/* SPDX-License-Identifier: GPL-3.0-or-later */
/*
 * cfront: the preprocessor and lexer (a C99 subset, enough for kernels).
 *
 * Object and function-like macros (# and ##, __VA_ARGS__), #if/#ifdef/
 * #ifndef/#elif/#else/#endif with defined(), #include "file" (read
 * relative to the including file) and #include <header>: the header's
 * line is kept for the output, and known headers (stdint.h, stddef.h,
 * stdbool.h, limits.h, string.h, math.h, immintrin.h ...) bring a small
 * built-in prelude of declarations.  #pragma, #line, #error, #warning are
 * skipped (#error inside a live group is an error).
 *
 * Every output token remembers where it came from: its own file offset,
 * and for tokens out of a macro expansion the source extent of the
 * outermost invocation in the main file, so that an AST node can be
 * mapped back to one contiguous piece of the original text (cf_span).
 *
 * Predefined: __STDC__, __STDC_VERSION__ 202311L, __STDC_HOSTED__,
 * __x86_64__, __x86_64, __amd64__, __LP64__, _LP64, __CHAR_BIT__,
 * __SIZEOF_{INT,LONG,POINTER,...}__, __ORDER_LITTLE_ENDIAN__,
 * __BYTE_ORDER__, and the target's feature macros (__SSE2__, __AVX2__,
 * __BMI2__, __POPCNT__ ...).  __GNUC__ is not defined: GNU extensions
 * are not parsed, so headers should take their portable paths.
 */
#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "cfront.h"

struct ptok {
	uint8_t kind, fl;
	uint16_t file;
	uint32_t off, len, line, col, sym;
	uint32_t o0, o1, grp;	/* origin extent in the main file, group */
};

struct ptbuf {
	struct ptok *t;
	uint32_t n, cap;
};

static struct ptok synth(const char *s, size_t n, const struct ptok *like);

static void
pt_push(struct ptbuf *b, const struct ptok *t)
{
	if (b->n == b->cap) {
		b->cap = newcap(b->cap, b->n + 1);
		b->t = xrealloc(b->t, b->cap * sizeof *b->t);
	}
	b->t[b->n++] = *t;
}

struct macro {
	uint32_t name;
	int fn, variadic, nparam;
	uint32_t param[32];
	struct ptbuf body;
	int active;
	int undef;
};

static struct {
	struct cf_unit *u;
	struct macro *m;
	int nm, mcap;
	uint32_t *ht;		/* name -> macro + 1 */
	uint32_t htcap;
	struct ptbuf syn;	/* synthetic text: file nfiles-1 */
	struct sbuf syntext;
	uint16_t synfile;
	uint32_t ngrp;
	uint8_t *grpbad;
	uint32_t grpcap;
	int depth;		/* include depth */
	const char *err;
	char errbuf[300];
	uint64_t known_hdr;	/* bit set of preludes already included */
} PP;

static uint32_t s_define, s_undef, s_include, s_if, s_ifdef, s_ifndef,
    s_elif, s_elifdef, s_elifndef, s_embed, s_else, s_endif, s_defined, s_va, s_pragma, s_line, s_error,
    s_warning, s_hash, s_hashhash, s_lp, s_rp, s_comma, s_ellipsis;
static uint32_t s_curline, s_curfile;

static void
pp_syms(void)
{
	s_define = sym_cstr("define");
	s_undef = sym_cstr("undef");
	s_include = sym_cstr("include");
	s_if = sym_cstr("if");
	s_ifdef = sym_cstr("ifdef");
	s_ifndef = sym_cstr("ifndef");
	s_elif = sym_cstr("elif");
	s_elifdef = sym_cstr("elifdef");
	s_elifndef = sym_cstr("elifndef");
	s_embed = sym_cstr("embed");
	s_else = sym_cstr("else");
	s_endif = sym_cstr("endif");
	s_defined = sym_cstr("defined");
	s_va = sym_cstr("__VA_ARGS__");
	s_pragma = sym_cstr("pragma");
	s_line = sym_cstr("line");
	s_error = sym_cstr("error");
	s_warning = sym_cstr("warning");
	s_hash = sym_cstr("#");
	s_hashhash = sym_cstr("##");
	s_lp = sym_cstr("(");
	s_rp = sym_cstr(")");
	s_comma = sym_cstr(",");
	s_ellipsis = sym_cstr("...");
	s_curline = sym_cstr("__LINE__");
	s_curfile = sym_cstr("__FILE__");
}

/* the line of a byte offset in the main file (for __LINE__ in a macro) */
static uint32_t
line_at(uint32_t off)
{
	const char *s = PP.u->ftext[0];
	uint32_t line = 1, k;

	for (k = 0; k < off && s[k]; k++)
		if (s[k] == '\n')
			line++;
	return line;
}

/* __LINE__ and __FILE__ are dynamic: they expand to the current token's
 * line and file, in ordinary text and in #if expressions alike.  For a
 * token out of a macro expansion the invocation's line/file is used, not
 * the macro definition's. */
static int
dyn_macro(const struct ptok *t, struct ptok *out)
{
	char buf[512];
	const char *f;
	uint32_t line;
	int invoked = (t->fl & CTF_MACRO) && t->grp && t->o0;

	if (t->kind != CK_ID)
		return 0;
	line = invoked ? line_at(t->o0) : t->line;
	f = PP.u->fname[invoked ? 0 : t->file];
	if (t->sym == s_curline) {
		snprintf(buf, sizeof buf, "%u", line);
		*out = synth(buf, strlen(buf), t);
		return 1;
	}
	if (t->sym == s_curfile) {
		snprintf(buf, sizeof buf, "\"%s\"", f ? f : "");
		*out = synth(buf, strlen(buf), t);
		return 1;
	}
	return 0;
}

static void
pp_error(const struct ptok *t, const char *fmt, const char *a)
{
	char m[200];

	if (PP.err)
		return;
	snprintf(m, sizeof m, fmt, a);
	if (t)
		snprintf(PP.errbuf, sizeof PP.errbuf, "%s:%u:%u: %s",
		    PP.u->fname[t->file], t->line, t->col, m);
	else
		snprintf(PP.errbuf, sizeof PP.errbuf, "%s", m);
	PP.err = PP.errbuf;
}

/* ---- files ---- */

static int
add_file(const char *name, char *text)
{
	struct cf_unit *u = PP.u;

	u->ftext = xrealloc(u->ftext, (size_t)(u->nfiles + 1) * sizeof *u->ftext);
	u->fname = xrealloc(u->fname, (size_t)(u->nfiles + 1) * sizeof *u->fname);
	u->ftext[u->nfiles] = text;
	u->fname[u->nfiles] = strdup(name);
	return u->nfiles++;
}

/* ---- the raw lexer ---- */

static const char *const puncts[] = {
	"...", "<<=", ">>=", "->", "++", "--", "<<", ">>", "<=", ">=", "==",
	"!=", "&&", "||", "*=", "/=", "%=", "+=", "-=", "&=", "^=", "|=", "##",
	"[", "]", "(", ")", "{", "}", ".", "&", "*", "+", "-", "~", "!", "/",
	"%", "<", ">", "^", "|", "?", ":", ";", "=", ",", "#", NULL
};

static void
lex_file(int file, struct ptbuf *out)
{
	const char *s = PP.u->ftext[file], *p = s;
	uint32_t line = 1;
	const char *lstart = s;
	int bol = 1, space = 0;

	while (*p) {
		struct ptok t;
		const char *st;
		int k;
		if (*p == '\n') {
			p++;
			line++;
			lstart = p;
			bol = 1;
			space = 0;
			continue;
		}
		if (*p == '\\' && p[1] == '\n') {
			p += 2;
			line++;
			lstart = p;
			continue;
		}
		if (*p == '\\' && p[1] == '\r' && p[2] == '\n') {
			p += 3;
			line++;
			lstart = p;
			continue;
		}
		if (isspace((unsigned char)*p)) {
			p++;
			space = 1;
			continue;
		}
		if (p[0] == '/' && p[1] == '/') {
			/* Translation phase 2 splices backslash-newline before
			 * comments are recognised, so a `//` comment continues
			 * across a spliced line. */
			while (*p && *p != '\n') {
				if (*p == '\\' && p[1] == '\n') {
					p += 2;
					line++;
					lstart = p;
					continue;
				}
				if (*p == '\\' && p[1] == '\r' && p[2] == '\n') {
					p += 3;
					line++;
					lstart = p;
					continue;
				}
				p++;
			}
			space = 1;
			continue;
		}
		if (p[0] == '/' && p[1] == '*') {
			p += 2;
			while (*p && !(p[0] == '*' && p[1] == '/')) {
				if (*p == '\n') {
					line++;
					lstart = p + 1;
				}
				p++;
			}
			if (*p)
				p += 2;
			space = 1;
			continue;
		}
		memset(&t, 0, sizeof t);
		t.file = (uint16_t)file;
		t.off = (uint32_t)(p - s);
		t.line = line;
		t.col = (uint32_t)(p - lstart) + 1;
		t.fl = (uint8_t)((bol ? CTF_BOL : 0) | (space ? CTF_SPACE : 0));
		st = p;
		if (isalpha((unsigned char)*p) || *p == '_' ||
		    ((*p == 'L' || *p == 'u' || *p == 'U') && (p[1] == '\'' ||
		    p[1] == '"'))) {
			if (((*p == 'L' || *p == 'u' || *p == 'U') &&
			    (p[1] == '\'' || p[1] == '"')) || (*p == 'u' &&
			    p[1] == '8' && (p[2] == '\'' || p[2] == '"')))
				goto quoted;
			while (isalnum((unsigned char)*p) || *p == '_' || *p == '$')
				p++;
			t.kind = CK_ID;
		} else if (isdigit((unsigned char)*p) || (*p == '.' &&
		    isdigit((unsigned char)p[1]))) {
			p++;
			for (;;) {
				if ((*p == '+' || *p == '-') && (p[-1] == 'e' ||
				    p[-1] == 'E' || p[-1] == 'p' || p[-1] == 'P'))
					p++;
				else if (isalnum((unsigned char)*p) || *p == '.' ||
				    *p == '_')
					p++;
				else if (*p == '\'' && (isalnum((unsigned char)p[1])
				    || p[1] == '_')) {
					/* a digit separator (C23) */
					p += 2;
					PP.u->c23 = 1;
				} else
					break;
			}
			t.kind = CK_NUM;
		} else if (*p == '\'' || *p == '"') {
			char q;
quoted:
			if (*p == 'u' && p[1] == '8')
				PP.u->c23 = 1;
			while (*p != '\'' && *p != '"')
				p++;	/* L, u, U, u8 */
			q = *p++;
			while (*p && *p != q && *p != '\n') {
				if (*p == '\\' && p[1])
					p++;
				p++;
			}
			if (*p == q)
				p++;
			t.kind = q == '"' ? CK_STR : CK_CHAR;
		} else {
			for (k = 0; puncts[k]; k++) {
				size_t l = strlen(puncts[k]);
				if (!strncmp(p, puncts[k], l)) {
					p += l;
					break;
				}
			}
			if (!puncts[k])
				p++;	/* a stray character: its own token */
			t.kind = CK_PUNCT;
		}
		t.len = (uint32_t)(p - st);
		t.sym = sym_intern(st, t.len);
		t.o0 = t.off;
		t.o1 = t.off + t.len;
		pt_push(out, &t);
		bol = 0;
		space = 0;
	}
}

/* ---- macros ---- */

static struct macro *
mac_find(uint32_t name)
{
	uint32_t j;

	if (!PP.htcap)
		return NULL;
	j = (name * 2654435761u) & (PP.htcap - 1);
	while (PP.ht[j]) {
		struct macro *m = &PP.m[PP.ht[j] - 1];
		if (m->name == name)
			return m->undef ? NULL : m;
		j = (j + 1) & (PP.htcap - 1);
	}
	return NULL;
}

static struct macro *
mac_new(uint32_t name)
{
	uint32_t j, i;
	struct macro *m;

	for (i = 0; i < (uint32_t)PP.nm; i++)
		if (PP.m[i].name == name) {
			m = &PP.m[i];
			free(m->body.t);
			memset(m, 0, sizeof *m);
			m->name = name;
			return m;
		}
	if ((uint32_t)(PP.nm + 1) * 2 > PP.htcap) {
		uint32_t cap = PP.htcap ? PP.htcap * 2 : 256;
		free(PP.ht);
		PP.ht = xcalloc(cap, sizeof *PP.ht);
		PP.htcap = cap;
		for (i = 0; i < (uint32_t)PP.nm; i++) {
			j = (PP.m[i].name * 2654435761u) & (cap - 1);
			while (PP.ht[j])
				j = (j + 1) & (cap - 1);
			PP.ht[j] = i + 1;
		}
	}
	if (PP.nm == PP.mcap) {
		PP.mcap = PP.mcap ? PP.mcap * 2 : 128;
		PP.m = xrealloc(PP.m, (size_t)PP.mcap * sizeof *PP.m);
	}
	m = &PP.m[PP.nm];
	memset(m, 0, sizeof *m);
	m->name = name;
	j = (name * 2654435761u) & (PP.htcap - 1);
	while (PP.ht[j])
		j = (j + 1) & (PP.htcap - 1);
	PP.ht[j] = (uint32_t)++PP.nm;
	{
		struct cf_unit *u = PP.u;
		u->macros = xrealloc(u->macros, (size_t)(u->nmacro + 1) *
		    sizeof *u->macros);
		u->macros[u->nmacro++] = name;
	}
	return m;
}

/* a token with new text (pasting, stringizing, numbers from #if) */
static struct ptok
synth(const char *s, size_t n, const struct ptok *like)
{
	struct ptok t = *like;
	struct cf_unit *u = PP.u;
	char *base0 = PP.syntext.p;

	t.file = PP.synfile;
	t.off = (uint32_t)PP.syntext.n;
	t.len = (uint32_t)n;
	sb_printf(&PP.syntext, "%.*s", (int)n, s);
	sb_putc(&PP.syntext, 0);
	if (PP.syntext.p != base0)
		u->ftext[PP.synfile] = PP.syntext.p;
	t.sym = sym_intern(s, n);
	if (n && (isalpha((unsigned char)*s) || *s == '_'))
		t.kind = CK_ID;
	else if (n && (isdigit((unsigned char)*s) || (*s == '.' && n > 1)))
		t.kind = CK_NUM;
	else if (n && *s == '"')
		t.kind = CK_STR;
	else if (n && *s == '\'')
		t.kind = CK_CHAR;
	else
		t.kind = CK_PUNCT;
	return t;
}

static const char *
ptext(const struct ptok *t)
{
	return PP.u->ftext[t->file] + t->off;
}

/* ---- the reader: a stack of token frames ---- */

struct frame {
	struct ptok *t;
	uint32_t n, i;
	struct macro *m;	/* re-enabled when the frame ends */
	int owned, file;	/* file frame: directives are seen */
};

struct reader {
	struct frame f[256];
	int nf;
};

static void
rd_push(struct reader *r, struct ptok *t, uint32_t n, struct macro *m,
    int owned, int file)
{
	struct frame *f;

	if (r->nf == 256) {
		pp_error(NULL, "macro expansion too deep%s", "");
		if (owned)
			free(t);
		return;
	}
	f = &r->f[r->nf++];
	f->t = t;
	f->n = n;
	f->i = 0;
	f->m = m;
	f->owned = owned;
	f->file = file;
	if (m)
		m->active = 1;
}

static void
rd_pop(struct reader *r)
{
	struct frame *f = &r->f[--r->nf];

	if (f->m)
		f->m->active = 0;
	if (f->owned)
		free(f->t);
}

/* the next token, popping finished expansion frames (not file frames) */
static struct ptok *
rd_peek(struct reader *r)
{
	while (r->nf > 0) {
		struct frame *f = &r->f[r->nf - 1];
		if (f->i < f->n)
			return &f->t[f->i];
		if (f->file)
			return NULL;
		rd_pop(r);
	}
	return NULL;
}

static int
rd_infile(struct reader *r)
{
	return r->nf > 0 && r->f[r->nf - 1].file;
}

static void expand_into(struct ptbuf *in, struct ptbuf *out, uint32_t grp,
    uint32_t o0, uint32_t o1);

static uint32_t
new_grp(void)
{
	if (PP.ngrp + 1 >= PP.grpcap) {
		uint32_t c = newcap(PP.grpcap, PP.ngrp + 2);
		PP.grpbad = xrealloc(PP.grpbad, c);
		memset(PP.grpbad + PP.grpcap, 0, c - PP.grpcap);
		PP.grpcap = c;
	}
	return ++PP.ngrp;
}

/* stringize raw argument tokens */
static struct ptok
stringize(const struct ptok *t, uint32_t n, const struct ptok *like)
{
	struct sbuf b = {0};
	struct ptok r;
	uint32_t i, k;

	sb_putc(&b, '"');
	for (i = 0; i < n; i++) {
		const char *s = ptext(&t[i]);
		if (i && (t[i].fl & CTF_SPACE))
			sb_putc(&b, ' ');
		for (k = 0; k < t[i].len; k++) {
			if ((t[i].kind == CK_STR || t[i].kind == CK_CHAR) &&
			    (s[k] == '"' || s[k] == '\\'))
				sb_putc(&b, '\\');
			sb_putc(&b, s[k]);
		}
	}
	sb_putc(&b, '"');
	r = synth(b.p, b.n, like);
	free(b.p);
	return r;
}

/*
 * Expand macro m whose name token is nt; for a function-like macro the
 * reader is at the '(' (already checked).  The replacement goes on the
 * reader as a new frame.
 */
static void
expand_macro(struct reader *r, struct macro *m, struct ptok nt)
{
	struct ptbuf args[33], body = {0}, *res;
	uint32_t i, nargs = 0, grp, o0, o1;
	int bad = 0;

	memset(args, 0, sizeof args);
	if (nt.grp) {
		grp = nt.grp;
		o0 = nt.o0;
		o1 = nt.o1;
	} else {
		grp = nt.file == 0 ? new_grp() : 0;
		o0 = nt.off;
		o1 = nt.off + nt.len;
	}
	if (m->fn) {
		int depth = 0;
		struct ptok *t;
		/* the '(' */
		t = rd_peek(r);
		r->f[r->nf - 1].i++;
		for (;;) {
			t = rd_peek(r);
			if (t == NULL) {
				pp_error(&nt, "unterminated call of macro %s",
				    sym_str(m->name));
				break;
			}
			r->f[r->nf - 1].i++;
			if (t->sym == s_lp)
				depth++;
			else if (t->sym == s_rp) {
				if (depth-- == 0) {
					if (t->grp != nt.grp)
						bad = 1;
					if (!t->grp && t->file == 0)
						o1 = t->off + t->len;
					break;
				}
			} else if (t->sym == s_comma && depth == 0 &&
			    !(m->variadic && nargs + 1 >= (uint32_t)m->nparam)) {
				if (nargs < 32)
					nargs++;
				continue;
			}
			if (t->grp != nt.grp)
				bad = 1;
			pt_push(&args[nargs], t);
		}
		nargs++;
		if (m->nparam == 0 && nargs == 1 && args[0].n == 0)
			nargs = 0;
		if ((int)nargs != m->nparam && !(m->variadic &&
		    (int)nargs == m->nparam - 1))
			pp_error(&nt, "macro %s: wrong number of arguments",
			    sym_str(m->name));
	}
	if (bad && nt.grp)
		PP.grpbad[nt.grp] = 1;
	/* substitute */
	for (i = 0; i < m->body.n; i++) {
		struct ptok t = m->body.t[i];
		int pi = -1, k;
		t.fl = (uint8_t)((t.fl & CTF_SPACE) | CTF_MACRO);
		if (m->fn && t.sym == s_hash && i + 1 < m->body.n) {
			for (k = 0; k < m->nparam; k++)
				if (m->param[k] == m->body.t[i + 1].sym)
					pi = k;
			if (pi >= 0) {
				struct ptok s = stringize(args[pi].t, args[pi].n, &t);
				s.fl = t.fl;
				pt_push(&body, &s);
				i++;
				continue;
			}
		}
		if (m->fn && t.kind == CK_ID)
			for (k = 0; k < m->nparam; k++)
				if (m->param[k] == t.sym)
					pi = k;
		if (pi >= 0) {
			int raw = (i > 0 && m->body.t[i - 1].sym == s_hashhash) ||
			    (i + 1 < m->body.n && m->body.t[i + 1].sym == s_hashhash);
			uint32_t j0 = body.n, j;
			if (raw) {
				for (j = 0; j < args[pi].n; j++)
					pt_push(&body, &args[pi].t[j]);
			} else {
				struct ptbuf ex = {0};
				expand_into(&args[pi], &ex, 0, 0, 0);
				for (j = 0; j < ex.n; j++)
					pt_push(&body, &ex.t[j]);
				free(ex.t);
			}
			for (j = j0; j < body.n; j++)
				body.t[j].fl |= CTF_MACRO;
			if (j0 < body.n)
				body.t[j0].fl = (uint8_t)((body.t[j0].fl & ~CTF_SPACE) |
				    (t.fl & CTF_SPACE));
			if (raw && args[pi].n == 0) {
				/* a placemarker: an empty token */
				struct ptok e = synth("", 0, &t);
				pt_push(&body, &e);
			}
			continue;
		}
		pt_push(&body, &t);
	}
	/* ## */
	for (i = 0; i < body.n; i++) {
		if (body.t[i].sym == s_hashhash && i > 0 && i + 1 < body.n &&
		    body.t[i].file != PP.synfile + 1) {
			struct sbuf b = {0};
			struct ptok p;
			sb_printf(&b, "%.*s%.*s", (int)body.t[i - 1].len,
			    ptext(&body.t[i - 1]), (int)body.t[i + 1].len,
			    ptext(&body.t[i + 1]));
			p = synth(b.p ? b.p : "", b.n, &body.t[i - 1]);
			free(b.p);
			body.t[i - 1] = p;
			memmove(&body.t[i], &body.t[i + 2], (body.n - i - 2) *
			    sizeof *body.t);
			body.n -= 2;
			i--;
		}
	}
	/* drop placemarkers */
	{
		uint32_t j = 0;
		for (i = 0; i < body.n; i++)
			if (body.t[i].len || body.t[i].kind != CK_PUNCT ||
			    body.t[i].file != PP.synfile)
				body.t[j++] = body.t[i];
		body.n = j;
	}
	for (i = 0; i < body.n; i++) {
		body.t[i].grp = grp;
		body.t[i].o0 = o0;
		body.t[i].o1 = o1;
		body.t[i].fl |= CTF_MACRO;
		if (nt.file != 0 && !nt.grp)
			body.t[i].file = body.t[i].file;	/* not main file */
	}
	if (body.n)
		body.t[0].fl = (uint8_t)((body.t[0].fl & ~CTF_SPACE) |
		    (nt.fl & CTF_SPACE));
	for (i = 0; i < 33; i++)
		free(args[i].t);
	res = &body;
	rd_push(r, res->t, res->n, m, 1, 0);
}

/* macro-expand a token list in isolation (arguments, #if lines) */
static void
expand_into(struct ptbuf *in, struct ptbuf *out, uint32_t grp, uint32_t o0,
    uint32_t o1)
{
	struct reader r;
	struct ptok *t;

	r.nf = 0;
	rd_push(&r, in->t, in->n, NULL, 0, 1);
	for (;;) {
		struct macro *m;
		t = rd_peek(&r);
		if (t == NULL) {
			/* the base frame is a "file": pop it at its end */
			if (r.nf == 1)
				break;
			continue;
		}
		r.f[r.nf - 1].i++;
		{
			struct ptok d;
			if (dyn_macro(t, &d)) {
				pt_push(out, &d);
				continue;
			}
		}
		if (t->kind == CK_ID && (m = mac_find(t->sym)) != NULL &&
		    !m->active) {
			struct ptok nt = *t, *q;
			if (m->fn) {
				q = rd_peek(&r);
				if (q == NULL || q->sym != s_lp) {
					pt_push(out, &nt);
					continue;
				}
			}
			expand_macro(&r, m, nt);
			if (PP.err)
				break;
			continue;
		}
		pt_push(out, t);
	}
	while (r.nf > 0)
		rd_pop(&r);
}

/* ---- #if expressions ---- */

struct cexp {
	struct ptok *t;
	uint32_t n, i;
	int err;
	int skip;		/* >0: consume tokens of a dead operand without
				 * evaluating (so division by zero there is fine) */
};

/*
 * C evaluates #if in intmax_t/uintmax_t with the usual arithmetic
 * conversions: a U-suffixed or too-large constant is uintmax_t, and a
 * negative operand is then converted to the large unsigned value.  A value
 * carries its signedness so comparisons and arithmetic can apply those
 * conversions; the bit pattern is always kept in v.
 */
struct cv {
	int64_t v;
	int u;			/* 1: uintmax_t */
};

static struct cv
cvs(int64_t v)
{
	struct cv r = {v, 0};
	return r;
}

static struct cv
cvu(uint64_t v)
{
	struct cv r = {(int64_t)v, 1};
	return r;
}

static struct cv cx_cond(struct cexp *c);

static int
cx_is(struct cexp *c, const char *s)
{
	if (c->i < c->n && c->t[c->i].len == strlen(s) &&
	    !strncmp(ptext(&c->t[c->i]), s, strlen(s))) {
		c->i++;
		return 1;
	}
	return 0;
}

int
cf_num_text(const char *s, size_t len, char *buf, size_t sz)
{
	size_t i, n = 0;
	int pre = len > 2 && s[0] == '0' && strchr("xXbB", s[1]) ? 2 : 0;

	if (len + 1 > sz)
		return 0;
	for (i = 0; i < len; i++) {
		if (s[i] != '\'') {
			buf[n++] = s[i];
			continue;
		}
		if (i == 0 || i + 1 == len || (int)i == pre ||
		    !isxdigit((unsigned char)s[i - 1]) ||
		    !isxdigit((unsigned char)s[i + 1]))
			return 0;
	}
	buf[n] = 0;
	return 1;
}

uint64_t
cf_num_value(const char *buf, char **end)
{
	char *e;
	uint64_t v;

	if (buf[0] == '0' && (buf[1] == 'b' || buf[1] == 'B'))
		v = strtoull(buf + 2, &e, 2);
	else
		v = strtoull(buf, &e, 0);
	if (end)
		*end = e;
	return v;
}

/* the numeric value of a character constant, like the C frontend's lexer */
static int
cx_charval(const char *s, size_t len)
{
	const char *e = s + len, *p = s;
	int v = 0, k;

	if (*p == 'L' || *p == 'u' || *p == 'U')
		p++;
	while (p < e && *p != '\'')
		p++;
	if (p < e)
		p++;
	if (p >= e)
		return 0;
	if (*p != '\\')
		return (unsigned char)*p;
	p++;
	if (p >= e)
		return 0;
	switch (*p) {
	case 'n': return 10;
	case 't': return 9;
	case 'r': return 13;
	case 'a': return 7;
	case 'b': return 8;
	case 'f': return 12;
	case 'v': return 11;
	case '\\': return '\\';
	case '\'': return '\'';
	case '"': return '"';
	case '?': return '?';
	case 'x':
		p++;
		while (p < e && isxdigit((unsigned char)*p)) {
			int d = isdigit((unsigned char)*p) ? *p - '0' :
			    tolower((unsigned char)*p) - 'a' + 10;
			v = v * 16 + d;
			p++;
		}
		return v;
	default:
		if (*p >= '0' && *p <= '7') {
			for (k = 0; k < 3 && p < e && *p >= '0' && *p <= '7'; k++)
				v = v * 8 + (*p++ - '0');
			return v;
		}
		return (unsigned char)*p;
	}
}

static struct cv
cx_prim(struct cexp *c)
{
	struct ptok *t;
	struct cv v, r;

	if (c->i >= c->n) {
		if (!c->skip)
			c->err = 1;
		return cvs(0);
	}
	if (cx_is(c, "(")) {
		v = cx_cond(c);
		if (!cx_is(c, ")") && !c->skip)
			c->err = 1;
		return v;
	}
	if (cx_is(c, "!"))
		return cvs(!cx_prim(c).v);
	if (cx_is(c, "-")) {
		v = cx_prim(c);
		return v.u ? cvu(0 - (uint64_t)v.v) :
		    cvs((int64_t)(0 - (uint64_t)v.v));
	}
	if (cx_is(c, "+"))
		return cx_prim(c);
	if (cx_is(c, "~")) {
		v = cx_prim(c);
		return v.u ? cvu(~(uint64_t)v.v) : cvs(~v.v);
	}
	t = &c->t[c->i++];
	if (t->kind == CK_NUM) {
		char buf[128], *p;
		uint64_t x;
		int u = 0;

		if (!cf_num_text(ptext(t), t->len, buf, sizeof buf) && !c->skip)
			c->err = 1;
		x = cf_num_value(buf, NULL);
		for (p = buf; *p; p++)
			if (*p == 'u' || *p == 'U')
				u = 1;
		/* an unsuffixed constant too large for intmax_t is uintmax_t
		 * (gcc's extension; C99 makes it a constraint violation) */
		if (x > (uint64_t)INT64_MAX)
			u = 1;
		return u ? cvu(x) : cvs((int64_t)x);
	}
	if (t->kind == CK_CHAR) {
		int q = cx_charval(ptext(t), t->len);
		const char *s = ptext(t);

		/* a plain char constant has type int; on this target char is
		 * signed, so '\xff' is -1 */
		if (*s == 'L' || *s == 'u' || *s == 'U')
			return cvs(q);
		return cvs((int64_t)(int8_t)(uint8_t)q);
	}
	if (t->kind == CK_ID)	/* an identifier left after expansion */
		return cvs(t->len == 4 && !strncmp(ptext(t), "true", 4));
	if (!c->skip)
		c->err = 1;
	return cvs(0);
}

static struct cv
cx_bin(struct cexp *c, int lev)
{
	static const char *const ops[][5] = {
		{"||"}, {"&&"}, {"|"}, {"^"}, {"&"}, {"==", "!="},
		{"<=", ">=", "<", ">"}, {"<<", ">>"}, {"+", "-"},
		{"*", "/", "%"}
	};
	struct cv a, b, r;
	int k;

	if (lev == 10)
		return cx_prim(c);
	a = cx_bin(c, lev + 1);
	for (;;) {
		const char *op = NULL;
		for (k = 0; k < 5 && ops[lev][k]; k++)
			if (cx_is(c, ops[lev][k])) {
				op = ops[lev][k];
				break;
			}
		if (op == NULL)
			return a;
		/* C's &&, || do not evaluate the right operand when the left
		 * already decides the result. */
		if (!c->skip && ((lev == 0 && !strcmp(op, "||") && a.v) ||
		    (lev == 1 && !strcmp(op, "&&") && !a.v))) {
			c->skip++;
			b = cx_bin(c, lev + 1);
			c->skip--;
			continue;
		}
		b = cx_bin(c, lev + 1);
		if (c->skip)
			continue;
		if (!strcmp(op, "||")) r = cvs(a.v || b.v);
		else if (!strcmp(op, "&&")) r = cvs(a.v && b.v);
		else if (!strcmp(op, "|"))
			r = a.u || b.u ? cvu((uint64_t)a.v | (uint64_t)b.v) :
			    cvs(a.v | b.v);
		else if (!strcmp(op, "^"))
			r = a.u || b.u ? cvu((uint64_t)a.v ^ (uint64_t)b.v) :
			    cvs(a.v ^ b.v);
		else if (!strcmp(op, "&"))
			r = a.u || b.u ? cvu((uint64_t)a.v & (uint64_t)b.v) :
			    cvs(a.v & b.v);
		else if (!strcmp(op, "==") || !strcmp(op, "!=") ||
		    !strcmp(op, "<=") || !strcmp(op, ">=") ||
		    !strcmp(op, "<") || !strcmp(op, ">")) {
			int eq = !strcmp(op, "==") || !strcmp(op, "!=");
			int cmp;
			if (a.u || b.u) {
				uint64_t ua = (uint64_t)a.v, ub = (uint64_t)b.v;
				cmp = eq ? ua == ub : !strcmp(op, "<=") ? ua <= ub :
				    !strcmp(op, ">=") ? ua >= ub :
				    !strcmp(op, "<") ? ua < ub : ua > ub;
			} else {
				cmp = eq ? a.v == b.v : !strcmp(op, "<=") ? a.v <= b.v :
				    !strcmp(op, ">=") ? a.v >= b.v :
				    !strcmp(op, "<") ? a.v < b.v : a.v > b.v;
			}
			r = cvs(!strcmp(op, "!=") ? !cmp : cmp);
		} else if (!strcmp(op, "<<")) {
			int sh = (int)(b.v & 63);
			r = a.u ? cvu((uint64_t)a.v << sh) :
			    cvs((int64_t)((uint64_t)a.v << sh));
		} else if (!strcmp(op, ">>")) {
			int sh = (int)(b.v & 63);
			r = a.u ? cvu((uint64_t)a.v >> sh) : cvs(a.v >> sh);
		} else if (!strcmp(op, "+"))
			r = a.u || b.u ? cvu((uint64_t)a.v + (uint64_t)b.v) :
			    cvs((int64_t)((uint64_t)a.v + (uint64_t)b.v));
		else if (!strcmp(op, "-"))
			r = a.u || b.u ? cvu((uint64_t)a.v - (uint64_t)b.v) :
			    cvs((int64_t)((uint64_t)a.v - (uint64_t)b.v));
		else if (!strcmp(op, "*"))
			r = a.u || b.u ? cvu((uint64_t)a.v * (uint64_t)b.v) :
			    cvs((int64_t)((uint64_t)a.v * (uint64_t)b.v));
		else if (b.v == 0) {
			c->err = 1;
			r = a;
		} else if (a.u || b.u) {
			uint64_t ua = (uint64_t)a.v, ub = (uint64_t)b.v;
			r = cvu(!strcmp(op, "/") ? ua / ub : ua % ub);
		} else if (b.v == -1) {
			/* avoid INT64_MIN / -1 UB in the evaluator itself */
			r = cvs(!strcmp(op, "/") ? (int64_t)(0 - (uint64_t)a.v) : 0);
		} else
			r = cvs(!strcmp(op, "/") ? a.v / b.v : a.v % b.v);
		a = r;
	}
}

static struct cv
cx_cond(struct cexp *c)
{
	struct cv a = cx_bin(c, 0), b, d;

	if (!cx_is(c, "?"))
		return a;
	if (a.v) {
		b = cx_cond(c);
		if (!cx_is(c, ":") && !c->skip)
			c->err = 1;
		c->skip++;
		d = cx_cond(c);
		c->skip--;
		return b;
	}
	c->skip++;
	b = cx_cond(c);
	c->skip--;
	if (!cx_is(c, ":") && !c->skip)
		c->err = 1;
	d = cx_cond(c);
	return d;
}

/* evaluate the directive line t[0..n) */
static int
pp_ifexpr(struct ptok *t, uint32_t n, const struct ptok *at)
{
	struct ptbuf in = {0}, out = {0};
	struct cexp c;
	uint32_t i;
	struct cv v;

	for (i = 0; i < n; i++) {
		if (t[i].sym == s_defined) {
			uint32_t nm;
			int par = 0;
			struct ptok one;
			if (i + 1 < n && t[i + 1].sym == s_lp)
				par = 1, i++;
			if (i + 1 >= n) {
				pp_error(at, "#if: defined needs a name%s", "");
				break;
			}
			nm = t[++i].sym;
			if (par && i + 1 < n && t[i + 1].sym == s_rp)
				i++;
			one = synth(mac_find(nm) ? "1" : "0", 1, &t[i]);
			pt_push(&in, &one);
			continue;
		}
		pt_push(&in, &t[i]);
	}
	expand_into(&in, &out, 0, 0, 0);
	c.t = out.t;
	c.n = out.n;
	c.i = 0;
	c.err = 0;
	c.skip = 0;
	v = cx_cond(&c);
	if (c.err || c.i != c.n)
		pp_error(at, "#if: cannot evaluate the expression%s", "");
	free(in.t);
	free(out.t);
	return v.v != 0;
}

/* ---- the built-in preludes for system headers ---- */

static const struct {
	const char *name;
	const char *text;
} preludes[] = {
	{"stdint.h",
	    "typedef signed char int8_t; typedef short int16_t; "
	    "typedef int int32_t; typedef long int64_t; "
	    "typedef unsigned char uint8_t; typedef unsigned short uint16_t; "
	    "typedef unsigned int uint32_t; typedef unsigned long uint64_t; "
	    "typedef signed char int_least8_t; typedef short int_least16_t; "
	    "typedef int int_least32_t; typedef long int_least64_t; "
	    "typedef unsigned char uint_least8_t; "
	    "typedef unsigned short uint_least16_t; "
	    "typedef unsigned int uint_least32_t; "
	    "typedef unsigned long uint_least64_t; "
	    "typedef signed char int_fast8_t; typedef long int_fast16_t; "
	    "typedef long int_fast32_t; typedef long int_fast64_t; "
	    "typedef unsigned char uint_fast8_t; "
	    "typedef unsigned long uint_fast16_t; "
	    "typedef unsigned long uint_fast32_t; "
	    "typedef unsigned long uint_fast64_t; "
	    "typedef long intptr_t; typedef unsigned long uintptr_t; "
	    "typedef long intmax_t; typedef unsigned long uintmax_t;\n"
	    "#define INT8_MIN (-128)\n#define INT8_MAX 127\n"
	    "#define UINT8_MAX 255\n#define INT16_MIN (-32767-1)\n"
	    "#define INT16_MAX 32767\n#define UINT16_MAX 65535\n"
	    "#define INT32_MIN (-2147483647-1)\n#define INT32_MAX 2147483647\n"
	    "#define UINT32_MAX 4294967295U\n"
	    "#define INT64_MIN (-9223372036854775807L-1)\n"
	    "#define INT64_MAX 9223372036854775807L\n"
	    "#define UINT64_MAX 18446744073709551615UL\n"
	    "#define SIZE_MAX 18446744073709551615UL\n"
	    "#define INTPTR_MAX 9223372036854775807L\n"
	    "#define UINTPTR_MAX 18446744073709551615UL\n"
	    "#define INT8_C(x) x\n#define INT16_C(x) x\n#define INT32_C(x) x\n"
	    "#define INT64_C(x) x ## L\n#define UINT8_C(x) x\n"
	    "#define UINT16_C(x) x\n#define UINT32_C(x) x ## U\n"
	    "#define UINT64_C(x) x ## UL\n"},
	{"inttypes.h", "#include <stdint.h>\n"},
	{"stddef.h",
	    "typedef unsigned long size_t; typedef long ptrdiff_t; "
	    "typedef int wchar_t; typedef void *nullptr_t;\n"
	    "#define NULL ((void*)0)\n"
	    "#define offsetof(t, m) ((size_t)&((t*)0)->m)\n"},
	{"stdbool.h",
	    "#define bool _Bool\n#define true 1\n#define false 0\n"
	    "#define __bool_true_false_are_defined 1\n"},
	{"limits.h",
	    "#define CHAR_BIT 8\n#define SCHAR_MIN (-128)\n#define SCHAR_MAX 127\n"
	    "#define UCHAR_MAX 255\n#define CHAR_MIN (-128)\n#define CHAR_MAX 127\n"
	    "#define SHRT_MIN (-32768)\n#define SHRT_MAX 32767\n"
	    "#define USHRT_MAX 65535\n#define INT_MIN (-2147483647-1)\n"
	    "#define INT_MAX 2147483647\n#define UINT_MAX 4294967295U\n"
	    "#define LONG_MIN (-9223372036854775807L-1)\n"
	    "#define LONG_MAX 9223372036854775807L\n"
	    "#define ULONG_MAX 18446744073709551615UL\n"
	    "#define LLONG_MIN (-9223372036854775807LL-1)\n"
	    "#define LLONG_MAX 9223372036854775807LL\n"
	    "#define ULLONG_MAX 18446744073709551615ULL\n"
	    "#define PATH_MAX 4096\n"},
	{"string.h",
	    "#include <stddef.h>\n"
	    "void *memcpy(void *restrict d, const void *restrict s, size_t n); "
	    "void *memmove(void *d, const void *s, size_t n); "
	    "void *memset(void *d, int c, size_t n); "
	    "int memcmp(const void *a, const void *b, size_t n); "
	    "size_t strlen(const char *s); "
	    "int strcmp(const char *a, const char *b); "
	    "char *strcpy(char *restrict d, const char *restrict s); "
	    "void *memchr(const void *s, int c, size_t n); "
	    "char *strchr(const char *s, int c); "
	    "int strncmp(const char *a, const char *b, size_t n); "
	    "char *strncpy(char *restrict d, const char *restrict s, size_t n); "
	    "char *strcat(char *restrict d, const char *restrict s); "
	    "char *strrchr(const char *s, int c); "
	    "char *strncat(char *restrict d, const char *restrict s, size_t n); "
	    "char *strstr(const char *h, const char *n); "
	    "size_t strspn(const char *s, const char *a); "
	    "size_t strcspn(const char *s, const char *r); "
	    "char *strpbrk(const char *s, const char *a); "
	    "char *strtok(char *restrict s, const char *restrict d); "
	    "char *strtok_r(char *restrict s, const char *restrict d, "
	    "char **restrict save); "
	    "char *strerror(int e); int strcoll(const char *a, const char *b); "
	    "char *strdup(const char *s); char *strndup(const char *s, size_t n); "
	    "size_t strnlen(const char *s, size_t n); "
	    "void *memmem(const void *h, size_t hn, const void *n, size_t nn); "
	    "char *strcasestr(const char *h, const char *n);\n"},
	{"stdlib.h",
	    "#include <stddef.h>\n"
	    "void *malloc(size_t n); void *calloc(size_t n, size_t m); "
	    "void *realloc(void *p, size_t n); void free(void *p); "
	    "void abort(void); void exit(int s); void _Exit(int s); "
	    "int atexit(void (*f)(void)); int abs(int x); "
	    "long labs(long x); long long llabs(long long x); "
	    "int rand(void); void srand(unsigned s); int atoi(const char *s); "
	    "long atol(const char *s); long long atoll(const char *s); "
	    "double atof(const char *s); "
	    "long strtol(const char *restrict s, char **restrict e, int b); "
	    "unsigned long strtoul(const char *restrict s, char **restrict e, "
	    "int b); "
	    "long long strtoll(const char *restrict s, char **restrict e, int b); "
	    "unsigned long long strtoull(const char *restrict s, "
	    "char **restrict e, int b); "
	    "double strtod(const char *restrict s, char **restrict e); "
	    "float strtof(const char *restrict s, char **restrict e); "
	    "long double strtold(const char *restrict s, char **restrict e); "
	    "void qsort(void *b, size_t n, size_t sz, "
	    "int (*cmp)(const void *, const void *)); "
	    "void *bsearch(const void *k, const void *b, size_t n, size_t sz, "
	    "int (*cmp)(const void *, const void *)); "
	    "char *getenv(const char *name); "
	    "int setenv(const char *name, const char *v, int over); "
	    "int unsetenv(const char *name); int system(const char *cmd); "
	    "char *realpath(const char *restrict p, char *restrict r); "
	    "char *mkdtemp(char *t); int mkstemp(char *t); "
	    "int mkstemps(char *t, int suffixlen);\n"
	    "#define EXIT_SUCCESS 0\n#define EXIT_FAILURE 1\n"
	    "#define RAND_MAX 2147483647\n"},
	{"ctype.h",
	    "int isdigit(int c); int isalpha(int c); int isalnum(int c); "
	    "int isspace(int c); int isupper(int c); int islower(int c); "
	    "int isxdigit(int c); int isprint(int c); int ispunct(int c); "
	    "int iscntrl(int c); int isgraph(int c); int isblank(int c); "
	    "int toupper(int c); int tolower(int c);\n"},
	{"errno.h",
	    "extern int errno;\n#define EDOM 33\n#define ERANGE 34\n"
	    "#define EINVAL 22\n#define ENOMEM 12\n#define EINTR 4\n"
	    "#define EAGAIN 11\n#define ENOENT 2\n#define EEXIST 17\n"
	    "#define EPIPE 32\n#define EACCES 13\n"},
	{"stdio.h",
	    "#include <stddef.h>\n#include <stdarg.h>\n"
	    "typedef struct __FILE FILE; typedef long fpos_t; "
	    "extern FILE *stdin, *stdout, *stderr; "
	    "int printf(const char *restrict f, ...); "
	    "int fprintf(FILE *restrict o, const char *restrict f, ...); "
	    "int puts(const char *s); int putchar(int c); "
	    "int fputs(const char *restrict s, FILE *restrict o); "
	    "int fputc(int c, FILE *o); int putc(int c, FILE *o); "
	    "size_t fwrite(const void *restrict p, size_t s, size_t n, "
	    "FILE *restrict o); "
	    "int sprintf(char *restrict d, const char *restrict f, ...); "
	    "int snprintf(char *restrict d, size_t n, const char *restrict f, "
	    "...); "
	    "int vprintf(const char *restrict f, va_list a); "
	    "int vfprintf(FILE *restrict o, const char *restrict f, va_list a); "
	    "int vsprintf(char *restrict d, const char *restrict f, va_list a); "
	    "int vsnprintf(char *restrict d, size_t n, const char *restrict f, "
	    "va_list a); "
	    "int scanf(const char *restrict f, ...); "
	    "int fscanf(FILE *restrict i, const char *restrict f, ...); "
	    "int sscanf(const char *restrict s, const char *restrict f, ...); "
	    "FILE *fopen(const char *restrict p, const char *restrict m); "
	    "FILE *freopen(const char *restrict p, const char *restrict m, "
	    "FILE *restrict f); "
	    "FILE *fdopen(int fd, const char *m); int fclose(FILE *f); "
	    "int fflush(FILE *f); "
	    "size_t fread(void *restrict p, size_t s, size_t n, "
	    "FILE *restrict f); "
	    "int fgetc(FILE *f); int getc(FILE *f); int getchar(void); "
	    "int ungetc(int c, FILE *f); "
	    "char *fgets(char *restrict s, int n, FILE *restrict f); "
	    "int fseek(FILE *f, long o, int w); long ftell(FILE *f); "
	    "void rewind(FILE *f); int feof(FILE *f); int ferror(FILE *f); "
	    "void clearerr(FILE *f); int fileno(FILE *f); "
	    "void perror(const char *s); "
	    "int setvbuf(FILE *restrict f, char *restrict b, int m, size_t n); "
	    "FILE *tmpfile(void); int remove(const char *p); "
	    "int rename(const char *a, const char *b); "
	    "FILE *popen(const char *c, const char *m); int pclose(FILE *f); "
	    "FILE *open_memstream(char **p, size_t *n); "
	    "FILE *fmemopen(void *restrict b, size_t n, "
	    "const char *restrict m);\n"
	    "#define EOF (-1)\n#define BUFSIZ 8192\n#define SEEK_SET 0\n"
	    "#define SEEK_CUR 1\n#define SEEK_END 2\n#define _IOFBF 0\n"
	    "#define _IOLBF 1\n#define _IONBF 2\n"},
	{"math.h",
	    "double sqrt(double x); float sqrtf(float x); "
	    "long double sqrtl(long double x); double fabs(double x); "
	    "float fabsf(float x); long double fabsl(long double x); "
	    "double floor(double x); float floorf(float x); "
	    "long double floorl(long double x); double ceil(double x); "
	    "float ceilf(float x); long double ceill(long double x); "
	    "double sin(double x); float sinf(float x); "
	    "long double sinl(long double x); double cos(double x); "
	    "float cosf(float x); long double cosl(long double x); "
	    "double tan(double x); float tanf(float x); "
	    "long double tanl(long double x); double asin(double x); "
	    "float asinf(float x); long double asinl(long double x); "
	    "double acos(double x); float acosf(float x); "
	    "long double acosl(long double x); double atan(double x); "
	    "float atanf(float x); long double atanl(long double x); "
	    "double sinh(double x); float sinhf(float x); "
	    "long double sinhl(long double x); double cosh(double x); "
	    "float coshf(float x); long double coshl(long double x); "
	    "double tanh(double x); float tanhf(float x); "
	    "long double tanhl(long double x); double asinh(double x); "
	    "float asinhf(float x); long double asinhl(long double x); "
	    "double acosh(double x); float acoshf(float x); "
	    "long double acoshl(long double x); double atanh(double x); "
	    "float atanhf(float x); long double atanhl(long double x); "
	    "double exp(double x); float expf(float x); "
	    "long double expl(long double x); double exp2(double x); "
	    "float exp2f(float x); long double exp2l(long double x); "
	    "double expm1(double x); float expm1f(float x); "
	    "long double expm1l(long double x); double log(double x); "
	    "float logf(float x); long double logl(long double x); "
	    "double log10(double x); float log10f(float x); "
	    "long double log10l(long double x); double log2(double x); "
	    "float log2f(float x); long double log2l(long double x); "
	    "double log1p(double x); float log1pf(float x); "
	    "long double log1pl(long double x); double logb(double x); "
	    "float logbf(float x); long double logbl(long double x); "
	    "double cbrt(double x); float cbrtf(float x); "
	    "long double cbrtl(long double x); double round(double x); "
	    "float roundf(float x); long double roundl(long double x); "
	    "double trunc(double x); float truncf(float x); "
	    "long double truncl(long double x); double rint(double x); "
	    "float rintf(float x); long double rintl(long double x); "
	    "double nearbyint(double x); float nearbyintf(float x); "
	    "long double nearbyintl(long double x); double erf(double x); "
	    "float erff(float x); long double erfl(long double x); "
	    "double erfc(double x); float erfcf(float x); "
	    "long double erfcl(long double x); double tgamma(double x); "
	    "float tgammaf(float x); long double tgammal(long double x); "
	    "double lgamma(double x); float lgammaf(float x); "
	    "long double lgammal(long double x); "
	    "double pow(double x, double y); float powf(float x, float y); "
	    "long double powl(long double x, long double y); "
	    "double fmin(double x, double y); float fminf(float x, float y); "
	    "long double fminl(long double x, long double y); "
	    "double fmax(double x, double y); float fmaxf(float x, float y); "
	    "long double fmaxl(long double x, long double y); "
	    "double fmod(double x, double y); float fmodf(float x, float y); "
	    "long double fmodl(long double x, long double y); "
	    "double atan2(double x, double y); float atan2f(float x, float y); "
	    "long double atan2l(long double x, long double y); "
	    "double hypot(double x, double y); float hypotf(float x, float y); "
	    "long double hypotl(long double x, long double y); "
	    "double copysign(double x, double y); "
	    "float copysignf(float x, float y); "
	    "long double copysignl(long double x, long double y); "
	    "double nextafter(double x, double y); "
	    "float nextafterf(float x, float y); "
	    "long double nextafterl(long double x, long double y); "
	    "double remainder(double x, double y); "
	    "float remainderf(float x, float y); "
	    "long double remainderl(long double x, long double y); "
	    "double fdim(double x, double y); float fdimf(float x, float y); "
	    "long double fdiml(long double x, long double y); "
	    "double fma(double x, double y, double z); "
	    "float fmaf(float x, float y, float z); "
	    "long double fmal(long double x, long double y, long double z); "
	    "double frexp(double x, int *e); float frexpf(float x, int *e); "
	    "long double frexpl(long double x, int *e); "
	    "double ldexp(double x, int e); float ldexpf(float x, int e); "
	    "long double ldexpl(long double x, int e); "
	    "double scalbn(double x, int e); float scalbnf(float x, int e); "
	    "long double scalbnl(long double x, int e); "
	    "double modf(double x, double *i); float modff(float x, float *i); "
	    "long double modfl(long double x, long double *i); "
	    "int ilogb(double x); int ilogbf(float x); "
	    "int ilogbl(long double x); long lround(double x); "
	    "long lroundf(float x); long lroundl(long double x); "
	    "long long llround(double x); long long llroundf(float x); "
	    "long long llroundl(long double x); long lrint(double x); "
	    "long lrintf(float x); long lrintl(long double x); "
	    "long long llrint(double x); long long llrintf(float x); "
	    "long long llrintl(long double x); double nan(const char *t); "
	    "float nanf(const char *t); long double nanl(const char *t); "
	    "\n#define INFINITY (1e300 * 1e300)\n#define NAN (0.0 / 0.0)\n"
	    "#define HUGE_VAL INFINITY\n#define HUGE_VALF ((float)INFINITY)\n"
	    "#define M_E 2.7182818284590452354\n#define M_LN2 0.69314718055994530942\n"
	    "#define M_LN10 2.30258509299404568402\n"
	    "#define M_PI 3.14159265358979323846\n"
	    "#define M_PI_2 1.57079632679489661923\n"
	    "#define M_SQRT2 1.41421356237309504880\n"
	    "#define isnan(x) ((x) != (x))\n"
	    "#define isinf(x) ((x) == INFINITY || (x) == -INFINITY)\n"
	    "#define isfinite(x) (!isnan(x) && !isinf(x))\n"
	    "#define signbit(x) __cf_signbit((double)(x))\n"
	    "int __cf_signbit(double x);\n"},
	{"assert.h", "#define assert(e) ((void)0)\n"
	    "#ifndef static_assert\n#define static_assert _Static_assert\n"
	    "#endif\n"},
	{"immintrin.h",
	    "typedef struct __cf_m128i { long __v[2]; } __m128i; "
	    "typedef struct __cf_m256i { long __v[4]; } __m256i; "
	    "typedef struct __cf_m512i { long __v[8]; } __m512i; "
	    "typedef struct __cf_m128 { float __v[4]; } __m128; "
	    "typedef struct __cf_m256 { float __v[8]; } __m256; "
	    "typedef struct __cf_m512 { float __v[16]; } __m512; "
	    "typedef struct __cf_m128d { double __v[2]; } __m128d; "
	    "typedef struct __cf_m256d { double __v[4]; } __m256d; "
	    "typedef struct __cf_m512d { double __v[8]; } __m512d;\n"},
	{"x86intrin.h", "#include <immintrin.h>\n"},
	{"emmintrin.h", "#include <immintrin.h>\n"},
	{"smmintrin.h", "#include <immintrin.h>\n"},
	{"nmmintrin.h", "#include <immintrin.h>\n"},
	{"tmmintrin.h", "#include <immintrin.h>\n"},
	{"xmmintrin.h", "#include <immintrin.h>\n"},
	{"float.h",
	    "#define FLT_MAX 3.40282347e+38F\n#define DBL_MAX 1.7976931348623157e+308\n"
	    "#define FLT_EPSILON 1.19209290e-7F\n"
	    "#define DBL_EPSILON 2.2204460492503131e-16\n"
	    "#define FLT_MIN 1.17549435e-38F\n#define DBL_MIN 2.2250738585072014e-308\n"
	    "#define FLT_MANT_DIG 24\n#define DBL_MANT_DIG 53\n"
	    "#define LDBL_MANT_DIG 64\n#define FLT_DIG 6\n#define DBL_DIG 15\n"
	    "#define LDBL_MAX 1.18973149535723176502e+4932L\n"
	    "#define LDBL_MIN 3.36210314311209350626e-4932L\n"
	    "#define LDBL_EPSILON 1.08420217248550443401e-19L\n"
	    "#define FLT_RADIX 2\n#define FLT_EVAL_METHOD 0\n"},
	/* x86-64 glibc's layouts and values: the sizes the code may take, the
	 * calls it may make (none of them is modelled) */
	{"setjmp.h",
	    "typedef long jmp_buf[25]; typedef long sigjmp_buf[25]; "
	    "int setjmp(jmp_buf e); _Noreturn void longjmp(jmp_buf e, int v); "
	    "int _setjmp(jmp_buf e); _Noreturn void _longjmp(jmp_buf e, int v); "
	    "int sigsetjmp(sigjmp_buf e, int m); "
	    "_Noreturn void siglongjmp(sigjmp_buf e, int v);\n"},
	{"stdarg.h",
	    "typedef struct __cf_va_list { unsigned __gp, __fp; void *__o, *__r; "
	    "} va_list[1]; "
	    "void __cf_va_start(va_list a); void *__cf_va_arg(va_list a); "
	    "void __cf_va_end(va_list a); void __cf_va_copy(va_list d, va_list s);\n"
	    "#define va_start(a, last) __cf_va_start(a)\n"
	    "#define va_arg(a, t) (*(t *)__cf_va_arg(a))\n"
	    "#define va_end(a) __cf_va_end(a)\n"
	    "#define va_copy(d, s) __cf_va_copy(d, s)\n"},
	{"strings.h",
	    "#include <stddef.h>\n"
	    "int strcasecmp(const char *a, const char *b); "
	    "int strncasecmp(const char *a, const char *b, size_t n); "
	    "int ffs(int i);\n"},
	{"sys/types.h",
	    "#include <stddef.h>\n"
	    "typedef long ssize_t; typedef long off_t; typedef int pid_t; "
	    "typedef unsigned mode_t; typedef unsigned uid_t; typedef unsigned gid_t; "
	    "typedef long time_t; typedef long clock_t; typedef int clockid_t; "
	    "typedef long suseconds_t; typedef unsigned long dev_t; "
	    "typedef unsigned long ino_t; typedef unsigned long nlink_t; "
	    "typedef long blksize_t; typedef long blkcnt_t;\n"},
	{"unistd.h",
	    "#include <sys/types.h>\n"
	    "ssize_t read(int fd, void *b, size_t n); "
	    "ssize_t write(int fd, const void *b, size_t n); int close(int fd); "
	    "off_t lseek(int fd, off_t o, int w); int pipe(int fd[2]); "
	    "int dup(int fd); int dup2(int a, int b); pid_t fork(void); "
	    "int execv(const char *p, char *const a[]); "
	    "int execvp(const char *f, char *const a[]); "
	    "_Noreturn void _exit(int s); pid_t getpid(void); "
	    "int isatty(int fd); int access(const char *p, int m); "
	    "int unlink(const char *p); int rmdir(const char *p); "
	    "int chdir(const char *p); char *getcwd(char *b, size_t n); "
	    "ssize_t readlink(const char *restrict p, char *restrict b, size_t n); "
	    "unsigned sleep(unsigned s); long sysconf(int n);\n"
	    "#define STDIN_FILENO 0\n#define STDOUT_FILENO 1\n"
	    "#define STDERR_FILENO 2\n#define F_OK 0\n#define X_OK 1\n"
	    "#define W_OK 2\n#define R_OK 4\n"},
	{"time.h",
	    "#include <sys/types.h>\n"
	    "struct timespec { time_t tv_sec; long tv_nsec; }; "
	    "struct tm { int tm_sec, tm_min, tm_hour, tm_mday, tm_mon, tm_year, "
	    "tm_wday, tm_yday, tm_isdst; long tm_gmtoff; const char *tm_zone; }; "
	    "clock_t clock(void); time_t time(time_t *t); "
	    "int clock_gettime(clockid_t c, struct timespec *t); "
	    "double difftime(time_t a, time_t b); "
	    "int nanosleep(const struct timespec *r, struct timespec *rem); "
	    "struct tm *localtime(const time_t *t); "
	    "struct tm *gmtime(const time_t *t); "
	    "size_t strftime(char *restrict s, size_t n, const char *restrict f, "
	    "const struct tm *restrict t);\n"
	    "#define CLOCKS_PER_SEC 1000000L\n#define CLOCK_REALTIME 0\n"
	    "#define CLOCK_MONOTONIC 1\n#define CLOCK_PROCESS_CPUTIME_ID 2\n"
	    "#define CLOCK_THREAD_CPUTIME_ID 3\n"},
	{"signal.h",
	    "#include <sys/types.h>\n"
	    "typedef int sig_atomic_t; typedef void (*sighandler_t)(int); "
	    "sighandler_t signal(int s, sighandler_t h); int raise(int s); "
	    "int kill(pid_t p, int s);\n"
	    "#define SIG_DFL ((sighandler_t)0)\n#define SIG_IGN ((sighandler_t)1)\n"
	    "#define SIG_ERR ((sighandler_t)-1)\n#define SIGHUP 1\n#define SIGINT 2\n"
	    "#define SIGQUIT 3\n#define SIGILL 4\n#define SIGTRAP 5\n#define SIGABRT 6\n"
	    "#define SIGBUS 7\n#define SIGFPE 8\n#define SIGKILL 9\n"
	    "#define SIGUSR1 10\n#define SIGSEGV 11\n#define SIGUSR2 12\n"
	    "#define SIGPIPE 13\n#define SIGALRM 14\n#define SIGTERM 15\n"
	    "#define SIGCHLD 17\n#define SIGXCPU 24\n#define SIGXFSZ 25\n"},
	{"fcntl.h",
	    "#include <sys/types.h>\n"
	    "int open(const char *p, int f, ...); int fcntl(int fd, int c, ...);\n"
	    "#define O_RDONLY 0\n#define O_WRONLY 1\n#define O_RDWR 2\n"
	    "#define O_CREAT 0100\n#define O_EXCL 0200\n#define O_TRUNC 01000\n"
	    "#define O_APPEND 02000\n#define O_NONBLOCK 04000\n"
	    "#define O_CLOEXEC 02000000\n"},
	{"sys/stat.h",
	    "#include <time.h>\n"
	    "struct stat { dev_t st_dev; ino_t st_ino; nlink_t st_nlink; "
	    "mode_t st_mode; uid_t st_uid; gid_t st_gid; int __pad0; "
	    "dev_t st_rdev; off_t st_size; blksize_t st_blksize; "
	    "blkcnt_t st_blocks; struct timespec st_atim, st_mtim, st_ctim; "
	    "long __unused[3]; }; "
	    "int stat(const char *restrict p, struct stat *restrict b); "
	    "int fstat(int fd, struct stat *b); int mkdir(const char *p, mode_t m); "
	    "mode_t umask(mode_t m);\n"
	    "#define S_IFMT 0170000\n#define S_IFDIR 0040000\n"
	    "#define S_IFREG 0100000\n#define S_ISDIR(m) (((m) & S_IFMT) == S_IFDIR)\n"
	    "#define S_ISREG(m) (((m) & S_IFMT) == S_IFREG)\n"
	    "#define S_IRWXU 0700\n#define S_IRUSR 0400\n#define S_IWUSR 0200\n"
	    "#define S_IXUSR 0100\n"},
	{"sys/wait.h",
	    "#include <sys/types.h>\n"
	    "pid_t wait(int *s); pid_t waitpid(pid_t p, int *s, int o);\n"
	    "#define WNOHANG 1\n#define WEXITSTATUS(s) (((s) & 0xff00) >> 8)\n"
	    "#define WTERMSIG(s) ((s) & 0x7f)\n#define WIFEXITED(s) (WTERMSIG(s) == 0)\n"
	    "#define WIFSIGNALED(s) (((signed char)(((s) & 0x7f) + 1) >> 1) > 0)\n"},
	{"sys/mman.h",
	    "#include <sys/types.h>\n"
	    "void *mmap(void *a, size_t n, int p, int f, int fd, off_t o); "
	    "int munmap(void *a, size_t n); int mprotect(void *a, size_t n, int p);\n"
	    "#define PROT_NONE 0\n#define PROT_READ 1\n#define PROT_WRITE 2\n"
	    "#define PROT_EXEC 4\n#define MAP_SHARED 1\n#define MAP_PRIVATE 2\n"
	    "#define MAP_ANONYMOUS 0x20\n#define MAP_ANON MAP_ANONYMOUS\n"
	    "#define MAP_FAILED ((void *)-1)\n"},
	{"sys/resource.h",
	    "#include <sys/types.h>\n"
	    "typedef unsigned long rlim_t; "
	    "struct rlimit { rlim_t rlim_cur, rlim_max; }; "
	    "int getrlimit(int r, struct rlimit *l); "
	    "int setrlimit(int r, const struct rlimit *l);\n"
	    "#define RLIMIT_CPU 0\n#define RLIMIT_FSIZE 1\n#define RLIMIT_DATA 2\n"
	    "#define RLIMIT_STACK 3\n#define RLIMIT_CORE 4\n#define RLIMIT_AS 9\n"
	    "#define RLIM_INFINITY (~0UL)\n"},
	{"poll.h",
	    "struct pollfd { int fd; short events, revents; }; "
	    "typedef unsigned long nfds_t; "
	    "int poll(struct pollfd *f, nfds_t n, int t);\n"
	    "#define POLLIN 1\n#define POLLPRI 2\n#define POLLOUT 4\n"
	    "#define POLLERR 8\n#define POLLHUP 16\n#define POLLNVAL 32\n"},
	{"dlfcn.h",
	    "void *dlopen(const char *f, int m); void *dlsym(void *restrict h, "
	    "const char *restrict s); int dlclose(void *h); char *dlerror(void);\n"
	    "#define RTLD_LAZY 1\n#define RTLD_NOW 2\n#define RTLD_GLOBAL 0x100\n"
	    "#define RTLD_NEXT ((void *)-1L)\n#define RTLD_DEFAULT ((void *)0)\n"},
	{"sys/sysctl.h", "#include <stddef.h>\n"},
	{"complex.h",
	    "#define complex _Complex\n"
	    "#define _Complex_I ((double _Complex)1.0)\n"
	    "#define I _Complex_I\n"
	    "double creal(double _Complex z); double cimag(double _Complex z); "
	    "double cabs(double _Complex z); double carg(double _Complex z); "
	    "double _Complex conj(double _Complex z); "
	    "double _Complex cexp(double _Complex z); "
	    "double _Complex clog(double _Complex z); "
	    "double _Complex cpow(double _Complex a, double _Complex b); "
	    "double _Complex csqrt(double _Complex z); "
	    "double _Complex csin(double _Complex z); "
	    "double _Complex ccos(double _Complex z); "
	    "double _Complex ctan(double _Complex z); "
	    "double _Complex csinh(double _Complex z); "
	    "double _Complex ccosh(double _Complex z); "
	    "double _Complex ctanh(double _Complex z); "
	    "double _Complex casin(double _Complex z); "
	    "double _Complex cacos(double _Complex z); "
	    "double _Complex catan(double _Complex z); "
	    "float crealf(float _Complex z); float cimagf(float _Complex z); "
	    "float cabsf(float _Complex z); "
	    "float _Complex conjf(float _Complex z);\n"},
	{NULL, NULL}
};
/* known_hdr has a bit for each */
typedef char cf_preludes_fit[sizeof preludes / sizeof preludes[0] <= 65 ?
    1 : -1];

/* GNU's builtins that C code calls without a header, declared in every
 * unit; the type-generic overflow checks take any arguments */
static const char builtins_text[] =
    "int __builtin_popcount(unsigned x); int __builtin_popcountl(unsigned long x); "
    "int __builtin_popcountll(unsigned long long x); "
    "int __builtin_clz(unsigned x); int __builtin_clzl(unsigned long x); "
    "int __builtin_clzll(unsigned long long x); "
    "int __builtin_ctz(unsigned x); int __builtin_ctzl(unsigned long x); "
    "int __builtin_ctzll(unsigned long long x); "
    "int __builtin_parity(unsigned x); int __builtin_parityll(unsigned long long x); "
    "int __builtin_ffs(int x); int __builtin_ffsll(long long x); "
    "unsigned short __builtin_bswap16(unsigned short x); "
    "unsigned __builtin_bswap32(unsigned x); "
    "unsigned long __builtin_bswap64(unsigned long x); "
    "_Bool __builtin_add_overflow(); _Bool __builtin_sub_overflow(); "
    "_Bool __builtin_mul_overflow(); void __builtin_prefetch(const void *p, ...); "
    "typedef __int128 __int128_t; "
    "typedef unsigned __int128 __uint128_t;\n"
    "#define __builtin_expect(e, c) (e)\n";

static void process(struct reader *r, struct ptbuf *out);

const char *cf_pp_tail;
const char *cf_pp_incdir;

static void
include_text(struct reader *r, const char *name, const char *text,
    int builtin, struct ptbuf *out)
{
	struct ptbuf raw = {0};
	int f = add_file(name, strdup(text));
	uint32_t i;
	struct reader sub;

	lex_file(f, &raw);
	for (i = 0; i < raw.n; i++)
		if (builtin)
			raw.t[i].fl |= CTF_BUILTIN;
	if (++PP.depth > 64) {
		pp_error(NULL, "#include nested too deeply (%s)", name);
		free(raw.t);
		PP.depth--;
		return;
	}
	sub.nf = 0;
	rd_push(&sub, raw.t, raw.n, NULL, 1, 1);
	process(&sub, out);
	while (sub.nf > 0)
		rd_pop(&sub);
	PP.depth--;
	(void)r;
}

static char *
read_file(const char *path)
{
	FILE *fp = fopen(path, "rb");
	struct sbuf b = {0};
	char buf[4096];
	size_t n;

	if (fp == NULL)
		return NULL;
	while ((n = fread(buf, 1, sizeof buf, fp)) > 0)
		sb_printf(&b, "%.*s", (int)n, buf);
	fclose(fp);
	sb_puts(&b, "");
	return b.p;
}

static void
do_include(struct reader *r, struct ptok *t, uint32_t n, struct ptok *at,
    struct ptbuf *out)
{
	char name[256];
	const char *s;
	int sys, k;

	if (n == 0) {
		pp_error(at, "#include needs a file%s", "");
		return;
	}
	s = ptext(&t[0]);
	if (t[0].kind == CK_STR) {
		snprintf(name, sizeof name, "%.*s", (int)t[0].len - 2, s + 1);
		sys = 0;
	} else if (t[0].sym == sym_cstr("<")) {
		/* <a/b.h>: the text up to '>' */
		const char *e = strchr(s, '>');
		if (e == NULL || (size_t)(e - s) > sizeof name) {
			pp_error(at, "#include <...>: no '>'%s", "");
			return;
		}
		snprintf(name, sizeof name, "%.*s", (int)(e - s - 1), s + 1);
		sys = 1;
	} else {
		pp_error(at, "#include: a \"file\" or <header>%s", "");
		return;
	}
	if (sys) {
		if (at->file == 0 || !(at->fl & CTF_BUILTIN))
			if (PP.depth == 0 || at->file == 0)
				sb_printf(&PP.u->includes, "#include <%s>\n", name);
		for (k = 0; preludes[k].name; k++)
			if (!strcmp(preludes[k].name, name)) {
				if (PP.known_hdr & ((uint64_t)1 << k))
					return;
				PP.known_hdr |= (uint64_t)1 << k;
				include_text(r, name, preludes[k].text, 1, out);
				return;
			}
		return;	/* unknown: its declarations are not known */
	}
	{
		char path[1024];
		const char *cur = PP.u->fname[at->file], *sl = strrchr(cur, '/');
		char *text;
		if (name[0] == '/' || sl == NULL)
			snprintf(path, sizeof path, "%s", name);
		else
			snprintf(path, sizeof path, "%.*s/%s", (int)(sl - cur), cur,
			    name);
		text = read_file(path);
		if (text == NULL && cf_pp_incdir && name[0] != '/') {
			snprintf(path, sizeof path, "%s/%s", cf_pp_incdir, name);
			text = read_file(path);
		}
		if (text == NULL) {
			pp_error(at, "#include \"%s\": cannot read it", name);
			return;
		}
		include_text(r, path, text, 0, out);
		free(text);
	}
}

#define EMBED_MAX 65536	/* bytes of one #embed */

/* a file's bytes, whatever they are (read_file's text stops at a NUL) */
static char *
read_bytes(const char *path, size_t *n)
{
	FILE *fp = fopen(path, "rb");
	char *p = NULL;
	size_t cap = 0, got;

	*n = 0;
	if (fp == NULL)
		return NULL;
	do {
		if (*n + 4096 > cap) {
			cap = cap ? cap * 2 : 8192;
			p = xrealloc(p, cap);
		}
		got = fread(p + *n, 1, 4096, fp);
		*n += got;
	} while (got == 4096);
	fclose(fp);
	return p;
}

/* t[i] is "(": its closing parenthesis' place, or n */
static uint32_t
embed_close(const struct ptok *t, uint32_t i, uint32_t n)
{
	int depth = 0;

	for (; i < n; i++) {
		if (t[i].sym == s_lp)
			depth++;
		else if (t[i].sym == s_rp && --depth == 0)
			return i;
	}
	return n;
}

/*
 * #embed "file" with C23's parameters: limit(N), prefix(...), suffix(...)
 * and if_empty(...).  The file is read beside the including one, its bytes
 * as integer constants with commas between them.
 */
static void
do_embed(struct ptok *t, uint32_t n, struct ptok *at, struct ptbuf *out)
{
	char name[256], path[1024], num[16], *bytes;
	const char *cur = PP.u->fname[at->file], *sl = strrchr(cur, '/'), *s;
	struct ptok *pre = NULL, *suf = NULL, *emp = NULL, one;
	uint32_t npre = 0, nsuf = 0, nemp = 0, i, e;
	size_t len, k;
	int64_t lim = -1;

	PP.u->c23 = 1;
	if (n == 0) {
		pp_error(at, "#embed needs a file%s", "");
		return;
	}
	s = ptext(&t[0]);
	if (t[0].kind == CK_STR) {
		snprintf(name, sizeof name, "%.*s", (int)t[0].len - 2, s + 1);
		i = 1;
	} else {
		pp_error(at, "#embed: a \"file\"%s", "");
		return;
	}
	while (i < n) {
		const char *w = ptext(&t[i]);
		size_t wl = t[i].len;
		/* the __limit__ spelling is the same parameter */
		if (wl > 4 && !strncmp(w, "__", 2) && !strncmp(w + wl - 2, "__", 2)) {
			w += 2;
			wl -= 4;
		}
		if (t[i].kind != CK_ID || i + 1 >= n || t[i + 1].sym != s_lp ||
		    (e = embed_close(t, i + 1, n)) == n) {
			pp_error(at, "#embed: unknown parameter '%s'",
			    sym_str(t[i].sym));
			return;
		}
		if (wl == 5 && !strncmp(w, "limit", 5)) {
			struct cexp c;
			struct cv v;
			struct ptbuf in = {0}, ex = {0};
			uint32_t q;
			for (q = i + 2; q < e; q++)
				pt_push(&in, &t[q]);
			expand_into(&in, &ex, 0, 0, 0);
			c.t = ex.t;
			c.n = ex.n;
			c.i = 0;
			c.err = 0;
			c.skip = 0;
			v = cx_cond(&c);
			if (c.err || c.i != c.n || v.v < 0)
				pp_error(at, "#embed: limit needs an integer "
				    "constant, 0 or more%s", "");
			lim = v.v;
			free(in.t);
			free(ex.t);
		} else if (wl == 6 && !strncmp(w, "prefix", 6)) {
			pre = &t[i + 2];
			npre = e - i - 2;
		} else if (wl == 6 && !strncmp(w, "suffix", 6)) {
			suf = &t[i + 2];
			nsuf = e - i - 2;
		} else if (wl == 8 && !strncmp(w, "if_empty", 8)) {
			emp = &t[i + 2];
			nemp = e - i - 2;
		} else {
			pp_error(at, "#embed: unknown parameter '%s'",
			    sym_str(t[i].sym));
			return;
		}
		i = e + 1;
		if (PP.err)
			return;
	}
	if (name[0] == '/' || sl == NULL)
		snprintf(path, sizeof path, "%s", name);
	else
		snprintf(path, sizeof path, "%.*s/%s", (int)(sl - cur), cur, name);
	bytes = read_bytes(path, &len);
	if (bytes == NULL) {
		pp_error(at, "#embed \"%s\": cannot read it", name);
		return;
	}
	if (lim >= 0 && (uint64_t)lim < len)
		len = (size_t)lim;
	if (len > EMBED_MAX) {
		char m[200];
		snprintf(m, sizeof m, "%s\": %zu bytes, more than %d", name, len,
		    EMBED_MAX);
		pp_error(at, "#embed \"%s", m);
		free(bytes);
		return;
	}
	if (len == 0) {
		for (i = 0; i < nemp; i++)
			pt_push(out, &emp[i]);
		free(bytes);
		return;
	}
	for (i = 0; i < npre; i++)
		pt_push(out, &pre[i]);
	for (k = 0; k < len; k++) {
		int m = snprintf(num, sizeof num, "%d", (unsigned char)bytes[k]);
		if (k) {
			one = synth(",", 1, at);
			one.fl &= ~CTF_BOL;
			pt_push(out, &one);
		}
		one = synth(num, (size_t)m, at);
		one.fl &= ~CTF_BOL;
		pt_push(out, &one);
	}
	for (i = 0; i < nsuf; i++)
		pt_push(out, &suf[i]);
	free(bytes);
}

static void
do_define(struct ptok *t, uint32_t n, struct ptok *at)
{
	struct macro *m;
	uint32_t i = 1;

	if (n == 0 || t[0].kind != CK_ID) {
		pp_error(at, "#define needs a name%s", "");
		return;
	}
	m = mac_new(t[0].sym);
	if (n > 1 && t[1].sym == s_lp && !(t[1].fl & CTF_SPACE)) {
		m->fn = 1;
		i = 2;
		while (i < n && t[i].sym != s_rp) {
			if (t[i].sym == s_ellipsis) {
				m->variadic = 1;
				if (m->nparam < 32)
					m->param[m->nparam++] = s_va;
			} else if (t[i].kind == CK_ID && m->nparam < 32)
				m->param[m->nparam++] = t[i].sym;
			i++;
			if (i < n && t[i].sym == s_comma)
				i++;
		}
		i++;
	}
	for (; i < n; i++)
		pt_push(&m->body, &t[i]);
}

/* the main loop over a reader whose bottom frame is a file */
static void
process(struct reader *r, struct ptbuf *out)
{
	/* conditional stack: live, taken (some branch taken), else seen */
	uint8_t live[256], taken[256];
	int nc = 0;
	struct ptok *t;

	for (;;) {
		struct macro *m;
		int on = 1, k;
		if (PP.err)
			return;
		for (k = 0; k < nc; k++)
			on &= live[k];
		t = rd_peek(r);
		if (t == NULL) {
			if (r->nf > 1) {	/* a file frame inside: never */
				rd_pop(r);
				continue;
			}
			break;
		}
		if (rd_infile(r) && t->sym == s_hash && (t->fl & CTF_BOL)) {
			/* a directive: the rest of the line */
			struct frame *f = &r->f[r->nf - 1];
			uint32_t s0 = f->i + 1, e = s0;
			struct ptok at = *t;
			uint32_t d;
			while (e < f->n && !(f->t[e].fl & CTF_BOL))
				e++;
			f->i = e;
			if (s0 == e)
				continue;	/* the null directive */
			d = f->t[s0].sym;
			if (d == s_if || d == s_ifdef || d == s_ifndef) {
				int v = 0;
				if (nc == 256) {
					pp_error(&at, "#if nested too deeply%s", "");
					return;
				}
				if (on) {
					if (d == s_if)
						v = pp_ifexpr(&f->t[s0 + 1], e - s0 - 1, &at);
					else if (e > s0 + 1)
						v = (mac_find(f->t[s0 + 1].sym) != NULL) ==
						    (d == s_ifdef);
				}
				live[nc] = (uint8_t)v;
				taken[nc] = (uint8_t)(v || !on);
				nc++;
			} else if (d == s_elif || d == s_elifdef ||
			    d == s_elifndef) {
				if (nc == 0) {
					pp_error(&at, "#%s without #if",
					    sym_str(d));
					return;
				}
				nc--;
				on = 1;
				for (k = 0; k < nc; k++)
					on &= live[k];
				if (taken[nc] || !on)
					live[nc] = 0;
				else if (d == s_elif) {
					live[nc] = (uint8_t)pp_ifexpr(&f->t[s0 + 1],
					    e - s0 - 1, &at);
					taken[nc] = live[nc];
				} else {
					PP.u->c23 = 1;
					live[nc] = 0;
					if (e == s0 + 1)
						pp_error(&at, "#%s needs a name",
						    sym_str(d));
					else
						live[nc] = (mac_find(f->t[s0 + 1].sym) !=
						    NULL) == (d == s_elifdef);
					taken[nc] = live[nc];
				}
				nc++;
			} else if (d == s_else) {
				if (nc == 0) {
					pp_error(&at, "#else without #if%s", "");
					return;
				}
				live[nc - 1] = !taken[nc - 1];
				taken[nc - 1] = 1;
			} else if (d == s_endif) {
				if (nc == 0) {
					pp_error(&at, "#endif without #if%s", "");
					return;
				}
				nc--;
			} else if (!on)
				continue;
			else if (d == s_define)
				do_define(&f->t[s0 + 1], e - s0 - 1, &at);
			else if (d == s_undef) {
				if (e > s0 + 1 && (m = mac_find(f->t[s0 + 1].sym)))
					m->undef = 1;
			} else if (d == s_include)
				do_include(r, &f->t[s0 + 1], e - s0 - 1, &at, out);
			else if (d == s_embed)
				do_embed(&f->t[s0 + 1], e - s0 - 1, &at, out);
			else if (d == s_error)
				pp_error(&at, "#error%s", "");
			else if (d == s_pragma || d == s_line || d == s_warning ||
			    f->t[s0].kind == CK_NUM)
				;
			else
				pp_error(&at, "unknown directive #%s",
				    sym_str(d));
			continue;
		}
		r->f[r->nf - 1].i++;
		if (!on)
			continue;
		{
			struct ptok d;
			if (dyn_macro(t, &d)) {
				pt_push(out, &d);
				continue;
			}
		}
		if (t->kind == CK_ID && (m = mac_find(t->sym)) != NULL &&
		    !m->active) {
			struct ptok nt = *t, *q;
			if (m->fn) {
				q = rd_peek(r);
				if (q == NULL || q->sym != s_lp) {
					pt_push(out, &nt);
					continue;
				}
			}
			expand_macro(r, m, nt);
			continue;
		}
		pt_push(out, t);
	}
	if (nc && !PP.err)
		pp_error(NULL, "#if without #endif%s", "");
}

static void
predefine(const char *name, const char *val)
{
	struct macro *m = mac_new(sym_cstr(name));
	struct ptok like;
	struct ptok t;

	memset(&like, 0, sizeof like);
	like.fl = CTF_BUILTIN;
	t = synth(val, strlen(val), &like);
	t.fl = CTF_BUILTIN;
	pt_push(&m->body, &t);
}

int
cf_preprocess(struct cf_unit *u, const char *path, const char *text,
    const struct cf_target *tg)
{
	struct ptbuf raw = {0}, out = {0};
	struct reader r;
	uint32_t i;
	int k;
	static const char *const pre[][2] = {
		{"__STDC__", "1"}, {"__STDC_VERSION__", "202311L"},
		{"__STDC_HOSTED__", "1"}, {"__x86_64__", "1"}, {"__x86_64", "1"},
		{"__amd64__", "1"}, {"__LP64__", "1"}, {"_LP64", "1"},
		{"__CHAR_BIT__", "8"}, {"__SIZEOF_INT__", "4"},
		{"__SIZEOF_LONG__", "8"}, {"__SIZEOF_LONG_LONG__", "8"},
		{"__SIZEOF_SHORT__", "2"}, {"__SIZEOF_POINTER__", "8"},
		{"__SIZEOF_SIZE_T__", "8"}, {"__ORDER_LITTLE_ENDIAN__", "1234"},
		{"__ORDER_BIG_ENDIAN__", "4321"}, {"__BYTE_ORDER__", "1234"},
		{"__ucas_cfront__", "1"}
	};

	memset(&PP, 0, sizeof PP);
	PP.u = u;
	pp_syms();
	u->path = path;
	u->text = strdup(text);
	add_file(path, u->text);
	PP.synfile = (uint16_t)add_file("<macro>", strdup(""));
	sb_puts(&PP.syntext, "");
	u->ftext[PP.synfile] = PP.syntext.p;
	for (i = 0; i < sizeof pre / sizeof pre[0]; i++)
		predefine(pre[i][0], pre[i][1]);
	if (tg)
		for (k = 0; k < CF_NFEAT; k++)
			if (tg->feat & CF_F(k))
				predefine(cf_feat_macro(k), "1");
	new_grp();
	r.nf = 0;
	include_text(&r, "<builtins>", builtins_text, 1, &out);
	lex_file(0, &raw);
	rd_push(&r, raw.t, raw.n, NULL, 1, 1);
	process(&r, &out);
	while (r.nf > 0)
		rd_pop(&r);
	/* added (the macro rewrite, cf_macro.c): the contract's models, C
	 * definitions in a file of their own after the main file, so the
	 * lowering inlines them and the emitter never prints them */
	if (cf_pp_tail && cf_pp_tail[0] && !PP.err)
		include_text(&r, "<contract>", cf_pp_tail, 0, &out);
	if (PP.err) {
		sb_puts(&u->err, PP.err);
		free(out.t);
		return 0;
	}
	/* to SoA; a token from a bad group, or of another file inside a
	 * main-file invocation, keeps grp but gets file 0xffff origin */
	{
		struct cf_toks *tk = &u->tk;
		tk->n = 0;
		tk->cap = out.n + 1;
		tk->kind = xmalloc(tk->cap);
		tk->fl = xmalloc(tk->cap);
		tk->file = xmalloc(tk->cap * sizeof *tk->file);
		tk->off = xmalloc(tk->cap * sizeof *tk->off);
		tk->len = xmalloc(tk->cap * sizeof *tk->len);
		tk->line = xmalloc(tk->cap * sizeof *tk->line);
		tk->col = xmalloc(tk->cap * sizeof *tk->col);
		tk->sym = xmalloc(tk->cap * sizeof *tk->sym);
		u->tk_o0 = xmalloc(tk->cap * sizeof *u->tk_o0);
		u->tk_o1 = xmalloc(tk->cap * sizeof *u->tk_o1);
		u->tk_grp = xmalloc(tk->cap * sizeof *u->tk_grp);
		for (i = 0; i <= out.n; i++) {
			struct ptok e, *p;
			if (i == out.n) {
				memset(&e, 0, sizeof e);
				e.kind = CK_EOF;
				e.file = 0;
				e.sym = sym_cstr("<eof>");
				if (out.n) {
					e.line = out.t[out.n - 1].line;
					e.col = out.t[out.n - 1].col;
					e.file = out.t[out.n - 1].file;
				}
				p = &e;
			} else
				p = &out.t[i];
			tk->kind[i] = p->kind;
			tk->fl[i] = p->fl;
			tk->file[i] = p->file;
			tk->off[i] = p->off;
			tk->len[i] = p->len;
			tk->line[i] = p->line;
			tk->col[i] = p->col;
			tk->sym[i] = p->sym;
			u->tk_o0[i] = p->o0;
			u->tk_o1[i] = p->o1;
			u->tk_grp[i] = p->grp && PP.grpbad[p->grp] ? 0xffffffffu :
			    p->grp;
			tk->n++;
		}
	}
	u->synfile = PP.synfile;
	free(out.t);
	return 1;
}

const char *
cf_tok_text(const struct cf_unit *u, uint32_t i, size_t *n)
{
	*n = u->tk.len[i];
	return u->ftext[u->tk.file[i]] + u->tk.off[i];
}

int
cf_is_macro(const struct cf_unit *u, uint32_t sym)
{
	int i;

	for (i = 0; i < u->nmacro; i++)
		if (u->macros[i] == sym)
			return 1;
	return 0;
}

/*
 * The main-file text of tokens t0..t1: both ends must be main-file
 * tokens or the first/last token of a main-file macro invocation, and
 * no directive may sit in between.
 */
int
cf_tspan(const struct cf_unit *u, uint32_t t0, uint32_t t1, uint32_t *from,
    uint32_t *to)
{
	uint32_t g0 = u->tk_grp[t0], g1 = u->tk_grp[t1], i;
	const char *s;

	if (t1 < t0 || t1 >= u->tk.n)
		return 0;
	if (g0 == 0xffffffffu || g1 == 0xffffffffu)
		return 0;
	if (g0 == 0 && u->tk.file[t0] != 0)
		return 0;
	if (g1 == 0 && u->tk.file[t1] != 0)
		return 0;
	if (g0 && t0 > 0 && u->tk_grp[t0 - 1] == g0)
		return 0;
	if (g1 && t1 + 1 < u->tk.n && u->tk_grp[t1 + 1] == g1)
		return 0;
	for (i = t0; i <= t1; i++)
		if (u->tk_grp[i] == 0xffffffffu ||
		    (u->tk_grp[i] == 0 && u->tk.file[i] != 0))
			return 0;
	*from = u->tk_o0[t0];
	*to = u->tk_o1[t1];
	if (*to <= *from)
		return 0;
	/* no directive inside */
	s = u->ftext[0];
	for (i = *from; i < *to; i++)
		if (s[i] == '\n') {
			uint32_t j = i + 1;
			while (j < *to && (s[j] == ' ' || s[j] == '\t'))
				j++;
			if (j < *to && s[j] == '#')
				return 0;
		}
	return 1;
}
