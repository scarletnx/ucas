# Macro rewrites: whole programs rebuilt from what they do

`c optimize` proves local rewrites: a value, a loop, a switch.  The
macro rewrite changes the structure of a whole program instead, by
observing every input it may take and the output it is meant to give,
and building the cheapest program with the same input-output behaviour.
The result is not meant to be read.  It is tied to the cost model, and
it is destructive: an enum can become one expression that happens to
give the same value, and a parser can become a decision tree over its
input's characters.  So it is off by default.  `c optimize` runs it and
shows it as a hint, with its code, only when the cost model says it
beats what `c optimize` does without it.  The option `macro` applies it
wherever it is cheaper than the original.

Code: `src/cf_macro.c` (the contract, the interpreter, the synthesis,
validation), `src/cf_arch.inc` (the architecture rewrites), `src/cf_mopt.inc`
(structural and algebraic macro-mode passes), the commands in `src/cf_cmd.c`.
Tests: `tests/cfmacro.ucas`, `tests/cfunswitch.ucas`, `tests/cfmopt.ucas`,
`tests/cfront/macro*.c`, `tests/cfront/unswitch.c`, `tests/cfront/mopt*.c`,
and their contracts `*.ucm`.

## The whitelist: a contract

What ruins a compiler's knowledge is code it cannot see: an unknown
function may do anything, so nothing can be assumed across a call.  Rust
gets exclusivity from its semantics.  C does not, so ucas turns the
problem around: **nothing outside the translation unit is assumed, and
everything outside it must be declared**.

- Every input the entry reads (its parameters, `argc`, an `argv[K]`
  string, an extern global) must have a bound.  An input without one is
  any value its type allows, so the rewrite is refused the moment the
  program reads it.  The refusal names the input and the line.
- Every function called that is not defined in the unit must be
  modelled, in a pure way:
  - `model PROTO = EXPR` (a C expression of its parameters) or
    `model PROTO { BODY }`.  The interpreter checks the model is pure
    while it runs: it may not write memory it did not allocate, write
    output or call a hole.
  - `order PROTO [= EXPR]`: an **ordering hole**, the only effect
    allowed.  Its calls are events whose order and arguments are part of
    the output (integers by value, `char *` by their bytes).  It does not
    clobber memory (the frame condition of separation logic: Reynolds,
    LICS 2002), so a mutator such as `mremap` is a hole that changes
    nothing the program can see.  Its result, if used, has a pure model.
- What C's library does is known ahead of time and built in (ISO/IEC
  9899:2011, clause 7): `strlen`, `strcmp`, `mem*`, `str*`, `malloc` and
  `free`, the ctype functions, `atoi`, `strtol`, the `printf` family,
  `exit`, `abort`, the correctly rounded `math.h` functions.
- **An error not checked for is assumed not to happen.**  A `malloc`
  whose result is never compared with a null pointer does not fail.  If
  `errno` is never read, the inputs on which `strtol` would set `ERANGE`
  are outside the domain.  An error that *is* checked is one the program
  expects; the rewrite is refused until the contract says
  `assume malloc ok`.  Inputs on which the original has undefined
  behaviour are outside the domain too.  Both kinds are counted in the
  report, with an example.  On how much a compiler may exploit such
  assumptions: Wang et al., SOSP 2013.

```
# tests/cfront/macro2.ucm
input argc 2 2
input argv[1] str 1 2 '0' '9'            # length 1..2, characters '0'..'9'
model int clampi(int x, int lo, int hi) = x < lo ? lo : x > hi ? hi : x
order void log_event(int code, const char *what)
```

Directives: `entry NAME`, `input NAME LO HI`,
`input NAME str LMIN LMAX CLO CHI`, `input NAME float LO HI` (or
`double`), `model`, `order`,
`assume NAME ok`, `points N` (the domain's cap, 65536), `steps N` (one
run's cap).  `assume NAME LO HI` given on the command line counts as an
input.  A contract's models are also handed to the ordinary `c optimize`
(as a file preprocessed after the main one), so its lowering inlines
them.

**Without a contract** the whitelist still bounds some functions.  An
input with no bound is any value of its type, so a function whose
parameters are small types (`char`, `short`, `bool`; at most 65536
combinations) is its own complete domain.  Such functions are entries of
their own, priced over all their inputs.

**Domains too large to run** (more than `points`, or with floats) are
sampled: 8192 inputs, the corners among them (each input at its ends,
empty and longest strings, 0.0).  The synthesis fits on half of them and
everything is checked on all of them, and tables over the whole input
are off.  The result is then tested, not proved.  It is shown, but only
`approx` applies it.

## The macro rewrite

1. **Run everything.**  A C interpreter (C99 on LP64 x86-64: the same
   promotions, conversions and wrap as the lowering, and every UB a
   stop) runs the entry on every input of the domain.  A run's trace is
   its output: the bytes on stdout and stderr (adjacent writes merged),
   the calls of the holes and their arguments, and how it ended (return
   value, `exit` status, `abort`).  String literals and const globals
   are built once, as a loader would, and are not charged to the runs.
2. **Group the behaviours.**  Traces are grouped by their skeleton: the
   events, and each output's text with its decimal numbers and echoed
   input strings abstracted.  So "unknown command %s" is one group and
   the usage message another.
3. **Fit every value** of a group as a function of the inputs'
   *features*: integer inputs, a string's length, its value as a decimal
   number, its first characters, whether it equals one of the program's
   own string literals, its index.  Fits, cheapest first: a constant, an
   affine or quadratic form (exact integer coefficients), an affine form
   in two features, a range test, a decision tree (CART splits chosen by
   entropy, simple fits at the leaves: Breiman et al. 1984, Quinlan
   1986), a table over one feature, a table over the whole input.  An
   output is printed as one `printf` whose format is the skeleton with
   `%ld` and `%s` slots (programming by example's substring and number
   expressions: Gulwani, POPL 2011).  The group itself is chosen the same
   way.
4. **Three syntheses compete**: decision trees as deep as they come,
   tables preferred to deep trees, and 64-bit register-constant LUTs
   (single-bit masks for 2-valued functions over span <= 64, and 2-bit /
   4-bit packed 64-bit constants over spans <= 32 / <= 16).  Each is
   validated and the meter picks the cheaper.
5. **Validate.**  The new program is parsed and run by the same
   interpreter on every input of the domain, and its traces must equal
   the original's (translation validation: Pnueli, Siegel, Singerman,
   TACAS 1998; Necula, PLDI 2000).  The inputs on which the original has
   UB or an unchecked error are free.  The proof is "exhaustive over the
   contract".
6. **Price.**  The interpreter carries a cost meter built from the
   target's numbers (`cf_target`: ALU, multiply, divide, load, branch
   misses), with stdio modelled per call, per byte and per conversion.
   Memory goes through a simulated L1 (32 KB, 8 ways), L2 (1 MB, 16
   ways) and L3 (8 MB, 16 ways) with 64-byte lines and LRU, and a
   next-line prefetcher on L2 misses (Smith, Computing Surveys 1982).
   An L1 hit costs the target's load, an L2 hit 14 cycles, an L3 hit 40,
   memory 200 (typical figures: Drepper, "What every programmer should
   know about memory", 2007; Hennessy and Patterson, *Computer
   Architecture: A Quantitative Approach*, ch. 2).  Simple ALU work
   costs a third of the target's number (three or four issue a cycle),
   and small static functions are inlined.  Loops a compiler would
   vectorise run in its lanes: the loops cfront's own vectoriser takes
   (`cf_extract_loop`), every access at a unit stride and no float
   reduction, are priced at their ALU work and L1 hits over the lanes
   (the target's vector bytes, 32 with AVX2, over the widest element),
   their misses as they are.  A strided access (stride 2 to 8: the
   fields of interleaved records) moves its stride's data per element
   and pays shuffles; a gather (an index that is not affine in the
   loop's) is an access per element; a scatter store vectorises only
   with AVX-512.  The iterations short of a full vector run as scalars,
   and a vector loop pays a setup.  Addresses are laid out as a process
   has them: statics apart; the heap in jemalloc's size classes
   (FreeBSD's malloc: no header, four classes per doubling; J. Evans,
   "A scalable concurrent malloc(3) implementation for FreeBSD", BSDCan
   2006), objects of a class next to one another; locals on a stack
   that returning frames give back.  Calibrated on a sieve whose
   flags are bytes or bits, against clang -O2 on this host (below).
   Each conditional branch has a 2-bit saturating counter (Smith, ISCA
   1981), and each switch remembers its last target; a wrong guess costs
   the target's branch miss.  The state is cold at the start of each run
   of `main` (a process of its own) and warm across the runs of any
   other entry (a function called again and again), whose inputs are
   then visited in a scrambled order.
   Each program is priced as its mean cycles per run over the domain:
   the original, the rewrite, and what `c optimize` makes of the
   original.

This is partial evaluation and supercompilation taken to the limit of a
finite input domain (Futamura 1971; Jones, Gomard, Sestoft 1993; Turchin,
TOPLAS 1986), with the program rebuilt from its input-output table as
in synthesis from examples (Solar-Lezama et al., ASPLOS 2006).

## Architecture rewrites

Tabulating a whole program is not always the cheapest form, and it says
nothing outside the contract.  Architecture rewrites keep the program
and change how it is built: how its data is represented, where its
memory lives, which of its functions compute and which look up.  Each
is a source-to-source rewrite proposed from what the runs observed (the
interpreter records each allocation site, each function's arguments and
purity, and each call site's values per frame).  Each is then validated
like the macro rewrite or proved for every input, and priced with the
same meter.  They are applied greedily, one after another, while each
pays (a search over rewrites, as superoptimizers search over code:
Massalin, ASPLOS 1987; Schkufza, Sharma, Aiken, ASPLOS 2013; Sasnauskas
et al., arXiv:1711.04422; Bunel et al., arXiv:1611.01787).  Choosing
among representations by cost is data representation synthesis's
question (Hawkins et al., PLDI 2011), asked here of finished C.

| rewrite | what | proof |
|---|---|---|
| tabulate | a pure function of the file whose integer arguments stay in a small box becomes a table over that box, with the function itself as the fallback outside it (memo functions: Michie, Nature 1968) | every entry is the function's value, computed: exact for every input |
| rebuild | a pure function whose parameters' whole types are small (`char`, `short`, `bool`) is rebuilt by the macro synthesis over all of them | exhaustive over its types: exact for every input |
| re-encode | an enum's constants get the values that make the code producing them cheapest: a classifier mapping characters to token kinds gives each kind made by exactly one character that character's code, and is then rebuilt for the new codes (so `classify` becomes the identity on them). This is the state-assignment problem of logic synthesis (De Micheli, Brayton, Sangiovanni-Vincentelli, TCAD 1985; Villa, Sangiovanni-Vincentelli, NOVA, TCAD 1990) | validated over the contract; for every input when every use of the enum's values is nominal (equality, switch, store, pass, return), since a bijective renaming then commutes with the program |
| stack | a malloc of one size, with one object alive per frame and none outliving the frame that made it, becomes a buffer in that frame, and its free becomes a no-op (escape analysis: Choi et al., OOPSLA 1999) | validated over the contract |
| hoist | a pure call (`strlen`, `strcmp`, … or a pure function of the file) that returned the same value all through each run of its loop is computed once before the loop (the "a compiler cannot know `strlen` is constant here" case) | validated over the contract |
| enum tables | the global arrays indexed only by an enum's values are laid out anew when it is re-encoded (`a'[new(k)] = a[old(k)]`), so an index is a nominal use too | with the re-encoding |
| narrow | an integer array whose every use is `a[i]` gets the smallest type its values fit (the values seen stored; a const table's values in its object; statics start at zero). This is what bit-width analysis finds statically (Stephenson, Babb, Amarasinghe, PLDI 2000); here the ranges are the contract's | validated over the contract (outside it a narrowed value may wrap: the contract's semantics) |
| soa | a global or local array of structures of scalar fields, used only as `a[i].f`, becomes one array per field (structure peeling; Radtke, Weinzierl, arXiv:2502.16517) | validated over the contract |
| dispatch | a pure function of one string (and up to three integers), seen called with strings of lengths LMIN..LMAX over characters CLO..CHI (and integers in the ranges seen), becomes a dispatcher: inside that box (checked first) the function is rebuilt by the macro synthesis over every input of the box, as a decision tree over the string's characters and the program's literals; outside it the original runs | exhaustive over the box, the original outside: exact for every input |
| pack | an integer array whose values (as seen) span fewer than 2^k, for k = 1, 2 or 4, is stored in k bits per element (`ucas_pgetK`/`ucas_psetK`, shifts and masks; a local's values biased by their minimum, a global's zero kept). Reads, writes, compound assignments and `++` are rewritten, nested ones inside | validated over the contract |
| split | hot/cold splitting: the fields accessed less than 1/2, 1/4 or 1/8 as often as the hottest (one candidate per distinct cold set) move to a struct of their own behind a pointer (structure splitting: Chilimbi, Davidson, Larus, PLDI 1999; Hundt et al., CGO 2006). When every object of the struct is an element of one global array, the cold parts are a parallel array whose pointers `main` sets first. When every object comes from malloc or calloc sites (never resized), each such call becomes `ucas_split_alloc_TAG`, which allocates the hot block (sized by the program's own `sizeof`, which shrinks) and takes the cold part from a pool of 256-element chunks, recycled through a free list, so cold parts stay away from hot ones; arrays get a cold block of their own.  The frees of those objects become `ucas_split_free_TAG` | validated over the contract |
| struct fields | the struct's body is written anew from evidence: narrowed field types (bytes); bit-fields for the fields of small ranges, next to one another; the packing order (only when it shrinks the struct); the hottest fields first; fields by affinity (two fields accessed close together on one object, counted by the runs: Chilimbi, Davidson, Larus, PLDI 1999; Hundt, Mannarswamy, Chakrabarti, CGO 2006). Positional initializers are permuted with the order, and a field whose address is taken keeps its type | validated over the contract |
| memo cache | a pure 1- or 2-argument integer function whose observed domain exceeds the direct-table box gets a 256-entry direct-mapped L1 software cache in front of the original | exact for every input: cache hit returns the value previously computed for that exact key, miss calls the original |
| prefix tabulate | (library mode, `macro`) a pure 1-integer-argument loop function in a library is evaluated on `[0, 255]` and given a narrowed `static const` lookup table with the original as fallback outside `[0, 255]` | every entry computed by the interpreter, original outside: exact for every input |
| pack struct | (library mode, `macro`) a file-local non-escaping struct is reordered by descending field alignment whenever the new layout is strictly smaller | structural: no address-of-field or external ABI exposure, exact for every input |

None of the struct layouts is applied by rule.  A language that always
reorders (Rust's default layout packs by alignment) can split fields
that are used together across cache lines, or pull a cold field
between two hot ones.  Here each layout is a candidate, validated and
priced by the cache-aware meter, and kept only where it pays.  On
macro11 the bit-fields cost more than they save and are not taken.  On
macro12 the hot-first order is (hot fields on one line: 22% by the
meter, 30% measured).

Bit-fields are laid out as the System V x86-64 ABI does (GCC and
clang): a field goes in the unit of its type's alignment holding the
current bit unless it would cross that unit's end, `:0` ends the unit,
and named fields align the struct.  The interpreter reads and writes
them through their unit (a plain `int` bit-field is signed), so the
meter sees the smaller footprint and the shifts and masks it costs.

In a file with no `main` (a library) only what is proved for every input
runs: an enum whose uses are all nominal is re-encoded for each
classifier of small parameter type, which is rebuilt for the new codes
and priced over that type; under `macro`, file-local struct alignment
packing and pure-loop prefix tabulation also compose on top of
`c optimize`'s output.  `incdir DIR` adds an include search path for
generated headers, and C99 `_Complex` / `<complex.h>` declarations parse
opaquely so translation units using them remain optimisable.

The macro rewrite and the architecture rewrites of an entry are
alternatives: `macro` applies the cheaper one.  `trace` lists every
proposal with its price, or with why it failed validation.

## Unswitching

A loop that decides, at every iteration, on a variable it never changes
is copied once for each value it decides on, inside a switch on the
variable, with the value in place of the variable in its copy; the loop
as it was is the default.  It is how an interpreter that runs one
operation over a column of values gets the operation's own code in its
inner loop: ucas's evaluator calls `scalar_int(op, ...)` for every point
of a column, and after unswitching each copy calls it with a constant,
which the compiler inlines and folds to the one case.  This is partial
evaluation of the loop on each value of its selector (Futamura 1971;
Jones, Gomard, Sestoft 1993), at the granularity of one loop.

A variable is a selector of a loop when the loop switches on it, or
passes it (directly or transitively up to depth 3) to a function of the
file that switches on its parameter or compares it with a constant; its
values are the cases of those switches and the constants it is compared
with (`==`, `!=`, and 0 where it is read as a truth value).  The loop is
unswitched on the selector with the most values, up to 48, while its
copies stay under 30000 tokens.  The proof is structural, for every
input: the selector is a parameter, or a local declared before the loop
with an initializer in a function with no `goto`; the loop never assigns
it, increments it or takes its address, and its address is taken nowhere
in the function, so in the copy for a value it equals that value at
every read (C99 6.8.4.2), and every other value takes the original loop.
A loop with a label, a case of a switch outside it, or a static local is
not copied.  The constant is cast to the selector's type, so every
expression keeps its type.  It runs with `macro`, since it trades code
size for speed; `trace` says why a loop over the size bound is kept.

## Structural and algebraic macro passes

Under `macro`, `src/cf_mopt.inc` applies nine additional proved
source-to-source passes targeting patterns baseline LLVM cannot safely
discharge from local C99 semantics alone:

- **Wide multiply**: unsigned 64-bit `x != 0 && y > m / x` becomes
  `((unsigned __int128)(y) * (unsigned __int128)(x) > (unsigned __int128)(m))`
  (algebraic proof; replaces a 64-bit divide with a single multiply).
- **Overflow builtins**: 64-bit signed `add_ovf` / `sub_ovf` (proved by
  SAT) and 4-quadrant division `mul_ovf` (proved algebraically) become
  `__builtin_{add,sub,mul}_overflow`.
- **Bit loops**: Kernighan popcount (`for (r = 0; u; u &= u - 1) r++;`)
  and bit-scan (`while (!(u >> r & 1)) r++;`) become
  `__builtin_popcountll` and `__builtin_ctzll`.
- **No-alias versioning + struct scalarisation + unswitching**: counted
  loops writing through a byte pointer (`char` / `uint8_t`, which aliases
  every object under C99 6.5p7) alongside other pointers or `const struct`
  pointers get an O(1) `(uintptr_t)` non-overlap and non-null guard,
  local `const struct` copies, `restrict`-qualified pointers, and
  composed loop unswitching, with the original loop in the `else` arm.
- **Fresh-allocation hoisting**: whole-TU analysis of file-local structs
  whose pointer fields are only assigned from fresh allocators
  (`malloc`/`calloc`/`realloc`/`xmalloc`/`xcalloc`/`xrealloc`) hoists
  loop-invariant pointer fields into locals (`restrict` only when no
  callee accesses the field or its pointee memory is read-only per C99
  6.7.3.1).
- **Monotone early exit**: for a side-effect-free loop incrementing a
  zero-initialised counter `u` whose post-loop statements only act on
  `u <= K` (K <= 3), inserts `if (u >= K + 1) break;` right after `u++`.
- **Small-trip-count specialisation**: nested inner search loops with
  `break` are fully unrolled for the two smallest trip counts (`n == 2, 3`
  or `n == start, start + 1`), preserving the exact induction variable
  value on exit and folding interior rewrites into every copy.
- **Gather prefetch**: bounds-guarded `if (i + 4 < n) __builtin_prefetch(&A[B[i + 4]], 0, 1);`
  for indirect gather loops `c = B[i]; ... A[c]`.
- **Exact long-double buffer narrowing**: functions with a local
  `long double` scratch array whose stores under an invariant selector
  value are provably `double`-exact (guarded by `x == (long double)(double)x`
  for any `long double` parameter) get an SSE2 `double` fast path with
  the original `long double` loop as fallback.

## Measured

On tests/cfront/macro3.c (`steps`, the Collatz step count, for x in
1..1000), compiled with clang -O2 on this host and called 2×10^7 times:
1.367 s for the loop, 0.031 s for the macro rewrite's table.  The meter
predicted 1505.5 → 7.0 cycles per call.  The rewritten macro1, macro2
and macro5 were compiled and run against the originals: every input of
macro2's contract, 2000 random words for macro5, and the edge cases of
macro1 gave the same stdout, stderr and exit status.  So did macro8
(structure of arrays and narrowing) on every input of its contract,
macro9's dispatcher on all 676 two-letter words plus strings outside its
box (which take the original), and macro10 (sampled; applied with
approx) on 1500 random words.  macro8's particle loop, forced to 3×10^6
steps, ran in 3.27 s as written and 0.30 s rewritten: one array per
field, in 16- and 8-bit lanes, vectorises.  (That run is outside the
contract: `x` leaves the short's range, and the output only matched
because `x & 255` survives the wrap.)

Sieve flags, bytes against bits (clang -O2, repeated to 6×10^8
elements): 1.17 against 1.24 s at 1.2M flags, 1.75 against 1.47 s at
8M, 3.83 against 1.55 s at 30M.  The bit array pays from a few MB, where
the byte array leaves the caches.  The meter declines it at 1.2 MB
(macro14: 20% dearer by the meter, 6% measured).  macro12: 2×10^8 steps in 0.57 s as written, 0.42 s reordered, 0.34 s
split (the meter: 464138, 363427, 212248 cycles per run: the same
order).  macro16's split: 0.72 against 0.34 s.  macro8 with the vector
units: 389998 -> 44635 cycles per run (8.7×; measured 11×).  macro15's
2-bit packing: 60% dearer by the meter, 6× slower measured.  macro17
(1024 malloc'd nodes walked by key and next): split 0.21 s against 0.49
s as written over 2×10^5 passes, 0.17 against 0.29 s at the contract's
scale (the program repeated); the meter at 36 passes: 924672 split,
1088190 reordered, 1179600 as written.  Reordering measured slower than
the original there (0.38 s), which the meter does not see.  Every
candidate of macro11, macro12 and macro13 (40 of them: narrowed fields,
bit-fields, orders, bit arrays, structure of arrays with an
initializer, the dispatcher on a string and an integer) was compiled
with clang and run on every input of its contract: no difference.

Self-optimisation of ucas itself (base `526ad07c`, 139 of 145 `.c` files
rewritten automatically under `macro` in an uncommitted scratch tree,
compiled with Clang 22.1.8, 5 interleaved rounds across 8 workloads,
wall-time median): total suite time dropped from 78.529 s to 67.741 s
(-13.74%) at `-O2`, and from 74.321 s to 62.693 s (-15.65%) at
`-O3 -march=native` (-20.17% Macro `-O3 -march=native` against baseline
`-O2`).  Per workload at `-O3 -march=native`: `stress1` 8.453 s to
4.173 s (-50.64%), `approxcert` 9.991 s to 7.596 s (-23.97%),
`peepproofs` 12.354 s to 9.821 s (-20.50%), `swar` 6.356 s to 5.381 s
(-15.33%), `approx` 8.780 s to 7.614 s (-13.28%), `identities` 9.152 s
to 8.801 s (-3.83%), `stoke` +0.13%, `mma_validate` +1.14%.  All
`--sat-selftest`, `--sort-selftest`, `tests/json/`, `tests/mcp/` and
`tests/*.ucas` checks matched baseline.

## Not done

- Struct inputs, files, pointer arguments of holes other than strings.
- Float outputs are fitted only as whole strings: a sampled program
  whose printed floats vary falls back to its architecture rewrites.
- The meter has no instruction cache, no prefetcher and no out-of-order
  overlap: its cycles are a sum.
- Layouts of structs shared with other files; splitting structs whose
  objects are both global and from malloc.
- The meter misses some hardware effects: on macro17 reordering is
  slower than the original on this host, the meter prices it cheaper.

## References

- Y. Futamura, "Partial evaluation of computation process: an approach
  to a compiler-compiler", Systems, Computers, Controls 2(5), 1971.
- N. D. Jones, C. K. Gomard, P. Sestoft, *Partial Evaluation and
  Automatic Program Generation*, Prentice Hall, 1993.
- V. F. Turchin, "The concept of a supercompiler", ACM TOPLAS 8(3),
  292-325, 1986.
- A. Solar-Lezama, L. Tancau, R. Bodik, S. Seshia, V. Saraswat,
  "Combinatorial sketching for finite programs", ASPLOS 2006.
- S. Gulwani, "Automating string processing in spreadsheets using
  input-output examples", POPL 2011.
- A. Pnueli, M. Siegel, E. Singerman, "Translation validation", TACAS
  1998, LNCS 1384.
- G. C. Necula, "Translation validation for an optimizing compiler",
  PLDI 2000.
- J. C. Reynolds, "Separation logic: a logic for shared mutable data
  structures", LICS 2002.
- J. M. Lucassen, D. K. Gifford, "Polymorphic effect systems", POPL
  1988.
- B. Meyer, "Applying 'design by contract'", IEEE Computer 25(10), 1992.
- X. Wang, N. Zeldovich, M. F. Kaashoek, A. Solar-Lezama, "Towards
  optimization-safe systems: analyzing the impact of undefined
  behavior", SOSP 2013.
- L. Breiman, J. H. Friedman, R. A. Olshen, C. J. Stone,
  *Classification and Regression Trees*, Wadsworth, 1984.
- J. R. Quinlan, "Induction of decision trees", Machine Learning 1(1),
  81-106, 1986.
- H. Massalin, "Superoptimizer: a look at the smallest program", ASPLOS
  1987.
- E. Schkufza, R. Sharma, A. Aiken, "Stochastic superoptimization",
  ASPLOS 2013.
- R. Sasnauskas, Y. Chen, P. Collingbourne, J. Ketema, G. Lup, J.
  Taneja, J. Regehr, "Souper: a synthesizing superoptimizer",
  arXiv:1711.04422, 2017. https://arxiv.org/abs/1711.04422
- R. Bunel, A. Desmaison, M. P. Kumar, P. H. S. Torr, P. Kohli,
  "Learning to superoptimize programs", ICLR 2017, arXiv:1611.01787.
  https://arxiv.org/abs/1611.01787
- M. Willsey, C. Nandi, Y. R. Wang, O. Flatt, Z. Tatlock, P.
  Panchekha, "egg: fast and extensible equality saturation", POPL 2021,
  arXiv:2004.03082 (the e-graph view of choosing among rewrites by
  cost). https://arxiv.org/abs/2004.03082
- P. Hawkins, A. Aiken, K. Fisher, M. Rinard, M. Sagiv, "Data
  representation synthesis", PLDI 2011.
- D. Michie, "'Memo' functions and machine learning", Nature 218,
  19-22, 1968.
- G. De Micheli, R. K. Brayton, A. Sangiovanni-Vincentelli, "Optimal
  state assignment for finite state machines", IEEE TCAD 4(3), 1985.
- T. Villa, A. Sangiovanni-Vincentelli, "NOVA: state assignment of
  finite state machines for optimal two-level logic implementation",
  IEEE TCAD 9(9), 905-924, 1990 (DAC 1989).
- J.-D. Choi, M. Gupta, M. Serrano, V. C. Sreedhar, S. Midkiff, "Escape
  analysis for Java", OOPSLA 1999.
- P. Radtke, T. Weinzierl, compiler-guided AoS-to-SoA conversion,
  arXiv:2502.16517 (and arXiv:2405.12507). https://arxiv.org/abs/2502.16517
- U. Drepper, "What every programmer should know about memory", 2007.
  https://people.freebsd.org/~lstewart/articles/cpumemory.pdf
- J. L. Hennessy, D. A. Patterson, *Computer Architecture: A
  Quantitative Approach*, 6th ed., Morgan Kaufmann, 2017, ch. 2.
- J. E. Smith, "A study of branch prediction strategies", ISCA 1981.
- T. M. Chilimbi, B. Davidson, J. R. Larus, "Cache-conscious structure
  definition", PLDI 1999.
- R. Hundt, S. Mannarswamy, D. Chakrabarti, "Practical structure layout
  optimization and advice", CGO 2006.
- A. J. Smith, "Cache memories", ACM Computing Surveys 14(3), 1982.
- J. Evans, "A scalable concurrent malloc(3) implementation for
  FreeBSD", BSDCan 2006.
- System V Application Binary Interface, AMD64 Architecture Processor
  Supplement, 3.1.2 (bit-fields).
- M. Stephenson, J. Babb, S. Amarasinghe, "Bitwidth analysis with
  application to silicon compilation", PLDI 2000.
- ISO/IEC 9899:2011, *Programming languages — C*: 3.4.3 (undefined
  behaviour), 5.1.2.2.3 (main's return), 7.4, 7.5, 7.21.6.1, 7.22,
  7.24.
