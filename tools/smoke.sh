#!/bin/sh
# SPDX-License-Identifier: GPL-3.0-or-later
# A small set of tests whose expected output is portable across the C
# libraries: the exact numeric lines of the full tests/*.out suite are not
# (last-digit libm differences, the order GCC evaluates arguments in), so
# `make test` stays the check on FreeBSD.  The Linux workflow
# (.github/workflows/linux.yml) runs this set.
set -eu

bin=${1:?usage: tools/smoke.sh PATH/TO/ucas}
# the tests run from their own folders: a relative path must not break
case $bin in /*) ;; *) bin=$(pwd)/$bin ;; esac
root=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
tmp=$(mktemp -d 2>/dev/null || mktemp -d -t ucas-smoke)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM

fail=0

"$bin" --sat-selftest

for n in cost find; do
	if (cd "$root/tests" && UCAS_SPIRV_CROSS=none "$bin" "$n.ucas") \
	    > "$tmp/$n.got" 2>&1 &&
	    diff -u "$root/tests/$n.out" "$tmp/$n.got"; then
		echo "ok   $n"
	else
		echo "FAIL $n"
		fail=1
	fi
done

if (cd "$root/tests/json" && UCAS_SPIRV_CROSS=none "$bin" --json \
    --files none < schema.jsonl) > "$tmp/schema.got" 2>&1 &&
    diff -u "$root/tests/json/schema.out" "$tmp/schema.got"; then
	echo "ok   json/schema"
else
	echo "FAIL json/schema"
	fail=1
fi

exit "$fail"
