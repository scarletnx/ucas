# GNU make reads this file before Makefile; BSD make never reads it.
# ucas's Makefile is BSD make's, so this hands every goal to bmake
# (BMAKE=..., flags in BMAKEFLAGS: `make test BMAKEFLAGS=-j3`).
BMAKE ?= bmake
GOALS := $(or $(MAKECMDGOALS),all)

.PHONY: $(GOALS)
$(GOALS):
	@command -v $(BMAKE) >/dev/null 2>&1 || { echo "ucas builds with BSD make:" \
	    "install bmake (a package on Linux and macOS) or set BMAKE" >&2; exit 1; }
	env -u MAKEFLAGS -u MFLAGS -u MAKELEVEL $(BMAKE) $(BMAKEFLAGS) $@
