# A Lean 4 check of the finite dimension bound

From this directory with the pinned Lean 4.14.0 toolchain, run

```sh
lean Trillion.lean
```

The file stands alone. It includes the terminal digit argument from Grid.lean.
It uses Lean's natural numbers throughout and calls no external checker.

* `Trillion.forbidden` says every exponent from 2 through 10^12 inclusive
  has a forbidden digit in positions 0 through 35, counting from the units.
* `Trillion.dimensions` says a grid with a filled digit other than 1 or 7
  has height and width each at least 845,098,000,001. This leaves open
  the existence of larger grids.

## What is formalized

A grid is a function on a finite rectangle with optional natural-number
entries. Indices count from the bottom and from the right. For each line,
`Line` records necessary conditions for spelling a power of seven with
blanks skipped and no leading zeros. The power fits, every nonzero digit
occurs, and each filled cell matches an actual place with every lower
place represented closer to the units end. These hypotheses allow extra
representations. The theorem applies even to that broader class.

The width proof descends to a lower row whenever a forbidden digit
forces another nontrivial cell below. Row indices cannot descend forever.
Swapping the axes gives height. The exact inequality
`10^422549 ≤ 7^500000` is checked with ordinary `decide` and raised
to the two-millionth power by monotonicity.

## Computation and trust

Starting with exponent 2 and stride 1, each step splits a progression
by the quotient and remainder of its index modulo the next factor.
The checker verifies the new period modulo the next power of ten
before discarding any child on digit grounds. It also checks divisibility
of the working modulus by each digit modulus. A leaf still in range
with no forbidden digit makes the check fail. The theorem `sound`
proves coverage for any factor list that passes the check.

The Boolean computation `finiteCheck` uses `native_decide`. Both final
theorems therefore rely on Lean's native evaluation via `Lean.ofReduceBool`
in addition to the usual logical axioms. The file prints both dependency
lists. The computational result is not a kernel-only certificate.
