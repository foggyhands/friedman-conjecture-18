# Computational bound for the powers-of-seven grid

Run on 64-bit Linux with GCC and GMP development headers.

```sh
g++ -std=c++17 -O3 verify36.cpp -lgmpxx -lgmp -o /tmp/verify36
/tmp/verify36
```

The checker compares exact survivor lists at all 36 depths with successive
multiplication by 7 for exponents 2 through 100,000. On the inclusive range
2 through 10^12 it finds four survivors at 34 digits, only **67,081,745,501**
at 35, and **none at 36**. Zero padding cannot introduce a forbidden digit.

## Coverage

Start with all exponents from 2 in one progression of step 1 modulo 1.
Given period P for k−1 digits, the checker finds a multiple Q = mP with
7^Q ≡ 1 modulo 10^k by testing m from 1 through 10 using exact residues.
At k = 1, m = 4 works. Thereafter the binomial expansion of
(1 + c·10^(k−1))^10 guarantees m = 10 works if needed.

A progression starting at a splits disjointly into progressions starting at
a + jP for 0 ≤ j < m, each with step Q. This follows by dividing each
progression index by m. Starts above the limit are skipped. Periods above
the limit represent singletons. Each child shares all k trailing digits,
so its new digit decides the entire child. The checker carries residues
modulo 10^36 and multiplies by 7^P modulo 10^36 between siblings.

## Dimensions

Assume standard decimal notation without leading zeros and skip blanks.
In the lowest row containing a digit besides 1 or 7, each occupied cell
either ends its column (1, 7, 9 or 3) or has only 1s and 7s below.
In the latter case the column ends in 01 or 07 because the two-digit cycle
is 01, 07, 49, 43. The zero must be in this row, since it cannot be below.
Thus the row uses only 0, 1, 3, 7, 9 and its exponent exceeds 10^12.

The checker compares the integers 7^500000 > 10^422549 exactly. Raising
both sides to 2,000,000 gives 7^(10^12) > 10^845098000000. The row needs
at least **845,098,000,001** columns. Transposition gives the same minimum
number of rows. This finite computation leaves the full conjecture open
and has no Lean certification.
