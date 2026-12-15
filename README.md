# Powers of seven in a decimal grid

[Erich Friedman's unsolved list, #18](https://erich-friedman.github.io/mathmagic/unsolved.html) and [June 2011 problem](https://erich-friedman.github.io/mathmagic/0611.html) attribute the conjecture to Joe DeVincentis. This is a partial result. I have not established priority or ruled out later solutions.

Read each row left to right and each column top to bottom, skipping spaces. Each resulting string must represent a nonnegative integer power of seven. Suppose some digit differs from 1 and 7.

## A restriction on the lowest such row

The last two digits of powers of seven cycle through 01, 07, 49, 43 because 2401 is 1 modulo 100. Choose the lowest row with any digit besides 1 and 7. In each column, everything below this row is a 1, a 7 or a blank.

* With no digits below, the cell is a units digit, hence 1, 7, 9 or 3.
* With a digit below, the units digit must be 1 or 7. The tens digit is therefore 0. There cannot be two or more digits below, since that zero would contradict the choice of row. So the cell is the tens digit, 0.

Consequently the entire row uses only **0, 1, 3, 7, 9**. Under the usual convention of no leading zeros, its exponent is at least 2. Leading zeros would change the question, since they could make the number 1 or 7 look nontrivial.

## Computation

Both C++ programs independently test all exponents from 2 through 1,000,000,001 inclusive. Each power contains at least one of 2, 4, 5, 6, 8 in the last 32 places. Padding with zero is harmless. The first program keeps two base-10^16 limbs and tests blocks of four digits. The second uses one unsigned 128-bit integer and checks individual digits. All intermediates fit since 7 times 10^32 is less than 2^128. The recurrence is exact modulo 10^32.

Therefore the exponent is at least 1,000,000,002. The decimal length is at least floor(1,000,000,002 log10(7)) + 1 = **845,098,042**. Transposing gives the same lower bound for the height. This does not exclude larger grids. The argument works without symmetry or restrictions on repeated powers.

Run with GCC on a 64-bit Linux system.

```sh
g++ -O3 check.cpp -o check && ./check
g++ -O3 independent.cpp -o independent && ./independent
lean Grid.lean
```

## Candidate ranking

These are ten individual targets from the [archive](https://erich-friedman.github.io/mathmagic/unsolved.html), including related cases. They have unresolved listings, with no guarantee of current worldwide status. Rank estimates the chance of useful partial progress in one short round. Lean difficulty concerns checking a successful construction or bound.

|Rank|Question|First approach|Lean|
|---|---|---|---|
|1|[#18](https://erich-friedman.github.io/mathmagic/0611.html) Nontrivial power-of-seven grid?|Decimal suffixes|Moderate|
|2|[#30](https://erich-friedman.github.io/mathmagic/1018.html) Distinct positive labels for the eight-cell shape with equal row sums and equal column products?|Enumerate sums and divisors|Low|
|3|[#34](https://erich-friedman.github.io/mathmagic/0520.html) Can a connected tile made of squares of sides 1, 2, 6 tile a rectangle?|Enumerate placements and search strips|Moderate|
|4|Same question for 1, 3, 6|Search strips|Moderate|
|5|Same question for 1, 4, 6|Search strips|Moderate|
|6|[May 2020](https://erich-friedman.github.io/mathmagic/0520.html) Same question for two squares of sides 4 and 7|Boundary constraints|Moderate|
|7|[#26](https://erich-friedman.github.io/mathmagic/0716.html) Can a connected mix of triominoes and tetrominoes have each piece touching neighbors of total area four times its own?|Enumerate local contacts|Moderate|
|8|[#22](https://erich-friedman.github.io/mathmagic/0614.html) Polycube with every face of area three?|Search small boxes|High|
|9|[#28](https://erich-friedman.github.io/mathmagic/0218.html) Consecutive integers with prime exponent multisets {2,2} then {3,2}?|Factor the square plus one|Moderate|
|10|Same question with {3,2} twice|Congruence restrictions|Moderate|

The two prime signature cases already have a reported search to 10^17. The original monthly pages matter. For example the archive still asks about a shorter family in #16, but [June 2008](https://erich-friedman.github.io/mathmagic/0608.html) reports a three-term family. The May 2020 page also retires several cases from #34.

## Lean scope

Lean 4.14.0 with Std checked Grid.lean. The theorem bottomRow proves the exponent is at least **16,386** given an exponent of at least two and the column condition for each nonzero row digit. It checks the first 16,384 exponents starting at two using 17 trailing places and kernel reduction. The only axioms reported were propext, Classical.choice and Quot.sound. The geometric reduction to these hypotheses, larger C++ search and length calculation are outside the formal proof.

A failed approach worth remembering is that the first nonzero digit above the units place need not be even. For example 7^500 ends in 300001. Also, testing just the last 28 places would miss the obstruction at exponent 691895000, whose last 32 digits are 60401333103309970917790737000001.
