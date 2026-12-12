# Erdős Problem 967, finite case: machine-checked partial results

Target (open): `Erdos967.erdos_967.variants.finite` in google-deepmind/formal-conjectures,
`∀ A : Finset ℕ, (∀ n ∈ A, 1 < n) → ∀ t : ℝ, 1 + ∑ n ∈ A, summand t n ≠ 0`,
where `summand t n = 1 / n ^ (1 + t * I)`.

These files do **not** prove the target. They record facts around it. The Lean files compile with
Lean 4.33.1 against formal-conjectures commit `9097e2f90e66` (options `-DautoImplicit=false
-DrelaxedAutoImplicit=false`) and depend only on the axioms `propext`, `Classical.choice`,
`Quot.sound`.

## 1. `EulerGapDichotomy.lean`: the Euler-gap criterion is sharp

For a finite set of primes `P` put `L(P) = ∏ (1 - 1/p)⁻¹` and `U(P) = ∏ (1 + 1/p)⁻¹`, and for unit
complex numbers `u p` let `χ` be the completely multiplicative function with `χ(p) = u p`
(`phase u` in the file). The Erdős sum is `1 + ∑ n ∈ A, χ(n)/n` at `u p = p^(-it)`
(`summand_eq_phase`).

`Erdos967.Sharp.euler_gap_dichotomy`: for a finite set of primes `P`,

    (for all finite A of integers > 1 with prime factors in P and all unit u:
        1 + ∑ n ∈ A, χ(n)/n ≠ 0)   ↔   L(P) - U(P) ≤ 2.

* Direction `←` is the theorem of the merged reduction
  `reductions/Erdos967.erdos_967.variants.finite.R3.lean` by @Zauberio, restated for arbitrary unit
  phases (`Erdos967.SharpD.no_torus_zero_of_euler_gap`). Its analytic lemmas are copied unchanged
  from that file and the rest is adapted from it; the credit comments are in the file.
* Direction `→` is new (`Erdos967.Sharp.torus_zero_of_euler_gap`): if `L(P) - U(P) > 2`, some
  finite `A` with prime factors in `P` has a zero on the unit torus. So above the threshold no
  argument that treats the prime phases as independent can work; what remains there is exactly
  the question whether the one-parameter orbit `t ↦ (p^(-it))` meets the zero set, which is the
  transcendence content of R1–R3.

Ingredients of the new direction:
* `exists_torus_zero`: an entire function of finitely many variables with a zero in the closed
  unit polydisc, whose slices through `(1, …, 1)` have no zero in the closed unit disc, has a zero
  on the unit torus. Proof: move one coordinate at a time to the circle, using connectedness of
  the parameter set and the minimum modulus principle.
* `torus_zero_of_odd_dominance`: the criterion for a concrete `A` (all elements with an odd number
  of prime factors, reciprocal sum `> 1`, and for each prime `q` the multiples of `q` weigh less
  than `1` plus the non-multiples). The starting zero is real: `x ↦ 1 + ∑ x^Ω(n)/n` changes sign
  on `[-1, 1]`.
* `Erdos967.SharpB.exists_odd_dominant_set`: such an `A` exists whenever `L(P) - U(P) > 2`
  (a box of exponent vectors with odd total degree).

## 2. `CardLeThree.lean`: at most three elements

`Erdos967.Small.finite_of_card_le_three`: the target holds for every `A` with at most three
elements other than `{2, 3, 5}`. So the three-element case is equivalent to the catalogue problem
`Erdos967.erdos_967.variants.two_three_five`, the case Erdős and Ingham singled out in 1964.

## 3. `certify.py`, `numeric_results.txt`: numerical certification (not a proof)

Using the Lipschitz bound `|F'(t)| ≤ ∑ log(n)/n` on a grid of step `0.01`, with local refinement in
50-digit arithmetic, the script certifies, under the stated floating-point error bound `E = 1e-6`,
that neither `1 + 2^(-1-it) + 3^(-1-it) + 5^(-1-it)` nor
`1 + 2^(-1-it) + 3^(-1-it) + 8^(-1-it) + 12^(-1-it)` vanishes for `|t| ≤ 10^8`.
Smallest values found: about `4.9e-7` near `t = 70553568.46` for `{2,3,5}` and about `2.0e-7` near
`t = 60951211.13` for `{2,3,8,12}`. The bound `E` relies on the accuracy of the platform's
double-precision `sin`/`cos`, checked only empirically; treat this as evidence, not as a theorem.
