# Notes on step `Erdos967.erdos_967.variants.finite.R2.H1`

The step: for distinct primes `p`, `q` and real `t ≠ 0`, the numbers `p^(it)` and `q^(it)` are not
both algebraic. It is open. These files do not prove it. They record what is checked in Lean
(Lean 4.33.1, Mathlib, axioms `propext`, `Classical.choice`, `Quot.sound` only) and what was tried.

## `FourExponentials.lean`

`Erdos967.FourExp.r2h1_of_four_exponentials : FourExponentials → R2H1`

The step follows from the four exponentials conjecture in the exact wording of the catalogue
problem `Exponentials.four_exponentials_conjecture`, with `x = (log p, log q)` and `y = (1, it)`.
The file proves the needed facts itself: `log p`, `log q` are `ℚ`-linearly independent, `1`, `it`
are `ℚ`-linearly independent, and `exp (log p * (t * I)) = p ^ (t * I)`.

## `PhaseSpace.lean`

Let `algSet p q` be the set of real `t` with `p^(it)` and `q^(it)` both algebraic. The step says
`algSet p q = {0}`.

* `zero_mem`, `add_mem`, `rat_mul_mem`: `algSet p q` is a `ℚ`-linear subspace of `ℝ`
  (no hypothesis).
* `dependent_of_six`: given the six exponentials theorem (a theorem of Lang and Ramachandra, taken
  as a hypothesis because it is not in Mathlib), any two elements of `algSet p q` are `ℚ`-linearly
  dependent. So the exceptional `t` form at most one `ℚ`-line.
* `real_imag_exclusive`: given six exponentials, if some irrational real `s` has `p^s` and `q^s`
  both algebraic, then `algSet p q = {0}`. The real problem (as in the catalogue problem
  `Exponentials.two_pow_three_pow_transcendental`) and the imaginary problem (this step) cannot
  both fail for the same pair of primes.
* `transcendental_of_mem`: given the Gelfond–Schneider theorem (as a hypothesis), every nonzero
  element of `algSet p q` is transcendental.

## What was tried and where it stops

1. Six exponentials needs a third independent exponent. Five exponentials adds a number that is
   not known to be algebraic. Neither gives a contradiction.
2. Diaz's complex conjugation argument needs `y₁, y₂, conj y₂` independent; here
   `conj (it) = -it`. With six exponentials, conjugation shows that for real `x` an exceptional
   exponent is real or purely imaginary modulo `ℚ`; the purely imaginary case is this step.
3. Brownawell and Waldschmidt proved four exponentials when `ℚ(x₁, x₂, y₁, y₂)` has transcendence
   degree at most 1. A counterexample needs `trdeg ℚ(log p, log q, t) ≥ 2`, which is not excluded.
4. Baker's theorem is linear in logarithms. The relation here,
   `log p · log β = log q · log α`, is quadratic.
5. Interpolation determinants with the functions `e^z`, `e^(itz)` at the points
   `a log p + b log q`: the analytic gain and the arithmetic cost are both of order `L⁴`
   (the known borderline). `|p^(it)| = 1` and the fact that `p^a q^b` are `S`-units do not change
   the constants enough.
6. Point counting: a counterexample puts `≫ log H` algebraic points of bounded degree and height
   at most `H` on the arc `{(e^z, e^(itz)) : 0 ≤ z ≤ 1}`. A bound `o(log H)` would prove the step.
   The known bounds I am aware of (Pila–Wilkie `H^ε`, polylogarithmic bounds for special
   curves) are weaker than this.
7. The simplest sub-case, `p^(it)` a root of unity, is equivalent to: `e^(2πi · log q / log p)` is
   transcendental. No source for this was found.
8. Numeric search (PSLQ) for a low-degree counterexample: see `pslq_results.txt` if present.
