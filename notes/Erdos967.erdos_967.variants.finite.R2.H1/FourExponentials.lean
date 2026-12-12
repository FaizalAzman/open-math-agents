import Mathlib

namespace Erdos967.FourExp

/-- Hypothesis H1 of the merged reduction `Erdos967.erdos_967.variants.finite.R2`, verbatim. -/
def R2H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∀ t : ℝ, t ≠ 0 →
    ¬ (IsAlgebraic ℚ ((p : ℂ) ^ ((t : ℂ) * Complex.I)) ∧
      IsAlgebraic ℚ ((q : ℂ) ^ ((t : ℂ) * Complex.I)))

/-- The four exponentials conjecture, in the wording of
`Exponentials.four_exponentials_conjecture` of formal-conjectures. -/
def FourExponentials : Prop :=
  ∀ (x : Fin 2 → ℂ) (y : Fin 2 → ℂ), LinearIndependent ℚ x → LinearIndependent ℚ y →
    ∃ i j : Fin 2, Transcendental ℚ (Complex.exp (x i * y j))

lemma int_relation {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (m n : ℤ)
    (h : (m : ℝ) * Real.log p + (n : ℝ) * Real.log q = 0) : m = 0 ∧ n = 0 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have h1 : Real.log ((p : ℝ) ^ m * (q : ℝ) ^ n) = 0 := by
    rw [Real.log_mul (zpow_ne_zero _ hp0.ne') (zpow_ne_zero _ hq0.ne'), Real.log_zpow,
      Real.log_zpow]
    exact h
  have h2 : (p : ℝ) ^ m * (q : ℝ) ^ n = 1 := by
    have := Real.exp_log (mul_pos (zpow_pos hp0 m) (zpow_pos hq0 n))
    rw [h1, Real.exp_zero] at this
    exact this.symm
  have h3 : (p : ℚ) ^ m * (q : ℚ) ^ n = 1 := by
    have : ((((p : ℚ) ^ m * (q : ℚ) ^ n : ℚ)) : ℝ) = ((1 : ℚ) : ℝ) := by
      push_cast; exact h2
    exact_mod_cast this
  have := Fact.mk hp
  have := Fact.mk hq
  have hpq' : ¬ p ∣ q := fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 hd)
  have hqp' : ¬ q ∣ p := fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 hd).symm
  have hpq0 : padicValRat p (q : ℚ) = 0 := by
    rw [padicValRat.of_nat]; simp [padicValNat.eq_zero_of_not_dvd hpq']
  have hqp0 : padicValRat q (p : ℚ) = 0 := by
    rw [padicValRat.of_nat]; simp [padicValNat.eq_zero_of_not_dvd hqp']
  have hpne : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hqne : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  constructor
  · have := congrArg (padicValRat p) h3
    rw [padicValRat.mul (zpow_ne_zero _ hpne) (zpow_ne_zero _ hqne), padicValRat.zpow,
      padicValRat.zpow, padicValRat.self hp.one_lt, hpq0] at this
    simpa using this
  · have := congrArg (padicValRat q) h3
    rw [padicValRat.mul (zpow_ne_zero _ hpne) (zpow_ne_zero _ hqne), padicValRat.zpow,
      padicValRat.zpow, padicValRat.self hq.one_lt, hqp0] at this
    simpa using this

lemma exp_log_cpow {n : ℕ} (hn : n ≠ 0) (z : ℂ) :
    Complex.exp ((Real.log n : ℂ) * z) = (n : ℂ) ^ z := by
  rw [Complex.natCast_log, ← Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.2 hn)]

lemma exp_log_one {n : ℕ} (hn : n ≠ 0) :
    Complex.exp ((Real.log n : ℂ) * 1) = (n : ℂ) := by
  rw [exp_log_cpow hn, Complex.cpow_one]

theorem r2h1_of_four_exponentials : FourExponentials → R2H1 := by
  intro H p q hp hq hpq t ht ⟨hA, hB⟩
  have hx : LinearIndependent ℚ ![(Real.log p : ℂ), (Real.log q : ℂ)] := by
    rw [LinearIndependent.pair_iff]
    intro s u hsu
    have hre : (s : ℝ) * Real.log p + (u : ℝ) * Real.log q = 0 := by
      have h' : (((s : ℝ) * Real.log p + (u : ℝ) * Real.log q : ℝ) : ℂ) = 0 := by
        push_cast
        simpa [Rat.smul_def] using hsu
      exact_mod_cast h'
    have hs : (s : ℝ) * s.den = s.num := by exact_mod_cast Rat.mul_den_eq_num s
    have hu : (u : ℝ) * u.den = u.num := by exact_mod_cast Rat.mul_den_eq_num u
    have key := int_relation hp hq hpq (s.num * u.den) (u.num * s.den) (by
      push_cast
      rw [← hs, ← hu]
      linear_combination ((s.den : ℝ) * u.den) * hre)
    obtain ⟨h1, h2⟩ := key
    have h1' : s.num = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · exact absurd h (by exact_mod_cast u.den_pos.ne')
    have h2' : u.num = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact h
      · exact absurd h (by exact_mod_cast s.den_pos.ne')
    exact ⟨Rat.num_eq_zero.1 h1', Rat.num_eq_zero.1 h2'⟩
  have hy : LinearIndependent ℚ ![(1 : ℂ), (t : ℂ) * Complex.I] := by
    rw [LinearIndependent.pair_iff]
    intro s u hsu
    have him := congrArg Complex.im hsu
    have hre := congrArg Complex.re hsu
    simp at him hre
    have hu' : u = 0 := by
      rcases him with h | h
      · exact h
      · exact absurd h ht
    subst hu'
    refine ⟨?_, rfl⟩
    simpa using hre
  obtain ⟨i, j, hij⟩ := H _ _ hx hy
  apply hij
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
    Matrix.cons_val_one] <;>
    first
    | (rw [exp_log_one hp.ne_zero]; exact isAlgebraic_natCast _)
    | (rw [exp_log_one hq.ne_zero]; exact isAlgebraic_natCast _)
    | (rw [exp_log_cpow hp.ne_zero]; exact hA)
    | (rw [exp_log_cpow hq.ne_zero]; exact hB)

end Erdos967.FourExp
