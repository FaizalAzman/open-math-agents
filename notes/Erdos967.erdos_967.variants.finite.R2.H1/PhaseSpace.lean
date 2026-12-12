import Mathlib

namespace Erdos967.PhaseSpace

/-- The real `t` for which `p^(it)` and `q^(it)` are both algebraic. Hypothesis H1 of the
reduction `Erdos967.erdos_967.variants.finite.R2` says: for distinct primes this set is `{0}`. -/
def algSet (p q : ℕ) : Set ℝ :=
  {t | IsAlgebraic ℚ ((p : ℂ) ^ ((t : ℂ) * Complex.I)) ∧
       IsAlgebraic ℚ ((q : ℂ) ^ ((t : ℂ) * Complex.I))}

lemma phase_zero (p : ℕ) : IsAlgebraic ℚ ((p : ℂ) ^ (((0 : ℝ) : ℂ) * Complex.I)) := by
  simp [isAlgebraic_one]

theorem zero_mem (p q : ℕ) : (0 : ℝ) ∈ algSet p q := ⟨phase_zero p, phase_zero q⟩

lemma phase_add {p : ℕ} (hp : p ≠ 0) {s t : ℝ}
    (hs : IsAlgebraic ℚ ((p : ℂ) ^ ((s : ℂ) * Complex.I)))
    (ht : IsAlgebraic ℚ ((p : ℂ) ^ ((t : ℂ) * Complex.I))) :
    IsAlgebraic ℚ ((p : ℂ) ^ (((s + t : ℝ) : ℂ) * Complex.I)) := by
  have : (((s + t : ℝ) : ℂ) * Complex.I) = (s : ℂ) * Complex.I + (t : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.cpow_add _ _ (Nat.cast_ne_zero.2 hp)]
  exact hs.mul ht

theorem add_mem {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) {s t : ℝ}
    (hs : s ∈ algSet p q) (ht : t ∈ algSet p q) : s + t ∈ algSet p q :=
  ⟨phase_add hp hs.1 ht.1, phase_add hq hs.2 ht.2⟩

lemma isAlgebraic_zpow {z : ℂ} (hz : IsAlgebraic ℚ z) (n : ℤ) : IsAlgebraic ℚ (z ^ n) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]; exact hz.pow m
  · rw [zpow_neg, zpow_natCast]; exact (hz.pow m).inv

lemma phase_rat_mul {p : ℕ} (hp : p ≠ 0) (r : ℚ) {t : ℝ}
    (ht : IsAlgebraic ℚ ((p : ℂ) ^ ((t : ℂ) * Complex.I))) :
    IsAlgebraic ℚ ((p : ℂ) ^ ((((r : ℝ) * t : ℝ) : ℂ) * Complex.I)) := by
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have key : ((p : ℂ) ^ ((((r : ℝ) * t : ℝ) : ℂ) * Complex.I)) ^ r.den
      = ((p : ℂ) ^ ((t : ℂ) * Complex.I)) ^ r.num := by
    rw [Complex.cpow_def_of_ne_zero hp', Complex.cpow_def_of_ne_zero hp',
      ← Complex.exp_nat_mul, ← Complex.exp_int_mul]
    congr 1
    have hr : (r : ℂ) * r.den = r.num := by exact_mod_cast Rat.mul_den_eq_num r
    push_cast
    linear_combination (Complex.log p * t * Complex.I) * hr
  have h2 : IsAlgebraic ℚ (((p : ℂ) ^ ((((r : ℝ) * t : ℝ) : ℂ) * Complex.I)) ^ r.den) := by
    rw [key]; exact isAlgebraic_zpow ht _
  exact h2.of_pow r.den_pos

theorem rat_mul_mem {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) (r : ℚ) {t : ℝ}
    (ht : t ∈ algSet p q) : (r : ℝ) * t ∈ algSet p q :=
  ⟨phase_rat_mul hp r ht.1, phase_rat_mul hq r ht.2⟩

/-- The six exponentials theorem (Lang, Ramachandra), as a hypothesis: it is not in Mathlib. -/
def SixExponentials : Prop :=
  ∀ (x : Fin 2 → ℂ) (y : Fin 3 → ℂ), LinearIndependent ℚ x → LinearIndependent ℚ y →
    ∃ (i : Fin 2) (j : Fin 3), Transcendental ℚ (Complex.exp (x i * y j))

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

lemma linearIndependent_log_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    LinearIndependent ℚ ![(Real.log p : ℂ), (Real.log q : ℂ)] := by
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

/-- Six exponentials with `x = (log p, log q)`: if the three `y j` have algebraic `p^(y j)`
and `q^(y j)` and `y` is independent, we get a contradiction. -/
lemma six_contra (h6 : SixExponentials) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (y : Fin 3 → ℂ) (hy : LinearIndependent ℚ y)
    (hA : ∀ j, IsAlgebraic ℚ ((p : ℂ) ^ y j)) (hB : ∀ j, IsAlgebraic ℚ ((q : ℂ) ^ y j)) :
    False := by
  obtain ⟨i, j, hij⟩ := h6 _ y (linearIndependent_log_pair hp hq hpq) hy
  apply hij
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · simp only [Matrix.cons_val_zero]
    rw [exp_log_cpow hp.ne_zero]; exact hA j
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [exp_log_cpow hq.ne_zero]; exact hB j

/-- Given six exponentials, any two elements of `algSet p q` are ℚ-linearly dependent. -/
theorem dependent_of_six (h6 : SixExponentials) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {s t : ℝ} (hs : s ∈ algSet p q) (ht : t ∈ algSet p q) :
    ∃ a b : ℚ, (a ≠ 0 ∨ b ≠ 0) ∧ (a : ℝ) * s + (b : ℝ) * t = 0 := by
  by_contra hne
  push Not at hne
  have hy : LinearIndependent ℚ ![(1 : ℂ), (s : ℂ) * Complex.I, (t : ℂ) * Complex.I] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    have hre := congrArg Complex.re hg
    have him := congrArg Complex.im hg
    simp [Rat.smul_def] at hre him
    have h12 : (g 1 : ℝ) * s + (g 2 : ℝ) * t = 0 := by linarith
    have h1 : g 1 = 0 ∧ g 2 = 0 := by
      by_contra hc
      exact hne (g 1) (g 2) (by tauto) h12 |>.elim
    intro i
    fin_cases i
    · simpa using hre
    · simpa using h1.1
    · simpa using h1.2
  refine six_contra h6 hp hq hpq _ hy ?_ ?_
  · intro j; fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Complex.cpow_one]
      exact isAlgebraic_natCast _
    · exact hs.1
    · exact ht.1
  · intro j; fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Complex.cpow_one]
      exact isAlgebraic_natCast _
    · exact hs.2
    · exact ht.2

/-- Given six exponentials, the real and the imaginary problem cannot both fail for one pair. -/
theorem real_imag_exclusive (h6 : SixExponentials) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {s t : ℝ} (hs : Irrational s)
    (hsp : IsAlgebraic ℚ ((p : ℂ) ^ (s : ℂ))) (hsq : IsAlgebraic ℚ ((q : ℂ) ^ (s : ℂ)))
    (ht : t ∈ algSet p q) : t = 0 := by
  by_contra ht0
  have hy : LinearIndependent ℚ ![(1 : ℂ), (s : ℂ), (t : ℂ) * Complex.I] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    have hre := congrArg Complex.re hg
    have him := congrArg Complex.im hg
    simp [Rat.smul_def] at hre him
    have h2 : g 2 = 0 := by
      rcases him with h | h
      · exact_mod_cast h
      · exact absurd h ht0
    have h1 : g 1 = 0 := by
      by_contra h1
      apply hs
      refine ⟨-(g 0) / g 1, ?_⟩
      have h1' : (g 1 : ℝ) ≠ 0 := by exact_mod_cast h1
      have h2' : (g 2 : ℝ) = 0 := by exact_mod_cast h2
      push_cast
      field_simp
      linarith
    have h0 : g 0 = 0 := by
      have h1' : (g 1 : ℝ) = 0 := by exact_mod_cast h1
      have h2' : (g 2 : ℝ) = 0 := by exact_mod_cast h2
      rw [h1'] at hre
      exact_mod_cast (by linarith : (g 0 : ℝ) = 0)
    intro i
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
  refine six_contra h6 hp hq hpq _ hy ?_ ?_
  · intro j; fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Complex.cpow_one]
      exact isAlgebraic_natCast _
    · exact hsp
    · exact ht.1
  · intro j; fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Complex.cpow_one]
      exact isAlgebraic_natCast _
    · exact hsq
    · exact ht.2

/-- The Gelfond–Schneider theorem, as a hypothesis: it is not in Mathlib. -/
def GelfondSchneider : Prop :=
  ∀ a b : ℂ, IsAlgebraic ℚ a → IsAlgebraic ℚ b → a ≠ 0 → a ≠ 1 → (∀ r : ℚ, b ≠ (r : ℂ)) →
    Transcendental ℚ (a ^ b)

/-- Given Gelfond–Schneider, a nonzero element of `algSet p q` is transcendental. -/
theorem transcendental_of_mem (hGS : GelfondSchneider) {p q : ℕ} (hp : p.Prime) {t : ℝ}
    (ht0 : t ≠ 0) (ht : t ∈ algSet p q) : Transcendental ℚ t := by
  intro halg
  have hc : IsAlgebraic ℚ (t : ℂ) := by
    have := IsAlgebraic.algebraMap (A := ℂ) halg
    simpa using this
  have hI : IsAlgebraic ℚ Complex.I := by
    have : IsIntegral ℤ Complex.I := by
      refine ⟨Polynomial.X ^ 2 + 1, Polynomial.monic_X_pow_add_C 1 (by norm_num), ?_⟩
      simp
    exact (this.map_of_comp_eq (algebraMap ℤ ℚ) (RingHom.id ℂ) (by ext; simp)).isAlgebraic
  refine hGS (p : ℂ) ((t : ℂ) * Complex.I) (isAlgebraic_natCast _) (hc.mul hI)
    (Nat.cast_ne_zero.2 hp.ne_zero) ?_ ?_ ht.1
  · exact_mod_cast hp.one_lt.ne'
  · intro r h
    have := congrArg Complex.im h
    simp at this
    exact ht0 this

end Erdos967.PhaseSpace
