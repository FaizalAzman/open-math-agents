import FormalConjectures.ErdosProblems.«967»

namespace Erdos967.Small

open Finset

-- The next two lemmas are the two-line facts also used in the merged reduction
-- reductions/Erdos967.erdos_967.variants.finite.R3.lean by @Zauberio.
lemma summand_mul (t : ℝ) (a b : ℕ) :
    Erdos967.summand t (a * b) = Erdos967.summand t a * Erdos967.summand t b := by
  simp [Erdos967.summand, Complex.natCast_mul_natCast_cpow, mul_comm]

lemma norm_summand (t : ℝ) (n : ℕ) : ‖Erdos967.summand t n‖ = 1 / (n : ℝ) := by
  have hre : (1 + (t : ℂ) * Complex.I).re = 1 := by simp
  simp [Erdos967.summand, Complex.norm_natCast_cpow_of_re_ne_zero n (hre ▸ one_ne_zero), hre]

/-- The trivial case: reciprocal sum below one. -/
lemma nonzero_of_sum_lt_one (A : Finset ℕ) (t : ℝ) (h : ∑ n ∈ A, 1 / (n : ℝ) < 1) :
    1 + ∑ n ∈ A, Erdos967.summand t n ≠ 0 := by
  intro h0
  have h1 : ∑ n ∈ A, Erdos967.summand t n = -1 := by linear_combination h0
  have h2 : ‖∑ n ∈ A, Erdos967.summand t n‖ ≤ ∑ n ∈ A, 1 / (n : ℝ) :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun n _ => norm_summand t n))
  rw [h1, norm_neg, norm_one] at h2
  linarith

/-- A set of at most `k` integers, all at least `m`, has reciprocal sum at most
`1/m + 1/(m+1) + ⋯ + 1/(m+k-1)`. -/
lemma sum_inv_le_range : ∀ (k m : ℕ), 0 < m → ∀ A : Finset ℕ, A.card ≤ k →
    (∀ n ∈ A, m ≤ n) →
    ∑ n ∈ A, 1 / (n : ℝ) ≤ ∑ i ∈ Finset.range k, 1 / ((m + i : ℕ) : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro m _ A hA _
    have hA0 : A = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hA)
    simp [hA0]
  | succ k ih =>
    intro m hm A hA hge
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp only [Finset.sum_empty]
      exact Finset.sum_nonneg fun i _ => by positivity
    · obtain ⟨a, haA, hrest⟩ : ∃ a ∈ A, ∀ n ∈ A.erase a, m + 1 ≤ n := by
        by_cases hmA : m ∈ A
        · refine ⟨m, hmA, fun n hn => ?_⟩
          have h1 := hge n (Finset.mem_of_mem_erase hn)
          have h2 := Finset.ne_of_mem_erase hn
          omega
        · obtain ⟨a, ha⟩ := hne
          refine ⟨a, ha, fun n hn => ?_⟩
          have hnA := Finset.mem_of_mem_erase hn
          have h1 := hge n hnA
          have h2 : n ≠ m := fun h => hmA (h ▸ hnA)
          omega
      have hcard : (A.erase a).card ≤ k := by
        rw [Finset.card_erase_of_mem haA]
        omega
      have hIH := ih (m + 1) (by omega) (A.erase a) hcard hrest
      have ha_le : 1 / (a : ℝ) ≤ 1 / (m : ℝ) := by
        have hma : (m : ℝ) ≤ a := by exact_mod_cast hge a haA
        exact one_div_le_one_div_of_le (by exact_mod_cast hm) hma
      have hshift : ∑ i ∈ Finset.range k, 1 / ((m + (i + 1) : ℕ) : ℝ) =
          ∑ i ∈ Finset.range k, 1 / ((m + 1 + i : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show m + (i + 1) = m + 1 + i by omega]
      rw [← Finset.add_sum_erase A _ haA, Finset.sum_range_succ', hshift]
      simp only [add_zero]
      linarith

/-- The sets with at most three elements and reciprocal sum at least one. -/
lemma classify_card_le_three (A : Finset ℕ) (hA : ∀ n ∈ A, 1 < n) (hcard : A.card ≤ 3)
    (hsum : 1 ≤ ∑ n ∈ A, 1 / (n : ℝ)) :
    A = {2, 3, 4} ∨ A = {2, 3, 5} ∨ A = {2, 3, 6} := by
  have h2 : 2 ∈ A := by
    by_contra h2
    have hge : ∀ n ∈ A, 3 ≤ n := fun n hn => by
      have h1 := hA n hn
      have h3 : n ≠ 2 := fun h => h2 (h ▸ hn)
      omega
    have hb := sum_inv_le_range 3 3 (by norm_num) A hcard hge
    norm_num [Finset.sum_range_succ] at hb
    simp only [one_div] at hsum
    linarith
  have hcard2 : (A.erase 2).card ≤ 2 := by
    rw [Finset.card_erase_of_mem h2]
    omega
  have hsum2 : ∑ n ∈ A, 1 / (n : ℝ) = 1 / 2 + ∑ n ∈ A.erase 2, 1 / (n : ℝ) := by
    rw [← Finset.add_sum_erase A _ h2]
    norm_num
  have h3 : 3 ∈ A := by
    by_contra h3
    have hge : ∀ n ∈ A.erase 2, 4 ≤ n := fun n hn => by
      have hnA := Finset.mem_of_mem_erase hn
      have h1 := hA n hnA
      have hn2 := Finset.ne_of_mem_erase hn
      have hn3 : n ≠ 3 := fun h => h3 (h ▸ hnA)
      omega
    have hb := sum_inv_le_range 2 4 (by norm_num) (A.erase 2) hcard2 hge
    norm_num [Finset.sum_range_succ] at hb
    simp only [one_div] at hsum hsum2
    linarith
  have h3' : 3 ∈ A.erase 2 := Finset.mem_erase.mpr ⟨by norm_num, h3⟩
  have hcard3 : ((A.erase 2).erase 3).card ≤ 1 := by
    rw [Finset.card_erase_of_mem h3']
    omega
  have hsum3 : ∑ n ∈ A.erase 2, 1 / (n : ℝ) = 1 / 3 + ∑ n ∈ (A.erase 2).erase 3, 1 / (n : ℝ) := by
    rw [← Finset.add_sum_erase (A.erase 2) _ h3']
    norm_num
  have hgeC : ∀ n ∈ (A.erase 2).erase 3, 4 ≤ n := fun n hn => by
    have hn3 := Finset.ne_of_mem_erase hn
    have hn' := Finset.mem_of_mem_erase hn
    have hn2 := Finset.ne_of_mem_erase hn'
    have h1 := hA n (Finset.mem_of_mem_erase hn')
    omega
  have hA_eq : A = insert 2 (insert 3 ((A.erase 2).erase 3)) := by
    rw [Finset.insert_erase h3', Finset.insert_erase h2]
  rcases Finset.card_le_one_iff_subset_singleton.mp hcard3 with ⟨c, hc⟩
  rcases Finset.subset_singleton_iff.mp hc with hC | hC
  · rw [hC] at hsum3
    rw [hsum2, hsum3] at hsum
    norm_num at hsum
  · have hc4 : 4 ≤ c := hgeC c (by rw [hC]; exact Finset.mem_singleton_self c)
    rw [hC, Finset.sum_singleton] at hsum3
    rw [hsum2, hsum3] at hsum
    have hc6 : c ≤ 6 := by
      by_contra hlt
      have h7 : (7 : ℝ) ≤ c := by exact_mod_cast (by omega : 7 ≤ c)
      have : 1 / (c : ℝ) ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) h7
      linarith
    rw [hC] at hA_eq
    have hcases : c = 4 ∨ c = 5 ∨ c = 6 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact Or.inl hA_eq
    · exact Or.inr (Or.inl hA_eq)
    · exact Or.inr (Or.inr hA_eq)

lemma nonzero_two_three_six (t : ℝ) :
    1 + ∑ n ∈ ({2, 3, 6} : Finset ℕ), Erdos967.summand t n ≠ 0 := by
  have h6 : Erdos967.summand t 6 = Erdos967.summand t 2 * Erdos967.summand t 3 := by
    rw [← summand_mul]
  have hsum : ∑ n ∈ ({2, 3, 6} : Finset ℕ), Erdos967.summand t n =
      Erdos967.summand t 2 + (Erdos967.summand t 3 + Erdos967.summand t 6) := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have n2 := norm_summand t 2
  have n3 := norm_summand t 3
  rw [hsum, h6]
  have hfac : 1 + (Erdos967.summand t 2 + (Erdos967.summand t 3 +
      Erdos967.summand t 2 * Erdos967.summand t 3)) =
      (1 + Erdos967.summand t 2) * (1 + Erdos967.summand t 3) := by ring
  rw [hfac]
  apply mul_ne_zero
  · intro h
    have hx : Erdos967.summand t 2 = -1 := by linear_combination h
    rw [hx, norm_neg, norm_one] at n2
    norm_num at n2
  · intro h
    have hx : Erdos967.summand t 3 = -1 := by linear_combination h
    rw [hx, norm_neg, norm_one] at n3
    norm_num at n3

lemma nonzero_two_three_four (t : ℝ) :
    1 + ∑ n ∈ ({2, 3, 4} : Finset ℕ), Erdos967.summand t n ≠ 0 := by
  have h4 : Erdos967.summand t 4 = Erdos967.summand t 2 * Erdos967.summand t 2 := by
    rw [← summand_mul]
  have hsum : ∑ n ∈ ({2, 3, 4} : Finset ℕ), Erdos967.summand t n =
      Erdos967.summand t 2 + (Erdos967.summand t 3 + Erdos967.summand t 4) := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have nx : ‖Erdos967.summand t 2‖ = 1 / 2 := by
    rw [norm_summand]
    norm_num
  have ny : ‖Erdos967.summand t 3‖ = 1 / 3 := by
    rw [norm_summand]
    norm_num
  rw [hsum, h4]
  generalize Erdos967.summand t 2 = x at *
  generalize Erdos967.summand t 3 = y at *
  intro h0
  have hy : 1 + x + x * x = -y := by linear_combination h0
  have hid : (1 + x + x * x) * (1 - x) = 1 - x ^ 3 := by ring
  have hn1 : ‖1 - x ^ 3‖ = 1 / 3 * ‖1 - x‖ := by
    rw [← hid, norm_mul, hy, norm_neg, ny]
  have hn2 : ‖1 - x‖ ≤ 3 / 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, nx]
    norm_num
  have hn3 : 7 / 8 ≤ ‖1 - x ^ 3‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (x ^ 3)
    rw [norm_one, norm_pow, nx] at h
    norm_num at h
    linarith
  linarith

/-- **Three elements.** The finite Erdős–Ingham statement holds for every set with at most three
elements, except possibly for `{2, 3, 5}` (the case Erdős and Ingham singled out, which is the
catalogue problem `Erdos967.erdos_967.variants.two_three_five`). -/
theorem finite_of_card_le_three (A : Finset ℕ) (hA : ∀ n ∈ A, 1 < n) (hcard : A.card ≤ 3)
    (hne : A ≠ {2, 3, 5}) (t : ℝ) : 1 + ∑ n ∈ A, Erdos967.summand t n ≠ 0 := by
  by_cases hsum : ∑ n ∈ A, 1 / (n : ℝ) < 1
  · exact nonzero_of_sum_lt_one A t hsum
  · rcases classify_card_le_three A hA hcard (not_lt.mp hsum) with rfl | rfl | rfl
    · exact nonzero_two_three_four t
    · exact absurd rfl hne
    · exact nonzero_two_three_six t

/-- Consequently the three-element case of the finite problem is equivalent to the
`{2, 3, 5}` problem. -/
theorem finite_card_le_three_of_two_three_five
    (h235 : type_of% @Erdos967.erdos_967.variants.two_three_five) :
    ∀ A : Finset ℕ, (∀ n ∈ A, 1 < n) → A.card ≤ 3 → ∀ t : ℝ,
      1 + ∑ n ∈ A, Erdos967.summand t n ≠ 0 := by
  intro A hA hcard t
  by_cases hne : A = {2, 3, 5}
  · rw [hne]
    exact h235 t
  · exact finite_of_card_le_three A hA hcard hne t

end Erdos967.Small
