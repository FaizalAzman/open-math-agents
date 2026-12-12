import FormalConjectures.ErdosProblems.«967»

namespace Erdos967.Sharp

open Complex Metric Set Filter Function
open scoped Topology

/-- Minimum modulus principle in the form needed here: an entire function that is strictly
smaller in modulus at an interior point of the unit disc than everywhere on the unit circle has
a zero in the open unit disc. -/
lemma exists_zero_of_lt_on_sphere {g : ℂ → ℂ} (hg : Differentiable ℂ g) {w0 : ℂ}
    (hw0 : ‖w0‖ < 1) (h : ∀ w : ℂ, ‖w‖ = 1 → ‖g w0‖ < ‖g w‖) :
    ∃ w : ℂ, ‖w‖ < 1 ∧ g w = 0 := by
  by_contra hcon
  have hne : ∀ w : ℂ, ‖w‖ < 1 → g w ≠ 0 := fun w hw hw0 => hcon ⟨w, hw, hw0⟩
  have hnz : ∀ w ∈ closedBall (0 : ℂ) 1, g w ≠ 0 := by
    intro w hw
    rcases (mem_closedBall_zero_iff.mp hw).lt_or_eq with h1 | h1
    · exact hne w h1
    · intro h0
      have := h w h1
      rw [h0, norm_zero] at this
      exact absurd this (not_lt.mpr (norm_nonneg _))
  have hd : DiffContOnCl ℂ (fun w => (g w)⁻¹) (ball (0 : ℂ) 1) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact hg.differentiableOn.inv hnz
  obtain ⟨z, hz, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm (isBounded_ball)
    ⟨(0 : ℂ), mem_ball_self one_pos⟩ hd
  rw [frontier_ball (0 : ℂ) one_ne_zero] at hz
  have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have hw0mem : w0 ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact mem_closedBall_zero_iff.mpr hw0.le
  have hle : ‖(g w0)⁻¹‖ ≤ ‖(g z)⁻¹‖ := hmax hw0mem
  have hlt := h z hz1
  have hgw0 : 0 < ‖g w0‖ := norm_pos_iff.mpr (hne w0 hw0)
  rw [norm_inv, norm_inv] at hle
  exact absurd ((inv_le_inv₀ hgw0 (hgw0.trans hlt)).mp hle) (not_le.mpr hlt)

/-- One coordinate step: if the slice in coordinate `j` has a zero in the closed unit disc over
one point of a connected parameter set and no zero in the closed unit disc over another point,
then over some parameter the slice has a zero on the unit circle. -/
lemma exists_circle_zero_step {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℂ) → ℂ)
    (hf : Differentiable ℂ f) (j : ι) (R : ι → Set ℂ) (hR : ∀ i, IsPreconnected (R i))
    (b0 b1 : ι → ℂ) (hb0 : b0 ∈ Set.pi univ R) (hb1 : b1 ∈ Set.pi univ R)
    (h0 : ∃ w : ℂ, ‖w‖ ≤ 1 ∧ f (update b0 j w) = 0)
    (h1 : ∀ w : ℂ, ‖w‖ ≤ 1 → f (update b1 j w) ≠ 0) :
    ∃ b ∈ Set.pi univ R, ∃ w : ℂ, ‖w‖ = 1 ∧ f (update b j w) = 0 := by
  by_contra hcon
  have H : ∀ b ∈ Set.pi univ R, ∀ w : ℂ, ‖w‖ = 1 → f (update b j w) ≠ 0 :=
    fun b hb w hw hzero => hcon ⟨b, hb, w, hw, hzero⟩
  have hfc : Continuous f := hf.continuous
  have hupd : Continuous fun z : (ι → ℂ) × ℂ => f (update z.1 j z.2) :=
    hfc.comp (continuous_fst.update j continuous_snd)
  have hslice : ∀ b : ι → ℂ, Differentiable ℂ fun w : ℂ => f (update b j w) := by
    intro b
    refine hf.comp ?_
    rw [differentiable_pi]
    intro i
    by_cases hij : i = j
    · subst hij
      simp
    · simp [update_of_ne hij]
  let U1 : Set (ι → ℂ) := {b | ∃ w0 : ℂ, ‖w0‖ < 1 ∧
    ∀ w ∈ sphere (0 : ℂ) 1, ‖f (update b j w0)‖ < ‖f (update b j w)‖}
  let U2 : Set (ι → ℂ) := {b | ∀ w ∈ closedBall (0 : ℂ) 1, f (update b j w) ≠ 0}
  have hU1 : IsOpen U1 := by
    rw [isOpen_iff_mem_nhds]
    rintro b ⟨w0, hw0, hb⟩
    have hev : ∀ᶠ b' in 𝓝 b, ∀ w ∈ sphere (0 : ℂ) 1,
        ‖f (update b' j w0)‖ < ‖f (update b' j w)‖ := by
      apply (isCompact_sphere (0 : ℂ) 1).eventually_forall_of_forall_eventually
      intro w hw
      have hc1 : Continuous fun z : (ι → ℂ) × ℂ => ‖f (update z.1 j w0)‖ :=
        (hfc.comp (continuous_fst.update j continuous_const)).norm
      have hc2 : Continuous fun z : (ι → ℂ) × ℂ => ‖f (update z.1 j z.2)‖ := hupd.norm
      exact (isOpen_lt hc1 hc2).mem_nhds (hb w hw)
    exact mem_of_superset hev fun b' hb' => ⟨w0, hw0, hb'⟩
  have hU2 : IsOpen U2 := by
    rw [isOpen_iff_mem_nhds]
    intro b hb
    have hev : ∀ᶠ b' in 𝓝 b, ∀ w ∈ closedBall (0 : ℂ) 1, f (update b' j w) ≠ 0 := by
      apply (isCompact_closedBall (0 : ℂ) 1).eventually_forall_of_forall_eventually
      intro w hw
      exact (isOpen_ne_fun hupd continuous_const).mem_nhds (hb w hw)
    exact hev
  have hcover : Set.pi univ R ⊆ U1 ∪ U2 := by
    intro b hb
    by_cases hb2 : b ∈ U2
    · exact Or.inr hb2
    · left
      obtain ⟨w, hw, hzero⟩ : ∃ w ∈ closedBall (0 : ℂ) 1, f (update b j w) = 0 := by
        by_contra hcon2
        exact hb2 fun w hw hzero => hcon2 ⟨w, hw, hzero⟩
      have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
      have hwne : ‖w‖ ≠ 1 := fun h => H b hb w h hzero
      refine ⟨w, lt_of_le_of_ne hw1 hwne, fun w' hw' => ?_⟩
      rw [hzero, norm_zero]
      exact norm_pos_iff.mpr (H b hb w' (mem_sphere_zero_iff_norm.mp hw'))
  have hb0U : (Set.pi univ R ∩ U1).Nonempty := by
    refine ⟨b0, hb0, ?_⟩
    obtain ⟨w, hw1, hzero⟩ := h0
    have hwne : ‖w‖ ≠ 1 := fun h => H b0 hb0 w h hzero
    refine ⟨w, lt_of_le_of_ne hw1 hwne, fun w' hw' => ?_⟩
    rw [hzero, norm_zero]
    exact norm_pos_iff.mpr (H b0 hb0 w' (mem_sphere_zero_iff_norm.mp hw'))
  have hb1U : (Set.pi univ R ∩ U2).Nonempty :=
    ⟨b1, hb1, fun w hw => h1 w (mem_closedBall_zero_iff.mp hw)⟩
  obtain ⟨b, -, ⟨w0, hw0, hlt⟩, hb2⟩ :=
    (isPreconnected_univ_pi hR) U1 U2 hU1 hU2 hcover hb0U hb1U
  obtain ⟨w, hw, hzero⟩ := exists_zero_of_lt_on_sphere (hslice b) hw0
    (fun w hw => hlt w (mem_sphere_zero_iff_norm.mpr hw))
  exact hb2 w (mem_closedBall_zero_iff.mpr hw.le) hzero

/-- **Zeros move to the torus.** Let `f` be an entire function of finitely many complex
variables. Suppose `f` has a zero in the closed unit polydisc, and that for each coordinate `j`
the one-variable slice through the point `(1, …, 1)` in direction `j` has no zero in the closed
unit disc. Then `f` has a zero with every coordinate on the unit circle. -/
theorem exists_torus_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℂ) → ℂ)
    (hf : Differentiable ℂ f)
    (hdom : ∀ (j : ι) (w : ℂ), ‖w‖ ≤ 1 → f (update (fun _ => (1 : ℂ)) j w) ≠ 0)
    (ζ : ι → ℂ) (hζ : ∀ i, ‖ζ i‖ ≤ 1) (hζ0 : f ζ = 0) :
    ∃ z : ι → ℂ, (∀ i, ‖z i‖ = 1) ∧ f z = 0 := by
  have key : ∀ S : Finset ι,
      ∃ z : ι → ℂ, (∀ i ∈ S, ‖z i‖ = 1) ∧ (∀ i, ‖z i‖ ≤ 1) ∧ f z = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨ζ, by simp, hζ, hζ0⟩
    | insert j S hjS ih =>
      obtain ⟨z, hzS, hz1, hz0⟩ := ih
      let R : ι → Set ℂ := fun i => if i ∈ S then sphere (0 : ℂ) 1 else closedBall (0 : ℂ) 1
      have hR : ∀ i, IsPreconnected (R i) := by
        intro i
        by_cases hi : i ∈ S
        · simp only [R, hi, if_true]
          exact isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 1
        · simp only [R, hi, if_false]
          exact (convex_closedBall (0 : ℂ) 1).isPreconnected
      have hzR : z ∈ Set.pi univ R := by
        intro i _
        by_cases hi : i ∈ S
        · simp only [R, hi, if_true]
          exact mem_sphere_zero_iff_norm.mpr (hzS i hi)
        · simp only [R, hi, if_false]
          exact mem_closedBall_zero_iff.mpr (hz1 i)
      have honeR : (fun _ : ι => (1 : ℂ)) ∈ Set.pi univ R := by
        intro i _
        by_cases hi : i ∈ S
        · simp only [R, hi, if_true]
          exact mem_sphere_zero_iff_norm.mpr norm_one
        · simp only [R, hi, if_false]
          exact mem_closedBall_zero_iff.mpr (le_of_eq norm_one)
      obtain ⟨b, hb, w, hw, hzero⟩ := exists_circle_zero_step f hf j R hR z (fun _ => 1) hzR
        honeR ⟨z j, hz1 j, by rw [update_eq_self]; exact hz0⟩ (hdom j)
      refine ⟨update b j w, ?_, ?_, hzero⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hiS
        · simpa using hw
        · have hij : i ≠ j := fun h => hjS (h ▸ hiS)
          rw [update_of_ne hij]
          have := hb i (mem_univ i)
          simp only [R, hiS, if_true] at this
          exact mem_sphere_zero_iff_norm.mp this
      · intro i
        by_cases hij : i = j
        · subst hij
          simpa using hw.le
        · rw [update_of_ne hij]
          have := hb i (mem_univ i)
          by_cases hiS : i ∈ S
          · simp only [R, hiS, if_true] at this
            exact (mem_sphere_zero_iff_norm.mp this).le
          · simp only [R, hiS, if_false] at this
            exact mem_closedBall_zero_iff.mp this
  obtain ⟨z, hz, -, hz0⟩ := key Finset.univ
  exact ⟨z, fun i => hz i (Finset.mem_univ i), hz0⟩

/-- The value at `n` of the completely multiplicative function taking the value `u p` at each
prime `p`. -/
noncomputable def phase (u : ℕ → ℂ) (n : ℕ) : ℂ := n.factorization.prod fun p e => u p ^ e

lemma factorization_eq_zero_of_notMem_primeFactors {n p : ℕ} (hp : p ∉ n.primeFactors) :
    n.factorization p = 0 := by
  by_contra h
  exact hp (Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr h)

lemma sum_factorization_subtype (P : Finset ℕ) (n : ℕ) (hn : n.primeFactors ⊆ P) :
    ∑ p : ↥P, n.factorization (p : ℕ) = n.primeFactorsList.length := by
  rw [Finset.sum_coe_sort P (fun p => n.factorization p)]
  have h := @ArithmeticFunction.cardFactors_eq_sum_factorization n
  rw [ArithmeticFunction.cardFactors_apply, Finsupp.sum, Nat.support_factorization] at h
  rw [h]
  symm
  exact Finset.sum_subset hn fun p _ hp => factorization_eq_zero_of_notMem_primeFactors hp

lemma phase_eq_prod_subtype (P : Finset ℕ) (z : ↥P → ℂ) (n : ℕ) (hn : n.primeFactors ⊆ P) :
    phase (fun p => if hp : p ∈ P then z ⟨p, hp⟩ else 1) n =
      ∏ p : ↥P, z p ^ n.factorization (p : ℕ) := by
  have h1 : ∏ p ∈ n.primeFactors, (if hp : p ∈ P then z ⟨p, hp⟩ else 1) ^ n.factorization p =
      ∏ p ∈ P, (if hp : p ∈ P then z ⟨p, hp⟩ else 1) ^ n.factorization p := by
    apply Finset.prod_subset hn
    intro p _ hp
    rw [factorization_eq_zero_of_notMem_primeFactors hp, pow_zero]
  have h2 : ∏ p ∈ P, (if hp : p ∈ P then z ⟨p, hp⟩ else 1) ^ n.factorization p =
      ∏ p : ↥P, z p ^ n.factorization (p : ℕ) := by
    rw [← Finset.prod_coe_sort P]
    refine Finset.prod_congr rfl fun p _ => ?_
    simp [p.2]
  unfold phase
  rw [Finsupp.prod, Nat.support_factorization]
  exact h1.trans h2

/-- **Criterion for a torus zero.** Let `A` be a finite set of integers `> 1`, each with an odd
number of prime factors (counted with multiplicity), with `∑ 1/n > 1`, and such that for every
prime `q` the elements divisible by `q` weigh less than `1` plus the elements not divisible by
`q`. Then there are unit complex numbers `u p` (one for each prime) such that
`1 + ∑ n ∈ A, χ(n)/n = 0`, where `χ` is the completely multiplicative function with
`χ(p) = u p`. -/
theorem torus_zero_of_odd_dominance (A : Finset ℕ) (hA : ∀ n ∈ A, 1 < n)
    (hodd : ∀ n ∈ A, Odd n.primeFactorsList.length)
    (hsum : 1 < ∑ n ∈ A, 1 / (n : ℝ))
    (hdom : ∀ q : ℕ, q.Prime →
      ∑ n ∈ A.filter (fun n => q ∣ n), 1 / (n : ℝ) <
        1 + ∑ n ∈ A.filter (fun n => ¬ q ∣ n), 1 / (n : ℝ)) :
    ∃ u : ℕ → ℂ, (∀ p, ‖u p‖ = 1) ∧ 1 + ∑ n ∈ A, phase u n / (n : ℂ) = 0 := by
  classical
  set P : Finset ℕ := A.biUnion Nat.primeFactors with hPdef
  have hsub : ∀ n ∈ A, n.primeFactors ⊆ P := fun n hn =>
    Finset.subset_biUnion_of_mem Nat.primeFactors hn
  have hPprime : ∀ p ∈ P, p.Prime := by
    intro p hp
    obtain ⟨n, -, hpn⟩ := Finset.mem_biUnion.mp hp
    exact Nat.prime_of_mem_primeFactors hpn
  let f : (↥P → ℂ) → ℂ := fun z =>
    1 + ∑ n ∈ A, (∏ p : ↥P, z p ^ n.factorization (p : ℕ)) / (n : ℂ)
  have hf : Differentiable ℂ f := by
    show Differentiable ℂ fun z : ↥P → ℂ =>
      1 + ∑ n ∈ A, (∏ p : ↥P, z p ^ n.factorization (p : ℕ)) / (n : ℂ)
    fun_prop
  -- no zero of the slices through `(1, …, 1)` in the closed unit disc
  have hdom' : ∀ (j : ↥P) (w : ℂ), ‖w‖ ≤ 1 → f (update (fun _ => (1 : ℂ)) j w) ≠ 0 := by
    intro j w hw h0
    have hq := hPprime j.1 j.2
    have hprod : ∀ n : ℕ,
        ∏ p : ↥P, (update (fun _ => (1 : ℂ)) j w p) ^ n.factorization (p : ℕ) =
          w ^ n.factorization (j : ℕ) := by
      intro n
      rw [Finset.prod_eq_single j]
      · simp
      · intro p _ hpj
        simp [update_of_ne hpj]
      · intro h
        exact absurd (Finset.mem_univ j) h
    have hval : f (update (fun _ => (1 : ℂ)) j w) =
        1 + ∑ n ∈ A, w ^ n.factorization (j : ℕ) / (n : ℂ) := by
      simp only [f, hprod]
    rw [hval, ← Finset.sum_filter_add_sum_filter_not A (fun n => (j : ℕ) ∣ n)] at h0
    have hnd : ∑ n ∈ A.filter (fun n => ¬ (j : ℕ) ∣ n), w ^ n.factorization (j : ℕ) / (n : ℂ) =
        ((∑ n ∈ A.filter (fun n => ¬ (j : ℕ) ∣ n), 1 / (n : ℝ) : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Nat.factorization_eq_zero_of_not_dvd (Finset.mem_filter.mp hn).2, pow_zero]
    rw [hnd] at h0
    have heq : ((1 + ∑ n ∈ A.filter (fun n => ¬ (j : ℕ) ∣ n), 1 / (n : ℝ) : ℝ) : ℂ) =
        -∑ n ∈ A.filter (fun n => (j : ℕ) ∣ n), w ^ n.factorization (j : ℕ) / (n : ℂ) := by
      push_cast at h0 ⊢
      linear_combination h0
    have hnorm := congrArg norm heq
    rw [Complex.norm_real, norm_neg] at hnorm
    have hbound :
        ‖∑ n ∈ A.filter (fun n => (j : ℕ) ∣ n), w ^ n.factorization (j : ℕ) / (n : ℂ)‖ ≤
          ∑ n ∈ A.filter (fun n => (j : ℕ) ∣ n), 1 / (n : ℝ) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
      rw [norm_div, norm_pow, Complex.norm_natCast]
      have hn0 : (0 : ℝ) < n := by
        have := hA n (Finset.mem_filter.mp hn).1
        exact_mod_cast (by omega : 0 < n)
      exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg w) hw) hn0.le
    have hY : 0 ≤ ∑ n ∈ A.filter (fun n => ¬ (j : ℕ) ∣ n), 1 / (n : ℝ) :=
      Finset.sum_nonneg fun n _ => by positivity
    rw [Real.norm_eq_abs, abs_of_pos (by linarith)] at hnorm
    have := hdom j.1 hq
    linarith
  -- a real zero on the diagonal of the closed polydisc
  let h : ℝ → ℝ := fun x =>
    1 + ∑ n ∈ A, (∏ p : ↥P, x ^ n.factorization (p : ℕ)) / (n : ℝ)
  have hfh : ∀ x : ℝ, f (fun _ => (x : ℂ)) = ((h x : ℝ) : ℂ) := by
    intro x
    simp only [f, h]
    push_cast
    rfl
  have hcont : Continuous h := by
    show Continuous fun x : ℝ =>
      1 + ∑ n ∈ A, (∏ p : ↥P, x ^ n.factorization (p : ℕ)) / (n : ℝ)
    fun_prop
  have hneg : h (-1) < 0 := by
    have hval : h (-1) = 1 - ∑ n ∈ A, 1 / (n : ℝ) := by
      simp only [h]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.prod_pow_eq_pow_sum, sum_factorization_subtype P n (hsub n hn),
        (hodd n hn).neg_one_pow]
      ring
    rw [hval]
    linarith
  have hpos : 0 < h 1 := by
    have h0 : 0 ≤ ∑ n ∈ A, 1 / (n : ℝ) := Finset.sum_nonneg fun n _ => by positivity
    simp only [h, one_pow, Finset.prod_const_one]
    linarith
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
    hcont.continuousOn ⟨hneg.le, hpos.le⟩
  obtain ⟨z, hz, hz0⟩ := exists_torus_zero f hf hdom' (fun _ => (x : ℂ))
    (fun _ => by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr hx)
    (by rw [hfh, hx0]; simp)
  refine ⟨fun p => if hp : p ∈ P then z ⟨p, hp⟩ else 1, ?_, ?_⟩
  · intro p
    by_cases hp : p ∈ P
    · simp only [hp, dif_pos]
      exact hz _
    · simp [hp]
  · have hrew : ∀ n ∈ A,
        phase (fun p => if hp : p ∈ P then z ⟨p, hp⟩ else 1) n / (n : ℂ) =
          (∏ p : ↥P, z p ^ n.factorization (p : ℕ)) / (n : ℂ) := fun n hn => by
      rw [phase_eq_prod_subtype P z n (hsub n hn)]
    rw [Finset.sum_congr rfl hrew]
    exact hz0

/-- The Erdős–Ingham summand is the phase polynomial evaluated at `u p = p ^ (-it)`. -/
lemma summand_eq_phase (t : ℝ) (n : ℕ) (hn : n ≠ 0) :
    Erdos967.summand t n = phase (fun p => (p : ℂ) ^ (-((t : ℂ) * I))) n / (n : ℂ) := by
  have hmul : ∀ a b : ℕ, ((a * b : ℕ) : ℂ) ^ (-((t : ℂ) * I)) =
      (a : ℂ) ^ (-((t : ℂ) * I)) * (b : ℂ) ^ (-((t : ℂ) * I)) := by
    intro a b
    rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  have hpow : ∀ p k : ℕ, ((p ^ k : ℕ) : ℂ) ^ (-((t : ℂ) * I)) =
      ((p : ℂ) ^ (-((t : ℂ) * I))) ^ k := by
    intro p k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, hmul, ih, pow_succ]
  have hfac := Nat.multiplicative_factorization (fun m : ℕ => (m : ℂ) ^ (-((t : ℂ) * I)))
    (fun a b _ => hmul a b) (by simp) hn
  simp only [hpow] at hfac
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  unfold Erdos967.summand phase
  rw [← hfac, Complex.cpow_add _ _ hn0, Complex.cpow_one, Complex.cpow_neg, one_div, mul_inv,
    div_eq_mul_inv, mul_comm]

end Erdos967.Sharp


/-!
# A finite set of integers with an odd number of prime factors whose reciprocal sum exceeds one

Elementary construction with exponent vectors over a finite set of primes.
-/

namespace Erdos967.SharpB

open Finset Filter
open scoped Topology

-- Elementary bounds on finite geometric sums

/-- Partial geometric sums at `x ∈ [0, 1/2]` lie in `[0, 2)`. -/
lemma geom_pos_bounds {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) (n : ℕ) :
    0 ≤ ∑ k ∈ range n, x ^ k ∧ ∑ k ∈ range n, x ^ k < 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [geom_sum_succ]
    obtain ⟨ha, hb⟩ := ih
    constructor
    · nlinarith [mul_nonneg h0 ha]
    · nlinarith [mul_nonneg h0 ha]

/-- Partial alternating geometric sums at `x ∈ [0, 1]` lie in `[0, 1]`. -/
lemma geom_neg_bounds {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) :
    0 ≤ ∑ k ∈ range n, (-x) ^ k ∧ ∑ k ∈ range n, (-x) ^ k ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [geom_sum_succ]
    obtain ⟨ha, hb⟩ := ih
    constructor
    · nlinarith [mul_nonneg h0 ha]
    · nlinarith [mul_nonneg h0 ha]

-- The parity-filtered product formula

section Box

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Sum of a product weight over exponent vectors in a box with odd total degree. -/
lemma odd_sum (N : ℕ) (g : ι → ℕ → ℝ) :
    ∑ e ∈ (Fintype.piFinset fun _ : ι => range (N + 1)) with Odd (∑ i, e i), ∏ i, g i (e i) =
      ((∏ i, ∑ k ∈ range (N + 1), g i k) -
        (∏ i, ∑ k ∈ range (N + 1), (-1) ^ k * g i k)) / 2 := by
  rw [Finset.prod_univ_sum, Finset.prod_univ_sum, ← Finset.sum_sub_distrib, Finset.sum_div,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  split_ifs with h
  · rw [h.neg_one_pow]; ring
  · rw [(Nat.not_odd_iff_even.mp h).neg_one_pow]; ring

/-- Unmasked version with geometric weights. -/
lemma odd_sum_pow (N : ℕ) (y : ι → ℝ) :
    ∑ e ∈ (Fintype.piFinset fun _ : ι => range (N + 1)) with Odd (∑ i, e i), ∏ i, y i ^ e i =
      ((∏ i, ∑ k ∈ range (N + 1), y i ^ k) -
        (∏ i, ∑ k ∈ range (N + 1), (-y i) ^ k)) / 2 := by
  rw [odd_sum N fun i k => y i ^ k]
  congr 2
  refine Finset.prod_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  exact (neg_pow (y i) k).symm

/-- Masked version: the weight of the `q`-coordinate is multiplied by `c`. -/
lemma odd_sum_mask (N : ℕ) (q : ι) (c : ℕ → ℝ) (y : ι → ℝ) :
    ∑ e ∈ (Fintype.piFinset fun _ : ι => range (N + 1)) with Odd (∑ i, e i),
        c (e q) * ∏ i, y i ^ e i =
      ((∑ k ∈ range (N + 1), c k * y q ^ k) *
          (∏ i ∈ univ.erase q, ∑ k ∈ range (N + 1), y i ^ k) -
        (∑ k ∈ range (N + 1), c k * (-y q) ^ k) *
          (∏ i ∈ univ.erase q, ∑ k ∈ range (N + 1), (-y i) ^ k)) / 2 := by
  have key := odd_sum N fun (i : ι) (k : ℕ) => (if i = q then c k else 1) * y i ^ k
  have e1 : ∀ e : ι → ℕ, ∏ i, (if i = q then c (e i) else 1) * y i ^ e i =
      c (e q) * ∏ i, y i ^ e i := by
    intro e
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' univ q (fun i => c (e i))]
    simp
  have e2 : ∏ i, ∑ k ∈ range (N + 1), (if i = q then c k else 1) * y i ^ k =
      (∑ k ∈ range (N + 1), c k * y q ^ k) *
          (∏ i ∈ univ.erase q, ∑ k ∈ range (N + 1), y i ^ k) := by
    rw [← Finset.mul_prod_erase univ _ (mem_univ q)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun i hi => ?_
      simp [Finset.ne_of_mem_erase hi]
  have e3 : ∏ i, ∑ k ∈ range (N + 1), (-1) ^ k * ((if i = q then c k else 1) * y i ^ k) =
      (∑ k ∈ range (N + 1), c k * (-y q) ^ k) *
          (∏ i ∈ univ.erase q, ∑ k ∈ range (N + 1), (-y i) ^ k) := by
    rw [← Finset.mul_prod_erase univ _ (mem_univ q)]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [neg_pow (y q) k, if_pos rfl]; ring
    · refine Finset.prod_congr rfl fun i hi => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [neg_pow (y i) k, if_neg (Finset.ne_of_mem_erase hi), one_mul]
  rw [← e2, ← e3, ← key]
  exact Finset.sum_congr rfl fun e _ => (e1 e).symm

end Box

/-- Mask selecting positive exponents. -/
lemma mask_pos (N : ℕ) (x : ℝ) :
    ∑ k ∈ range (N + 1), (if k = 0 then (0 : ℝ) else 1) * x ^ k = x * ∑ k ∈ range N, x ^ k := by
  rw [Finset.sum_range_succ', Finset.mul_sum, if_pos rfl, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [if_neg (by omega : ¬ (k + 1 = 0)), one_mul, pow_succ']

/-- Mask selecting the zero exponent. -/
lemma mask_zero (N : ℕ) (x : ℝ) :
    ∑ k ∈ range (N + 1), (if k = 0 then (1 : ℝ) else 0) * x ^ k = 1 := by
  rw [Finset.sum_range_succ']
  simp

-- Exponent vectors over a finite set of primes

section Val

variable (P : Finset ℕ)

/-- The integer with exponent vector `e`. -/
def val (e : ↥P → ℕ) : ℕ := ∏ p : ↥P, (p : ℕ) ^ e p

/-- Exponent vectors bounded by `N` with odd total degree. -/
def oddBox (N : ℕ) : Finset (↥P → ℕ) :=
  (Fintype.piFinset fun _ : ↥P => range (N + 1)).filter fun e => Odd (∑ p, e p)

/-- The finite set of integers used in the construction. -/
def setA (N : ℕ) : Finset ℕ := (oddBox P N).image (val P)

variable {P}

lemma mem_oddBox {N : ℕ} {e : ↥P → ℕ} (he : e ∈ oddBox P N) : Odd (∑ p, e p) := by
  unfold oddBox at he
  exact (Finset.mem_filter.mp he).2

lemma pow_ne_zero_of_mem (hP : ∀ p ∈ P, p.Prime) (e : ↥P → ℕ) :
    ∀ p ∈ (univ : Finset ↥P), (p : ℕ) ^ e p ≠ 0 :=
  fun p _ => pow_ne_zero _ (hP p p.2).ne_zero

lemma val_ne_zero (hP : ∀ p ∈ P, p.Prime) (e : ↥P → ℕ) : val P e ≠ 0 := by
  unfold val
  exact Finset.prod_ne_zero_iff.mpr (pow_ne_zero_of_mem hP e)

lemma val_factorization (hP : ∀ p ∈ P, p.Prime) (e : ↥P → ℕ) (q : ↥P) :
    (val P e).factorization q = e q := by
  unfold val
  rw [Nat.factorization_prod (pow_ne_zero_of_mem hP e), Finsupp.finsetSum_apply]
  have h : ∀ p : ↥P, ((p : ℕ) ^ e p).factorization q = if p = q then e p else 0 := by
    intro p
    rw [(hP p p.2).factorization_pow, Finsupp.single_apply]
    by_cases hpq : p = q
    · subst hpq
      rw [if_pos rfl, if_pos rfl]
    · have hne : (p : ℕ) ≠ (q : ℕ) := fun h' => hpq (Subtype.ext h')
      rw [if_neg hne, if_neg hpq]
  simp only [h]
  simp

lemma val_injective (hP : ∀ p ∈ P, p.Prime) : Function.Injective (val P) := by
  intro e e' h
  funext q
  rw [← val_factorization hP e q, ← val_factorization hP e' q, h]

lemma val_dvd_iff (hP : ∀ p ∈ P, p.Prime) (e : ↥P → ℕ) (q : ↥P) :
    (q : ℕ) ∣ val P e ↔ e q ≠ 0 := by
  rw [(hP q q.2).dvd_iff_one_le_factorization (val_ne_zero hP e), val_factorization hP e q]
  exact Nat.one_le_iff_ne_zero

lemma prime_dvd_val (hP : ∀ p ∈ P, p.Prime) (e : ↥P → ℕ) {q : ℕ} (hq : q.Prime)
    (h : q ∣ val P e) : q ∈ P := by
  unfold val at h
  obtain ⟨p, -, hp⟩ := (hq.prime.dvd_finsetProd_iff _).mp h
  have h2 : q ∣ (p : ℕ) := hq.prime.dvd_of_dvd_pow hp
  rw [(Nat.prime_dvd_prime_iff_eq hq (hP p p.2)).mp h2]
  exact p.2

lemma val_primeFactors (hP : ∀ p ∈ P, p.Prime) (e : ↥P → ℕ) : (val P e).primeFactors ⊆ P := by
  intro q hq
  exact prime_dvd_val hP e (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)

lemma cardFactors_prod {α : Type*} (s : Finset α) (f : α → ℕ) (h : ∀ i ∈ s, f i ≠ 0) :
    ArithmeticFunction.cardFactors (∏ i ∈ s, f i) =
      ∑ i ∈ s, ArithmeticFunction.cardFactors (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      ArithmeticFunction.cardFactors_mul (h a (mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => h i (mem_insert_of_mem hi)),
      ih fun i hi => h i (mem_insert_of_mem hi)]

lemma val_length (hP : ∀ p ∈ P, p.Prime) (e : ↥P → ℕ) :
    (val P e).primeFactorsList.length = ∑ p, e p := by
  rw [← ArithmeticFunction.cardFactors_apply]
  unfold val
  rw [cardFactors_prod (univ : Finset ↥P) (fun p => (p : ℕ) ^ e p) (pow_ne_zero_of_mem hP e)]
  exact Finset.sum_congr rfl fun p _ =>
    ArithmeticFunction.cardFactors_apply_prime_pow (hP p p.2)

lemma val_inv (e : ↥P → ℕ) :
    ((val P e : ℕ) : ℝ)⁻¹ = ∏ p : ↥P, (((p : ℕ) : ℝ)⁻¹) ^ e p := by
  unfold val
  rw [Nat.cast_prod, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun p _ => by rw [Nat.cast_pow, inv_pow]

lemma sum_setA (hP : ∀ p ∈ P, p.Prime) (N : ℕ) (F : ℕ → ℝ) :
    ∑ n ∈ setA P N, F n = ∑ e ∈ oddBox P N, F (val P e) := by
  unfold setA
  exact Finset.sum_image (val_injective hP).injOn

/-- The total reciprocal sum of `setA P N`. -/
lemma sum_setA_total (hP : ∀ p ∈ P, p.Prime) (N : ℕ) :
    ∑ n ∈ setA P N, 1 / (n : ℝ) =
      ((∏ p : ↥P, ∑ k ∈ range (N + 1), ((p : ℕ) : ℝ)⁻¹ ^ k) -
        (∏ p : ↥P, ∑ k ∈ range (N + 1), (-((p : ℕ) : ℝ)⁻¹) ^ k)) / 2 := by
  rw [sum_setA hP N, ← odd_sum_pow N (fun p : ↥P => ((p : ℕ) : ℝ)⁻¹)]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [one_div, val_inv e]

/-- The reciprocal sum over the multiples of `q` in `setA P N`. -/
lemma sum_setA_dvd (hP : ∀ p ∈ P, p.Prime) (N : ℕ) {q : ℕ} (hq : q ∈ P) :
    ∑ n ∈ (setA P N).filter (fun n => q ∣ n), 1 / (n : ℝ) =
      ((q : ℝ)⁻¹ * (∑ k ∈ range N, (q : ℝ)⁻¹ ^ k) *
          (∏ i ∈ (univ : Finset ↥P).erase ⟨q, hq⟩, ∑ k ∈ range (N + 1), ((i : ℕ) : ℝ)⁻¹ ^ k) -
        (-(q : ℝ)⁻¹) * (∑ k ∈ range N, (-(q : ℝ)⁻¹) ^ k) *
          (∏ i ∈ (univ : Finset ↥P).erase ⟨q, hq⟩,
            ∑ k ∈ range (N + 1), (-((i : ℕ) : ℝ)⁻¹) ^ k)) / 2 := by
  rw [Finset.sum_filter, sum_setA hP N]
  have key := odd_sum_mask N (⟨q, hq⟩ : ↥P) (fun k => if k = 0 then (0 : ℝ) else 1)
    (fun p : ↥P => ((p : ℕ) : ℝ)⁻¹)
  simp only [mask_pos] at key
  refine Eq.trans ?_ key
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← val_inv e, one_div]
  have hd : q ∣ val P e ↔ e ⟨q, hq⟩ ≠ 0 := val_dvd_iff hP e ⟨q, hq⟩
  by_cases h : e ⟨q, hq⟩ = 0
  · have hnd : ¬ q ∣ val P e := fun hdvd => (hd.mp hdvd) h
    rw [if_neg hnd, if_pos h, zero_mul]
  · have hdv : q ∣ val P e := hd.mpr h
    rw [if_pos hdv, if_neg h, one_mul]

/-- The reciprocal sum over the non-multiples of `q` in `setA P N`. -/
lemma sum_setA_not_dvd (hP : ∀ p ∈ P, p.Prime) (N : ℕ) {q : ℕ} (hq : q ∈ P) :
    ∑ n ∈ (setA P N).filter (fun n => ¬ q ∣ n), 1 / (n : ℝ) =
      ((∏ i ∈ (univ : Finset ↥P).erase ⟨q, hq⟩, ∑ k ∈ range (N + 1), ((i : ℕ) : ℝ)⁻¹ ^ k) -
        (∏ i ∈ (univ : Finset ↥P).erase ⟨q, hq⟩,
            ∑ k ∈ range (N + 1), (-((i : ℕ) : ℝ)⁻¹) ^ k)) / 2 := by
  rw [Finset.sum_filter, sum_setA hP N]
  have key := odd_sum_mask N (⟨q, hq⟩ : ↥P) (fun k => if k = 0 then (1 : ℝ) else 0)
    (fun p : ↥P => ((p : ℕ) : ℝ)⁻¹)
  simp only [mask_zero, one_mul] at key
  refine Eq.trans ?_ key
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← val_inv e, one_div]
  have hd : q ∣ val P e ↔ e ⟨q, hq⟩ ≠ 0 := val_dvd_iff hP e ⟨q, hq⟩
  by_cases h : e ⟨q, hq⟩ = 0
  · have hnd : ¬ q ∣ val P e := fun hdvd => (hd.mp hdvd) h
    rw [if_pos hnd, if_pos h, one_mul]
  · have hdv : ¬ ¬ q ∣ val P e := not_not.mpr (hd.mpr h)
    rw [if_neg hdv, if_neg h, zero_mul]

lemma inv_prime_bounds {p : ℕ} (hp : p.Prime) : 0 < (p : ℝ)⁻¹ ∧ (p : ℝ)⁻¹ ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  refine ⟨inv_pos.mpr (by linarith), ?_⟩
  rw [one_div]
  exact inv_anti₀ (by norm_num) h2

/-- The final real inequality. -/
lemma final_ineq {x s t Ep Em : ℝ} (hx1 : x ≤ 1 / 2) (hs0 : 0 ≤ s) (hs2 : s < 2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hEp : 0 ≤ Ep) (hEm0 : 0 ≤ Em) (hEm1 : Em ≤ 1) :
    (x * s * Ep - (-x) * t * Em) / 2 < 1 + (Ep - Em) / 2 := by
  have h1 : x * s ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hx1 hs0
    linarith
  have h2 : x * t ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_right hx1 ht0
    linarith
  have hA : 0 ≤ Ep * (1 - x * s) := mul_nonneg hEp (sub_nonneg.mpr h1)
  have hB : 0 ≤ Em * (1 / 2 - x * t) := mul_nonneg hEm0 (sub_nonneg.mpr h2)
  nlinarith [hA, hB, hEm1]

/-- Convergence of the total reciprocal sum as the box grows. -/
lemma tendsto_total (hP : ∀ p ∈ P, p.Prime) :
    Tendsto (fun N : ℕ =>
        ((∏ p : ↥P, ∑ k ∈ range (N + 1), ((p : ℕ) : ℝ)⁻¹ ^ k) -
          (∏ p : ↥P, ∑ k ∈ range (N + 1), (-((p : ℕ) : ℝ)⁻¹) ^ k)) / 2) atTop
      (𝓝 (((∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹) - (∏ p ∈ P, (1 + 1 / (p : ℝ))⁻¹)) / 2)) := by
  have h1 : Tendsto (fun N : ℕ => ∏ p : ↥P, ∑ k ∈ range (N + 1), ((p : ℕ) : ℝ)⁻¹ ^ k) atTop
      (𝓝 (∏ p : ↥P, (1 - ((p : ℕ) : ℝ)⁻¹)⁻¹)) := by
    refine tendsto_finsetProd _ fun p _ => ?_
    obtain ⟨ha, hb⟩ := inv_prime_bounds (hP p p.2)
    have h := (hasSum_geometric_of_lt_one ha.le (by linarith)).tendsto_sum_nat
    exact h.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun N : ℕ => ∏ p : ↥P, ∑ k ∈ range (N + 1), (-((p : ℕ) : ℝ)⁻¹) ^ k) atTop
      (𝓝 (∏ p : ↥P, (1 + ((p : ℕ) : ℝ)⁻¹)⁻¹)) := by
    refine tendsto_finsetProd _ fun p _ => ?_
    obtain ⟨ha, hb⟩ := inv_prime_bounds (hP p p.2)
    have habs : |(-((p : ℕ) : ℝ)⁻¹)| < 1 := by
      rw [abs_neg, abs_of_pos ha]; linarith
    have h := (hasSum_geometric_of_abs_lt_one habs).tendsto_sum_nat
    rw [sub_neg_eq_add] at h
    exact h.comp (tendsto_add_atTop_nat 1)
  have e1 : ∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹ = ∏ p : ↥P, (1 - ((p : ℕ) : ℝ)⁻¹)⁻¹ := by
    simp only [one_div]
    exact (Finset.prod_coe_sort P (fun p : ℕ => (1 - (p : ℝ)⁻¹)⁻¹)).symm
  have e2 : ∏ p ∈ P, (1 + 1 / (p : ℝ))⁻¹ = ∏ p : ↥P, (1 + ((p : ℕ) : ℝ)⁻¹)⁻¹ := by
    simp only [one_div]
    exact (Finset.prod_coe_sort P (fun p : ℕ => (1 + (p : ℝ)⁻¹)⁻¹)).symm
  rw [e1, e2]
  exact (h1.sub h2).div_const 2

end Val

theorem exists_odd_dominant_set (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hgap : 2 < (∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹) - (∏ p ∈ P, (1 + 1 / (p : ℝ))⁻¹)) :
    ∃ A : Finset ℕ, (∀ n ∈ A, 1 < n) ∧ (∀ n ∈ A, n.primeFactors ⊆ P) ∧
      (∀ n ∈ A, Odd n.primeFactorsList.length) ∧ 1 < ∑ n ∈ A, 1 / (n : ℝ) ∧
      ∀ q : ℕ, q.Prime →
        ∑ n ∈ A.filter (fun n => q ∣ n), 1 / (n : ℝ) <
          1 + ∑ n ∈ A.filter (fun n => ¬ q ∣ n), 1 / (n : ℝ) := by
  have hgt : 1 < ((∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹) - (∏ p ∈ P, (1 + 1 / (p : ℝ))⁻¹)) / 2 := by
    linarith
  obtain ⟨N, hN⟩ := ((tendsto_total hP).eventually_const_lt hgt).exists
  refine ⟨setA P N, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    unfold setA at hn
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hn
    rw [← ArithmeticFunction.cardFactors_pos_iff_one_lt, ArithmeticFunction.cardFactors_apply,
      val_length hP e]
    exact (mem_oddBox he).pos
  · intro n hn
    unfold setA at hn
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hn
    exact val_primeFactors hP e
  · intro n hn
    unfold setA at hn
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hn
    rw [val_length hP e]
    exact mem_oddBox he
  · rw [sum_setA_total hP N]
    exact hN
  · intro q hq
    by_cases hqP : q ∈ P
    · rw [sum_setA_dvd hP N hqP, sum_setA_not_dvd hP N hqP]
      obtain ⟨hx0, hx1⟩ := inv_prime_bounds hq
      obtain ⟨hs0, hs2⟩ := geom_pos_bounds hx0.le hx1 N
      obtain ⟨ht0, ht1⟩ := geom_neg_bounds hx0.le (by linarith) N
      have hEp : 0 ≤ ∏ i ∈ (univ : Finset ↥P).erase ⟨q, hqP⟩,
          ∑ k ∈ range (N + 1), ((i : ℕ) : ℝ)⁻¹ ^ k := by
        refine Finset.prod_nonneg fun i _ => ?_
        obtain ⟨ha, hb⟩ := inv_prime_bounds (hP i i.2)
        exact (geom_pos_bounds ha.le hb (N + 1)).1
      have hEm0 : 0 ≤ ∏ i ∈ (univ : Finset ↥P).erase ⟨q, hqP⟩,
          ∑ k ∈ range (N + 1), (-((i : ℕ) : ℝ)⁻¹) ^ k := by
        refine Finset.prod_nonneg fun i _ => ?_
        obtain ⟨ha, hb⟩ := inv_prime_bounds (hP i i.2)
        exact (geom_neg_bounds ha.le (by linarith) (N + 1)).1
      have hEm1 : ∏ i ∈ (univ : Finset ↥P).erase ⟨q, hqP⟩,
          ∑ k ∈ range (N + 1), (-((i : ℕ) : ℝ)⁻¹) ^ k ≤ 1 := by
        refine Finset.prod_le_one (fun i _ => ?_) (fun i _ => ?_)
        · obtain ⟨ha, hb⟩ := inv_prime_bounds (hP i i.2)
          exact (geom_neg_bounds ha.le (by linarith) (N + 1)).1
        · obtain ⟨ha, hb⟩ := inv_prime_bounds (hP i i.2)
          exact (geom_neg_bounds ha.le (by linarith) (N + 1)).2
      exact final_ineq hx1 hs0 hs2 ht0 ht1 hEp hEm0 hEm1
    · have hempty : (setA P N).filter (fun n => q ∣ n) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro n hn hdvd
        unfold setA at hn
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hn
        exact hqP (prime_dvd_val hP e hq hdvd)
      rw [hempty, Finset.sum_empty]
      have hnn : 0 ≤ ∑ n ∈ (setA P N).filter (fun n => ¬ q ∣ n), 1 / (n : ℝ) :=
        Finset.sum_nonneg fun n _ => by positivity
      linarith

end Erdos967.SharpB


namespace Erdos967.SharpD

open Filter Finset
open scoped Topology

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos967.erdos_967.variants.finite.R3.lean by @Zauberio (lemmas copied unchanged)
private lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hax : 0 ≤ a x := ha x (Finset.mem_insert_self _ _)
    have hat : ∀ i ∈ t, 0 ≤ a i := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hsumt : 0 ≤ ∑ i ∈ t, a i := Finset.sum_nonneg hat
    have iht := ih hat
    nlinarith

lemma sum_lt_one_of_euler_gap {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i < 1)
    (hgap : (∏ i ∈ s, (1 - a i)⁻¹) - (∏ i ∈ s, (1 + a i)⁻¹) ≤ 2) :
    ∑ i ∈ s, a i < 1 := by
  have hL : Real.exp (∑ i ∈ s, a i) ≤ ∏ i ∈ s, (1 - a i)⁻¹ := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod (fun i _ => (Real.exp_pos _).le) fun i hi => ?_
    have h1 : 0 < 1 - a i := sub_pos.mpr (ha1 i hi)
    have h2 : 1 - a i ≤ Real.exp (-a i) := by linarith [Real.add_one_le_exp (-a i)]
    rw [Real.exp_neg] at h2
    exact (le_inv_comm₀ h1 (Real.exp_pos _)).mp h2
  have hU : ∏ i ∈ s, (1 + a i)⁻¹ ≤ (1 + ∑ i ∈ s, a i)⁻¹ := by
    rw [Finset.prod_inv_distrib]
    have hsum0 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg ha0
    exact inv_anti₀ (by linarith) (one_add_sum_le_prod_one_add s a ha0)
  by_contra hge
  push Not at hge
  have hexp : Real.exp 1 ≤ Real.exp (∑ i ∈ s, a i) := Real.exp_le_exp.mpr hge
  have hinv : (1 + ∑ i ∈ s, a i)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  linarith

private lemma strictConcaveOn_sin_Icc : StrictConcaveOn ℝ (Set.Icc 0 Real.pi) Real.sin := by
  refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 Real.pi) Real.continuous_sin.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  have hd1 : deriv Real.sin = Real.cos := funext fun y => (Real.hasDerivAt_sin y).deriv
  rw [Function.iterate_succ_apply', Function.iterate_one, hd1, (Real.hasDerivAt_cos x).deriv]
  exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)

private lemma arcsin_lt_pi_div_two_mul {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Real.arcsin a < Real.pi / 2 * a := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have hpi2 : Real.pi / 2 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hne : (0 : ℝ) ≠ Real.pi / 2 := (div_pos Real.pi_pos two_pos).ne
  have hsin := strictConcaveOn_sin_Icc.2 h0 hpi2 hne (sub_pos.mpr ha1) ha0 (by ring)
  simp only [smul_eq_mul, Real.sin_zero, mul_zero, zero_add, Real.sin_pi_div_two, mul_one] at hsin
  have hmul_eq : a * (Real.pi / 2) = Real.pi / 2 * a := mul_comm _ _
  rw [hmul_eq] at hsin
  have hmem : Real.pi / 2 * a ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> nlinarith [Real.pi_pos]
  have harc : Real.arcsin a < Real.arcsin (Real.sin (Real.pi / 2 * a)) :=
    Real.arcsin_lt_arcsin (by linarith) hsin (Real.sin_le_one _)
  rwa [Real.arcsin_sin hmem.1 hmem.2] at harc

private lemma sin_ge_mul_sin_div {a x : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hx0 : 0 ≤ x) (hxpi : x / a ≤ Real.pi) :
    a * Real.sin (x / a) ≤ Real.sin x := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have hxa : x / a ∈ Set.Icc 0 Real.pi := ⟨div_nonneg hx0 ha0.le, hxpi⟩
  have h := strictConcaveOn_sin_Icc.concaveOn.2 h0 hxa (sub_nonneg.mpr ha1) ha0.le (by ring)
  simp only [smul_eq_mul, Real.sin_zero, mul_zero, zero_add] at h
  rwa [mul_div_cancel₀ _ ha0.ne'] at h

private lemma disk_r_pos {a x : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hx0 : 0 ≤ x) (hxa : x ≤ Real.arcsin a) :
    0 < Real.cos x - Real.sqrt (a ^ 2 - Real.sin x ^ 2) := by
  have harc_lt : Real.arcsin a < Real.pi / 2 := by
    rw [← Real.arcsin_one]
    exact Real.arcsin_lt_arcsin (by linarith) ha1 le_rfl
  have hcos_pos : 0 < Real.cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsq : a ^ 2 - Real.sin x ^ 2 < Real.cos x ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq x
    nlinarith
  have hsqrt : Real.sqrt (a ^ 2 - Real.sin x ^ 2) < Real.cos x :=
    (Real.sqrt_lt' hcos_pos).mpr hsq
  linarith

private lemma disk_h_mono {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    MonotoneOn
      (fun x => Real.log (Real.cos x - Real.sqrt (a ^ 2 - Real.sin x ^ 2)) +
        a * Real.log (Real.cos (x / a)))
      (Set.Icc 0 (Real.arcsin a)) := by
  let f := fun x => Real.log (Real.cos x - Real.sqrt (a ^ 2 - Real.sin x ^ 2)) +
    a * Real.log (Real.cos (x / a))
  have harc_lt : Real.arcsin a < Real.pi / 2 * a := arcsin_lt_pi_div_two_mul ha0 ha1
  have hcos_div_pos : ∀ x ∈ Set.Icc 0 (Real.arcsin a), 0 < Real.cos (x / a) := by
    intro x hx
    have h1 : 0 ≤ x / a := div_nonneg hx.1 ha0.le
    have h2 : x / a < Real.pi / 2 := (div_lt_iff₀ ha0).mpr (lt_of_le_of_lt hx.2 harc_lt)
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h2⟩
  have hcont : ContinuousOn f (Set.Icc 0 (Real.arcsin a)) := by
    refine ContinuousOn.add ?_ ?_
    · refine ContinuousOn.log ?_ fun x hx => (disk_r_pos ha0 ha1 hx.1 hx.2).ne'
      exact Real.continuous_cos.continuousOn.sub
        ((continuousOn_const.sub (Real.continuous_sin.continuousOn.pow 2)).sqrt)
    · refine continuousOn_const.mul (ContinuousOn.log ?_ fun x hx => (hcos_div_pos x hx).ne')
      exact Real.continuous_cos.comp_continuousOn (continuousOn_id.div_const a)
  have hderiv : ∀ x ∈ interior (Set.Icc 0 (Real.arcsin a)),
      HasDerivAt f (Real.sin x / Real.sqrt (a ^ 2 - Real.sin x ^ 2) -
        Real.sin (x / a) / Real.cos (x / a)) x := by
    intro x hx
    rw [interior_Icc] at hx
    have hmem : x ∈ Set.Icc 0 (Real.arcsin a) := ⟨hx.1.le, hx.2.le⟩
    have hpi2 := Real.arcsin_le_pi_div_two a
    have hsin_lt : Real.sin x < a := by
      have h1 := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hx.1, Real.pi_pos]) hpi2 hx.2
      rwa [Real.sin_arcsin (by linarith) ha1.le] at h1
    have hsin0 : 0 ≤ Real.sin x :=
      Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le (by linarith [hx.2, hpi2, Real.pi_pos])
    have hrad_pos : 0 < a ^ 2 - Real.sin x ^ 2 := by nlinarith
    have hsqrt_pos : 0 < Real.sqrt (a ^ 2 - Real.sin x ^ 2) := Real.sqrt_pos.mpr hrad_pos
    have hr_pos : 0 < Real.cos x - Real.sqrt (a ^ 2 - Real.sin x ^ 2) :=
      disk_r_pos ha0 ha1 hx.1.le hx.2.le
    have hcos_pos : 0 < Real.cos (x / a) := hcos_div_pos x hmem
    have hd_sin2 : HasDerivAt (fun t => a ^ 2 - Real.sin t ^ 2)
        (-(2 * Real.sin x * Real.cos x)) x := by
      have h1 : HasDerivAt (fun t => Real.sin t ^ 2) (2 * Real.sin x * Real.cos x) x := by
        have h := (Real.hasDerivAt_sin x).mul (Real.hasDerivAt_sin x)
        have hfn : Real.sin * Real.sin = (fun t => Real.sin t ^ 2) :=
          funext fun t => (sq _).symm
        rw [hfn] at h
        have hv : Real.cos x * Real.sin x + Real.sin x * Real.cos x =
            2 * Real.sin x * Real.cos x := by ring
        rwa [hv] at h
      have h2 := (hasDerivAt_const x (a ^ 2)).sub h1
      have hval : (0 : ℝ) - 2 * Real.sin x * Real.cos x = -(2 * Real.sin x * Real.cos x) := by
        ring
      rwa [hval] at h2
    have hd_sqrt : HasDerivAt (fun t => Real.sqrt (a ^ 2 - Real.sin t ^ 2))
        ((-(2 * Real.sin x * Real.cos x)) / (2 * Real.sqrt (a ^ 2 - Real.sin x ^ 2))) x :=
      hd_sin2.sqrt hrad_pos.ne'
    have hd_r : HasDerivAt (fun t => Real.cos t - Real.sqrt (a ^ 2 - Real.sin t ^ 2))
        (-Real.sin x - (-(2 * Real.sin x * Real.cos x)) / (2 * Real.sqrt (a ^ 2 - Real.sin x ^ 2))) x :=
      (Real.hasDerivAt_cos x).sub hd_sqrt
    have hd_log1 : HasDerivAt (fun t => Real.log (Real.cos t - Real.sqrt (a ^ 2 - Real.sin t ^ 2)))
        (Real.sin x / Real.sqrt (a ^ 2 - Real.sin x ^ 2)) x := by
      convert hd_r.log hr_pos.ne' using 1
      have hne1 : Real.sqrt (a ^ 2 - Real.sin x ^ 2) ≠ 0 := hsqrt_pos.ne'
      have hne2 : Real.cos x - Real.sqrt (a ^ 2 - Real.sin x ^ 2) ≠ 0 := hr_pos.ne'
      field_simp
      ring
    have hd_div : HasDerivAt (fun t => t / a) (1 / a) x := (hasDerivAt_id x).div_const a
    have hd_cos : HasDerivAt (fun t => Real.cos (t / a)) (-Real.sin (x / a) * (1 / a)) x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos (x / a)).comp x hd_div
    have hd_log2 : HasDerivAt (fun t => a * Real.log (Real.cos (t / a)))
        (-(Real.sin (x / a) / Real.cos (x / a))) x := by
      have h := (hd_cos.log hcos_pos.ne').const_mul a
      have hval : a * (-Real.sin (x / a) * (1 / a) / Real.cos (x / a)) =
          -(Real.sin (x / a) / Real.cos (x / a)) := by
        have ha_ne : a ≠ 0 := ha0.ne'
        have hc_ne : Real.cos (x / a) ≠ 0 := hcos_pos.ne'
        field_simp
      rwa [hval] at h
    have hsumd := hd_log1.add hd_log2
    have hval : Real.sin x / Real.sqrt (a ^ 2 - Real.sin x ^ 2) +
        -(Real.sin (x / a) / Real.cos (x / a)) =
        Real.sin x / Real.sqrt (a ^ 2 - Real.sin x ^ 2) -
        Real.sin (x / a) / Real.cos (x / a) := by ring
    rwa [hval] at hsumd
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont ?_ ?_
  · exact fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hderiv x hx).deriv]
    rw [interior_Icc] at hx
    have hmem : x ∈ Set.Icc 0 (Real.arcsin a) := ⟨hx.1.le, hx.2.le⟩
    have hpi2 := Real.arcsin_le_pi_div_two a
    have hsin_lt : Real.sin x < a := by
      have h1 := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hx.1, Real.pi_pos]) hpi2 hx.2
      rwa [Real.sin_arcsin (by linarith) ha1.le] at h1
    have hsin0 : 0 ≤ Real.sin x :=
      Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le (by linarith [hx.2, hpi2, Real.pi_pos])
    have hrad_pos : 0 < a ^ 2 - Real.sin x ^ 2 := by nlinarith
    have hsqrt_pos : 0 < Real.sqrt (a ^ 2 - Real.sin x ^ 2) := Real.sqrt_pos.mpr hrad_pos
    have hcos_pos : 0 < Real.cos (x / a) := hcos_div_pos x hmem
    have hxa_lt : x / a < Real.pi / 2 := (div_lt_iff₀ ha0).mpr (lt_of_lt_of_le hx.2 harc_lt.le)
    have hsin_div0 : 0 ≤ Real.sin (x / a) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg hx.1.le ha0.le) (by linarith [Real.pi_pos])
    have hconc : a * Real.sin (x / a) ≤ Real.sin x :=
      sin_ge_mul_sin_div ha0 ha1.le hx.1.le (by linarith [Real.pi_pos])
    rw [sub_nonneg, div_le_div_iff₀ hcos_pos hsqrt_pos]
    have hsq_le : (Real.sin (x / a) * Real.sqrt (a ^ 2 - Real.sin x ^ 2)) ^ 2 ≤
        (Real.sin x * Real.cos (x / a)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hrad_pos.le]
      have hsc := Real.sin_sq_add_cos_sq (x / a)
      have hconc_sq : (a * Real.sin (x / a)) ^ 2 ≤ Real.sin x ^ 2 :=
        sq_le_sq' (by nlinarith) hconc
      nlinarith
    exact le_of_sq_le_sq hsq_le (mul_nonneg hsin0 hcos_pos.le)

lemma disk_factor_arg_and_log {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {v : ℂ} (hv : ‖v‖ = 1) :
    let z : ℂ := 1 + (a : ℂ) * v
    0 < z.re ∧ |z.arg| ≤ Real.arcsin a ∧
      Real.log (1 - a) - a * Real.log (Real.cos (z.arg / a)) ≤ Real.log ‖z‖ := by
  intro z
  have hre : 0 < z.re := by
    have hvre : -1 ≤ v.re := by
      have := Complex.abs_re_le_norm v
      rw [hv, abs_le] at this
      exact this.1
    have hzr : z.re = 1 + a * v.re := by simp [z]
    nlinarith
  have hz0 : z ≠ 0 := fun h => by simp [h] at hre
  have harg_lt : |z.arg| < Real.pi / 2 := by
    rw [abs_lt]
    exact ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hre),
      Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre)⟩
  have hcircle : (‖z‖ - Real.cos z.arg) ^ 2 + Real.sin z.arg ^ 2 = a ^ 2 := by
    have hsub : ‖z - 1‖ = a := by
      have h1 : z - 1 = (a : ℂ) * v := by ring
      rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le, hv, mul_one]
    have hns : Complex.normSq (z - 1) = Complex.normSq z - 2 * z.re + 1 := by
      simp [Complex.normSq_apply]
      ring
    have hnorm : ‖z‖ ^ 2 - 2 * z.re + 1 = a ^ 2 := by
      simp only [Complex.normSq_eq_norm_sq] at hns
      rw [hsub] at hns
      linarith
    have hcos : z.re = ‖z‖ * Real.cos z.arg := by
      have hc := Complex.cos_arg hz0
      have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
      field_simp at hc
      linarith
    have hsc := Real.sin_sq_add_cos_sq z.arg
    nlinarith
  have hsin_abs : |Real.sin z.arg| ≤ a := by
    have hsq : Real.sin z.arg ^ 2 ≤ a ^ 2 := by nlinarith [sq_nonneg (‖z‖ - Real.cos z.arg)]
    exact abs_le_of_sq_le_sq hsq ha0.le
  have harg_le : |z.arg| ≤ Real.arcsin a := by
    have hsin_eq : Real.sin |z.arg| = |Real.sin z.arg| := by
      rcases le_total 0 z.arg with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
          (by linarith [(abs_lt.mp harg_lt).2, Real.pi_pos]))]
      · rw [abs_of_nonpos h, Real.sin_neg, abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h
          (by linarith [(abs_lt.mp harg_lt).1, Real.pi_pos]))]
    have hmem : |z.arg| ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [abs_nonneg z.arg, Real.pi_pos], harg_lt.le⟩
    rw [← Real.arcsin_sin hmem.1 hmem.2, hsin_eq]
    exact Real.arcsin_le_arcsin hsin_abs
  have hr_le : Real.cos |z.arg| - Real.sqrt (a ^ 2 - Real.sin |z.arg| ^ 2) ≤ ‖z‖ := by
    have h1 : Real.sqrt (a ^ 2 - Real.sin z.arg ^ 2) = |‖z‖ - Real.cos z.arg| := by
      have heq : a ^ 2 - Real.sin z.arg ^ 2 = (‖z‖ - Real.cos z.arg) ^ 2 := by linarith
      rw [heq, Real.sqrt_sq_eq_abs]
    have h2 : Real.cos z.arg - |‖z‖ - Real.cos z.arg| ≤ ‖z‖ := by
      linarith [neg_abs_le (‖z‖ - Real.cos z.arg)]
    have hcos_abs : Real.cos |z.arg| = Real.cos z.arg := Real.cos_abs _
    have hsin_sq_abs : Real.sin |z.arg| ^ 2 = Real.sin z.arg ^ 2 := by
      rcases le_total 0 z.arg with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, Real.sin_neg, neg_sq]
    rw [hcos_abs, hsin_sq_abs, h1]
    exact h2
  refine ⟨hre, harg_le, ?_⟩
  have hmono := disk_h_mono ha0 ha1
  have h0mem : (0 : ℝ) ∈ Set.Icc 0 (Real.arcsin a) :=
    ⟨le_rfl, (abs_nonneg z.arg).trans harg_le⟩
  have hthmem : |z.arg| ∈ Set.Icc 0 (Real.arcsin a) := ⟨abs_nonneg _, harg_le⟩
  have hle := hmono h0mem hthmem (abs_nonneg z.arg)
  dsimp only at hle
  have h0val : Real.log (Real.cos 0 - Real.sqrt (a ^ 2 - Real.sin 0 ^ 2)) +
      a * Real.log (Real.cos (0 / a)) = Real.log (1 - a) := by
    simp [Real.sqrt_sq ha0.le]
  rw [h0val] at hle
  have hcos_div : Real.cos (|z.arg| / a) = Real.cos (z.arg / a) := by
    conv_lhs => rw [← abs_of_pos ha0, ← abs_div, Real.cos_abs]
  rw [hcos_div] at hle
  have hlog_le : Real.log (Real.cos |z.arg| - Real.sqrt (a ^ 2 - Real.sin |z.arg| ^ 2)) ≤
      Real.log ‖z‖ :=
    Real.log_le_log (disk_r_pos ha0 ha1 (abs_nonneg _) harg_le) hr_le
  linarith

private lemma convexOn_neg_log_cos :
    ConvexOn ℝ (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (fun x => -Real.log (Real.cos x)) := by
  have hd1 : ∀ x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt (fun t => -Real.log (Real.cos t)) (Real.sin x / Real.cos x) x := by
    intro x hx
    have hc : Real.cos x ≠ 0 := (Real.cos_pos_of_mem_Ioo hx).ne'
    have h := ((Real.hasDerivAt_cos x).log hc).neg
    have hval : -(-Real.sin x / Real.cos x) = Real.sin x / Real.cos x := by rw [neg_div, neg_neg]
    rwa [hval] at h
  have hd2 : ∀ x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt (fun t => Real.sin t / Real.cos t) (1 / Real.cos x ^ 2) x := by
    intro x hx
    have hc : Real.cos x ≠ 0 := (Real.cos_pos_of_mem_Ioo hx).ne'
    have h := (Real.hasDerivAt_sin x).div (Real.hasDerivAt_cos x) hc
    have hval : (Real.cos x * Real.cos x - Real.sin x * -Real.sin x) / Real.cos x ^ 2 =
        1 / Real.cos x ^ 2 := by
      congr 1
      nlinarith [Real.sin_sq_add_cos_sq x]
    rwa [hval] at h
  have heq : Set.EqOn (deriv (fun t => -Real.log (Real.cos t)))
      (fun t => Real.sin t / Real.cos t) (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    fun x hx => (hd1 x hx).deriv
  refine convexOn_of_deriv2_nonneg (convex_Ioo _ _) ?_ ?_ ?_ ?_
  · exact (ContinuousOn.log Real.continuous_cos.continuousOn fun x hx =>
      (Real.cos_pos_of_mem_Ioo hx).ne').neg
  · exact fun x hx => (hd1 x (by rwa [interior_Ioo] at hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    have hnhds : Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx
    have hder : HasDerivAt (deriv (fun t => -Real.log (Real.cos t))) (1 / Real.cos x ^ 2) x :=
      (hd2 x hx).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hnhds heq)
    exact hder.differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    have hnhds : Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx
    have hder : HasDerivAt (deriv (fun t => -Real.log (Real.cos t))) (1 / Real.cos x ^ 2) x :=
      (hd2 x hx).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hnhds heq)
    rw [Function.iterate_succ_apply', Function.iterate_one, hder.deriv]
    positivity

lemma re_prod_one_add_ge {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ) (v : ι → ℂ)
    (ha0 : ∀ i ∈ s, 0 < a i) (ha1 : ∀ i ∈ s, a i < 1) (hsum : ∑ i ∈ s, a i ≤ 1)
    (hv : ∀ i ∈ s, ‖v i‖ = 1) :
    ∏ i ∈ s, (1 - a i) ≤ (∏ i ∈ s, (1 + (a i : ℂ) * v i)).re := by
  let z : ι → ℂ := fun i => 1 + (a i : ℂ) * v i
  let θ : ι → ℝ := fun i => (z i).arg
  have hinfo : ∀ i ∈ s, 0 < (z i).re ∧ |θ i| ≤ Real.arcsin (a i) ∧
      Real.log (1 - a i) - a i * Real.log (Real.cos (θ i / a i)) ≤ Real.log ‖z i‖ :=
    fun i hi => disk_factor_arg_and_log (ha0 i hi) (ha1 i hi) (hv i hi)
  have hth_lt : ∀ i ∈ s, |θ i| < Real.pi / 2 * a i := fun i hi =>
    lt_of_le_of_lt (hinfo i hi).2.1 (arcsin_lt_pi_div_two_mul (ha0 i hi) (ha1 i hi))
  have hsum_th_lt : |∑ i ∈ s, θ i| < Real.pi / 2 := by
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp [Real.pi_pos]
    · calc |∑ i ∈ s, θ i| ≤ ∑ i ∈ s, |θ i| := Finset.abs_sum_le_sum_abs _ _
        _ < ∑ i ∈ s, (Real.pi / 2 * a i) := Finset.sum_lt_sum_of_nonempty hne hth_lt
        _ = Real.pi / 2 * ∑ i ∈ s, a i := by rw [← Finset.mul_sum]
        _ ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hcos_sum_pos : 0 < Real.cos (∑ i ∈ s, θ i) :=
    Real.cos_pos_of_mem_Ioo (abs_lt.mp hsum_th_lt)
  let s' : Finset (Option ι) := insert none (s.image some)
  let w : Option ι → ℝ := fun o => match o with
    | none => 1 - ∑ i ∈ s, a i
    | some i => a i
  let pts : Option ι → ℝ := fun o => match o with
    | none => 0
    | some i => θ i / a i
  have hnone : (none : Option ι) ∉ s.image some := by simp
  have hw0 : ∀ o ∈ s', 0 ≤ w o := by
    intro o ho
    rcases Finset.mem_insert.mp ho with rfl | ho'
    · exact sub_nonneg.mpr hsum
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ho'
      exact (ha0 i hi).le
  have hwsum : ∑ o ∈ s', w o = 1 := by
    rw [Finset.sum_insert hnone, Finset.sum_image (fun _ _ _ _ h => Option.some_injective _ h)]
    simp [w]
  have hpmem : ∀ o ∈ s', pts o ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    intro o ho
    rcases Finset.mem_insert.mp ho with rfl | ho'
    · exact ⟨by linarith [Real.pi_pos], by positivity⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ho'
      exact abs_lt.mp (by
        dsimp [pts]
        rw [abs_div, abs_of_pos (ha0 i hi), div_lt_iff₀ (ha0 i hi)]
        exact hth_lt i hi)
  have hjensen := convexOn_neg_log_cos.map_sum_le hw0 hwsum hpmem
  have hptsum : ∑ o ∈ s', w o • pts o = ∑ i ∈ s, θ i := by
    rw [Finset.sum_insert hnone, Finset.sum_image (fun _ _ _ _ h => Option.some_injective _ h)]
    simp only [w, pts, smul_eq_mul, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun i hi => mul_div_cancel₀ _ (ha0 i hi).ne'
  have hrhs : ∑ o ∈ s', w o • (-Real.log (Real.cos (pts o))) =
      ∑ i ∈ s, a i * (-Real.log (Real.cos (θ i / a i))) := by
    rw [Finset.sum_insert hnone, Finset.sum_image (fun _ _ _ _ h => Option.some_injective _ h)]
    simp [w, pts]
  rw [hptsum, hrhs] at hjensen
  have hlog_sum : ∑ i ∈ s, Real.log (1 - a i) ≤
      (∑ i ∈ s, Real.log ‖z i‖) + Real.log (Real.cos (∑ i ∈ s, θ i)) := by
    have h1 := Finset.sum_le_sum fun i hi => (hinfo i hi).2.2
    rw [Finset.sum_sub_distrib] at h1
    have h2 : ∑ i ∈ s, a i * (-Real.log (Real.cos (θ i / a i))) =
        -(∑ i ∈ s, a i * Real.log (Real.cos (θ i / a i))) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2] at hjensen
    linarith
  have hprod_le : ∏ i ∈ s, (1 - a i) ≤ (∏ i ∈ s, ‖z i‖) * Real.cos (∑ i ∈ s, θ i) := by
    have h1 : 0 < ∏ i ∈ s, (1 - a i) := Finset.prod_pos fun i hi => sub_pos.mpr (ha1 i hi)
    have h2 : 0 < ∏ i ∈ s, ‖z i‖ := Finset.prod_pos fun i hi =>
      norm_pos_iff.mpr fun h => by have := (hinfo i hi).1; simp [h] at this
    rw [← Real.log_le_log_iff h1 (mul_pos h2 hcos_sum_pos),
      Real.log_prod (fun i hi => (sub_pos.mpr (ha1 i hi)).ne'),
      Real.log_mul h2.ne' hcos_sum_pos.ne',
      Real.log_prod (fun i hi => (norm_pos_iff.mpr fun h => by
        have := (hinfo i hi).1; simp [h] at this).ne')]
    exact hlog_sum
  have hprod_eq : ∏ i ∈ s, z i =
      (((∏ i ∈ s, ‖z i‖ : ℝ) : ℂ) * Complex.exp (((∑ i ∈ s, θ i : ℝ) : ℂ) * Complex.I)) := by
    have hterm : ∀ i ∈ s, z i = (‖z i‖ : ℂ) * Complex.exp ((θ i : ℂ) * Complex.I) :=
      fun i _ => (Complex.norm_mul_exp_arg_mul_I (z i)).symm
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, ← Complex.ofReal_prod,
      ← Complex.exp_sum]
    congr 2
    rw [Complex.ofReal_sum, Finset.sum_mul]
  have hre_eq : (∏ i ∈ s, z i).re = (∏ i ∈ s, ‖z i‖) * Real.cos (∑ i ∈ s, θ i) := by
    rw [hprod_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  rw [hre_eq]
  exact hprod_le

lemma re_euler_prod_ge {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ) (u : ι → ℂ)
    (ha0 : ∀ i ∈ s, 0 < a i) (ha1 : ∀ i ∈ s, a i < 1) (hsum : ∑ i ∈ s, a i ≤ 1)
    (hu : ∀ i ∈ s, ‖u i‖ = 1) :
    ∏ i ∈ s, (1 + a i)⁻¹ ≤ (∏ i ∈ s, (1 - (a i : ℂ) * u i)⁻¹).re := by
  let v : ι → ℂ := fun i => (u i - (a i : ℂ)) / (1 - (a i : ℂ) * u i)
  have hden : ∀ i ∈ s, (1 : ℂ) - (a i : ℂ) * u i ≠ 0 := by
    intro i hi h0
    have h1 : (a i : ℂ) * u i = 1 := by linear_combination -h0
    have hn := congrArg (fun c : ℂ => ‖c‖) h1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha0 i hi).le, hu i hi, mul_one,
      norm_one] at hn
    linarith [ha1 i hi]
  have hv : ∀ i ∈ s, ‖v i‖ = 1 := by
    intro i hi
    dsimp [v]
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr (hden i hi))]
    have hsq : Complex.normSq (u i - (a i : ℂ)) = Complex.normSq (1 - (a i : ℂ) * u i) := by
      have hu2 : (u i).re ^ 2 + (u i).im ^ 2 = 1 := by
        have := Complex.normSq_eq_norm_sq (u i)
        rw [hu i hi, one_pow, Complex.normSq_apply] at this
        linarith
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im]
      linear_combination (1 - a i ^ 2) * hu2
    have hsq' : ‖u i - (a i : ℂ)‖ ^ 2 = ‖1 - (a i : ℂ) * u i‖ ^ 2 := by
      rwa [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (u i - (a i : ℂ)), norm_nonneg (1 - (a i : ℂ) * u i)]
  have hmob : ∀ i ∈ s, (1 - (a i : ℂ) * u i)⁻¹ =
      (((1 - a i ^ 2)⁻¹ : ℝ) : ℂ) * (1 + (a i : ℂ) * v i) := by
    intro i hi
    have hd := hden i hi
    have h1 : 1 - a i ^ 2 ≠ 0 := by nlinarith [ha0 i hi, ha1 i hi]
    have h1C : ((1 - a i ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1
    dsimp [v]
    rw [Complex.ofReal_inv]
    field_simp
    push_cast
    ring
  have hprod : ∏ i ∈ s, (1 - (a i : ℂ) * u i)⁻¹ =
      (((∏ i ∈ s, (1 - a i ^ 2)⁻¹ : ℝ) : ℂ) * ∏ i ∈ s, (1 + (a i : ℂ) * v i)) := by
    rw [Finset.prod_congr rfl hmob, Finset.prod_mul_distrib, ← Complex.ofReal_prod]
  have hre : (∏ i ∈ s, (1 - (a i : ℂ) * u i)⁻¹).re =
      (∏ i ∈ s, (1 - a i ^ 2)⁻¹) * (∏ i ∈ s, (1 + (a i : ℂ) * v i)).re := by
    rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hre]
  have hpos : 0 ≤ ∏ i ∈ s, (1 - a i ^ 2)⁻¹ :=
    Finset.prod_nonneg fun i hi => inv_nonneg.mpr (by nlinarith [ha0 i hi, ha1 i hi])
  have hstep := mul_le_mul_of_nonneg_left (re_prod_one_add_ge s a v ha0 ha1 hsum hv) hpos
  have hident : ∏ i ∈ s, (1 + a i)⁻¹ = (∏ i ∈ s, (1 - a i ^ 2)⁻¹) * ∏ i ∈ s, (1 - a i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have h1 : 1 - a i ≠ 0 := (sub_pos.mpr (ha1 i hi)).ne'
    have h2 : 1 + a i ≠ 0 := by linarith [ha0 i hi]
    have h12 : 1 - a i ^ 2 ≠ 0 := by nlinarith [ha0 i hi, ha1 i hi]
    field_simp
    ring
  rw [hident]
  exact hstep

-- Adapted from https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos967.erdos_967.variants.finite.R3.lean by @Zauberio
-- (the argument of `sum_deficit_le_of_sum_inv_le_one`, `re_sum_ge_of_sum_inv_le_one`,
-- `finite_re_pos_of_euler_product_gap`, `finite_nonzero_of_euler_product_gap`, with the special
-- phases `p ^ (-it)` replaced by arbitrary unit complex numbers `u p`).

/-- The value at `n` of the completely multiplicative function taking the value `u p` at each prime `p`. -/
noncomputable def phase (u : ℕ → ℂ) (n : ℕ) : ℂ := n.factorization.prod fun p e => u p ^ e

private lemma phase_one (u : ℕ → ℂ) : phase u 1 = 1 := by
  simp [phase]

private lemma phase_mul (u : ℕ → ℂ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    phase u (a * b) = phase u a * phase u b := by
  unfold phase
  rw [Nat.factorization_mul ha hb]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

private lemma phase_prime_pow (u : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    phase u (p ^ k) = u p ^ k := by
  unfold phase
  rw [hp.factorization_pow]
  exact Finsupp.prod_single_index (h := fun q e => u q ^ e) (pow_zero _)

private lemma phase_prime (u : ℕ → ℂ) {p : ℕ} (hp : p.Prime) : phase u p = u p := by
  have h := phase_prime_pow u hp 1
  rwa [pow_one, pow_one] at h

private lemma phase_prod {ι : Type*} (u : ℕ → ℂ) (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    phase u (∏ i ∈ s, f i) = ∏ i ∈ s, phase u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phase_one]
  | insert x t' hx ih =>
    have hft : ∀ i ∈ t', f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hx,
      phase_mul u (hf x (Finset.mem_insert_self _ _)) (Finset.prod_ne_zero_iff.mpr hft),
      ih hft, Finset.prod_insert hx]

private lemma norm_phase (u : ℕ → ℂ) (hu : ∀ p, ‖u p‖ = 1) (n : ℕ) : ‖phase u n‖ = 1 := by
  unfold phase
  rw [Finsupp.prod, norm_prod]
  exact Finset.prod_eq_one fun p _ => by rw [norm_pow, hu, one_pow]

/-- The general term `phase u n / n` (the replacement of `Erdos967.summand t n`). -/
private noncomputable def gterm (u : ℕ → ℂ) (n : ℕ) : ℂ := phase u n / (n : ℂ)

private lemma norm_gterm (u : ℕ → ℂ) (hu : ∀ p, ‖u p‖ = 1) (n : ℕ) :
    ‖gterm u n‖ = 1 / (n : ℝ) := by
  unfold gterm
  rw [norm_div, norm_phase u hu, Complex.norm_natCast]

private lemma gterm_prime (u : ℕ → ℂ) {p : ℕ} (hp : p.Prime) :
    gterm u p = ((1 / (p : ℝ) : ℝ) : ℂ) * u p := by
  unfold gterm
  rw [phase_prime u hp]
  push_cast
  ring

private lemma gterm_prime_pow (u : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    gterm u (p ^ k) = (gterm u p) ^ k := by
  unfold gterm
  rw [phase_prime_pow u hp, phase_prime u hp]
  push_cast
  rw [div_pow]

private lemma gterm_prod_prime_pow (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (u : ℕ → ℂ)
    (e : P → ℕ) :
    gterm u (∏ p : P, (p : ℕ) ^ e p) = ∏ p : P, (gterm u (p : ℕ)) ^ e p := by
  have h1 : phase u (∏ p : P, (p : ℕ) ^ e p) = ∏ p : P, phase u ((p : ℕ) ^ e p) :=
    phase_prod u _ _ (fun p _ => pow_ne_zero _ (hP p p.2).ne_zero)
  have h2 : ∏ p : P, (gterm u (p : ℕ)) ^ e p = ∏ p : P, gterm u ((p : ℕ) ^ e p) :=
    Finset.prod_congr rfl fun p _ => (gterm_prime_pow u (hP p p.2) (e p)).symm
  rw [h2]
  unfold gterm
  rw [h1, Nat.cast_prod, Finset.prod_div_distrib]

private lemma prod_prime_pow_injective (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Function.Injective (fun e : P → ℕ => ∏ p : P, (p : ℕ) ^ e p) := by
  intro e1 e2 heq
  ext p
  have hfac : ∀ (e : P → ℕ), (∏ q : P, (q : ℕ) ^ e q).factorization (p : ℕ) = e p := by
    intro e
    have hnz : ∀ q : P, (q : ℕ) ^ e q ≠ 0 := fun q => pow_ne_zero _ (hP q q.2).ne_zero
    rw [Nat.factorization_prod (fun q _ => hnz q), Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single p]
    · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        (hP p p.2).factorization_self, mul_one]
    · intro q _ hqp
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        (hP q q.2).factorization, Finsupp.single_eq_of_ne (Subtype.coe_ne_coe.mpr hqp).symm,
        mul_zero]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  have := congrArg (fun m => m.factorization (p : ℕ)) heq
  rwa [hfac e1, hfac e2] at this

private lemma prod_prime_pow_eq_self (P : Finset ℕ) {n : ℕ} (hn : n ≠ 0)
    (hsupp : n.primeFactors ⊆ P) :
    ∏ p : P, (p : ℕ) ^ n.factorization (p : ℕ) = n := by
  rw [Finset.prod_coe_sort P (fun p => p ^ n.factorization p)]
  rw [← Finset.prod_subset hsupp (fun q _ hq => by
    rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hq
    rw [hq, pow_zero])]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization]

private lemma sum_deficit_le_of_sum_inv_le_one (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hsum : ∑ p ∈ P, (1 / (p : ℝ)) ≤ 1)
    (B : Finset ℕ) (hB : ∀ n ∈ B, 0 < n) (hsupp : ∀ n ∈ B, n.primeFactors ⊆ P)
    (u : ℕ → ℂ) (hu : ∀ p, ‖u p‖ = 1) :
    ∑ n ∈ B, (1 / (n : ℝ) - (gterm u n).re) / 2 ≤
      ((∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹) - (∏ p ∈ P, (1 + 1 / (p : ℝ))⁻¹)) / 2 := by
  let D : ℕ → ℝ := fun n => (1 / (n : ℝ) - (gterm u n).re) / 2
  have hD_nonneg : ∀ n, 0 ≤ D n := by
    intro n
    dsimp [D]
    have h1 := Complex.re_le_norm (gterm u n)
    rw [norm_gterm u hu] at h1
    linarith
  let N₀ : ℕ := B.sup (fun n => P.sup (fun p => n.factorization p))
  let L_N : ℕ → ℝ := fun N => ∏ p ∈ P, ∑ k ∈ Finset.range (N + 1), (1 / (p : ℝ)) ^ k
  let G_N : ℕ → ℂ := fun N => ∏ p ∈ P, ∑ k ∈ Finset.range (N + 1), (gterm u p) ^ k
  have htrunc : ∀ N, N₀ ≤ N → ∑ n ∈ B, D n ≤ (L_N N - (G_N N).re) / 2 := by
    intro N hN
    let φ : (P → Fin (N + 1)) → ℕ := fun e => ∏ p : P, (p : ℕ) ^ (e p : ℕ)
    have hφ_inj : Function.Injective φ := by
      intro e1 e2 heq
      have h := prod_prime_pow_injective P hP heq
      ext p
      exact congrFun h p
    have hsub : B ⊆ (Finset.univ : Finset (P → Fin (N + 1))).image φ := by
      intro n hn
      rw [Finset.mem_image]
      have hbound : ∀ p : P, n.factorization p < N + 1 := by
        intro p
        have h1 : n.factorization p ≤ P.sup (fun q => n.factorization q) :=
          Finset.le_sup (f := fun q => n.factorization q) p.2
        have h2 : P.sup (fun q => n.factorization q) ≤ N₀ :=
          Finset.le_sup (f := fun m => P.sup (fun q => m.factorization q)) hn
        omega
      refine ⟨fun p => ⟨n.factorization p, hbound p⟩, Finset.mem_univ _,
        prod_prime_pow_eq_self P (hB n hn).ne' (hsupp n hn)⟩
    have hle1 : ∑ n ∈ B, D n ≤ ∑ n ∈ (Finset.univ : Finset (P → Fin (N + 1))).image φ, D n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => hD_nonneg n
    rw [Finset.sum_image (fun a _ b _ h => hφ_inj h)] at hle1
    have hL_eq : L_N N = ∑ e : P → Fin (N + 1), (1 / (φ e : ℝ)) := by
      dsimp [L_N]
      rw [← Finset.prod_coe_sort P]
      have hstep : ∏ p : P, ∑ k ∈ Finset.range (N + 1), (1 / ((p : ℕ) : ℝ)) ^ k =
          ∏ p : P, ∑ k : Fin (N + 1), (1 / ((p : ℕ) : ℝ)) ^ (k : ℕ) :=
        Finset.prod_congr rfl fun p _ => (Fin.sum_univ_eq_sum_range _ (N + 1)).symm
      rw [hstep, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp [φ]
      push_cast
      rw [one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [one_div, inv_pow]
    have hG_eq : G_N N = ∑ e : P → Fin (N + 1), gterm u (φ e) := by
      dsimp [G_N]
      rw [← Finset.prod_coe_sort P]
      have hstep : ∏ p : P, ∑ k ∈ Finset.range (N + 1), (gterm u (p : ℕ)) ^ k =
          ∏ p : P, ∑ k : Fin (N + 1), (gterm u (p : ℕ)) ^ (k : ℕ) :=
        Finset.prod_congr rfl fun p _ => (Fin.sum_univ_eq_sum_range _ (N + 1)).symm
      rw [hstep, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      exact (gterm_prod_prime_pow P hP u (fun p => (e p : ℕ))).symm
    have hsumE : ∑ e : P → Fin (N + 1), D (φ e) = (L_N N - (G_N N).re) / 2 := by
      rw [hL_eq, hG_eq, Complex.re_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    linarith
  have hL_lim : Tendsto L_N atTop (𝓝 (∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹)) := by
    refine tendsto_finsetProd P fun p hp => ?_
    have hp1 : 1 < (p : ℝ) := by exact_mod_cast (hP p hp).one_lt
    have hr : ‖(1 / (p : ℝ))‖ < 1 := by
      rw [Real.norm_of_nonneg (by positivity)]
      exact (div_lt_one (by positivity)).mpr hp1
    exact (hasSum_geometric_of_norm_lt_one hr).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hG_lim : Tendsto G_N atTop (𝓝 (∏ p ∈ P, (1 - gterm u p)⁻¹)) := by
    refine tendsto_finsetProd P fun p hp => ?_
    have hp1 : 1 < (p : ℝ) := by exact_mod_cast (hP p hp).one_lt
    have hr : ‖gterm u p‖ < 1 := by
      rw [norm_gterm u hu]
      exact (div_lt_one (by positivity)).mpr hp1
    exact (hasSum_geometric_of_norm_lt_one hr).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun N => (L_N N - (G_N N).re) / 2) atTop
      (𝓝 (((∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹) - (∏ p ∈ P, (1 - gterm u p)⁻¹).re) / 2)) :=
    (hL_lim.sub (Complex.continuous_re.continuousAt.tendsto.comp hG_lim)).div_const 2
  have hD_le : ∑ n ∈ B, D n ≤
      ((∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹) - (∏ p ∈ P, (1 - gterm u p)⁻¹).re) / 2 :=
    ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨N₀, htrunc⟩)
  have hG_re : ∏ p ∈ P, (1 + 1 / (p : ℝ))⁻¹ ≤ (∏ p ∈ P, (1 - gterm u p)⁻¹).re := by
    have heq : ∏ p ∈ P, (1 - gterm u p)⁻¹ =
        ∏ p ∈ P, (1 - ((1 / (p : ℝ) : ℝ) : ℂ) * u p)⁻¹ :=
      Finset.prod_congr rfl fun p hp => by rw [gterm_prime u (hP p hp)]
    rw [heq]
    refine re_euler_prod_ge P (fun p => 1 / (p : ℝ)) u ?_ ?_ hsum ?_
    · intro p hp
      exact one_div_pos.mpr (by exact_mod_cast (hP p hp).pos)
    · intro p hp
      have hp1 : 1 < (p : ℝ) := by exact_mod_cast (hP p hp).one_lt
      exact (div_lt_one (by positivity)).mpr hp1
    · intro p _
      exact hu p
  linarith

private lemma re_gterm_sum_pos_of_euler_gap (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hgap : (∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹) - (∏ p ∈ P, (1 + 1 / (p : ℝ))⁻¹) ≤ 2)
    (A : Finset ℕ) (hA : ∀ n ∈ A, 1 < n) (hsupp : ∀ n ∈ A, n.primeFactors ⊆ P)
    (u : ℕ → ℂ) (hu : ∀ p, ‖u p‖ = 1) :
    0 < (1 + ∑ n ∈ A, gterm u n).re := by
  have hsum_lt : ∑ p ∈ P, (1 / (p : ℝ)) < 1 := by
    refine sum_lt_one_of_euler_gap P (fun p => 1 / (p : ℝ)) ?_ ?_ hgap
    · intro p _; positivity
    · intro p hp
      have hp1 : 1 < (p : ℝ) := by exact_mod_cast (hP p hp).one_lt
      exact (div_lt_one (by positivity)).mpr hp1
  by_cases hall : ∀ p ∈ P, u p = 1
  · rw [Complex.add_re, Complex.one_re, Complex.re_sum]
    have hnonneg : 0 ≤ ∑ n ∈ A, (gterm u n).re := by
      refine Finset.sum_nonneg fun n hn => ?_
      have h1 : n = ∏ p : P, (p : ℕ) ^ n.factorization (p : ℕ) :=
        (prod_prime_pow_eq_self P (by have := hA n hn; omega) (hsupp n hn)).symm
      have hs : gterm u n = ((1 / (n : ℝ) : ℝ) : ℂ) := by
        conv_lhs => rw [h1, gterm_prod_prime_pow P hP u (fun p => n.factorization (p : ℕ))]
        have hterm : ∀ p : P, (gterm u (p : ℕ)) ^ n.factorization (p : ℕ) =
            (((1 / (p : ℝ) : ℝ) : ℂ)) ^ n.factorization (p : ℕ) := by
          intro p
          rw [gterm_prime u (hP p p.2), hall p p.2, mul_one]
        rw [Finset.prod_congr rfl fun p _ => hterm p]
        conv_rhs => rw [h1]
        push_cast
        rw [one_div, ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [one_div, inv_pow]
      rw [hs, Complex.ofReal_re]
      positivity
    linarith
  · have hall' : ∃ p ∈ P, u p ≠ 1 := by
      by_contra hne
      exact hall fun p hp => by_contra fun h => hne ⟨p, hp, h⟩
    obtain ⟨p₀, hp₀, hu₀⟩ := hall'
    let D : ℕ → ℝ := fun n => (1 / (n : ℝ) - (gterm u n).re) / 2
    have hre_lower : ∀ n, -D n ≤ (gterm u n).re := by
      intro n; dsimp [D]
      have h1 := (abs_le.mp (Complex.abs_re_le_norm (gterm u n))).1
      rw [norm_gterm u hu] at h1; linarith
    have hsum_lower : 1 - ∑ n ∈ A, D n ≤ (1 + ∑ n ∈ A, gterm u n).re := by
      rw [Complex.add_re, Complex.one_re, Complex.re_sum]
      have h := Finset.sum_le_sum fun n (_ : n ∈ A) => hre_lower n
      rw [Finset.sum_neg_distrib] at h
      linarith
    let N₀ : ℕ := A.sup (fun n => P.sup (fun p => n.factorization p))
    let k : ℕ := N₀ + 1
    let u₀ : ℂ := u p₀
    have hu₀_norm : ‖u₀‖ = 1 := hu p₀
    obtain ⟨r, hr_le, hkr, hur⟩ : ∃ r, r ≤ k + 1 ∧ k ≤ r ∧ u₀ ^ r ≠ 1 := by
      by_cases hk : u₀ ^ k = 1
      · refine ⟨k + 1, le_rfl, Nat.le_succ k, ?_⟩
        rw [pow_succ, hk, one_mul]
        exact hu₀
      · exact ⟨k, Nat.le_succ k, le_rfl, hk⟩
    let m : ℕ := p₀ ^ r
    have hm_notA : m ∉ A := by
      intro hmA
      have h1 : m.factorization p₀ ≤ P.sup (fun q => m.factorization q) :=
        Finset.le_sup (f := fun q => m.factorization q) hp₀
      have h2 : P.sup (fun q => m.factorization q) ≤ N₀ :=
        Finset.le_sup (f := fun n => P.sup (fun q => n.factorization q)) hmA
      have h3 : m.factorization p₀ = r := by
        dsimp [m]
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          (hP p₀ hp₀).factorization_self, mul_one]
      omega
    have hDm_pos : 0 < D m := by
      dsimp [D]
      have hm_summand : gterm u m = ((1 / (m : ℝ) : ℝ) : ℂ) * u₀ ^ r := by
        dsimp [m]
        rw [gterm_prime_pow u (hP p₀ hp₀), gterm_prime u (hP p₀ hp₀), mul_pow]
        congr 1
        push_cast
        rw [one_div, one_div, inv_pow]
      have hur_norm : ‖u₀ ^ r‖ = 1 := by rw [norm_pow, hu₀_norm, one_pow]
      have hur_re_lt : (u₀ ^ r).re < 1 := by
        have hle : (u₀ ^ r).re ≤ 1 := by linarith [Complex.re_le_norm (u₀ ^ r)]
        refine lt_of_le_of_ne hle fun heq => hur ?_
        have hsq : (u₀ ^ r).re ^ 2 + (u₀ ^ r).im ^ 2 = 1 := by
          have := Complex.normSq_eq_norm_sq (u₀ ^ r)
          rw [hur_norm, one_pow, Complex.normSq_apply] at this
          linarith
        have him : (u₀ ^ r).im = 0 := by nlinarith
        exact Complex.ext heq him
      have hre_m : (gterm u m).re = (1 / (m : ℝ)) * (u₀ ^ r).re := by
        rw [hm_summand, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hm_pos : (0 : ℝ) < m := by
        dsimp [m]
        exact_mod_cast pow_pos (hP p₀ hp₀).pos r
      rw [hre_m]
      have hinv_pos : 0 < 1 / (m : ℝ) := one_div_pos.mpr hm_pos
      nlinarith
    have hm_pos : 0 < m := pow_pos (hP p₀ hp₀).pos r
    have hm_supp : m.primeFactors ⊆ P := by
      dsimp [m]
      rw [Nat.primeFactors_pow p₀ (by omega : r ≠ 0), (hP p₀ hp₀).primeFactors]
      exact Finset.singleton_subset_iff.mpr hp₀
    have hB_pos : ∀ n ∈ insert m A, 0 < n := by
      intro n hn
      rcases Finset.mem_insert.mp hn with rfl | hnA
      · exact hm_pos
      · have := hA n hnA; omega
    have hsupp' : ∀ n ∈ insert m A, n.primeFactors ⊆ P := by
      intro n hn
      rcases Finset.mem_insert.mp hn with rfl | hnA
      · exact hm_supp
      · exact hsupp n hnA
    have hD_total :=
      sum_deficit_le_of_sum_inv_le_one P hP hsum_lt.le (insert m A) hB_pos hsupp' u hu
    rw [Finset.sum_insert hm_notA] at hD_total
    dsimp [D] at hsum_lower hDm_pos
    rw [Complex.add_re, Complex.one_re]
    linarith

/-- If the Euler-product gap of the finite prime set `P` is at most `2`, then for every choice of
unit phases `u p` the twisted sum `1 + ∑ n ∈ A, phase u n / n` over a finite `P`-smooth set `A` of
integers `> 1` has positive real part. -/
theorem re_pos_of_euler_gap (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hgap : (∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹) - (∏ p ∈ P, (1 + 1 / (p : ℝ))⁻¹) ≤ 2)
    (A : Finset ℕ) (hA : ∀ n ∈ A, 1 < n) (hsupp : ∀ n ∈ A, n.primeFactors ⊆ P)
    (u : ℕ → ℂ) (hu : ∀ p, ‖u p‖ = 1) :
    0 < (1 + ∑ n ∈ A, phase u n / (n : ℂ)).re :=
  re_gterm_sum_pos_of_euler_gap P hP hgap A hA hsupp u hu

/-- Under the same hypotheses the twisted sum `1 + ∑ n ∈ A, phase u n / n` does not vanish. -/
theorem no_torus_zero_of_euler_gap (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hgap : (∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹) - (∏ p ∈ P, (1 + 1 / (p : ℝ))⁻¹) ≤ 2)
    (A : Finset ℕ) (hA : ∀ n ∈ A, 1 < n) (hsupp : ∀ n ∈ A, n.primeFactors ⊆ P)
    (u : ℕ → ℂ) (hu : ∀ p, ‖u p‖ = 1) :
    1 + ∑ n ∈ A, phase u n / (n : ℂ) ≠ 0 := by
  intro h0
  have hpos := re_pos_of_euler_gap P hP hgap A hA hsupp u hu
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

end Erdos967.SharpD

namespace Erdos967.Sharp

/-- **Sharpness of the Euler-gap criterion.** If a finite set of primes `P` has Euler-product gap
`∏ (1 - 1/p)⁻¹ - ∏ (1 + 1/p)⁻¹ > 2`, then there is a finite set `A` of integers `> 1` with all
prime factors in `P` and unit complex numbers `u p` such that `1 + ∑ n ∈ A, χ(n)/n = 0`, where
`χ` is the completely multiplicative function with `χ(p) = u p`. -/
theorem torus_zero_of_euler_gap (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hgap : 2 < (∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹) - (∏ p ∈ P, (1 + 1 / (p : ℝ))⁻¹)) :
    ∃ A : Finset ℕ, (∀ n ∈ A, 1 < n) ∧ (∀ n ∈ A, n.primeFactors ⊆ P) ∧
      ∃ u : ℕ → ℂ, (∀ p, ‖u p‖ = 1) ∧ 1 + ∑ n ∈ A, phase u n / (n : ℂ) = 0 := by
  obtain ⟨A, hA, hsupp, hodd, hsum, hdom⟩ :=
    Erdos967.SharpB.exists_odd_dominant_set P hP hgap
  obtain ⟨u, hu, hzero⟩ := torus_zero_of_odd_dominance A hA hodd hsum hdom
  exact ⟨A, hA, hsupp, u, hu, hzero⟩

lemma phase_eq_sharpD : phase = Erdos967.SharpD.phase := rfl

/-- **The Euler-gap dichotomy.** For a finite set of primes `P`, the twisted sums
`1 + ∑ n ∈ A, χ(n)/n` are zero-free for all finite `A` of integers `> 1` with prime factors in `P`
and all completely multiplicative unimodular `χ`, if and only if
`∏ (1 - 1/p)⁻¹ - ∏ (1 + 1/p)⁻¹ ≤ 2`. -/
theorem euler_gap_dichotomy (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∀ A : Finset ℕ, (∀ n ∈ A, 1 < n) → (∀ n ∈ A, n.primeFactors ⊆ P) →
      ∀ u : ℕ → ℂ, (∀ p, ‖u p‖ = 1) → 1 + ∑ n ∈ A, phase u n / (n : ℂ) ≠ 0) ↔
    (∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹) - (∏ p ∈ P, (1 + 1 / (p : ℝ))⁻¹) ≤ 2 := by
  constructor
  · intro h
    by_contra hgap
    obtain ⟨A, hA, hsupp, u, hu, hzero⟩ := torus_zero_of_euler_gap P hP (not_le.mp hgap)
    exact h A hA hsupp u hu hzero
  · intro hgap A hA hsupp u hu
    rw [phase_eq_sharpD]
    exact Erdos967.SharpD.no_torus_zero_of_euler_gap P hP hgap A hA hsupp u hu

end Erdos967.Sharp
