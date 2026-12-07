import Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation.IntSource

/-!
# Evolution of component sums of derivatives (helpers for the interior estimates)

* derivatives of sums of squares and the principal part of `intCS b (Dⁿu)`;
* the time derivative of `intCS b (Dⁿ(w t) z)` for a chart solution;
* uniform ellipticity and bounds for the coefficients on compact sets.
-/

open Set Filter Topology
open scoped ContDiff

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section SumSq

variable {Ω : Set E}

theorem int_hasFDerivAt_sum_sq {ι : Type*} [Fintype ι] (hΩ : IsOpen Ω) {φ : ι → E → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) Ω) {y : E} (hy : y ∈ Ω) :
    HasFDerivAt (fun y => ∑ i, φ i y ^ 2) (∑ i, (2 * φ i y) • fderiv ℝ (φ i) y) y := by
  apply HasFDerivAt.fun_sum
  intro i _
  have := (int_differentiableAt_of_open hΩ (hφ i) hy).hasFDerivAt.pow 2
  simpa using this

theorem int_dd_sum_sq {ι : Type*} [Fintype ι] (hΩ : IsOpen Ω) {φ : ι → E → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) Ω) {y : E} (hy : y ∈ Ω) (v : E) :
    dd (fun y => ∑ i, φ i y ^ 2) v y = ∑ i, 2 * φ i y * dd (φ i) v y := by
  show fderiv ℝ (fun y => ∑ i, φ i y ^ 2) y v = _
  rw [(int_hasFDerivAt_sum_sq hΩ hφ hy).fderiv]
  simp [dd]

theorem int_dd_dd_sum_sq {ι : Type*} [Fintype ι] (hΩ : IsOpen Ω) {φ : ι → E → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) Ω) {z : E} (hz : z ∈ Ω) (v w' : E) :
    dd (dd (fun y => ∑ i, φ i y ^ 2) v) w' z =
      ∑ i, (2 * dd (φ i) w' z * dd (φ i) v z + 2 * φ i z * dd (dd (φ i) v) w' z) := by
  have hev : dd (fun y => ∑ i, φ i y ^ 2) v =ᶠ[𝓝 z] fun y => ∑ i, 2 * φ i y * dd (φ i) v y :=
    Filter.eventually_of_mem (hΩ.mem_nhds hz) (fun y hy => int_dd_sum_sq hΩ hφ hy v)
  show fderiv ℝ (dd (fun y => ∑ i, φ i y ^ 2) v) z w' = _
  rw [hev.fderiv_eq]
  have hd : ∀ i, HasFDerivAt (fun y => 2 * φ i y * dd (φ i) v y)
      ((2 * φ i z) • fderiv ℝ (dd (φ i) v) z + dd (φ i) v z • ((2 : ℝ) • fderiv ℝ (φ i) z)) z := by
    intro i
    have h1 := (int_differentiableAt_of_open hΩ (hφ i) hz).hasFDerivAt.const_mul (2 : ℝ)
    have h2 := (int_differentiableAt_of_open hΩ (int_contDiffOn_dd hΩ (hφ i) v) hz).hasFDerivAt
    exact h1.mul h2
  rw [(HasFDerivAt.fun_sum (fun i _ => hd i)).fderiv]
  simp only [dd]
  simp
  apply Finset.sum_congr rfl
  intro i _
  ring

end SumSq

theorem int_prod_norm_b_le (b : Module.Basis (Fin 2) ℝ E) {n : ℕ} (ι : Fin n → Fin 2) :
    ∏ l, ‖b (ι l)‖ ≤ intMb b ^ n := by
  calc ∏ l, ‖b (ι l)‖ ≤ ∏ _l : Fin n, intMb b :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun l _ => int_norm_b_le b (ι l))
    _ = intMb b ^ n := by simp

section Components

variable {b : Module.Basis (Fin 2) ℝ E} {Ω : Set E}

theorem int_contDiffOn_comp (hΩ : IsOpen Ω) {u : E → ℝ} (hu : ContDiffOn ℝ ∞ u Ω) (n : ℕ)
    (ι : Fin n → Fin 2) :
    ContDiffOn ℝ ∞ (fun y => iteratedFDeriv ℝ n u y (fun l => b (ι l))) Ω :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℝ (fun l => b (ι l))).contDiff.comp_contDiffOn
    (int_contDiffOn_iteratedFDeriv hΩ hu n)

theorem int_principal_cs {P : Fin 2 → Fin 2 → E → ℝ} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : ContDiffOn ℝ ∞ u Ω) {z : E} (hz : z ∈ Ω) (n : ℕ) :
    ∑ i, ∑ j, P i j z * dd (dd (fun y => intCS b (iteratedFDeriv ℝ n u y)) (b j)) (b i) z =
      ∑ ι : Fin n → Fin 2, (2 * iteratedFDeriv ℝ n u z (fun l => b (ι l)) *
          (∑ i, ∑ j, P i j z *
            dd (dd (fun y => iteratedFDeriv ℝ n u y (fun l => b (ι l))) (b j)) (b i) z) +
        2 * ∑ i, ∑ j, P i j z * iteratedFDeriv ℝ (n + 1) u z (Fin.cons (b i) (fun l => b (ι l))) *
          iteratedFDeriv ℝ (n + 1) u z (Fin.cons (b j) (fun l => b (ι l)))) := by
  have hφ : ∀ ι : Fin n → Fin 2,
      ContDiffOn ℝ ∞ (fun y => iteratedFDeriv ℝ n u y (fun l => b (ι l))) Ω :=
    fun ι => int_contDiffOn_comp hΩ hu n ι
  have hcs : (fun y => intCS b (iteratedFDeriv ℝ n u y)) =
      fun y => ∑ ι : Fin n → Fin 2, (iteratedFDeriv ℝ n u y (fun l => b (ι l))) ^ 2 := rfl
  rw [hcs]
  simp only [int_dd_dd_sum_sq hΩ hφ hz, int_dd_iteratedFDeriv_apply hΩ hu hz]
  simp only [Fin.sum_univ_two, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ι _
  ring

theorem int_grad_lower {P : Fin 2 → Fin 2 → E → ℝ} {z : E} {lam : ℝ}
    (hlam : ∀ ξ : Fin 2 → ℝ, lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, P i j z * ξ i * ξ j) {n : ℕ}
    (Ψ : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => E) ℝ) :
    lam * intCS b Ψ ≤ ∑ ι : Fin n → Fin 2, ∑ i, ∑ j, P i j z *
      Ψ (Fin.cons (b i) (fun l => b (ι l))) * Ψ (Fin.cons (b j) (fun l => b (ι l))) := by
  have h1 : intCS b Ψ = ∑ ι : Fin n → Fin 2, ∑ i : Fin 2,
      (Ψ (Fin.cons (b i) (fun l => b (ι l)))) ^ 2 := by
    rw [int_cs_succ, Finset.sum_comm]
  rw [h1, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ι _
  exact hlam (fun i => Ψ (Fin.cons (b i) (fun l => b (ι l))))

theorem int_norm_fderiv_comp_le (hΩ : IsOpen Ω) {u : E → ℝ} (hu : ContDiffOn ℝ ∞ u Ω) {z : E}
    (hz : z ∈ Ω) (n : ℕ) (ι : Fin n → Fin 2) :
    ‖fderiv ℝ (fun y => iteratedFDeriv ℝ n u y (fun l => b (ι l))) z‖ ≤
      ‖iteratedFDeriv ℝ (n + 1) u z‖ * intMb b ^ n := by
  have hMb := intMb_nonneg b
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have h := int_dd_iteratedFDeriv_apply hΩ hu hz n v (fun l => b (ι l))
  change ‖dd (fun y => iteratedFDeriv ℝ n u y (fun l => b (ι l))) v z‖ ≤ _
  rw [h]
  refine ((iteratedFDeriv ℝ (n + 1) u z).le_opNorm _).trans ?_
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have hprod := int_prod_norm_b_le b ι
  have h0 : 0 ≤ ‖iteratedFDeriv ℝ (n + 1) u z‖ := norm_nonneg _
  calc ‖iteratedFDeriv ℝ (n + 1) u z‖ * (‖v‖ * ∏ l, ‖b (ι l)‖)
      ≤ ‖iteratedFDeriv ℝ (n + 1) u z‖ * (‖v‖ * intMb b ^ n) := by gcongr
    _ = ‖iteratedFDeriv ℝ (n + 1) u z‖ * intMb b ^ n * ‖v‖ := by ring

theorem int_norm_fderiv_cs (hΩ : IsOpen Ω) {u : E → ℝ} (hu : ContDiffOn ℝ ∞ u Ω) {z : E}
    (hz : z ∈ Ω) (n : ℕ) :
    ‖fderiv ℝ (fun y => intCS b (iteratedFDeriv ℝ n u y)) z‖ ≤
      2 ^ n * (2 * (‖iteratedFDeriv ℝ n u z‖ * intMb b ^ n) *
        (‖iteratedFDeriv ℝ (n + 1) u z‖ * intMb b ^ n)) := by
  have hφ : ∀ ι : Fin n → Fin 2,
      ContDiffOn ℝ ∞ (fun y => iteratedFDeriv ℝ n u y (fun l => b (ι l))) Ω :=
    fun ι => int_contDiffOn_comp hΩ hu n ι
  have hcs : (fun y => intCS b (iteratedFDeriv ℝ n u y)) =
      fun y => ∑ ι : Fin n → Fin 2, (iteratedFDeriv ℝ n u y (fun l => b (ι l))) ^ 2 := rfl
  rw [hcs, (int_hasFDerivAt_sum_sq hΩ hφ hz).fderiv]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ ι : Fin n → Fin 2,
      ‖(2 * iteratedFDeriv ℝ n u z (fun l => b (ι l))) •
        fderiv ℝ (fun y => iteratedFDeriv ℝ n u y (fun l => b (ι l))) z‖ ≤
      2 * (‖iteratedFDeriv ℝ n u z‖ * intMb b ^ n) *
        (‖iteratedFDeriv ℝ (n + 1) u z‖ * intMb b ^ n) := by
    intro ι
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
    have h1 := int_abs_apply_le b (iteratedFDeriv ℝ n u z) ι
    have h2 := int_norm_fderiv_comp_le (b := b) hΩ hu hz n ι
    exact mul_le_mul (by linarith) h2 (norm_nonneg _)
      (mul_nonneg zero_le_two (mul_nonneg (norm_nonneg _) (pow_nonneg (intMb_nonneg b) n)))
  calc ∑ ι : Fin n → Fin 2, ‖(2 * iteratedFDeriv ℝ n u z (fun l => b (ι l))) •
        fderiv ℝ (fun y => iteratedFDeriv ℝ n u y (fun l => b (ι l))) z‖
      ≤ ∑ _ι : Fin n → Fin 2, 2 * (‖iteratedFDeriv ℝ n u z‖ * intMb b ^ n) *
          (‖iteratedFDeriv ℝ (n + 1) u z‖ * intMb b ^ n) :=
        Finset.sum_le_sum fun ι _ => hterm ι
    _ = 2 ^ n * (2 * (‖iteratedFDeriv ℝ n u z‖ * intMb b ^ n) *
          (‖iteratedFDeriv ℝ (n + 1) u z‖ * intMb b ^ n)) := by
        simp [Finset.card_univ]

theorem int_contDiffOn_cs {w : ℝ → E → ℝ} {U : Set (ℝ × E)} (hU : IsOpen U)
    (hw : ContDiffOn ℝ ∞ (fun q : ℝ × E => w q.1 q.2) U) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E => intCS b (iteratedFDeriv ℝ n (w q.1) q.2)) U := by
  have h := int_contDiffOn_slice_iteratedFDeriv hU hw n
  show ContDiffOn ℝ ∞ (fun q : ℝ × E =>
    ∑ ι : Fin n → Fin 2, (iteratedFDeriv ℝ n (w q.1) q.2 (fun l => b (ι l))) ^ 2) U
  apply ContDiffOn.sum
  intro ι _
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℝ
    (fun l => b (ι l))).contDiff.comp_contDiffOn h).pow 2

theorem int_hasDerivAt_cs {P : Fin 2 → Fin 2 → E → ℝ} {Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ}
    (hc : CoeffHyp b P Γ Ω) {κ : E → ℝ} {k a T : ℝ} {w : ℝ → E → ℝ}
    (hw : ChartSol b P Γ κ k Ω a T w) (n : ℕ) {t : ℝ} (ht : t ∈ Ioo a T) {z : E} (hz : z ∈ Ω) :
    HasDerivAt (fun s => intCS b (iteratedFDeriv ℝ n (w s) z))
      (∑ ι : Fin n → Fin 2, 2 * iteratedFDeriv ℝ n (w t) z (fun l => b (ι l)) *
        iteratedFDeriv ℝ n (fun y => k + Real.exp (-2 * w t y) * (lapOp b P Γ (w t) y - κ y)) z
          (fun l => b (ι l))) t := by
  have hU : IsOpen (Ioo a T ×ˢ Ω) := isOpen_Ioo.prod hc.isOpen
  have hD := int_hasDerivAt_slice_iteratedFDeriv hU hw.1
    (V := fun t y => k + Real.exp (-2 * w t y) * (lapOp b P Γ (w t) y - κ y))
    (fun q hq => hw.2 q.1 hq.1 q.2 hq.2) n (t := t) (z := z) ⟨ht, hz⟩
  have hcs : (fun s => intCS b (iteratedFDeriv ℝ n (w s) z)) =
      fun s => ∑ ι : Fin n → Fin 2, (iteratedFDeriv ℝ n (w s) z (fun l => b (ι l))) ^ 2 := rfl
  rw [hcs]
  apply HasDerivAt.fun_sum
  intro ι _
  have h1 : HasDerivAt (fun s => iteratedFDeriv ℝ n (w s) z (fun l => b (ι l)))
      (iteratedFDeriv ℝ n (fun y => k + Real.exp (-2 * w t y) * (lapOp b P Γ (w t) y - κ y)) z
        (fun l => b (ι l))) t :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℝ
      (fun l => b (ι l))).hasFDerivAt.comp_hasDerivAt t hD
  convert h1.pow 2 using 1
  simp

end Components

section Compact

variable {b : Module.Basis (Fin 2) ℝ E} {P : Fin 2 → Fin 2 → E → ℝ}
  {Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ} {Ω : Set E}

theorem int_bound_compact {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (n : ℕ) : ∃ C, ∀ j ≤ n, ∀ z ∈ K, ‖iteratedFDeriv ℝ j f z‖ ≤ C := by
  induction n with
  | zero =>
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
      ((int_contDiffOn_iteratedFDeriv hΩ hf 0).continuousOn.mono hKΩ)
    refine ⟨C, fun j hj z hz => ?_⟩
    obtain rfl : j = 0 := by omega
    exact hC z hz
  | succ n ih =>
    obtain ⟨C₁, hC₁⟩ := ih
    obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn
      ((int_contDiffOn_iteratedFDeriv hΩ hf (n + 1)).continuousOn.mono hKΩ)
    refine ⟨max C₁ C₂, fun j hj z hz => ?_⟩
    rcases Nat.lt_or_ge j (n + 1) with h | h
    · exact (hC₁ j (by omega) z hz).trans (le_max_left _ _)
    · obtain rfl : j = n + 1 := by omega
      exact (hC₂ z hz).trans (le_max_right _ _)

theorem int_coeff_bounds (hc : CoeffHyp b P Γ Ω) {κ : E → ℝ} (hκ : ContDiffOn ℝ ∞ κ Ω)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (n : ℕ) :
    ∃ K₁ : ℝ, ∀ z ∈ K, (∀ j ≤ n, ∀ i i', ‖iteratedFDeriv ℝ j (P i i') z‖ ≤ K₁) ∧
      (∀ j ≤ n, ∀ i i' l, ‖iteratedFDeriv ℝ j (Γ i i' l) z‖ ≤ K₁) ∧
      (∀ j ≤ n, ‖iteratedFDeriv ℝ j κ z‖ ≤ K₁) := by
  have hP : ∀ p : Fin 2 × Fin 2, ∃ C, ∀ j ≤ n, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ j (P p.1 p.2) z‖ ≤ C :=
    fun p => int_bound_compact hc.isOpen (hc.P_smooth p.1 p.2) hK hKΩ n
  have hG : ∀ p : Fin 2 × Fin 2 × Fin 2, ∃ C, ∀ j ≤ n, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ j (Γ p.1 p.2.1 p.2.2) z‖ ≤ C :=
    fun p => int_bound_compact hc.isOpen (hc.Γ_smooth p.1 p.2.1 p.2.2) hK hKΩ n
  choose CP hCP using hP
  choose CG hCG using hG
  obtain ⟨Cκ, hCκ⟩ := int_bound_compact hc.isOpen hκ hK hKΩ n
  obtain ⟨M1, hM1⟩ := Finite.exists_le CP
  obtain ⟨M2, hM2⟩ := Finite.exists_le CG
  refine ⟨max (max M1 M2) Cκ, fun z hz => ⟨?_, ?_, ?_⟩⟩
  · intro j hj i i'
    exact (hCP (i, i') j hj z hz).trans
      ((hM1 (i, i')).trans ((le_max_left _ _).trans (le_max_left _ _)))
  · intro j hj i i' l
    exact (hCG (i, i', l) j hj z hz).trans
      ((hM2 (i, i', l)).trans ((le_max_right _ _).trans (le_max_left _ _)))
  · intro j hj
    exact (hCκ j hj z hz).trans (le_max_right _ _)

theorem int_ellipticity (hc : CoeffHyp b P Γ Ω) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ z ∈ K, ∀ ξ : Fin 2 → ℝ,
      lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, P i j z * ξ i * ξ j := by
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · exact ⟨1, one_pos, fun z hz => by simp [hKe] at hz⟩
  have hPc : ∀ i j, ContinuousOn (P i j) K := fun i j =>
    ((hc.P_smooth i j).continuousOn).mono hKΩ
  have hdetc : ContinuousOn (fun z => P 0 0 z * P 1 1 z - P 0 1 z * P 0 1 z) K :=
    ((hPc 0 0).mul (hPc 1 1)).sub ((hPc 0 1).mul (hPc 0 1))
  have htrc : ContinuousOn (fun z => P 0 0 z + P 1 1 z) K := (hPc 0 0).add (hPc 1 1)
  have hpos : ∀ z ∈ Ω, 0 < P 0 0 z ∧ 0 < P 1 1 z ∧
      0 < P 0 0 z * P 1 1 z - P 0 1 z * P 0 1 z := by
    intro z hz
    have hs : P 1 0 z = P 0 1 z := hc.P_symm 1 0 z hz
    have h00 : 0 < P 0 0 z := by
      have := hc.P_pos z hz ![1, 0] (by
        intro h; have := congr_fun h 0; simp at this)
      simpa [Fin.sum_univ_two] using this
    have h11 : 0 < P 1 1 z := by
      have := hc.P_pos z hz ![0, 1] (by
        intro h; have := congr_fun h 1; simp at this)
      simpa [Fin.sum_univ_two] using this
    refine ⟨h00, h11, ?_⟩
    have := hc.P_pos z hz ![P 0 1 z, -P 0 0 z] (by
      intro h; have := congr_fun h 1; simp at this; linarith)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hs] at this
    have h2 : 0 < P 0 0 z * (P 0 0 z * P 1 1 z - P 0 1 z * P 0 1 z) := by nlinarith
    exact pos_of_mul_pos_right h2 h00.le
  obtain ⟨z₁, hz₁, hmin⟩ := hK.exists_isMinOn hKne hdetc
  obtain ⟨z₂, hz₂, hmax⟩ := hK.exists_isMaxOn hKne htrc
  have hδ := (hpos z₁ (hKΩ hz₁)).2.2
  have hM : 0 < P 0 0 z₂ + P 1 1 z₂ := by
    linarith [(hpos z₂ (hKΩ hz₂)).1, (hpos z₂ (hKΩ hz₂)).2.1]
  refine ⟨(P 0 0 z₁ * P 1 1 z₁ - P 0 1 z₁ * P 0 1 z₁) / (P 0 0 z₂ + P 1 1 z₂),
    div_pos hδ hM, ?_⟩
  intro z hz ξ
  have hs : P 1 0 z = P 0 1 z := hc.P_symm 1 0 z (hKΩ hz)
  have hdz : P 0 0 z₁ * P 1 1 z₁ - P 0 1 z₁ * P 0 1 z₁ ≤
      P 0 0 z * P 1 1 z - P 0 1 z * P 0 1 z := hmin hz
  have htz : P 0 0 z + P 1 1 z ≤ P 0 0 z₂ + P 1 1 z₂ := hmax hz
  obtain ⟨h00, h11, hdet⟩ := hpos z (hKΩ hz)
  simp only [Fin.sum_univ_two, hs]
  set Q := P 0 0 z * ξ 0 * ξ 0 + P 0 1 z * ξ 0 * ξ 1 + (P 0 1 z * ξ 1 * ξ 0 + P 1 1 z * ξ 1 * ξ 1)
    with hQ
  have key : (P 0 0 z + P 1 1 z) * Q - (P 0 0 z * P 1 1 z - P 0 1 z * P 0 1 z) *
      (ξ 0 ^ 2 + ξ 1 ^ 2) = (P 0 0 z * ξ 0 + P 0 1 z * ξ 1) ^ 2 +
        (P 0 1 z * ξ 0 + P 1 1 z * ξ 1) ^ 2 := by
    rw [hQ]; ring
  have hS : 0 ≤ ξ 0 ^ 2 + ξ 1 ^ 2 := by positivity
  have hQtr : (P 0 0 z * P 1 1 z - P 0 1 z * P 0 1 z) * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤
      (P 0 0 z + P 1 1 z) * Q := by
    have h1 := sq_nonneg (P 0 0 z * ξ 0 + P 0 1 z * ξ 1)
    have h2 := sq_nonneg (P 0 1 z * ξ 0 + P 1 1 z * ξ 1)
    linarith
  have hQ0 : 0 ≤ Q := by
    by_contra hneg
    have hneg' : Q < 0 := lt_of_not_ge hneg
    have : (P 0 0 z + P 1 1 z) * Q < 0 := mul_neg_of_pos_of_neg (by linarith) hneg'
    have : 0 ≤ (P 0 0 z * P 1 1 z - P 0 1 z * P 0 1 z) * (ξ 0 ^ 2 + ξ 1 ^ 2) :=
      mul_nonneg hdet.le hS
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hM]
  calc (P 0 0 z₁ * P 1 1 z₁ - P 0 1 z₁ * P 0 1 z₁) * (ξ 0 ^ 2 + ξ 1 ^ 2)
      ≤ (P 0 0 z * P 1 1 z - P 0 1 z * P 0 1 z) * (ξ 0 ^ 2 + ξ 1 ^ 2) :=
        mul_le_mul_of_nonneg_right hdz hS
    _ ≤ (P 0 0 z + P 1 1 z) * Q := hQtr
    _ ≤ (P 0 0 z₂ + P 1 1 z₂) * Q := mul_le_mul_of_nonneg_right htz hQ0
    _ = Q * (P 0 0 z₂ + P 1 1 z₂) := by ring

end Compact

section Arith

theorem int_amgm {x y δ : ℝ} (hδ : 0 < δ) : x * y ≤ x ^ 2 / (4 * δ) + δ * y ^ 2 := by
  rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x - 2 * δ * y)]

/-- Absorption estimate for the evolution of `|Dᵐw|²`. -/
theorem int_absorb1 {κ₁ a n' A N c₁ ε : ℝ} (hκ : 0 ≤ κ₁) (hc₁ : 0 ≤ c₁)
    (hε : 0 < ε) (hA0 : 0 ≤ A) (hN0 : 0 ≤ N) (hA : a ^ 2 ≤ c₁ * A) (hN : n' ^ 2 ≤ c₁ * N) :
    κ₁ * a * (1 + a + n') ≤
      (κ₁ + 2 * κ₁ * c₁ + κ₁ ^ 2 * c₁ * (c₁ + 1) / (4 * ε)) * (1 + A) + ε * N := by
  have hδ : 0 < ε / (c₁ + 1) := div_pos hε (by linarith)
  have h1 : κ₁ * a ≤ κ₁ + κ₁ * c₁ * A := by
    have : a ≤ 1 + a ^ 2 := by nlinarith [sq_nonneg (a - 1)]
    nlinarith
  have h2 : κ₁ * a * a ≤ κ₁ * c₁ * A := by nlinarith
  have h3 : κ₁ * a * n' ≤ (κ₁ * a) ^ 2 / (4 * (ε / (c₁ + 1))) + ε / (c₁ + 1) * n' ^ 2 :=
    int_amgm hδ
  have h4 : (κ₁ * a) ^ 2 / (4 * (ε / (c₁ + 1))) ≤ κ₁ ^ 2 * c₁ * (c₁ + 1) / (4 * ε) * A := by
    have e : (κ₁ * a) ^ 2 / (4 * (ε / (c₁ + 1))) = κ₁ ^ 2 * (c₁ + 1) / (4 * ε) * a ^ 2 := by
      field_simp
    rw [e]
    have : κ₁ ^ 2 * (c₁ + 1) / (4 * ε) * a ^ 2 ≤ κ₁ ^ 2 * (c₁ + 1) / (4 * ε) * (c₁ * A) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    calc κ₁ ^ 2 * (c₁ + 1) / (4 * ε) * a ^ 2 ≤ κ₁ ^ 2 * (c₁ + 1) / (4 * ε) * (c₁ * A) := this
      _ = κ₁ ^ 2 * c₁ * (c₁ + 1) / (4 * ε) * A := by ring
  have h5 : ε / (c₁ + 1) * n' ^ 2 ≤ ε * N := by
    have : ε / (c₁ + 1) * n' ^ 2 ≤ ε / (c₁ + 1) * (c₁ * N) :=
      mul_le_mul_of_nonneg_left hN hδ.le
    have e : ε / (c₁ + 1) * (c₁ * N) = ε * N * (c₁ / (c₁ + 1)) := by ring
    have hq : c₁ / (c₁ + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hεN : 0 ≤ ε * N := by positivity
    nlinarith
  have hC : 0 ≤ κ₁ ^ 2 * c₁ * (c₁ + 1) / (4 * ε) := by positivity
  have hexp : κ₁ * a * (1 + a + n') = κ₁ * a + κ₁ * a * a + κ₁ * a * n' := by ring
  rw [hexp]
  have hfin : κ₁ + κ₁ * c₁ * A + κ₁ * c₁ * A + κ₁ ^ 2 * c₁ * (c₁ + 1) / (4 * ε) * A + ε * N ≤
      (κ₁ + 2 * κ₁ * c₁ + κ₁ ^ 2 * c₁ * (c₁ + 1) / (4 * ε)) * (1 + A) + ε * N := by
    nlinarith [mul_nonneg hκ hc₁]
  linarith

/-- Absorption estimate for the evolution of `|Dᵐ⁻¹w|²`. -/
theorem int_absorb2 {κ₂ K₀ a A c₁ ε : ℝ} (hc₁ : 0 ≤ c₁) (hε : 0 < ε) (hA0 : 0 ≤ A)
    (hA : a ^ 2 ≤ c₁ * A) :
    κ₂ * (1 + K₀ + a) ≤ κ₂ * (1 + K₀) + κ₂ ^ 2 * (c₁ + 1) / (4 * ε) + ε * A := by
  have hδ : 0 < ε / (c₁ + 1) := div_pos hε (by linarith)
  have h3 : κ₂ * a ≤ κ₂ ^ 2 / (4 * (ε / (c₁ + 1))) + ε / (c₁ + 1) * a ^ 2 := int_amgm hδ
  have e : κ₂ ^ 2 / (4 * (ε / (c₁ + 1))) = κ₂ ^ 2 * (c₁ + 1) / (4 * ε) := by field_simp
  have h5 : ε / (c₁ + 1) * a ^ 2 ≤ ε * A := by
    have : ε / (c₁ + 1) * a ^ 2 ≤ ε / (c₁ + 1) * (c₁ * A) :=
      mul_le_mul_of_nonneg_left hA hδ.le
    have hq : c₁ / (c₁ + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have e2 : ε / (c₁ + 1) * (c₁ * A) = ε * A * (c₁ / (c₁ + 1)) := by ring
    nlinarith [mul_nonneg hε.le hA0]
  rw [e] at h3
  linarith

end Arith

end Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation
