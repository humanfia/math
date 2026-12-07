import Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation.IntEvol

/-!
# Hypotheses of the cutoff maximum principle for `|Dᵐw|²` (helpers for the interior estimates)

`int_cutoff_data` checks, for `A = |Dᵐw|²`, `B = |Dᵐ⁻¹w|²` and `N = |Dᵐ⁺¹w|²` (component sums in
the basis `b`), the differential inequalities required by the cutoff maximum principle, given
bounds on `w`, `Δw` and on the derivatives of order `< m`.
-/

open Set Filter Topology
open scoped ContDiff

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {b : Module.Basis (Fin 2) ℝ E} {P : Fin 2 → Fin 2 → E → ℝ}
  {Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ} {Ω : Set E} {κ : E → ℝ}

theorem int_slice_smooth {w : ℝ → E → ℝ} {a T : ℝ}
    (hw : ContDiffOn ℝ ∞ (fun q : ℝ × E => w q.1 q.2) (Ioo a T ×ˢ Ω)) {t : ℝ}
    (ht : t ∈ Ioo a T) : ContDiffOn ℝ ∞ (w t) Ω :=
  hw.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hy => ⟨ht, hy⟩)

theorem int_alg {ι : Type*} [Fintype ι] (f g p q : ι → ℝ) (F : ℝ) :
    ∑ i, 2 * f i * g i - F * ∑ i, (2 * f i * p i + 2 * q i) =
      ∑ i, 2 * f i * (g i - F * p i) - 2 * F * ∑ i, q i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The evolution inequality for `intCS b (Dⁿw)`. -/
theorem int_evol_ineq (hc : CoeffHyp b P Γ Ω) (hκ : ContDiffOn ℝ ∞ κ Ω) {k a T : ℝ}
    {w : ℝ → E → ℝ} (hw : ChartSol b P Γ κ k Ω a T w) (n : ℕ) (hn : 1 ≤ n)
    (C₀ K₀ K₁ Λ : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Ioo a T, ∀ z ∈ Ω,
      IntPt b P Γ κ Ω n C₀ K₀ K₁ Λ (w t) z →
      ∀ lam : ℝ, 0 ≤ lam →
      (∀ ξ : Fin 2 → ℝ, lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, P i j z * ξ i * ξ j) →
      ∃ d : ℝ, HasDerivAt (fun s => intCS b (iteratedFDeriv ℝ n (w s) z)) d t ∧
        d - Real.exp (-2 * w t z) * (∑ i, ∑ j, P i j z *
          dd (dd (fun y => intCS b (iteratedFDeriv ℝ n (w t) y)) (b j)) (b i) z) ≤
        K * ‖iteratedFDeriv ℝ n (w t) z‖ * intY n (w t) z -
          2 * Real.exp (-2 * w t z) * lam * intCS b (iteratedFDeriv ℝ (n + 1) (w t) z) := by
  obtain ⟨KS, hKS⟩ := int_source_bound hc hκ k n hn C₀ K₀ K₁ Λ
  have hMb := intMb_nonneg b
  refine ⟨2 ^ n * (2 * intMb b ^ n * |KS|), by positivity, ?_⟩
  intro t ht z hz h lam hlam hell
  refine ⟨_, int_hasDerivAt_cs hc hw n ht hz, ?_⟩
  rw [int_principal_cs hc.isOpen h.smooth hz n, int_alg]
  have hF0 : 0 < Real.exp (-2 * w t z) := Real.exp_pos _
  have hY : 0 ≤ intY n (w t) z := le_trans zero_le_one (intY_ge_one n (w t) z)
  have hterm : ∀ ι : Fin n → Fin 2,
      2 * iteratedFDeriv ℝ n (w t) z (fun l => b (ι l)) *
        (iteratedFDeriv ℝ n (fun y => k + Real.exp (-2 * w t y) * (lapOp b P Γ (w t) y - κ y)) z
          (fun l => b (ι l)) -
        Real.exp (-2 * w t z) * ∑ i, ∑ j, P i j z *
          dd (dd (fun y => iteratedFDeriv ℝ n (w t) y (fun l => b (ι l))) (b j)) (b i) z) ≤
      2 * (‖iteratedFDeriv ℝ n (w t) z‖ * intMb b ^ n) * (|KS| * intY n (w t) z) := by
    intro ι
    have h1 := int_abs_apply_le b (iteratedFDeriv ℝ n (w t) z) ι
    have h2 := hKS (w t) z h ι
    have h2' := h2.trans (mul_le_mul_of_nonneg_right (le_abs_self KS) hY)
    set x := iteratedFDeriv ℝ n (w t) z (fun l => b (ι l))
    set y := iteratedFDeriv ℝ n (fun y => k + Real.exp (-2 * w t y) * (lapOp b P Γ (w t) y - κ y))
        z (fun l => b (ι l)) - Real.exp (-2 * w t z) * ∑ i, ∑ j, P i j z *
          dd (dd (fun y => iteratedFDeriv ℝ n (w t) y (fun l => b (ι l))) (b j)) (b i) z
    calc 2 * x * y ≤ 2 * (|x| * |y|) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            ((le_abs_self _).trans (abs_mul x y).le) zero_le_two
      _ ≤ 2 * ((‖iteratedFDeriv ℝ n (w t) z‖ * intMb b ^ n) * (|KS| * intY n (w t) z)) := by
          gcongr
      _ = 2 * (‖iteratedFDeriv ℝ n (w t) z‖ * intMb b ^ n) * (|KS| * intY n (w t) z) := by ring
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun ι _ => hterm ι
  have hcard : ∑ _ι : Fin n → Fin 2,
      2 * (‖iteratedFDeriv ℝ n (w t) z‖ * intMb b ^ n) * (|KS| * intY n (w t) z) =
      2 ^ n * (2 * intMb b ^ n * |KS|) * ‖iteratedFDeriv ℝ n (w t) z‖ * intY n (w t) z := by
    simp [Finset.card_univ]; ring
  have hgrad := int_grad_lower (b := b) hell (iteratedFDeriv ℝ (n + 1) (w t) z)
  have hgrad' : 2 * Real.exp (-2 * w t z) * (lam * intCS b (iteratedFDeriv ℝ (n + 1) (w t) z)) ≤
      2 * Real.exp (-2 * w t z) * ∑ ι : Fin n → Fin 2, ∑ i, ∑ j, P i j z *
        iteratedFDeriv ℝ (n + 1) (w t) z (Fin.cons (b i) (fun l => b (ι l))) *
        iteratedFDeriv ℝ (n + 1) (w t) z (Fin.cons (b j) (fun l => b (ι l))) :=
    mul_le_mul_of_nonneg_left hgrad (by positivity)
  rw [hcard] at hsum
  linarith

/-- The hypotheses of the cutoff maximum principle for `A = |Dᵐw|²`, `B = |Dᵐ⁻¹w|²`,
`N = |Dᵐ⁺¹w|²` (with the principal part written out). -/
theorem int_cutoff_data (hc : CoeffHyp b P Γ Ω) (hκ : ContDiffOn ℝ ∞ κ Ω) {k a t₀ T : ℝ}
    (hat₀ : a < t₀) {w : ℝ → E → ℝ} (hw : ChartSol b P Γ κ k Ω a T w)
    {z₀ : E} {R₁ : ℝ} (hball : Metric.closedBall z₀ R₁ ⊆ Ω) {C₀ Λ K₀ : ℝ}
    (h0 : ∀ t ∈ Ico t₀ T, ∀ z ∈ Metric.closedBall z₀ R₁, |w t z| ≤ C₀)
    (hΛ : ∀ t ∈ Ico t₀ T, ∀ z ∈ Metric.closedBall z₀ R₁, |lapOp b P Γ (w t) z| ≤ Λ)
    (m : ℕ) (hm : 2 ≤ m)
    (hlow : ∀ i < m, ∀ t ∈ Ico t₀ T, ∀ z ∈ Metric.closedBall z₀ R₁,
      ‖iteratedFDeriv ℝ i (w t) z‖ ≤ K₀) :
    ∃ C c : ℝ, 0 < c ∧
      (∀ t ∈ Ioo t₀ T, ∀ z ∈ Metric.ball z₀ R₁, ∃ d : ℝ,
        HasDerivAt (fun s => intCS b (iteratedFDeriv ℝ m (w s) z)) d t ∧
        d - Real.exp (-2 * w t z) * (∑ i, ∑ j, P i j z *
          dd (dd (fun y => intCS b (iteratedFDeriv ℝ m (w t) y)) (b j)) (b i) z) ≤
        C * (1 + intCS b (iteratedFDeriv ℝ m (w t) z)) -
          c * intCS b (iteratedFDeriv ℝ (m + 1) (w t) z)) ∧
      (∀ t ∈ Ioo t₀ T, ∀ z ∈ Metric.ball z₀ R₁, ∃ d : ℝ,
        HasDerivAt (fun s => intCS b (iteratedFDeriv ℝ (m - 1) (w s) z)) d t ∧
        d - Real.exp (-2 * w t z) * (∑ i, ∑ j, P i j z *
          dd (dd (fun y => intCS b (iteratedFDeriv ℝ (m - 1) (w t) y)) (b j)) (b i) z) ≤
        C - c * intCS b (iteratedFDeriv ℝ m (w t) z)) ∧
      (∀ t ∈ Ioo t₀ T, ∀ z ∈ Metric.ball z₀ R₁,
        ‖fderiv ℝ (fun y => intCS b (iteratedFDeriv ℝ m (w t) y)) z‖ ^ 2 ≤
          C * intCS b (iteratedFDeriv ℝ m (w t) z) *
            intCS b (iteratedFDeriv ℝ (m + 1) (w t) z)) ∧
      (∀ t ∈ Ico t₀ T, ∀ z ∈ Metric.closedBall z₀ R₁,
        intCS b (iteratedFDeriv ℝ (m - 1) (w t) z) ≤ C) := by
  have hΩ := hc.isOpen
  have hKc : IsCompact (Metric.closedBall z₀ R₁) := isCompact_closedBall z₀ R₁
  obtain ⟨K₁, hK₁⟩ := int_coeff_bounds hc hκ hKc hball m
  obtain ⟨lam, hlam, hell⟩ := int_ellipticity hc hKc hball
  obtain ⟨KA, hKA0, hKA⟩ := int_evol_ineq hc hκ hw m (by omega) C₀ K₀ K₁ Λ
  obtain ⟨KB, hKB0, hKB⟩ := int_evol_ineq hc hκ hw (m - 1) (by omega) C₀ K₀ K₁ Λ
  have hm1 : m - 1 + 1 = m := by omega
  have hMb := intMb_nonneg b
  have hCb := intCb_nonneg b
  set F₀ := Real.exp (-2 * C₀) with hF₀def
  have hF₀ : 0 < F₀ := Real.exp_pos _
  set ε := F₀ * lam with hεdef
  have hε : 0 < ε := mul_pos hF₀ hlam
  set c₁ := intCb b ^ (2 * m) * 2 ^ m + intCb b ^ (2 * (m + 1)) * 2 ^ (m + 1) with hc₁def
  have hc₁ : 0 ≤ c₁ := by positivity
  set C₁ := KA + 2 * KA * c₁ + KA ^ 2 * c₁ * (c₁ + 1) / (4 * ε) with hC₁def
  set κ₂ := KB * K₀ with hκ₂def
  set C₂ := κ₂ * (1 + K₀) + κ₂ ^ 2 * (c₁ + 1) / (4 * ε) with hC₂def
  set C₃ := (2 ^ m * (2 * intMb b ^ m * intMb b ^ m)) ^ 2 * c₁ ^ 2 with hC₃def
  set C₄ := 2 ^ (m - 1) * (K₀ * intMb b ^ (m - 1)) ^ 2 with hC₄def
  set C := max (max C₁ C₂) (max C₃ C₄) with hCdef
  have hC1 : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC2 : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC3 : C₃ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC4 : C₄ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  -- pointwise facts
  have hpt : ∀ n ≤ m, ∀ t ∈ Ioo t₀ T, ∀ z ∈ Metric.closedBall z₀ R₁,
      IntPt b P Γ κ Ω n C₀ K₀ K₁ Λ (w t) z := by
    intro n hn t ht z hz
    have htc : t ∈ Ico t₀ T := ⟨ht.1.le, ht.2⟩
    exact ⟨int_slice_smooth hw.1 ⟨hat₀.trans ht.1, ht.2⟩, hball hz, h0 t htc z hz,
      fun i hi => hlow i (by omega) t htc z hz, hΛ t htc z hz,
      fun j hj i i' => (hK₁ z hz).1 j (by omega) i i',
      fun j hj i i' l => (hK₁ z hz).2.1 j (by omega) i i' l,
      fun j hj => (hK₁ z hz).2.2 j (by omega)⟩
  have hFlow : ∀ t ∈ Ioo t₀ T, ∀ z ∈ Metric.closedBall z₀ R₁, F₀ ≤ Real.exp (-2 * w t z) := by
    intro t ht z hz
    apply Real.exp_le_exp.mpr
    have := (abs_le.mp (h0 t ⟨ht.1.le, ht.2⟩ z hz)).2
    linarith
  have hcA : intCb b ^ (2 * m) * 2 ^ m ≤ c₁ := by
    have : (0:ℝ) ≤ intCb b ^ (2 * (m + 1)) * 2 ^ (m + 1) := by positivity
    rw [hc₁def]; linarith
  have hcN : intCb b ^ (2 * (m + 1)) * 2 ^ (m + 1) ≤ c₁ := by
    have : (0:ℝ) ≤ intCb b ^ (2 * m) * 2 ^ m := by positivity
    rw [hc₁def]; linarith
  have hsqA : ∀ Φ : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℝ,
      ‖Φ‖ ^ 2 ≤ c₁ * intCS b Φ := fun Φ =>
    (int_norm_sq_le_cs b Φ).trans (mul_le_mul_of_nonneg_right hcA (intCS_nonneg b Φ))
  have hsqN : ∀ Φ : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => E) ℝ,
      ‖Φ‖ ^ 2 ≤ c₁ * intCS b Φ := fun Φ =>
    (int_norm_sq_le_cs b Φ).trans (mul_le_mul_of_nonneg_right hcN (intCS_nonneg b Φ))
  refine ⟨C, ε, hε, ?_, ?_, ?_, ?_⟩
  · -- evolution of `A`
    intro t ht z hz
    have hzc : z ∈ Metric.closedBall z₀ R₁ := Metric.ball_subset_closedBall hz
    obtain ⟨d, hd, hdle⟩ := hKA t ⟨hat₀.trans ht.1, ht.2⟩ z (hball hzc) (hpt m le_rfl t ht z hzc)
      lam hlam.le (hell z hzc)
    refine ⟨d, hd, ?_⟩
    set A := intCS b (iteratedFDeriv ℝ m (w t) z) with hA
    set N := intCS b (iteratedFDeriv ℝ (m + 1) (w t) z) with hN
    have hA0 : 0 ≤ A := intCS_nonneg b _
    have hN0 : 0 ≤ N := intCS_nonneg b _
    have ha2 := hsqA (iteratedFDeriv ℝ m (w t) z)
    have hn2 := hsqN (iteratedFDeriv ℝ (m + 1) (w t) z)
    have habs : KA * ‖iteratedFDeriv ℝ m (w t) z‖ *
        (1 + ‖iteratedFDeriv ℝ m (w t) z‖ + ‖iteratedFDeriv ℝ (m + 1) (w t) z‖) ≤
        C₁ * (1 + A) + ε * N :=
      int_absorb1 (κ₁ := KA) (a := ‖iteratedFDeriv ℝ m (w t) z‖)
        (n' := ‖iteratedFDeriv ℝ (m + 1) (w t) z‖) hKA0 hc₁ hε hA0 hN0 ha2 hn2
    have hF := hFlow t ht z hzc
    have hgood : 2 * F₀ * lam * N ≤ 2 * Real.exp (-2 * w t z) * lam * N := by
      have h1 := mul_le_mul_of_nonneg_right hF (mul_nonneg hlam.le hN0)
      have e1 : 2 * F₀ * lam * N = 2 * (F₀ * (lam * N)) := by ring
      have e2 : 2 * Real.exp (-2 * w t z) * lam * N = 2 * (Real.exp (-2 * w t z) * (lam * N)) := by
        ring
      rw [e1, e2]
      linarith
    have hYdef : intY m (w t) z = 1 + ‖iteratedFDeriv ℝ m (w t) z‖ +
        ‖iteratedFDeriv ℝ (m + 1) (w t) z‖ := rfl
    rw [hYdef] at hdle
    have hCA : C₁ * (1 + A) ≤ C * (1 + A) := mul_le_mul_of_nonneg_right hC1 (by linarith)
    have hεN : ε * N = F₀ * lam * N := by rw [hεdef]
    have e3 : 2 * F₀ * lam * N = 2 * (F₀ * lam * N) := by ring
    linarith
  · -- evolution of `B`
    intro t ht z hz
    have hzc : z ∈ Metric.closedBall z₀ R₁ := Metric.ball_subset_closedBall hz
    obtain ⟨d, hd, hdle⟩ := hKB t ⟨hat₀.trans ht.1, ht.2⟩ z (hball hzc)
      (hpt (m - 1) (by omega) t ht z hzc) lam hlam.le (hell z hzc)
    refine ⟨d, hd, ?_⟩
    rw [hm1] at hdle
    set A := intCS b (iteratedFDeriv ℝ m (w t) z) with hA
    have hA0 : 0 ≤ A := intCS_nonneg b _
    have ha2 := hsqA (iteratedFDeriv ℝ m (w t) z)
    have hb0 : ‖iteratedFDeriv ℝ (m - 1) (w t) z‖ ≤ K₀ :=
      hlow (m - 1) (by omega) t ⟨ht.1.le, ht.2⟩ z hzc
    have hb00 : 0 ≤ ‖iteratedFDeriv ℝ (m - 1) (w t) z‖ := norm_nonneg _
    have hK00 : 0 ≤ K₀ := hb00.trans hb0
    have hYdef : intY (m - 1) (w t) z = 1 + ‖iteratedFDeriv ℝ (m - 1) (w t) z‖ +
        ‖iteratedFDeriv ℝ (m - 1 + 1) (w t) z‖ := rfl
    rw [hYdef, hm1] at hdle
    have hmono : KB * ‖iteratedFDeriv ℝ (m - 1) (w t) z‖ *
        (1 + ‖iteratedFDeriv ℝ (m - 1) (w t) z‖ + ‖iteratedFDeriv ℝ m (w t) z‖) ≤
        κ₂ * (1 + K₀ + ‖iteratedFDeriv ℝ m (w t) z‖) := by
      rw [hκ₂def]
      have h1 : KB * ‖iteratedFDeriv ℝ (m - 1) (w t) z‖ ≤ KB * K₀ :=
        mul_le_mul_of_nonneg_left hb0 hKB0
      have h2 : 1 + ‖iteratedFDeriv ℝ (m - 1) (w t) z‖ + ‖iteratedFDeriv ℝ m (w t) z‖ ≤
          1 + K₀ + ‖iteratedFDeriv ℝ m (w t) z‖ := by linarith
      exact mul_le_mul h1 h2 (by positivity) (mul_nonneg hKB0 hK00)
    have habs : κ₂ * (1 + K₀ + ‖iteratedFDeriv ℝ m (w t) z‖) ≤ C₂ + ε * A :=
      int_absorb2 (κ₂ := κ₂) (K₀ := K₀) (a := ‖iteratedFDeriv ℝ m (w t) z‖) hc₁ hε hA0 ha2
    have hF := hFlow t ht z hzc
    have hgood : 2 * F₀ * lam * A ≤ 2 * Real.exp (-2 * w t z) * lam * A := by
      have h1 := mul_le_mul_of_nonneg_right hF (mul_nonneg hlam.le hA0)
      have e1 : 2 * F₀ * lam * A = 2 * (F₀ * (lam * A)) := by ring
      have e2 : 2 * Real.exp (-2 * w t z) * lam * A = 2 * (Real.exp (-2 * w t z) * (lam * A)) := by
        ring
      rw [e1, e2]
      linarith
    have hεA : ε * A = F₀ * lam * A := by rw [hεdef]
    have e3 : 2 * F₀ * lam * A = 2 * (F₀ * lam * A) := by ring
    linarith
  · -- gradient bound
    intro t ht z hz
    have hzc : z ∈ Metric.closedBall z₀ R₁ := Metric.ball_subset_closedBall hz
    have hsm := int_slice_smooth hw.1 ⟨hat₀.trans ht.1, ht.2⟩
    have hgr := int_norm_fderiv_cs (b := b) hΩ hsm (hball hzc) m
    set A := intCS b (iteratedFDeriv ℝ m (w t) z) with hA
    set N := intCS b (iteratedFDeriv ℝ (m + 1) (w t) z) with hN
    have hA0 : 0 ≤ A := intCS_nonneg b _
    have hN0 : 0 ≤ N := intCS_nonneg b _
    have ha2 := hsqA (iteratedFDeriv ℝ m (w t) z)
    have hn2 := hsqN (iteratedFDeriv ℝ (m + 1) (w t) z)
    set x := ‖iteratedFDeriv ℝ m (w t) z‖
    set y := ‖iteratedFDeriv ℝ (m + 1) (w t) z‖
    have hx : 0 ≤ x := norm_nonneg _
    have hy : 0 ≤ y := norm_nonneg _
    have hfd : 0 ≤ ‖fderiv ℝ (fun y => intCS b (iteratedFDeriv ℝ m (w t) y)) z‖ := norm_nonneg _
    have h1 : ‖fderiv ℝ (fun y => intCS b (iteratedFDeriv ℝ m (w t) y)) z‖ ≤
        (2 ^ m * (2 * intMb b ^ m * intMb b ^ m)) * (x * y) := by
      refine hgr.trans (le_of_eq ?_); ring
    have hK : 0 ≤ 2 ^ m * (2 * intMb b ^ m * intMb b ^ m) := by positivity
    have h2 : ‖fderiv ℝ (fun y => intCS b (iteratedFDeriv ℝ m (w t) y)) z‖ ^ 2 ≤
        (2 ^ m * (2 * intMb b ^ m * intMb b ^ m)) ^ 2 * (x ^ 2 * y ^ 2) := by
      have := pow_le_pow_left₀ hfd h1 2
      rw [mul_pow, mul_pow] at this
      linarith [this]
    have h3 : x ^ 2 * y ^ 2 ≤ (c₁ * A) * (c₁ * N) :=
      mul_le_mul ha2 hn2 (sq_nonneg _) (mul_nonneg hc₁ hA0)
    have h4 : C₃ * A * N ≤ C * A * N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC3 hA0) hN0
    have h5 : (2 ^ m * (2 * intMb b ^ m * intMb b ^ m)) ^ 2 * (x ^ 2 * y ^ 2) ≤ C₃ * A * N := by
      have h6 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (2 ^ m * (2 * intMb b ^ m * intMb b ^ m)))
      refine h6.trans (le_of_eq ?_)
      rw [hC₃def]; ring
    linarith
  · -- boundedness of `B`
    intro t ht z hz
    have h1 := int_cs_le b (iteratedFDeriv ℝ (m - 1) (w t) z)
    have hb0 : ‖iteratedFDeriv ℝ (m - 1) (w t) z‖ ≤ K₀ := hlow (m - 1) (by omega) t ht z hz
    have hb00 : 0 ≤ ‖iteratedFDeriv ℝ (m - 1) (w t) z‖ := norm_nonneg _
    have h2 : (‖iteratedFDeriv ℝ (m - 1) (w t) z‖ * intMb b ^ (m - 1)) ^ 2 ≤
        (K₀ * intMb b ^ (m - 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hb0 (by positivity)) 2
    have h3 : 2 ^ (m - 1) * (‖iteratedFDeriv ℝ (m - 1) (w t) z‖ * intMb b ^ (m - 1)) ^ 2 ≤ C₄ :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith

end Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation
