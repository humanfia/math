import Submission.Obl.SphereFlow__PoissonSurface__local_regularity.OperatorCoordinates

open Set MeasureTheory
open scoped Topology

namespace Submission.Obl.SphereFlow__PoissonSurface__local_regularity

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time

theorem compact_fderiv_of_constant_off_compact {f : R2 → ℝ} {K : Set R2}
    (hK : IsCompact K) {b : ℝ} (hf : ∀ x, x ∉ K → f x = b) :
    HasCompactSupport (fderiv ℝ f) := by
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro x hx
  by_contra hxK
  have heq : f =ᶠ[𝓝 x] (fun _ => b) := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
    exact hf y hy
  exact hx (by rw [heq.fderiv_eq]; simp)

theorem operatorMatrix_derivative_bound
    {A : R2 → (R2 →L[ℝ] ℝ) →L[ℝ] R2} (hA : ContDiff ℝ (⊤ : ℕ∞) A)
    {K : Set R2} (hK : IsCompact K) {B : (R2 →L[ℝ] ℝ) →L[ℝ] R2}
    (hconst : ∀ x, x ∉ K → A x = B) :
    ∃ L : ℝ, ∀ i j x, ‖fderiv ℝ (operatorMatrix A i j) x‖ ≤ L := by
  have hh (i j : Fin 2) : ∃ L : ℝ, 0 ≤ L ∧ ∀ x, ‖fderiv ℝ (operatorMatrix A i j) x‖ ≤ L := by
    apply compact_continuous_norm_bound ((operatorMatrix_smooth hA i j).continuous_fderiv (by simp))
    apply compact_fderiv_of_constant_off_compact hK (b := (B (EuclideanSpace.proj j)) i)
    intro x hx
    simp [operatorMatrix, hconst x hx]
  choose L hL0 hL using hh
  refine ⟨L 0 0 + L 0 1 + L 1 0 + L 1 1, fun i j x => (hL i j x).trans ?_⟩
  fin_cases i <;> fin_cases j <;> dsimp <;> linarith only [hL0 0 0, hL0 0 1, hL0 1 0, hL0 1 1]

/-- Near every point a positive smooth coefficient field agrees with a smooth
globally uniformly elliptic field that is constant outside a compact set. -/
theorem exists_global_operator_extension
    {U : Set R2} (hU : IsOpen U) {A : R2 → (R2 →L[ℝ] ℝ) →L[ℝ] R2}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A U)
    (hpos : ∀ y ∈ U, ∀ ℓ : R2 →L[ℝ] ℝ, ℓ ≠ 0 → 0 < ℓ (A y ℓ))
    {x : R2} (hx : x ∈ U) :
    ∃ V : Set R2, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∃ B : R2 → (R2 →L[ℝ] ℝ) →L[ℝ] R2, ContDiff ℝ (⊤ : ℕ∞) B ∧
        EqOn B A V ∧ ∃ c L : ℝ, 0 < c ∧
          (∀ y (ℓ : R2 →L[ℝ] ℝ), c * ‖ℓ‖^2 ≤ ℓ (B y ℓ)) ∧
          ∀ i j y, ‖fderiv ℝ (operatorMatrix B i j) y‖ ≤ L := by
  obtain ⟨r, c, hr, hc, hballU, hell⟩ := exists_uniformly_elliptic_closedBall hU hA.continuousOn hpos hx
  obtain ⟨χ, hχ, hχrange, V, hVo, hxV, hVball, hχV⟩ :=
    exists_test_one_near Metric.isOpen_ball (Metric.mem_ball_self hr)
  let B : R2 → (R2 →L[ℝ] ℝ) →L[ℝ] R2 := fun y => χ y • A y + (1-χ y) • A x
  have hχU : tsupport χ ⊆ U := (hχ.subset.trans Metric.ball_subset_closedBall).trans hballU
  obtain ⟨hB, hBell, hBeq⟩ := elliptic_cutoff_extension hU hA
    (hell x (Metric.mem_closedBall_self hr.le)) hχ.smooth hχU hχrange
    (fun y hy => hell y (Metric.ball_subset_closedBall (hχ.subset hy)))
  have hBc : ∀ y, y ∉ tsupport χ → B y = A x := by
    intro y hy
    ext ℓ i
    simp [B, image_eq_zero_of_notMem_tsupport hy, add_apply, smul_apply]
  obtain ⟨L, hL⟩ := operatorMatrix_derivative_bound hB hχ.compact hBc
  exact ⟨V, hVo, hxV, hVball.trans (Metric.ball_subset_closedBall.trans hballU),
    B, hB, fun y hy => hBeq y (hχV y hy), c, L, hc, hBell, hL⟩

/-- The local regularity theorem on the Euclidean plane with its standard
volume measure and only pointwise positivity of the original coefficients. -/
theorem local_regularity_R2
    {U : Set R2} (hU : IsOpen U) {A : R2 → (R2 →L[ℝ] ℝ) →L[ℝ] R2}
    {u F : R2 → ℝ} {G : R2 → R2 →L[ℝ] ℝ}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A U)
    (hpos : ∀ y ∈ U, ∀ ℓ : R2 →L[ℝ] ℝ, ℓ ≠ 0 → 0 < ℓ (A y ℓ))
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hu : ∀ K : Set R2, IsCompact K → K ⊆ U → MemLp u 2 (volume.restrict K))
    (hG : ∀ K : Set R2, IsCompact K → K ⊆ U → MemLp G 2 (volume.restrict K))
    (hgrad : HasWeakGradientOn volume U u G)
    (hdiv : HasWeakDivergenceOn volume U (fun y => A y (G y)) F) :
    ∃ w : R2 → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) w U ∧ u =ᵐ[volume.restrict U] w := by
  apply patch_smooth_representatives volume
  intro x hx
  obtain ⟨V, hVo, hxV, hVU, B, hB, hBeq, c, L, hc, hBell, hBD⟩ :=
    exists_global_operator_extension hU hA hpos hx
  have huV (K : Set R2) (hK : IsCompact K) (hKV : K ⊆ V) := hu K hK (hKV.trans hVU)
  have hGV (K : Set R2) (hK : IsCompact K) (hKV : K ⊆ V) := hG K hK (hKV.trans hVU)
  have hGscalar (j : Fin 2) (K : Set R2) (hK : IsCompact K) (hKV : K ⊆ V) :
      MemLp (fun y => G y (eb j)) 2 (volume.restrict K) :=
    (ContinuousLinearMap.apply ℝ ℝ (eb j)).comp_memLp' (hGV K hK hKV)
  have hgradV (j : Fin 2) : HasWeakPartialOn V u (fun y => G y (eb j)) j := by
    intro ψ hψ
    exact hgrad ψ hψ.smooth hψ.compact (hψ.subset.trans hVU) (eb j)
  have hdivV : HasWeakDivergenceOn volume V (fun y => B y (G y)) F := by
    intro ψ hψ hψc hψV
    calc
      (∫ y, fderiv ℝ ψ y (B y (G y))) = ∫ y, fderiv ℝ ψ y (A y (G y)) := by
        apply integral_congr_ae
        filter_upwards [] with y
        by_cases hy : y ∈ V
        · rw [hBeq hy]
        · have hnot : y ∉ tsupport ψ := fun hh => hy (hψV hh)
          simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) hnot]
      _ = -∫ y, F y * ψ y := hdiv ψ hψ hψc (hψV.trans hVU)
  obtain ⟨w, hw, hae⟩ := local_regularity_uniform_coefficients hVo (operatorMatrix_smooth hB)
    (show 0 < c/2 by positivity) (operatorMatrix_elliptic hc hBell) hBD
    huV hGscalar (hF.mono hVU) hgradV
    (hdivV.to_weakEllipticOn hB (locallyIntegrableOn_of_memLp_compacts hVo hGV))
  exact ⟨V, hVo, hxV, hVU, w, hw, hae⟩

end Submission.Obl.SphereFlow__PoissonSurface__local_regularity
