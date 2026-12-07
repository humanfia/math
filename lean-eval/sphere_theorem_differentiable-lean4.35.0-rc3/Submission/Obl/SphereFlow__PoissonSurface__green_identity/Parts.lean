import Submission.Obl.SphereFlow__PoissonSurface__green_identity.Analysis

/-!
# Integration by parts against a divergence on `E`

* `integral_fderiv_eq_zero`: `∫ Dg(v) = 0` for `g` of class `C¹` with compact support;
* `integral_divE_eq_zero`: `∫ div G = 0` for `G` of class `C¹` with compact support;
* `integral_mul_divE`: `∫ ψ div F = -∫ Dψ(F)` for `ψ` of class `C¹` with compact support in an
  open set `U` on which `F` is of class `C¹`.
-/

open Set Filter ContinuousLinearMap Module MeasureTheory
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__PoissonSurface__green_identity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- A function continuous on an open set `U` and vanishing outside a closed subset of `U` is
continuous. -/
theorem continuous_of_continuousOn_of_vanish {F : Type*} [TopologicalSpace F] [Zero F]
    {f : E → F} {U K : Set E} (hU : IsOpen U) (hf : ContinuousOn f U) (hK : IsClosed K)
    (hKU : K ⊆ U) (h0 : ∀ x ∉ K, f x = 0) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · exact hf.continuousAt (hU.mem_nhds hx)
  · have hxK : x ∉ K := fun h => hx (hKU h)
    apply continuousAt_const.congr
    filter_upwards [hK.isOpen_compl.mem_nhds hxK] with z hz
    exact (h0 z hz).symm

/-- A function of class `C^n` on an open set `U` and vanishing outside a closed subset of `U`
is of class `C^n`. -/
theorem contDiff_of_contDiffOn_of_vanish {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {f : E → F} {U K : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ n f U)
    (hK : IsClosed K) (hKU : K ⊆ U) (h0 : ∀ x ∉ K, f x = 0) : ContDiff ℝ n f := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hf.contDiffAt (hU.mem_nhds hx)
  · have hxK : x ∉ K := fun h => hx (hKU h)
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [hK.isOpen_compl.mem_nhds hxK] with z hz
    exact h0 z hz

omit [FiniteDimensional ℝ E] in
theorem integral_fderiv_eq_zero [FiniteDimensional ℝ E] {g : E → ℝ} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (v : E) : ∫ x, fderiv ℝ g x v ∂μ = 0 := by
  have hd : Differentiable ℝ g := hg.differentiable (by simp)
  have hcont : Continuous (fun x => fderiv ℝ g x v) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsupp : HasCompactSupport (fun x => fderiv ℝ g x v) :=
    hgc.fderiv_apply (𝕜 := ℝ) v
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (f := fun _ => (1 : ℝ))
    (g := g) (v := v) (by simp) (by simpa using hcont.integrable_of_hasCompactSupport hsupp)
    (by simpa using hg.continuous.integrable_of_hasCompactSupport hgc)
    (fun x _ => differentiableAt_const _) (fun x _ => hd x)
  simpa using h

theorem integral_divE_eq_zero {ι : Type*} [Fintype ι] (e : Basis ι ℝ E) {G : E → E}
    (hG : ContDiff ℝ 1 G) (hGc : HasCompactSupport G) : ∫ x, divE e G x ∂μ = 0 := by
  have hk : ∀ k, (fun x => e.coord k (fderiv ℝ G x (e k))) =
      fun x => fderiv ℝ (fun z => (LinearMap.toContinuousLinearMap (e.coord k)) (G z)) x (e k) := by
    intro k
    funext x
    have h := ((LinearMap.toContinuousLinearMap (e.coord k)).hasFDerivAt.comp x
      (hG.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [show (fun z => (LinearMap.toContinuousLinearMap (e.coord k)) (G z)) =
      (LinearMap.toContinuousLinearMap (e.coord k)) ∘ G from rfl, h]
    rfl
  have hci : ∀ k, ContDiff ℝ 1 (fun z => (LinearMap.toContinuousLinearMap (e.coord k)) (G z)) :=
    fun k => (LinearMap.toContinuousLinearMap (e.coord k)).contDiff.comp hG
  have hcc : ∀ k, HasCompactSupport (fun z => (LinearMap.toContinuousLinearMap (e.coord k)) (G z)) :=
    fun k => hGc.comp_left (map_zero _)
  unfold divE
  rw [integral_finset_sum]
  · apply Finset.sum_eq_zero
    intro k _
    rw [hk k]
    exact integral_fderiv_eq_zero μ (hci k) (hcc k) (e k)
  · intro k _
    rw [hk k]
    exact (((hci k).continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hcc k).fderiv_apply (𝕜 := ℝ) (e k))

/-- Integration by parts against a divergence. -/
theorem integral_mul_divE {ι : Type*} [Fintype ι] (e : Basis ι ℝ E) {U : Set E} (hU : IsOpen U)
    {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    {F : E → E} (hF : ContDiffOn ℝ 1 F U) :
    ∫ x, ψ x * divE e F x ∂μ = - ∫ x, fderiv ℝ ψ x (F x) ∂μ := by
  have hK : IsClosed (tsupport ψ) := isClosed_tsupport ψ
  have hψ0 : ∀ x ∉ tsupport ψ, ψ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hψev : ∀ x ∉ tsupport ψ, ψ =ᶠ[𝓝 x] fun _ => 0 := by
    intro x hx
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with z hz
    exact hψ0 z hz
  have hDψ0 : ∀ x ∉ tsupport ψ, fderiv ℝ ψ x = 0 := by
    intro x hx
    rw [(hψev x hx).fderiv_eq]
    simp
  set G : E → E := fun x => ψ x • F x with hG_def
  have hG0 : ∀ x ∉ tsupport ψ, G x = 0 := by
    intro x hx; simp [G, hψ0 x hx]
  have hGd : ContDiff ℝ 1 G :=
    contDiff_of_contDiffOn_of_vanish hU (hψ.contDiffOn.smul hF) hK hψU hG0
  have hGc : HasCompactSupport G := hψc.smul_right
  have hFd : ContinuousOn (fderiv ℝ F) U := hF.continuousOn_fderiv_of_isOpen hU (by simp)
  have hdivF : ContinuousOn (divE e F) U := by
    unfold divE
    apply continuousOn_finset_sum
    intro k _
    exact (LinearMap.continuous_of_finiteDimensional (e.coord k)).comp_continuousOn
      (hFd.clm_apply continuousOn_const)
  have hpt : ∀ x, divE e G x = ψ x * divE e F x + fderiv ℝ ψ x (F x) := by
    intro x
    by_cases hx : x ∈ tsupport ψ
    · have hxU : x ∈ U := hψU hx
      have hFx : DifferentiableAt ℝ F x :=
        (hF.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
      have hψx : DifferentiableAt ℝ ψ x := hψ.differentiable (by simp) x
      have hfd : fderiv ℝ G x = ψ x • fderiv ℝ F x + (fderiv ℝ ψ x).smulRight (F x) :=
        (hψx.hasFDerivAt.smul hFx.hasFDerivAt).fderiv
      unfold divE
      rw [hfd]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_eq_mul,
        Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      conv_rhs => rw [← e.sum_repr (F x)]
      simp only [map_sum, map_smul, smul_eq_mul, Basis.coord_apply]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    · have hG' : fderiv ℝ G x = 0 := by
        have : G =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [hK.isOpen_compl.mem_nhds hx] with z hz
          exact hG0 z hz
        rw [this.fderiv_eq]
        simp
      unfold divE
      rw [hG', hψ0 x hx, hDψ0 x hx]
      simp
  have hint1 : Integrable (fun x => ψ x * divE e F x) μ := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact continuous_of_continuousOn_of_vanish hU (hψ.continuous.continuousOn.mul hdivF) hK hψU
        (fun x hx => by simp [hψ0 x hx])
    · exact hψc.mul_right
  have hint2 : Integrable (fun x => fderiv ℝ ψ x (F x)) μ := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact continuous_of_continuousOn_of_vanish hU
        ((hψ.continuous_fderiv (by simp)).continuousOn.clm_apply hF.continuousOn) hK hψU
        (fun x hx => by simp [hDψ0 x hx])
    · apply HasCompactSupport.intro hψc.isCompact
      intro x hx
      simp [hDψ0 x hx]
  have h := integral_divE_eq_zero μ e hGd hGc
  simp only [hpt] at h
  rw [integral_add hint1 hint2] at h
  linarith

end Submission.Obl.SphereFlow__PoissonSurface__green_identity
