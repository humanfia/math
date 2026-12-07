import Submission.Obl.Root.LegendreInverse

open Set Filter
open scoped Topology ContDiff

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.SmoothProperInverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A proper smooth local diffeomorphism that is injective has a smooth global inverse.
This needs no uniform lower bound on its derivative. -/
theorem exists_homeomorph {F : E → E} (hF : ContDiff ℝ ∞ F)
    (hinj : Function.Injective F) (hproper : IsProperMap F)
    (hdinj : ∀ x, Function.Injective (fderiv ℝ F x)) :
    ∃ e : E ≃ₜ E, (∀ x, e x = F x) ∧ ContDiff ℝ ∞ e.symm := by
  let d (x : E) : E ≃L[ℝ] E :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ F x).toLinearMap (hdinj x)).toContinuousLinearEquiv
  have hd (x : E) : (d x : E →L[ℝ] E) = fderiv ℝ F x := rfl
  have hopen : IsOpenMap F := by
    apply isOpenMap_of_hasStrictFDerivAt_equiv (f' := d)
    intro x
    rw [hd]
    exact hF.contDiffAt.hasStrictFDerivAt (by simp)
  have hsurj : Function.Surjective F := by
    have hh : IsClopen (range F) := ⟨hproper.isClosed_range, hopen.isOpen_range⟩
    exact range_eq_univ.mp (hh.eq_univ (range_nonempty F))
  let e : E ≃ₜ E := (Equiv.ofBijective F ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen
    hF.continuous hopen
  refine ⟨e, fun x => rfl, ?_⟩
  rw [contDiff_iff_contDiffAt]
  intro y
  let x := e.symm y
  have he : F x = y := e.apply_symm_apply y
  have hf : ContDiffAt ℝ ∞ F x := hF.contDiffAt
  have hfd : HasFDerivAt F (d x : E →L[ℝ] E) x := by
    rw [hd]
    exact (hF.differentiable (by simp) x).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hs := hf.hasStrictFDerivAt' hfd hn
  have heq : e.symm =ᶠ[𝓝 (F x)] hf.localInverse hfd hn := by
    filter_upwards [hs.eventually_right_inverse] with z hz
    apply e.injective
    rw [e.apply_symm_apply]
    change z = F (hf.localInverse hfd hn z)
    exact hz.symm
  have hh := (hf.to_localInverse hfd hn).congr_of_eventuallyEq heq
  simpa only [he] using hh

/-- A quadratic lower envelope for a convex potential makes its continuous gradient proper. -/
theorem proper_gradient {φ : E → ℝ} (hφ : Differentiable ℝ φ)
    (hcφ : ConvexOn ℝ univ φ) (hgc : Continuous (gradient φ))
    {c D : ℝ} (hc : 0 < c) (hfloor : ∀ x, c * ‖x‖ ^ 2 ≤ φ x + D) :
    IsProperMap (gradient φ) := by
  apply isProperMap_iff_tendsto_cocompact.mpr
  refine ⟨hgc, ?_⟩
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded,
    Metric.cobounded_eq_cocompact]
  have hnorm : Tendsto (fun x : E => c * ‖x‖ - |D + φ 0|) (cocompact E) atTop :=
    by
      simpa only [sub_eq_add_neg] using
        tendsto_atTop_add_const_right (cocompact E) (-|D + φ 0|)
          (tendsto_norm_cocompact_atTop.const_mul_atTop hc)
  apply tendsto_atTop_mono' _ ?_ hnorm
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hx
  have ht := convex_gradient_tangent hcφ (hφ x) (0 : E)
  simp only [zero_sub, inner_neg_right] at ht
  have hi := real_inner_le_norm (gradient φ x) x
  have hf := hfloor x
  have hC := le_abs_self (D + φ 0)
  have hCr := mul_le_mul_of_nonneg_left hx (abs_nonneg (D + φ 0))
  have hr : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
  nlinarith

/-- Properness and pointwise derivative invertibility suffice for a smooth Legendre inverse. -/
theorem exists_legendre {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcφ : ConvexOn ℝ univ φ) {c D : ℝ} (hc : 0 < c)
    (hfloor : ∀ x, c * ‖x‖ ^ 2 ≤ φ x + D)
    (hinj : Function.Injective (gradient φ))
    (hdinj : ∀ x, Function.Injective (fderiv ℝ (gradient φ) x)) :
    ∃ (e : E ≃ₜ E) (ψ : E → ℝ),
      (∀ x, e x = gradient φ x) ∧ ContDiff ℝ ∞ e.symm ∧ ContDiff ℝ ∞ ψ ∧
      ConvexOn ℝ univ ψ ∧ (∀ y, gradient ψ y = e.symm y) := by
  have hgc := LegendreInverse.contDiff_gradient hφ
  obtain ⟨e, he, hg⟩ := exists_homeomorph hgc hinj
    (proper_gradient (hφ.differentiable (by simp)) hcφ hgc.continuous hc hfloor) hdinj
  refine ⟨e, LegendreInverse.potential φ e, he, hg,
    LegendreInverse.contDiff_potential hφ e hg,
    LegendreInverse.convex_potential (hφ.differentiable (by simp)) hcφ e (fun x => (he x).symm), ?_⟩
  exact LegendreInverse.gradient_potential (hφ.differentiable (by simp)) e
    (fun x => (he x).symm) (hg.differentiable (by simp))

end Submission.Obl.Root.SmoothProperInverse
