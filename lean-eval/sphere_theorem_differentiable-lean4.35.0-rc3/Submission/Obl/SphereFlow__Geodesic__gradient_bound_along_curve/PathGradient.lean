import Mathlib
import Submission.Obl.SphereFlow__metric_regularity

open Bundle Set MeasureTheory
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__gradient_bound_along_curve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The ordinary derivative of a scalar function along a differentiable manifold curve. -/
theorem hasDerivAt_comp_curve {q : M → ℝ} {γ : ℝ → M} {s : ℝ}
    (hq : MDifferentiableAt I 𝓘(ℝ) q (γ s))
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ s) :
    HasDerivAt (fun t ↦ q (γ t))
      (mvfderiv I q (γ s) (mfderiv 𝓘(ℝ) I γ s 1)) s := by
  have hd : DifferentiableAt ℝ (q ∘ γ) s :=
    mdifferentiableAt_iff_differentiableAt.mp (hq.comp s hγ)
  have hc := mvfderiv_comp_apply s hq hγ (1 : TangentSpace 𝓘(ℝ) s)
  rw [mvfderiv_eq_fderiv] at hc
  exact hd.hasFDerivAt.hasDerivAt.congr_deriv hc


/-- Homogeneity extends a bound on unit tangent vectors to all tangent vectors. -/
theorem gradient_bound_all_vectors
    (h : RiemannianMetric (TangentSpace I : M → Type _))
    {q : M → ℝ} {δ : ℝ}
    (hgrad : ∀ (x : M) (v : TangentSpace I x), h.inner x v v = 1 →
      |mvfderiv I q x v| ≤ δ) (x : M) (v : TangentSpace I x) :
    |mvfderiv I q x v| ≤ δ * Real.sqrt (h.inner x v v) := by
  by_cases hv : v = 0
  · subst v
    simp
  have hpos := h.pos x v hv
  have ha : 0 < Real.sqrt (h.inner x v v) := Real.sqrt_pos.mpr hpos
  have hsquare : (Real.sqrt (h.inner x v v)) ^ 2 = h.inner x v v :=
    Real.sq_sqrt hpos.le
  have hunit : h.inner x ((Real.sqrt (h.inner x v v))⁻¹ • v)
      ((Real.sqrt (h.inner x v v))⁻¹ • v) = 1 := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    field_simp [ha.ne']
    nlinarith [hsquare]
  have hh := hgrad x ((Real.sqrt (h.inner x v v))⁻¹ • v) hunit
  simp only [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_of_pos ha] at hh
  apply (div_le_iff₀ ha).mp
  simpa only [div_eq_inv_mul] using hh

/-- Integrating the gradient bound requires only continuity of the metric speed. -/
theorem gradient_bound_along_curve_of_continuous_speed
    (h : RiemannianMetric (TangentSpace I : M → Type _))
    {q : M → ℝ} (hq : ContMDiff I 𝓘(ℝ) ∞ q) {δ a b : ℝ} (hab : a ≤ b)
    (hgrad : ∀ (x : M) (v : TangentSpace I x), h.inner x v v = 1 →
      |mvfderiv I q x v| ≤ δ)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I 1 γ)
    (hspeed : Continuous (fun s ↦ Real.sqrt (h.inner (γ s)
      (mfderiv 𝓘(ℝ) I γ s 1) (mfderiv 𝓘(ℝ) I γ s 1)))) :
    |q (γ b) - q (γ a)| ≤ δ * ∫ s : ℝ in a..b, Real.sqrt (h.inner (γ s)
      (mfderiv 𝓘(ℝ) I γ s 1) (mfderiv 𝓘(ℝ) I γ s 1)) := by
  have hc : ContDiff ℝ 1 (q ∘ γ) :=
    contMDiff_iff_contDiff.mp ((hq.of_le (by simp)).comp hγ)
  have hd (s : ℝ) : deriv (q ∘ γ) s =
      mvfderiv I q (γ s) (mfderiv 𝓘(ℝ) I γ s 1) :=
    (hasDerivAt_comp_curve ((hq.mdifferentiable (by simp)) (γ s))
      ((hγ.mdifferentiable (by simp)) s)).deriv
  have hdc : Continuous (deriv (q ∘ γ)) := hc.continuous_deriv (by norm_num)
  have hFTC : (∫ s : ℝ in a..b, deriv (q ∘ γ) s) = q (γ b) - q (γ a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ ((hc.differentiable (by norm_num)) s).hasDerivAt)
      (hdc.intervalIntegrable a b)
  calc
    |q (γ b) - q (γ a)| = ‖∫ s : ℝ in a..b, deriv (q ∘ γ) s‖ := by rw [hFTC]; rfl
    _ ≤ ∫ s : ℝ in a..b, δ * Real.sqrt (h.inner (γ s)
        (mfderiv 𝓘(ℝ) I γ s 1) (mfderiv 𝓘(ℝ) I γ s 1)) := by
      apply intervalIntegral.norm_integral_le_of_norm_le hab
      · apply Filter.Eventually.of_forall
        intro s _
        rw [hd]
        exact gradient_bound_all_vectors h hgrad (γ s) _
      · exact (continuous_const.mul hspeed).intervalIntegrable a b
    _ = _ := intervalIntegral.integral_const_mul _ _

variable [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- Weak smoothness of the metric implies continuity of speed for every `C¹` curve. -/
theorem continuous_curve_speed
    (h : RiemannianMetric (TangentSpace I : M → Type _))
    (hh : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x ↦ TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x ↦ TotalSpace.mk' E x (Y x)) →
      ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ h.inner x (X x) (Y x)))
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I 1 γ) :
    Continuous (fun s ↦ Real.sqrt (h.inner (γ s)
      (mfderiv 𝓘(ℝ) I γ s 1) (mfderiv 𝓘(ℝ) I γ s 1))) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨h.inner, (Submission.SphereFlow.metric_regularity h hh).continuous, fun _ _ _ ↦ rfl⟩
  have hinput : Continuous (fun s : ℝ ↦ (⟨s, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hvelocity : Continuous (fun s ↦
      (⟨γ s, mfderiv 𝓘(ℝ) I γ s 1⟩ : TangentBundle I M)) :=
    (hγ.continuous_tangentMap le_rfl).comp hinput
  have hinner : Continuous (fun s ↦ h.inner (γ s)
      (mfderiv 𝓘(ℝ) I γ s 1) (mfderiv 𝓘(ℝ) I γ s 1)) :=
    hvelocity.inner_bundle hvelocity
  exact hinner.sqrt

/-- The unit-gradient estimate bounds scalar variation by metric path length. -/
theorem gradient_bound_along_curve
    (h : RiemannianMetric (TangentSpace I : M → Type _))
    (hh : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x ↦ TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x ↦ TotalSpace.mk' E x (Y x)) →
      ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ h.inner x (X x) (Y x)))
    {q : M → ℝ} (hq : ContMDiff I 𝓘(ℝ) ∞ q) {δ a b : ℝ} (hab : a ≤ b)
    (hgrad : ∀ (x : M) (v : TangentSpace I x), h.inner x v v = 1 →
      |mvfderiv I q x v| ≤ δ)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I 1 γ) :
    |q (γ b) - q (γ a)| ≤ δ * ∫ s : ℝ in a..b, Real.sqrt (h.inner (γ s)
      (mfderiv 𝓘(ℝ) I γ s 1) (mfderiv 𝓘(ℝ) I γ s 1)) :=
  gradient_bound_along_curve_of_continuous_speed h hq hab hgrad hγ
    (continuous_curve_speed h hh hγ)

end Submission.Obl.SphereFlow__Geodesic__gradient_bound_along_curve
