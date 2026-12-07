import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskLengthModel

open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

noncomputable def quadraticLengthDerivativeDensity
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (u : M → ℝ) (F : ℝ × ℝ → M) (X : ℝ × ℝ → ℝ × ℝ) (θ : ℝ) : ℝ :=
  let p := (Real.cos θ, Real.sin θ)
  let T := (-Real.sin θ, Real.cos θ)
  let G := diskMetricForm g F
  let l := Real.sqrt (G p T T)
  Real.exp (u (F p)) * fderiv ℝ (u ∘ F) p (X p) * l +
    Real.exp (u (F p)) *
      ((fderiv ℝ G p (X p)) T T + 2 * G p (fderiv ℝ X p T) T) / (2 * l)

theorem hasDerivAt_quadraticBoundaryDensity_zero
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F)
    {u : M → ℝ} (hu : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ u)
    {X Y : ℝ × ℝ → ℝ × ℝ} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) (θ : ℝ) :
    HasDerivAt (fun r => quadraticBoundaryDensity g u F X Y (r, θ))
      (quadraticLengthDerivativeDensity g u F X θ) 0 := by
  let p := (Real.cos θ, Real.sin θ)
  let T := (-Real.sin θ, Real.cos θ)
  let G := diskMetricForm g F
  have hD2 : IsOpen {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 2} :=
    isOpen_lt (by fun_prop) continuous_const
  have hp : p ∈ {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 2} := by
    dsimp [p]
    nlinarith [Real.cos_sq_add_sin_sq θ]
  have hG : DifferentiableAt ℝ G p :=
    ((contDiffOn_diskMetricForm g hg hF).contDiffAt (hD2.mem_nhds hp)).differentiableAt (by simp)
  have huF : DifferentiableAt ℝ (u ∘ F) p :=
    ((hu.comp_contMDiffOn hF.1).contDiffOn.contDiffAt (hD2.mem_nhds hp)).differentiableAt (by simp)
  have hX' := (hX.differentiable (by simp)).differentiableAt (x := p)
  have hY' := (hY.differentiable (by simp)).differentiableAt (x := p)
  have hGr := hasDerivAt_quadratic_speed_sq T hG hX' hY'
    (fun a b => planarMetricForm_symm _ _ _ a b)
  have hG0 : G (quadraticPerturbation X Y 0 p)
      (fderiv ℝ (quadraticPerturbation X Y 0) p T)
      (fderiv ℝ (quadraticPerturbation X Y 0) p T) = G p T T := by
    simp [fderiv_quadraticPerturbation hX' hY', quadraticPerturbation]
  have hGpos : 0 < G p T T := by
    rw [diskMetricForm_apply]
    exact Real.sqrt_pos.mp (disk_boundary_density_pos g hF θ)
  have hur := huF.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (hasDerivAt_quadraticPerturbation_zero X Y p) (by simp [quadraticPerturbation])
  have hsqrt := hGr.sqrt (by rw [hG0]; exact hGpos.ne')
  have h := hur.exp.mul hsqrt
  convert h using 1
  · rfl
  · rw [hG0]
    dsimp only [quadraticLengthDerivativeDensity, Function.comp_apply]
    simp only [quadraticPerturbation, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div,
      zero_smul, add_zero]
    ring

/-- First derivative of the frozen boundary length for every smooth
quadratic parameter variation. The acceleration does not enter this first jet. -/
theorem hasDerivAt_diskLength_quadraticPerturbation
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F)
    {u : M → ℝ} (hu : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ u)
    {X Y : ℝ × ℝ → ℝ × ℝ} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) :
    HasDerivAt (fun r => diskLength g u (F ∘ quadraticPerturbation X Y r))
      (∫ θ in (0 : ℝ)..(2 * Real.pi), quadraticLengthDerivativeDensity g u F X θ) 0 := by
  obtain ⟨U, hU, hKU, hf, he⟩ := exists_quadraticBoundaryDensity_neighborhood g hg hF hu hX hY
  have hd := hasDerivAt_intervalIntegral_of_joint_neighborhood
    (show (0 : ℝ) ≤ 2 * Real.pi by positivity) hU hf hKU
    (fun θ _ => hasDerivAt_quadraticBoundaryDensity_zero g hg hF hu hX hY θ)
  exact hd.congr_of_eventuallyEq he

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
