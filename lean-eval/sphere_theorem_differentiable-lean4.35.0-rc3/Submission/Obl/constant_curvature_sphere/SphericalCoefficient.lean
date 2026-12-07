import Submission.Obl.constant_curvature_sphere.LocalFrobenius
import Submission.Obl.constant_curvature_sphere.WeakMetric

open Set Filter ContinuousLinearMap
open scoped ContDiff Manifold Topology

namespace Submission.Obl.constant_curvature_sphere
namespace SphericalCoefficient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The local linear system for a parallel section of the spherical connection. -/
noncomputable def coefficient (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (x : E) : E →L[ℝ] (ℝ × E) →L[ℝ] (ℝ × E) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h ↦ ((G x h).comp (snd ℝ ℝ E)).prod
        (-((fst ℝ ℝ E).smulRight h) - (Γ x h).comp (snd ℝ ℝ E))
      map_add' := fun h k ↦ by
        apply ContinuousLinearMap.ext
        intro p
        apply Prod.ext <;> simp <;> module
      map_smul' := fun a h ↦ by
        apply ContinuousLinearMap.ext
        intro p
        apply Prod.ext <;> simp <;> module }

theorem coefficient_apply (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (x h : E) (p : ℝ × E) :
    coefficient G Γ x h p = (G x h p.2, -p.1 • h - Γ x h p.2) := by
  change (G x h p.2, -(p.1 • h) - Γ x h p.2) = _
  rw [neg_smul]

theorem contDiffOn_coefficient {G : E → E →L[ℝ] E →L[ℝ] ℝ}
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {U : Set E} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (hΓ : ContDiffOn ℝ ∞ Γ U) :
    ContDiffOn ℝ ∞ (coefficient G Γ) U := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  apply ContMDiffAt.contDiffAt
  apply contMDiffAt_clm_of_apply
  intro h
  apply contMDiffAt_clm_of_apply
  intro p
  simp_rw [coefficient_apply]
  exact (((hG.contDiffAt (hU.mem_nhds hx)).clm_apply (contDiffAt_const (c := h))).clm_apply
    contDiffAt_const).contMDiffAt.prodMk_space
    ((contDiffAt_const.sub (((hΓ.contDiffAt (hU.mem_nhds hx)).clm_apply (contDiffAt_const (c := h))).clm_apply contDiffAt_const)).contMDiffAt)

omit [FiniteDimensional ℝ E] in
/-- Differentiation commutes with evaluation of a continuous bilinear operator family. -/
theorem fderiv_clm2_apply {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : E → E →L[ℝ] V →L[ℝ] F} {x : E} (hA : DifferentiableAt ℝ A x)
    (w h : E) (v : V) :
    fderiv ℝ (fun y ↦ A y h v) x w = fderiv ℝ A x w h v := by
  have hd := (hA.hasFDerivAt.clm_apply (hasFDerivAt_const h x)).clm_apply (hasFDerivAt_const v x)
  have he := congrArg (fun L : E →L[ℝ] F ↦ L w) hd.fderiv
  simpa using he

theorem fderiv_coefficient {G : E → E →L[ℝ] E →L[ℝ] ℝ}
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {U : Set E} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    {x : E} (hx : x ∈ U) (w h : E) (p : ℝ × E) :
    fderiv ℝ (coefficient G Γ) x w h p =
      (fderiv ℝ (fun y ↦ G y h p.2) x w, -fderiv ℝ (fun y ↦ Γ y h p.2) x w) := by
  have hA := ((contDiffOn_coefficient hU hG hΓ).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  rw [← fderiv_clm2_apply hA]
  simp_rw [coefficient_apply]
  have hg := (((hG.contDiffAt (hU.mem_nhds hx)).clm_apply (contDiffAt_const (c := h))).clm_apply
    (contDiffAt_const (c := p.2))).differentiableAt (by simp)
  have hγ := (((hΓ.contDiffAt (hU.mem_nhds hx)).clm_apply (contDiffAt_const (c := h))).clm_apply
    (contDiffAt_const (c := p.2))).differentiableAt (by simp)
  have hd := hg.hasFDerivAt.prodMk ((hasFDerivAt_const (-p.1 • h) x).sub hγ.hasFDerivAt)
  have he := congrArg (fun L : E →L[ℝ] ℝ × E ↦ L w) hd.fderiv
  simpa using he

/-- Torsion freeness, metric compatibility and curvature one make the spherical system flat. -/
theorem isFlatOn {G : E → E →L[ℝ] E →L[ℝ] ℝ}
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {U : Set E} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (hGs : ∀ x ∈ U, ∀ h k, G x h k = G x k h)
    (hΓs : ∀ x ∈ U, ∀ h k, Γ x h k = Γ x k h)
    (hmet : ∀ x ∈ U, ∀ h k v,
      fderiv ℝ (fun y ↦ G y k v) x h = G x (Γ x h k) v + G x k (Γ x h v))
    (hcurv : ∀ x ∈ U, ∀ h k v,
      fderiv ℝ (fun y ↦ Γ y k v) x h - fderiv ℝ (fun y ↦ Γ y h v) x k +
        Γ x h (Γ x k v) - Γ x k (Γ x h v) = G x k v • h - G x h v • k) :
    LinearFrobenius.IsFlatOn (coefficient G Γ) U := by
  intro x hx h k p
  rcases p with ⟨a, v⟩
  rw [fderiv_coefficient hU hG hΓ hx, fderiv_coefficient hU hG hΓ hx]
  simp only [coefficient_apply, Prod.mk_sub_mk]
  apply Prod.ext
  · simp only [hmet x hx, map_sub, map_smul, hΓs x hx h k, hGs x hx h k]
    ring
  · simp only [map_sub, map_smul, hΓs x hx h k]
    have hr := hcurv x hx h k v
    calc
      _ = -(fderiv ℝ (fun y ↦ Γ y k v) x h - fderiv ℝ (fun y ↦ Γ y h v) x k) := by abel
      _ = -((G x k v • h - G x h v • k + Γ x k (Γ x h v)) - Γ x h (Γ x k v)) :=
        congrArg Neg.neg (eq_sub_of_add_eq (eq_add_of_sub_eq hr))
      _ = _ := by module

end SphericalCoefficient
end Submission.Obl.constant_curvature_sphere
