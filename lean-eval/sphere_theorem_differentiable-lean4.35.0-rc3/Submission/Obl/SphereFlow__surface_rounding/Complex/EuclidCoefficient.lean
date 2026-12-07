import Submission.Obl.constant_curvature_sphere.SphericalCoefficient

/-!
# The Euclidean linear system of a flat metric

For a metric `G` and Christoffel coefficients `Γ` on an open set of a model space, the linear
system `D(a, v) = (G(·, v), -Γ(·, v))` describes the pairs of a function and a vector field with
`da = g(·, V)` and `∇V = 0`. It is integrable exactly when the curvature of `Γ` vanishes, in
which case the local linear Frobenius theorem of the accepted o002 supplies a fundamental matrix.
This is the flat analogue of `SphericalCoefficient` (o002).
-/

open Set Filter ContinuousLinearMap
open scoped ContDiff Manifold Topology

namespace Submission.Obl.SphereFlow__surface_rounding.Complex
namespace EuclidCoefficient

open Submission.Obl.constant_curvature_sphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The local linear system for a parallel section of the Euclidean connection. -/
noncomputable def coefficient (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (x : E) : E →L[ℝ] (ℝ × E) →L[ℝ] (ℝ × E) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h ↦ ((G x h).comp (snd ℝ ℝ E)).prod (-((Γ x h).comp (snd ℝ ℝ E)))
      map_add' := fun h k ↦ by
        apply ContinuousLinearMap.ext
        intro p
        apply Prod.ext <;> simp <;> abel
      map_smul' := fun a h ↦ by
        apply ContinuousLinearMap.ext
        intro p
        apply Prod.ext <;> simp }

theorem coefficient_apply (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (x h : E) (p : ℝ × E) :
    coefficient G Γ x h p = (G x h p.2, -Γ x h p.2) := rfl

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
    ((((hΓ.contDiffAt (hU.mem_nhds hx)).clm_apply (contDiffAt_const (c := h))).clm_apply
      contDiffAt_const).neg.contMDiffAt)

theorem fderiv_coefficient {G : E → E →L[ℝ] E →L[ℝ] ℝ}
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {U : Set E} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    {x : E} (hx : x ∈ U) (w h : E) (p : ℝ × E) :
    fderiv ℝ (coefficient G Γ) x w h p =
      (fderiv ℝ (fun y ↦ G y h p.2) x w, -fderiv ℝ (fun y ↦ Γ y h p.2) x w) := by
  have hA := ((contDiffOn_coefficient hU hG hΓ).contDiffAt (hU.mem_nhds hx)).differentiableAt
    (by simp)
  rw [← SphericalCoefficient.fderiv_clm2_apply hA]
  simp_rw [coefficient_apply]
  have hg := (((hG.contDiffAt (hU.mem_nhds hx)).clm_apply (contDiffAt_const (c := h))).clm_apply
    (contDiffAt_const (c := p.2))).differentiableAt (by simp)
  have hγ := (((hΓ.contDiffAt (hU.mem_nhds hx)).clm_apply (contDiffAt_const (c := h))).clm_apply
    (contDiffAt_const (c := p.2))).differentiableAt (by simp)
  have hd := hg.hasFDerivAt.prodMk hγ.hasFDerivAt.neg
  have he := congrArg (fun L : E →L[ℝ] ℝ × E ↦ L w) hd.fderiv
  simpa using he

/-- Torsion freeness, metric compatibility and vanishing curvature make the Euclidean system
flat. -/
theorem isFlatOn {G : E → E →L[ℝ] E →L[ℝ] ℝ}
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {U : Set E} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (hΓs : ∀ x ∈ U, ∀ h k, Γ x h k = Γ x k h)
    (hmet : ∀ x ∈ U, ∀ h k v,
      fderiv ℝ (fun y ↦ G y k v) x h = G x (Γ x h k) v + G x k (Γ x h v))
    (hcurv : ∀ x ∈ U, ∀ h k v,
      fderiv ℝ (fun y ↦ Γ y k v) x h - fderiv ℝ (fun y ↦ Γ y h v) x k +
        Γ x h (Γ x k v) - Γ x k (Γ x h v) = 0) :
    LinearFrobenius.IsFlatOn (coefficient G Γ) U := by
  intro x hx h k p
  rcases p with ⟨a, v⟩
  rw [fderiv_coefficient hU hG hΓ hx, fderiv_coefficient hU hG hΓ hx]
  simp only [coefficient_apply]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub, map_neg, hmet x hx, hΓs x hx h k]
    ring
  · have hr := hcurv x hx h k v
    simp only [Prod.snd_sub, map_neg, neg_neg]
    rw [← sub_eq_zero]
    calc _ = -(fderiv ℝ (fun y ↦ Γ y k v) x h - fderiv ℝ (fun y ↦ Γ y h v) x k +
          Γ x h (Γ x k v) - Γ x k (Γ x h v)) := by abel
      _ = 0 := by rw [hr, neg_zero]

end EuclidCoefficient
end Submission.Obl.SphereFlow__surface_rounding.Complex
