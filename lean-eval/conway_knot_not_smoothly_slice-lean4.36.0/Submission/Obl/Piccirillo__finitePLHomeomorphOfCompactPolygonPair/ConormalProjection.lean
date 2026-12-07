import Mathlib

open Set Function Filter Topology
open scoped RealInnerProductSpace

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

/-- Orthogonal projection onto the normal line of a nonzero scalar
differential. This depends only on its kernel. -/
def conormalProjection (L : E →L[ℝ] ℝ) : E →L[ℝ] E := L.kerᗮ.starProjection

omit [FiniteDimensional ℝ E] in
theorem conormal_span (L : E →L[ℝ] ℝ) :
    ℝ ∙ ((InnerProductSpace.toDual ℝ E).symm L) = L.kerᗮ := by
  have h : (ℝ ∙ ((InnerProductSpace.toDual ℝ E).symm L))ᗮ = L.ker := by
    ext w
    simp only [Submodule.mem_orthogonal_singleton_iff_inner_right,
      InnerProductSpace.toDual_symm_apply,LinearMap.mem_ker]
    rfl
  rw [←h,Submodule.orthogonal_orthogonal]

theorem conormalProjection_continuousAt {L : E →L[ℝ] ℝ} (nz : L ≠ 0) :
    ContinuousAt (conormalProjection (E := E)) L := by
  let g := (InnerProductSpace.toDual ℝ E).symm
  have formula (k : E →L[ℝ] ℝ) : conormalProjection k =
      (‖g k‖^2)⁻¹ • (ContinuousLinearMap.smulRightL ℝ E E k (g k)) := by
    have proj : conormalProjection k = (ℝ ∙ g k).starProjection :=
      congrArg (fun Q : Submodule ℝ E => Q.starProjection) (conormal_span k).symm
    ext w
    rw [proj,Submodule.starProjection_singleton]
    simp [g,div_eq_inv_mul,smul_smul]
  have nonzero : g L ≠ 0 := (map_ne_zero_iff g g.injective).mpr nz
  rw [show conormalProjection (E := E) = _ from funext formula]
  exact ((g.continuous.norm.pow 2).continuousAt.inv₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr nonzero))).smul
    ((ContinuousLinearMap.smulRightL ℝ E E).continuous.continuousAt.clm_apply g.continuous.continuousAt)

omit [FiniteDimensional ℝ E] in
theorem conormalProjection_idem (L : E →L[ℝ] ℝ) (w : E) :
    conormalProjection L (conormalProjection L w) = conormalProjection L w :=
  Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)

omit [FiniteDimensional ℝ E] in
theorem conormalProjection_nonzero {L : E →L[ℝ] ℝ} (nz : L ≠ 0) :
    ∃ v, conormalProjection L v ≠ 0 := by
  let g := (InnerProductSpace.toDual ℝ E).symm
  have ne : g L ≠ 0 := (map_ne_zero_iff g g.injective).mpr nz
  have mem : g L ∈ L.kerᗮ := conormal_span L ▸ Submodule.mem_span_singleton_self _
  exact ⟨g L,(Submodule.starProjection_eq_self_iff.mpr mem).symm ▸ ne⟩

omit [FiniteDimensional ℝ E] in
theorem nonzero_on_conormal {L : E →L[ℝ] ℝ} {w : E} (nw : w ≠ 0)
    (fixed : conormalProjection L w = w) : L w ≠ 0 := by
  intro h
  have both : w ∈ L.ker ⊓ L.kerᗮ := ⟨h,Submodule.starProjection_eq_self_iff.mp fixed⟩
  exact nw (by simpa only [Submodule.inf_orthogonal_eq_bot,Submodule.mem_bot] using both)

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
