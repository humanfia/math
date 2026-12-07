import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O154.CircleJordan
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.CrossingCurves
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.SheetTopology

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology Schoenflies
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.sourcePoint, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/CrossingJordan.lean:15-17, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CrossingJordan.lean.
/-- The first parameter of an ordered double point, in the Euclidean plane. -/
noncomputable def sourcePoint (d : C(Disk, Y)) (v : collisionPairs id d) : Plane :=
  Complex.orthonormalBasisOneI.repr (v.1.1 : ℂ)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.GoodImmersion.sourcePoint_isEmbedding, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/CrossingJordan.lean:19-22, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CrossingJordan.lean.
theorem GoodImmersion.sourcePoint_isEmbedding (hd : GoodImmersion q ρ d) :
    IsEmbedding (sourcePoint d) :=
  Complex.orthonormalBasisOneI.repr.toHomeomorph.isEmbedding.comp
    (IsEmbedding.subtypeVal.comp hd.collision_fst_isEmbedding)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.componentCurve, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/CrossingJordan.lean:24-26, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CrossingJordan.lean.
/-- The planar parameter curve belonging to a double-point component. -/
def componentCurve (d : C(Disk, Y)) (v : collisionPairs id d) : Set Plane :=
  sourcePoint d '' connectedComponent v

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.NormalCrossings.componentCurve_isJordan, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/CrossingJordan.lean:28-55, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CrossingJordan.lean.
theorem NormalCrossings.componentCurve_isJordan
    (hn : NormalCrossings q ρ d) (hq : IsLocalHomeomorph q)
    (hd : GoodImmersion q ρ d) (v : collisionPairs id d)
    (hint : ∀ w ∈ connectedComponent v, ‖(w.1.1 : ℂ)‖ < 1) :
    IsJordanCurve (componentCurve d v) := by
  obtain ⟨e⟩ := hn.component_circle hq hd v hint
  let l := Complex.orthonormalBasisOneI.repr
  let e₀ : Circle ≃ₜ Metric.sphere (0 : Plane) 1 :=
    l.toHomeomorph.subtype (fun z => by
      change z ∈ Metric.sphere (0 : ℂ) 1 ↔ l z ∈ Metric.sphere (0 : Plane) 1
      simp only [Metric.mem_sphere, dist_zero_right, l.norm_map])
  let a : C(Circle, Plane) :=
    ⟨fun z => sourcePoint d (e.symm (e₀ z)),
      hd.sourcePoint_isEmbedding.continuous.comp
        (continuous_subtype_val.comp (e.symm.continuous.comp e₀.continuous))⟩
  have hai : Function.Injective a := hd.sourcePoint_isEmbedding.injective.comp
    (Subtype.val_injective.comp (e.symm.injective.comp e₀.injective))
  have hrange : range a = componentCurve d v := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨e.symm (e₀ z), (e.symm (e₀ z)).property, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨e₀.symm (e ⟨w, hw⟩), ?_⟩
      change sourcePoint d (e.symm (e₀ (e₀.symm (e ⟨w, hw⟩)))) = sourcePoint d w
      simp
  rw [← hrange]
  exact Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.Sources.hs_surface_crossing_empty_bigon.isJordanCurve_range_circle a hai

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.componentCurve_subset_ball, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/CrossingJordan.lean:57-62, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CrossingJordan.lean.
theorem componentCurve_subset_ball (v : collisionPairs id d)
    (hint : ∀ w ∈ connectedComponent v, ‖(w.1.1 : ℂ)‖ < 1) :
    componentCurve d v ⊆ Metric.ball (0 : Plane) 1 := by
  rintro _ ⟨w, hw, rfl⟩
  simpa only [Metric.mem_ball, dist_zero_right, sourcePoint,
    LinearIsometryEquiv.norm_map] using hint w hw

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end
end
