import Mathlib
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.HilbertSmith.CornerRegionBoundaryModTwoVanishing.BoundaryCharts
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.HilbertSmith.PolyhedralShellPi1Retraction.HalfSpaceModel
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.HilbertSmith.SurfaceCyclicRegionAnnulus.SubspaceLocalCharts

noncomputable section

section
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_corner_region_boundary_mod_two_vanishing
open Set Function Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.negativeHalfSpaceHomeomorph, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/RegionManifold.lean:15-32, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o306, sessions x0562 and x0653, commit 8b7b434.
--   where it stands there: section | namespace Submission.Obl.hs_corner_region_boundary_mod_two_vanishing | open Set Function Topology
/-- Change the sign of the normal coordinate and combine the three coordinates. -/
def negativeHalfSpaceHomeomorph :
    {z : ℝ × EuclideanSpace ℝ (Fin 2) // z.1 ≤ 0} ≃ₜ EuclideanHalfSpace 3 where
  toFun z := ⟨WithLp.toLp 2 ![-z.val.1, z.val.2 0, z.val.2 1], by
    simpa using neg_nonneg.mpr z.property⟩
  invFun z := ⟨(-z.val 0, WithLp.toLp 2 ![z.val 1, z.val 2]), neg_nonpos.mpr z.property⟩
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · simp
    · ext i
      fin_cases i <;> rfl
  right_inv z := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_corner_region_boundary_mod_two_vanishing
end

section
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_corner_region_boundary_mod_two_vanishing
open Set Function Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.region_chartedSpace_of_frontier_charts, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/RegionManifold.lean:34-59, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o306, sessions x0562 and x0653, commit 8b7b434.
--   where it stands there: section | namespace Submission.Obl.hs_corner_region_boundary_mod_two_vanishing | open Set Function Topology
/-- A region in an etale three-manifold is a manifold with boundary when its
frontier has ambient half-space charts. -/
theorem region_chartedSpace_of_frontier_charts
    {Y : Type} [TopologicalSpace Y] (q : Y → EuclideanSpace ℝ (Fin 3))
    (hq : IsLocalHomeomorph q) (V : Set Y)
    (hchart : ∀ p ∈ frontier V,
      ∃ Θ : OpenPartialHomeomorph Y (ℝ × EuclideanSpace ℝ (Fin 2)),
        p ∈ Θ.source ∧ ∀ y ∈ Θ.source, y ∈ V ↔ (Θ y).1 ≤ 0) :
    Nonempty (ChartedSpace (EuclideanHalfSpace 3) V) := by
  apply nonempty_chartedSpace_of_forall
  intro x
  by_cases hx : x.val ∈ interior V
  · obtain ⟨e, hxe, _⟩ := hq x.val
    let Θ := e.restrOpen (interior V) isOpen_interior
    have hxΘ : x.val ∈ Θ.source := ⟨hxe, hx⟩
    obtain ⟨c, hc⟩ := exists_subtype_chart Θ univ id id continuous_id.continuousOn
      continuous_id (fun _ => mem_univ _) (fun _ => rfl) (fun _ _ => rfl)
      (fun y hy => ⟨fun _ => mem_univ _, fun _ => interior_subset hy.2⟩) x hxΘ
    refine ⟨c.trans
      Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_polyhedral_shell_pi1_retraction.euclideanThreeHalfSpaceChart, ?_⟩
    exact ⟨hc, mem_univ _⟩
  · obtain ⟨Θ, hxΘ, hV⟩ := hchart x.val ⟨subset_closure x.property, hx⟩
    obtain ⟨c, hc⟩ :=
      Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_surface_cyclic_region_annulus.exists_subspace_chart_of_partialHomeomorph
        Θ V {z : ℝ × EuclideanSpace ℝ (Fin 2) | z.1 ≤ 0} hV x hxΘ
    exact ⟨c.transHomeomorph negativeHalfSpaceHomeomorph, hc⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_corner_region_boundary_mod_two_vanishing
end

end
