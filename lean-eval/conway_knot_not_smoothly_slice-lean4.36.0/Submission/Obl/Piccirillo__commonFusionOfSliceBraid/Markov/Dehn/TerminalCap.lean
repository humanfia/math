import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.CapSheets
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.FrontierSpheres

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower

open Set Function Topology Geometry LeanEval.KnotTheory Lib.PolyhedralPairs Lib.LiftedPolyhedra

/-- The prescribed tetrahedral meridian bounds an embedded disk made of
finitely many lifted physical polyhedra at the last stage of its finite
two-sheeted tower. The entire disk fits in the prescribed closed side. -/
theorem terminal_tetrahedral_cap (t : Fin 4 → R3) (ind : AffineIndependent ℝ t) (D : Set R3) (h : R3 ≃ₜ R3)
    (mid : D = convexHull ℝ ({midpoint ℝ (t 0) (t 1),t 2,t 3} : Set R3))
    (reg : ∀ x ∈ D ∩ frontier (solid t), AffineGerm h x) {U : Set R3} (op : IsOpen U) (inU : h '' D ⊆ U) :
    ∃ A : PreparedMeridian D (solid t) U h, ∀ W : Set A.lift.ambient, IsOpen W → range A.lift.disk ⊆ W →
      ∃ (K : Set A.lift.ambient) (p : D ≃ₜ K) (n : ℕ) (F : Fin n → PolyhedralSheet A.lift.projection),
        (⋃ i, (F i).image) = K ∧ K ⊆ W ∩ A.lift.projection ⁻¹' (A.side ∩ A.wallPatch) ∧
          ∀ x : D, x.val ∈ frontier (solid t) → (p x).val = A.lift.disk x := by
  let b : AffineBasis (Fin 4) ℝ R3 := ⟨t,ind,ind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [R3])⟩
  obtain ⟨A⟩ := tetrahedral_meridian_tower t D h mid reg op inU
  refine ⟨A,fun W opened inside => ?_⟩
  have compact : IsCompact D := mid.symm ▸ (((finite_singleton (t 3)).insert (t 2)).insert (midpoint ℝ (t 0) (t 1))).isCompact_convexHull ℝ
  have convex : Convex ℝ D := mid.symm ▸ convex_convexHull ..
  let := isPathConnected_iff_pathConnectedSpace.mp (convex.isPathConnected A.domainNonempty)
  obtain ⟨N⟩ := terminal_meridian_region b h A compact reg opened inside
  obtain ⟨H⟩ := cap_of_spherical_frontier b h A N mid N.component_sphere
  obtain ⟨n,F,cover⟩ := H.sheets
  exact ⟨H.carrier,H.chart,n,F,cover,H.within,H.chart_fixed⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower
