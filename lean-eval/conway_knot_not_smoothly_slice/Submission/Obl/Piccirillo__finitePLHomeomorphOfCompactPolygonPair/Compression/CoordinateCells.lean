-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CoordinateCells.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.RadialWeightField
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.LevelTower

/-! Compatible arrangements for the smooth coordinate charts and the level
face of an affine compression tower. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Filter Metric Topology Geometry LeanEval.KnotTheory
open Submission.Lib.AffineArrangement Submission.Lib.PolyhedralRegions Submission.Lib.PolyhedralPairs
open scoped ContDiff

theorem simplexCoordinates_cuts (χ : R3 ≃ₜ R3) (b : AffineBasis (Fin 4) ℝ R3)
    (regular : Submission.Lib.SmoothTetrahedra.RegularCoverOn χ (solid b))
    (fixed : EqOn χ id (interior (solid b))ᶜ) :
    ∃ F : Finset (R3 →ᵃ[ℝ] ℝ), ∀ T : Arrangement, F ⊆ T.forms →
      ∀ V : Set R3, Nonempty (SimplexCoordinates (complex T V) χ) := by
  classical
  obtain ⟨D,cover,charts⟩ := regular
  have cuts (t : ↥D) : HasCutPlanes (solid t.val) := by
    let s := Finset.univ.image t.val
    have eq : (s : Set R3) = range t.val := by simp [s]
    change HasCutPlanes (convexHull ℝ (range t.val))
    rw [← eq]
    exact cuts_convexHull s
  obtain ⟨G,good⟩ := HasCutPlanes.finite_family (fun t : ↥D => solid t.val) cuts
  refine ⟨G ∪ Finset.univ.image b.coord,?_⟩
  intro T enough V
  obtain ⟨inc,boundary⟩ := Finset.union_subset_iff.mp enough
  have existsBranch (s : (complex T V).faces) : ∃ u : R3 → R3,
      EqOn χ u (convexHull ℝ (s.val : Set R3)) ∧
      ∀ x ∈ convexHull ℝ (s.val : Set R3), ContDiffAt ℝ ∞ u x ∧ Injective (fderiv ℝ u x) := by
    obtain ⟨p,_,cell⟩ := hull_subset_cell_of_face s.property
    by_cases within : p ∈ solid b
    · obtain ⟨t,ht,pt⟩ := mem_iUnion₂.mp (cover.symm ▸ within)
      have sub := cell.trans (good T inc ⟨t,ht⟩ p pt)
      obtain ⟨_,u,U,op,inU,agree,smooth,rank⟩ := charts t ht
      exact ⟨u,agree.mono sub,fun x hx => ⟨(smooth x (inU (sub hx))).contDiffAt
        (op.mem_nhds (inU (sub hx))),rank x (inU (sub hx))⟩⟩
    · change p ∉ convexHull ℝ (range b) at within
      rw [b.convexHull_eq_nonneg_coord] at within
      obtain ⟨i,neg⟩ := not_forall.mp within
      have cutI := T.neg_mem (boundary (Finset.mem_image_of_mem b.coord (Finset.mem_univ i)))
      refine ⟨id,fixed.mono ?_,fun x _ => ⟨contDiffAt_id,by rw [fderiv_id]; exact fun _ _ h => h⟩⟩
      intro y hy inner
      have nonpos := (cell hy) (-(b.coord i)) cutI (neg_apply_nonneg.mpr (le_of_not_ge neg))
      exact (neg_apply_nonneg.mp nonpos).not_gt ((b.interior_convexHull ▸ inner : y ∈ {z | ∀ j, 0 < b.coord j z}) i)
  choose u eq facts using existsBranch
  exact ⟨⟨u,eq,fun s x h => (facts s x h).1,fun s x h => (facts s x h).2⟩⟩

/-- On any further refinement the level is a subcomplex locally wherever it
meets the triangulated region. -/
theorem level_carried_in_arrangement {T : Arrangement} {V S : Set R3}
    (cv : IsUnionOfCells T V) (cs : IsUnionOfCells T S) (bounded : Bornology.IsBounded V)
    {x : R3} (hx : x ∈ V ∩ S) :
    ∃ s ∈ (complex T V).faces, x ∈ convexHull ℝ (s : Set R3) ∧ convexHull ℝ (s : Set R3) ⊆ S := by
  let M := complex T (V ∩ S)
  have eq : M.space = V ∩ S := space_eq_of_cells (bounded.subset inter_subset_left) (cv.inter cs)
  obtain ⟨s,hs,xs⟩ := M.mem_space_iff.mp (eq.symm ▸ hx)
  obtain ⟨ne,chain,p,hp,support⟩ := hs
  refine ⟨s,⟨ne,chain,p,hp.1,support⟩,xs,?_⟩
  exact (convexHull_min support (Dc_convex p)).trans (cs p hp.2)

theorem AffineLevelDisk.regular_arrangements {ρ : R3 → ℝ} {O : Set R3} (A : AffineLevelDisk ρ O) :
    ∃ F : Finset (R3 →ᵃ[ℝ] ℝ), ∀ T : Arrangement, F ⊆ T.forms →
      (∀ V : Set R3, Nonempty (SimplexCoordinates (complex T V) A.chart.symm)) ∧
      IsUnionOfCells T (A.chart '' {x | ρ x = 0}) ∧
      IsUnionOfCells T (A.chart '' {x | A.sign * ρ x ≤ 0}) := by
  classical
  obtain ⟨F,hF⟩ := simplexCoordinates_cuts A.chart.symm A.enclosing A.coordinatesRegular A.coordinatesFixed
  obtain ⟨G,hG⟩ := A.levelCuts
  obtain ⟨H,hH⟩ := A.sideCuts
  refine ⟨F ∪ (G ∪ H),fun T h => ?_⟩
  obtain ⟨inc,rest⟩ := Finset.union_subset_iff.mp h
  obtain ⟨zero,side⟩ := Finset.union_subset_iff.mp rest
  exact ⟨hF T inc,hG T zero,hH T side⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
