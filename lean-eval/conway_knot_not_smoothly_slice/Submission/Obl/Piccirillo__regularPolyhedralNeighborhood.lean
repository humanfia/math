import Mathlib
import ChallengeDeps
import Submission.Lib.PolyhedralBoundary
import Submission.Lib.PolyhedralPairs
import Submission.Lib.AffineArrangement
import Submission.Lib.CubicalNeighborhood

open Set LeanEval.KnotTheory
open Submission.Lib.AffineArrangement Submission.Lib.CubicalNeighborhood
open Submission.Lib.PolyhedralBoundary Submission.Lib.PolyhedralPairs

namespace Submission.Obl.Piccirillo__regularPolyhedralNeighborhood

/-- An arrangement respecting the region, its frontier, and the affine formulas
induces the required triangulations on both sets. -/
theorem triangulate_region {P : Set R3} {f : R3 → R3} (T : Arrangement)
    (hc : IsCompact P) (hr : closure (interior P) = P)
    (hsurf : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 2)) (frontier P)))
    (hP : ∀ x ∈ P, Dc T x ⊆ P) (hF : ∀ x ∈ frontier P, Dc T x ⊆ frontier P)
    (hL : ∀ x ∈ P, ∃ L : R3 →ᵃ[ℝ] R3, EqOn f L (Dc T x)) :
    AffineCoverOn f P ∧ BoundaryMap P f := by
  have face_formula {V : Set R3} (hV : V ⊆ P) (s : Finset R3)
      (hs : s ∈ (complex T V).faces) : ∃ L : R3 →ᵃ[ℝ] R3, EqOn f L (convexHull ℝ (s : Set R3)) := by
    obtain ⟨x, hx, hsub⟩ := hull_subset_cell_of_face hs
    obtain ⟨L, heq⟩ := hL x (hV hx)
    exact ⟨L, heq.mono hsub⟩
  have hFP : frontier P ⊆ P := frontier_subset_iff_isClosed.mpr hc.isClosed
  exact ⟨affineCover_of_triangulation (complex T P) (faces_finite T P)
      (space_eq_of_cells hc.isBounded hP) hr (face_formula Subset.rfl),
    hc, hr, hsurf, complex T (frontier P), faces_finite _ _,
      space_eq_of_cells (hc.isBounded.subset hFP) hF, face_formula hFP⟩

end Submission.Obl.Piccirillo__regularPolyhedralNeighborhood

open Submission.Obl.Piccirillo__regularPolyhedralNeighborhood

theorem Submission.Piccirillo.regularPolyhedralNeighborhood :
    ∀ (U S : Set LeanEval.KnotTheory.R3) (f : LeanEval.KnotTheory.R3 → LeanEval.KnotTheory.R3),
      IsCompact S → S ⊆ interior U → Submission.Lib.PolyhedralPairs.AffineCoverOn f U →
      ∃ P : Set LeanEval.KnotTheory.R3, S ⊆ interior P ∧ P ⊆ interior U ∧
        Submission.Lib.PolyhedralPairs.AffineCoverOn f P ∧
        Submission.Lib.PolyhedralBoundary.BoundaryMap P f := by
  classical
  intro U S f hc hSU hcover
  obtain ⟨C, r, _, hS, hU, hcompact, hregular, hsurface⟩ := exists_boxRegion hc isOpen_interior hSU
  obtain ⟨F, hregion, hfront⟩ := boxRegion_cuts C r
  obtain ⟨G, hformula⟩ := cover_cuts hcover
  let T := ofForms (F ∪ G)
  have region_signs {x y} (hy : y ∈ Dc T x) : KeepsSigns F x y :=
    fun L hL => hy L (mem_ofForms (Finset.mem_union_left G hL))
  have formula_signs {x y} (hy : y ∈ Dc T x) : KeepsSigns G x y :=
    fun L hL => hy L (mem_ofForms (Finset.mem_union_right F hL))
  refine ⟨boxRegion C r, hS, hU, triangulate_region T hcompact hregular hsurface
    (fun x hx y hy => hregion x hx y (region_signs hy))
    (fun x hx y hy => hfront x hx y (region_signs hy)) ?_⟩
  intro x hx
  obtain ⟨L, hL⟩ := hformula x (interior_subset (hU hx))
  exact ⟨L, fun y hy => hL y (formula_signs hy)⟩
