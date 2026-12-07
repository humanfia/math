import Submission.Lib.PolyhedralRegions
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Formulas

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function Geometry LeanEval.KnotTheory
open Lib.AffineArrangement Lib.PolyhedralRegions Lib.CubicalNeighborhood
open Piccirillo__collarTriangulatedRegion (Formulas)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Interpolate arbitrary values on the vertices of one geometric simplex. -/
theorem face_interpolant {s : Finset R3} (ind : AffineIndependent ℝ ((↑) : s → R3))
    (w : R3 → V) : ∃ A : R3 →ᵃ[ℝ] V, EqOn A w (s : Set R3) := by
  classical
  obtain ⟨T, sub, hi, span⟩ := exists_subset_affineIndependent_affineSpan_eq_top ind
  let B : AffineBasis T ℝ R3 := ⟨Subtype.val,hi,by simpa using span⟩
  let e (i : s) : T := ⟨i,sub i.2⟩
  let A := ∑ i : s, (LinearMap.toSpanSingleton ℝ V (w i)).toAffineMap.comp (B.coord (e i))
  refine ⟨A,fun x hx => ?_⟩
  let j : s := ⟨x,hx⟩
  have h (i : s) : B.coord (e i) x = if i = j then 1 else 0 := by
    change B.coord (e i) (B (e j)) = _
    rw [B.coord_apply]
    by_cases hij : i = j
    · simp [hij]
    · have ne : e i ≠ e j := fun h => hij (Subtype.ext (congrArg (fun x : T => (x : R3)) h))
      simp [ne,hij]
  simp [A,h,ite_smul,j]

theorem agree_on_hull {s : Set R3} {A B : R3 →ᵃ[ℝ] V} (eq : EqOn A B s) :
    EqOn A B (convexHull ℝ s) := (AffineMap.eqOn_affineSpan eq).mono (convexHull_subset_affineSpan _)

/-- The affine interpolants determined by one vertex marking agree across all the
shared faces of a geometric simplicial complex. -/
theorem face_interpolants (M : SimplicialComplex ℝ R3) (w : R3 → V) :
    ∃ A : M.faces → R3 →ᵃ[ℝ] V, (∀ s, EqOn (A s) w (s.val : Set R3)) ∧
      ∀ s t, EqOn (A s) (A t) (convexHull ℝ (s.val : Set R3) ∩ convexHull ℝ (t.val : Set R3)) := by
  choose A eq using fun s : M.faces => face_interpolant (M.indep s.2) w
  refine ⟨A,eq,fun s t => (agree_on_hull (s := (s.val : Set R3) ∩ (t.val : Set R3))
    (fun x hx => (eq s hx.1).trans (eq t hx.2).symm)).mono (M.inter_subset_convexHull s.2 t.2)⟩

/-- The common triangulation contains a smaller face supporting each point
of an assigned polyhedral subset. Every vertex of that face is in the subset. -/
theorem face_on_prescribed_set {A : Arrangement} {S Q : Set R3} (sub : S ⊆ Q)
    (bounded : Bornology.IsBounded S) (cells : IsUnionOfCells A S) {x : R3} (hx : x ∈ S) :
    ∃ s : (complex A Q).faces, x ∈ convexHull ℝ (s.val : Set R3) ∧ (s.val : Set R3) ⊆ S := by
  have inM : x ∈ (complex A S).space := (space_eq_of_cells bounded cells).symm ▸ hx
  obtain ⟨s,hs,hx⟩ := SimplicialComplex.mem_space_iff.mp inM
  obtain ⟨hn,chain,p,hp,inside⟩ := hs
  exact ⟨⟨s,hn,chain,p,sub hp,inside⟩,hx,inside.trans (cells p hp)⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
