import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.TraceSegments
import Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL.Expansion

open Set Function LeanEval.KnotTheory AffineMap
open Submission.Lib.PolygonSubdivision
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
namespace DiskSweep

private theorem arc_by_cuts (f : R3 → R3) {U : Set R3} (inj : InjOn f U) (cuts : Finset HalfSpaceCut)
    (a b : R3) (diff : a ≠ b) (inside : side a b ⊆ U)
    (leaf : ∀ x y : R3, x ≠ y → side x y ⊆ side a b →
      (∀ L ∈ cuts, OnOneSide L (side x y)) → PolyArc (f x) (f y) (f '' side x y)) :
    PolyArc (f a) (f b) (f '' side a b) := by
  classical
  induction cuts using Finset.induction_on generalizing a b with
  | empty => exact leaf a b diff Subset.rfl (by simp)
  | insert L cuts _ ih =>
    obtain ⟨p,hp,left,right⟩ := split_segment_at_cut L a b
    have child {x y : R3} (ne : x ≠ y) (sub : side x y ⊆ side a b) (hside : OnOneSide L (side x y)) :
        PolyArc (f x) (f y) (f '' side x y) :=
      ih x y ne (sub.trans inside) (fun u v uv seg hs => leaf u v uv (seg.trans sub) (fun A hA => by
        rcases Finset.mem_insert.mp hA with rfl|hA
        · exact hside.mono seg
        · exact hs A hA))
    by_cases eq : a = p
    · subst p
      exact child diff Subset.rfl right
    by_cases eq' : p = b
    · subst p
      exact child diff Subset.rfl left
    have sl : side a p ⊆ side a b :=
      (convex_segment ..).segment_subset (left_mem_segment ..) hp
    have sr : side p b ⊆ side a b :=
      (convex_segment ..).segment_subset hp (right_mem_segment ..)
    rw [← split_side hp, image_union]
    apply (child eq sl left).join (child eq' sr right)
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,eqf⟩
    have vu := inj (inside (sr hv)) (inside (sl hu)) eqf
    exact congrArg f (disjoint_subsegments diff hp u hu (vu ▸ hv))

/-- A spatial polygonal disk chart takes every straight chord to a polygonal arc. -/
theorem arc_of_formula_selection {U : Set R3} {f : R3 → R3} (cf : ContinuousOn f U)
    (inj : InjOn f U) (F : Finset (R3 →ᵃ[ℝ] R3)) (sel : ∀ x ∈ U, ∃ A ∈ F, f x = A x)
    {a b : R3} (ne : a ≠ b) (sub : side a b ⊆ U) :
    PolyArc (f a) (f b) (f '' side a b) := by
  apply arc_by_cuts f inj (traceCuts F) a b ne sub
  intro x y diff seg cuts
  have small := seg.trans sub
  obtain ⟨A,hA⟩ := formula_on_uncut_segment (cf.mono small) F (fun z hz => sel z (small hz)) cuts
  rw [image_congr hA,image_segment,← hA (left_mem_segment ..),← hA (right_mem_segment ..)]
  exact PolyArc.edge (fun h => diff (inj (small (left_mem_segment ..)) (small (right_mem_segment ..)) h))

end DiskSweep
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
