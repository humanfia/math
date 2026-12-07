import Mathlib
import ChallengeDeps
import Submission.Lib.KirbyPants
import Submission.Lib.PantsBlock
import Submission.Obl.Piccirillo__differenceFillingsOfPolygonBoundary.Boundary
import Submission.Obl.Piccirillo__differenceFillingsOfPolygonBoundary.FreeLoops
import Submission.Obl.Piccirillo__differenceFillingsOfPolygonBoundary.Puncture

namespace Submission.Obl.Piccirillo__differenceFillingsOfPolygonBoundary

open Set LeanEval.KnotTheory Submission.Lib.KnotTrace Submission.Lib.PantsBlock
open Submission.Obl.Piccirillo__matchSplitRims
open scoped unitInterval

noncomputable section

private abbrev circleClock : C(I,circle1) := traversal unitCircle_simpleLoop unitCircle_range

/-- Moving a point in the complement gives a free loop of nonzero differences. -/
private def differenceFamily {B : Set R3} (b : C(circle1,B)) : C(↥(Bᶜ),FreeLoop Puncture) :=
  let E : C(↥(Bᶜ) × I, Puncture) :=
    ⟨fun z => ⟨z.1.val - (b (circleClock z.2)).val, sub_ne_zero.mpr
      (fun h => z.1.property (h ▸ (b (circleClock z.2)).property))⟩,
      Continuous.subtype_mk (by fun_prop) _⟩
  ⟨fun x => ⟨E.curry x, Subtype.ext (congrArg (fun u : circle1 => x.val - (b u).val)
      (traversal_ends unitCircle_simpleLoop unitCircle_range))⟩, E.curry.continuous.subtype_mk _⟩

theorem zero_linking (Q : PLKnot) (B : Set R3) (hQ : Q.IsSimple)
    (hb : Submission.Lib.KirbyPants.BoundsInComplement Q.vertices B) : ZeroLinking Q.image B := by
  classical
  intro a b ha hbcont haQ hbB
  let A : C(circle1,Q.image) := ⟨fun u => ⟨a u, haQ u.property⟩, ha.domRestrict.subtype_mk _⟩
  let b' : C(circle1,B) := ⟨fun u => ⟨b u, hbB u.property⟩, hbcont.domRestrict.subtype_mk _⟩
  let : SimplyConnectedSpace Puncture := simplyConnectedPuncture
  let : PathConnectedSpace (FreeLoop Puncture) := pathConnectedFree
  let x := Classical.arbitrary Puncture
  let : IsMulCommutative (FundamentalGroup (FreeLoop Puncture) (constLoop x)) :=
    IsMulCommutative.of_comm (free_loops_comm x)
  obtain ⟨y,⟨H⟩⟩ := polygon_null (constLoop x) Q B (differenceFamily b') hQ hb
  let K := H.symm.compContinuousMap A
  obtain ⟨g,hg⟩ := fill_disk K.toContinuousMap y (fun u => K.apply_zero u)
  let E : C(disk2 × I, Puncture) := ⟨fun z => (g z.1).val z.2, by fun_prop⟩
  let : CompactSpace disk2 := isCompact_iff_compactSpace.mp Submission.Lib.SliceHandle.disk2_compact
  obtain ⟨G,hG⟩ := descend_traversal unitCircle_simpleLoop unitCircle_range E (fun d => (g d).property)
  let out (z : Plane × Plane) :=
    if hz : z ∈ disk2 ×ˢ circle1 then (G (⟨z.1,hz.1⟩, ⟨z.2,hz.2⟩)).val else 0
  refine ⟨out, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun z : ↥(disk2 ×ˢ circle1) => out z.val)
    simp only [out, dite_eq_left (Subtype.property _)]
    fun_prop
  · intro z hz
    simp only [out, dite_eq_left hz]
    exact (G (⟨z.1,hz.1⟩, ⟨z.2,hz.2⟩)).property
  · intro u hu v hv
    let U : circle1 := ⟨u,hu⟩
    let d : disk2 := ⟨u,le_of_eq hu⟩
    obtain ⟨t,ht⟩ := traversal_surjective unitCircle_simpleLoop unitCircle_range ⟨v,hv⟩
    have hz : (u,v) ∈ disk2 ×ˢ circle1 := ⟨d.property,hv⟩
    simp only [out, dite_eq_left hz]
    change (G (d,⟨v,hv⟩)).val = _
    rw [← ht, hG]
    change ((g d).val t).val = _
    have bound : g d = K (1,U) := hg U
    rw [bound, K.apply_one]
    change a u - b (circleClock t).val = a u - b v
    rw [show (circleClock t).val = v from congrArg Subtype.val ht]

end
end Submission.Obl.Piccirillo__differenceFillingsOfPolygonBoundary

theorem Submission.Piccirillo.differenceFillingsOfPolygonBoundary :
    ∀ (Q : LeanEval.KnotTheory.PLKnot) (B : Set LeanEval.KnotTheory.R3),
      Q.IsSimple → Submission.Lib.KirbyPants.BoundsInComplement Q.vertices B →
        Submission.Lib.PantsBlock.ZeroLinking Q.image B :=
  Submission.Obl.Piccirillo__differenceFillingsOfPolygonBoundary.zero_linking
