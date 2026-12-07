import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.RoundedAmbient
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.ComponentMatching

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function LeanEval.KnotTheory
open Lib.OrientedPolygonMoves Lib.OrientedBraidClosure Lib.PolygonalMoves Lib.PolygonRounding
open scoped Topology unitInterval
noncomputable section

/-- Oriented topological versus smooth ambient equivalence, tested only on
one common finite index set of pairwise disjoint smooth embedded circles. -/
def SmoothLinkComparison : Prop :=
  ∀ (ι : Type) [Fintype ι] (J K : ι → Knot),
    (Pairwise fun i j => Disjoint (range (J i).curve) (range (J j).curve)) →
    (Pairwise fun i j => Disjoint (range (K i).curve) (range (K j).curve)) →
    (∃ H : TopAmbientIsotopy, ∀ i, Carries (H.H 1) (unitClock (J i).curve) (unitClock (K i).curve)) →
    ∃ H : AmbientIsotopy, ∀ i, Carries (H.H 1) (unitClock (J i).curve) (unitClock (K i).curve)

theorem exists_rounded {ι : Type} [Fintype ι] (P : ι → PLKnot) (simple : ∀ i, (P i).IsSimple)
    (apart : Pairwise fun i j => Disjoint (P i).image (P j).image) : ∃ J, Rounded P J := by
  obtain ⟨r,hr,round⟩ := rounded_links P simple apart
  let φ : ContDiffBump (0:ℝ) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  obtain ⟨J,_,yes⟩ := round φ le_rfl
  exact ⟨J,yes⟩

theorem Rounded.compare {ι : Type} [Fintype ι] {P Q : ι → PLKnot} {J K : ι → Knot}
    (rP : Rounded P J) (rQ : Rounded Q K) (H : TopAmbientIsotopy)
    (carry : ∀ i, Carries (H.H 1) (loop (P i)) (loop (Q i))) :
    ∃ G : TopAmbientIsotopy, ∀ i, Carries (G.H 1) (unitClock (J i).curve) (unitClock (K i).curve) := by
  obtain ⟨A,src⟩ := rP.ambient
  obtain ⟨B,tgt⟩ := rQ.ambient
  refine ⟨composeIsotopies (composeIsotopies (inverseIsotopy A) H) B,fun i => ?_⟩
  obtain ⟨e,per,act⟩ := carry i
  refine ⟨e,per,fun s => ?_⟩
  change B.H 1 (H.H 1 (A.Hinv 1 (unitClock (J i).curve s))) = _
  rw [←src i s,A.inv_left,act,tgt]

/-- Finite PL comparison of marked polygonal links follows from comparison
of smooth links alone. The rounding isotopies and both circle markings are
constructed simultaneously from the original polygonal pair. -/
theorem finitePL_of_smooth_link_comparison (compare : SmoothLinkComparison) (L M : Set PLKnot)
    (hL : IsLink L) (hM : IsLink M) (H : TopAmbientIsotopy) (carry : CarriesLink (H.H 1) L M) :
    ∃ g : R3 ≃ₜ R3, FinitePL g ∧ CarriesLink g L M := by
  classical
  let := hL.1.fintype
  obtain ⟨q,match_⟩ := component_equivalence hL hM (LeftInverse.injective (H.inv_left 1)) carry
  let P : L → PLKnot := Subtype.val
  let Q (p : L) := (q p).val
  obtain ⟨J,rP⟩ := exists_rounded P (fun p => hL.2.1 _ p.2)
    (fun i j ne => hL.2.2 i.2 j.2 (fun e => ne (Subtype.ext e)))
  obtain ⟨K,rQ⟩ := exists_rounded Q (fun p => hM.2.1 _ (q p).2)
    (fun i j ne => hM.2.2 (q i).2 (q j).2 (fun e => ne (q.injective (Subtype.ext e))))
  obtain ⟨G,act⟩ := compare L J K rP.disjoint rQ.disjoint (rP.compare rQ H match_)
  exact carriesLink_of_match q (matches_of_rounded_ambient rP rQ G act)

end
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
