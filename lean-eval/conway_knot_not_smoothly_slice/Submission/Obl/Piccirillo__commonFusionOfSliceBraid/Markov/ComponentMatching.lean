import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Matches
import Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap.Presentations

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function LeanEval.KnotTheory
open Lib.OrientedPolygonMoves Lib.OrientedBraidClosure Lib.PolygonalMoves
open Piccirillo__triangleMovesOfFinitePLLinkMap (image_carries loop_range)
noncomputable section

private theorem equal_component {L : Set PLKnot} (hl : IsLink L) {P Q : L} (eq : P.val.image = Q.val.image) : P = Q := by
  by_contra ne
  have dis : Disjoint P.val.image Q.val.image := hl.2.2 P.2 Q.2 (fun e => ne (Subtype.ext e))
  have mem : loop P 0 ∈ P.val.image := (loop_range P) ▸ mem_range_self 0
  exact disjoint_left.mp dis mem (eq ▸ mem)

/-- An injective ambient identification pairs the actual labeled polygonal
components bijectively, with the given orientations. -/
theorem component_equivalence {L M : Set PLKnot} (hL : IsLink L) (hM : IsLink M)
    {f : R3 → R3} (inj : Injective f) (h : CarriesLink f L M) :
    ∃ q : L ≃ M, ∀ p : L, Carries f (loop p) (loop (q p)) := by
  classical
  choose R good maps using fun P : L => h.1 P.val P.property
  let q (p : L) : M := ⟨R p,good p⟩
  have im (p : L) : f '' p.val.image = (q p).val.image := image_carries (maps p)
  have inject : Injective q := by
    intro p r eq
    apply equal_component hL
    exact (image_injective.mpr inj) ((im p).trans (eq ▸ (im r).symm))
  have onto : Surjective q := by
    intro r
    obtain ⟨P,hp,car⟩ := h.2 r.val r.property
    exact ⟨⟨P,hp⟩,equal_component hM ((im ⟨P,hp⟩).symm.trans (image_carries car))⟩
  exact ⟨Equiv.ofBijective q ⟨inject,onto⟩,maps⟩

theorem carriesLink_of_match {L M : Set PLKnot} (q : L ≃ M)
    (h : Matches (ι := L) Subtype.val (fun p => (q p).val)) :
    ∃ g : R3 ≃ₜ R3, FinitePL g ∧ CarriesLink g L M := by
  obtain ⟨g,pl,move⟩ := h
  have car (p : L) : Carries g (loop p) (loop (q p)) := ⟨OrderIso.refl _,fun _ => rfl,move p⟩
  refine ⟨g,pl,fun P hp => ⟨_,(q ⟨P,hp⟩).2,car ⟨P,hp⟩⟩,?_⟩
  intro R hR
  obtain ⟨p,eq⟩ := q.surjective (⟨R,hR⟩ : M)
  exact ⟨p,p.2,by simpa only [eq] using car p⟩

end
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
