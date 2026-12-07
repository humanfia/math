import Mathlib
import ChallengeDeps
import Submission.Lib.BraidLee
import Submission.Lib.KirbyBands
import Submission.Lib.KirbyPictures
import Submission.Lib.SparseLeePairing
import Submission.Obl.Piccirillo__conwayLongitudeSplicePath
import Submission.Obl.Piccirillo__pantsOfLongitudeSplice
import Submission.Obl.Piccirillo__sparsePairingOfExtremalChain

namespace Submission.Obl.Piccirillo__conwayCompanionPictures

open Submission.Lib KirbyBands KirbyPictures KirbySplice

private abbrev Steps (d e : Diagram) :=
  Relation.ReflTransGen (fun u v => Step BalancedCone u v ∧ v.Valid) d e

private theorem swap_valid {r p k : Loop} (h : (Diagram.mk r p k).Valid) :
    (Diagram.mk r k p).Valid := by
  obtain ⟨hr, hp, hk, hrp, hrk, hpk⟩ := h
  exact ⟨hr, hk, hp, hrk, hrp, hpk.symm⟩

private theorem adjust_blue {r k p q : Loop} (move : Adjust r k p q) :
    Steps ⟨r,p,k⟩ ⟨r,q,k⟩ := by
  induction move with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail ⟨.elementary (.blue step.1), step.2⟩

private theorem adjust_green {r k p q : Loop} (move : Adjust r k p q) :
    Steps ⟨r,k,p⟩ ⟨r,k,q⟩ := by
  induction move with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail ⟨.elementary (.green step.1), swap_valid step.2⟩

private theorem steps_of_edit {d e : Diagram} (h : Edit d e) (hd : d.Valid) (he : e.Valid) :
    Steps d e := by
  cases h with
  | red m => exact .single ⟨.elementary (.red m), he⟩
  | blue m => exact .single ⟨.elementary (.blue m), he⟩
  | green m => exact .single ⟨.elementary (.green m), he⟩
  | motion m => exact .single ⟨.motion m, he⟩
  | exchangeBlue splice =>
    obtain ⟨s, t, before, pants, link₁, link₂, link₃, ht, after⟩ :=
      Piccirillo.pantsOfLongitudeSplice _ _ _ _ hd he splice
    exact ((adjust_blue before).tail ⟨.blue pants link₁ link₂ link₃, ht⟩).trans (adjust_blue after)
  | exchangeGreen splice =>
    obtain ⟨s, t, before, pants, link₁, link₂, link₃, ht, after⟩ :=
      Piccirillo.pantsOfLongitudeSplice _ _ _ _ (swap_valid hd) (swap_valid he) splice
    exact ((adjust_green before).tail
      ⟨.green pants link₁ link₂ link₃, swap_valid ht⟩).trans (adjust_green after)

private theorem realize {d e : Diagram} (hd : d.Valid)
    (path : Relation.ReflTransGen (fun u v => Edit u v ∧ v.Valid) d e) : Steps d e ∧ e.Valid := by
  induction path with
  | refl => exact ⟨.refl, hd⟩
  | tail _ step ih => exact ⟨ih.1.trans (steps_of_edit step.1 ih.2 step.2), step.2⟩

private theorem present_at_end {d e : Diagram} {q : Loop} {P : LeanEval.KnotTheory.PLKnot}
    (hd : d.Valid) (path : Steps d e) (h : EndFrame e q) (verts : q.map realPoint = P.vertices) :
    Presents BalancedCone d P := by
  have finish {p : Loop} (u : Relation.ReflTransGen (fun x y => IsotopyStep x y ∅ ∧ Simple y) p q) :
      Relation.ReflTransGen (fun x y => (IsotopyStep x y ∅ ∨
        Motion (fun _ : Fin 1 => x) (fun _ => y)) ∧ Simple y) p q :=
    Relation.ReflTransGen.mono (fun _ _ hm => ⟨Or.inl hm.1, hm.2⟩) _ _ u
  rcases h with ⟨kill, move⟩ | ⟨kill, move⟩
  · exact ⟨hd, e, e.green, q, path, Or.inl ⟨kill, rfl⟩, finish move, verts⟩
  · exact ⟨hd, e, e.blue, q, path, Or.inr ⟨kill, rfl⟩, finish move, verts⟩

end Submission.Obl.Piccirillo__conwayCompanionPictures

open Submission.Lib Submission.Obl.Piccirillo__conwayCompanionPictures in
theorem Submission.Piccirillo.conwayCompanionPictures : ∃ (d : Submission.Lib.KirbyBands.Diagram) (b : Submission.Lib.BraidLee.KnotBraid) (c : Submission.Lib.SparseLeePairing.Certificate), Submission.Lib.KirbyPictures.Presents Submission.Lib.KirbyPictures.BalancedCone d LeanEval.KnotTheory.conwayKnot ∧ Submission.Lib.KirbyPictures.Presents Submission.Lib.KirbyPictures.BalancedCone d (Submission.Lib.BraidLee.KnotBraid.toPL b) ∧ Submission.Lib.SparseLeePairing.check b c = true := by
  obtain ⟨d, e, b, dual, v, hd, conway, path, braid, hv⟩ := Submission.Piccirillo.conwayLongitudeSplicePath
  refine ⟨d, b, LeeExtremal.complete b dual v, ?_, ?_, ?_⟩
  · exact present_at_end hd .refl conway KirbyRealization.conwayLoop_vertices
  · exact present_at_end hd (realize hd path).1 braid (KirbyMovieChecks.RationalBraid.braid_vertices b)
  · exact Submission.Piccirillo.sparsePairingOfExtremalChain b dual v hv
