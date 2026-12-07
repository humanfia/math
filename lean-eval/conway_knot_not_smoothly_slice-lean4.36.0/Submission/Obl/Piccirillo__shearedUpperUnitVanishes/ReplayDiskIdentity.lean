-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ReplayDiskIdentity.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ReplaySemanticDisk
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingData

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ReplaySemanticDisk

open DiskReplay DiskValue DiskMatchingData CompanionFrontiers
open scoped Classical

def smallFaces (n w : ℕ) : Bool :=
  (components n (pairs n w ++ pairs n w)).all (fun p => (List.range n).countP p.2.testBit ≤ 2)

private theorem face_zero {n : ℕ} (φ : Color n) (x : (ℕ × ℕ) × ℕ)
    (h : (List.range n).countP x.1.2.testBit ≤ 2) : face φ 0 x = Weight.unit := by
  rcases x with ⟨⟨r,m⟩,k⟩
  change (List.range n).countP m.testBit ≤ 2 at h
  have he : (List.range n).countP m.testBit / 2 - 1 = 0 := by omega
  simp [face,Weight.unit,he]

private theorem fold_unit {n : ℕ} (φ : Color n) (xs : List ((ℕ × ℕ) × ℕ))
    (h : ∀ x ∈ xs, (List.range n).countP x.1.2.testBit ≤ 2) :
    xs.foldr (fun f v => (face φ 0 f).mul v) Weight.unit = Weight.unit := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldr_cons,face_zero φ a (h a List.mem_cons_self),ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

theorem identity_from_faces {n w : ℕ} (hs : smallFaces n w = true) (φ : Color n) (hf : fits w φ = true) :
    value φ w w 0 = 1 := by
  apply Eq.trans (b := Weight.unit.value)
  · apply congrArg Weight.value
    unfold monomial
    rw [hf]
    apply fold_unit
    intro x hx
    obtain ⟨p,k⟩ := x
    have hp : p ∈ components n (pairs n w ++ pairs n w) := by
      obtain ⟨_,_,he⟩ := List.mem_zipIdx hx
      rw [he]
      apply List.getElem_mem
    exact of_decide_eq_true (List.all_eq_true.mp hs p hp)
  · exact Weight.value_unit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ReplaySemanticDisk
