-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ResolutionGluingSplit.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ResolutionGluing

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ResolutionGluing

universe u
variable {B L R I A : Type u} {p : B → L} {q : B → R}
  (s : L ≃ I ⊕ A) (a : B → A) (hp : ∀ b, s (p b) = .inr (a b))

private def classMap : I ⊕ A → I ⊕ Glued a q := Sum.map id (leftComponent a q)

private def separate : Glued p q → I ⊕ Glued a q :=
  (compatibleLabels p q _).symm ⟨(classMap a ∘ s,Sum.inr ∘ rightComponent a q),by
    intro b
    change classMap a (s (p b)) = Sum.inr _
    rw [hp]
    exact congrArg Sum.inr (at_port a q b)⟩

private def joinOuter : Glued a q → Glued p q :=
  (compatibleLabels a q _).symm ⟨(fun c => leftComponent p q (s.symm (.inr c)),rightComponent p q),by
    intro b
    change leftComponent p q (s.symm (.inr (a b))) = _
    rw [← hp,s.symm_apply_apply]
    exact at_port p q b⟩

private def rejoin : I ⊕ Glued a q → Glued p q :=
  Sum.elim (fun c => leftComponent p q (s.symm (.inl c))) (joinOuter s a hp)

private theorem rejoinClass (x : I ⊕ A) :
    rejoin s a hp (classMap a x) = leftComponent p q (s.symm x) := by
  cases x <;> rfl

/-- An old circle that meets no attaching port remains a separate summand
after the next local gluing. -/
def splitUnused : Glued p q ≃ I ⊕ Glued a q where
  toFun := separate s a hp
  invFun := rejoin s a hp
  left_inv x := by
    induction x using Quot.ind with
    | _ v =>
      rcases v with l | r
      · change rejoin s a hp (classMap a (s l)) = _
        rw [rejoinClass,s.symm_apply_apply]
        rfl
      · rfl
  right_inv x := by
    rcases x with i | z
    · change classMap a (s (s.symm (.inl i))) = _
      rw [s.apply_symm_apply]
      rfl
    · induction z using Quot.ind with
      | _ v =>
        rcases v with b | r
        · change classMap a (s (s.symm (.inr b))) = _
          rw [s.apply_symm_apply]
          rfl
        · rfl

theorem split_left (x : L) : splitUnused s a hp (leftComponent p q x) =
    (s x).map id (leftComponent a q) := rfl

theorem split_right (x : R) : splitUnused s a hp (rightComponent p q x) =
    .inr (rightComponent a q x) := rfl

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ResolutionGluing
