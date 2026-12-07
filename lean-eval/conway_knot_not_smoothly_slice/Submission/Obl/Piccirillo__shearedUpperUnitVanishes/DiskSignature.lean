-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSignature.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskWeightData

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskSignature.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.DiskValue

theorem gather_at {n : ℕ} (φ : Color n) (fs : List ((ℕ × ℕ) × ℕ)) (d : ℕ) :
    (gather φ fs).atDots d = fs.foldr (fun f v => (face φ d f).mul v) Weight.unit := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rcases f with ⟨⟨root,ports⟩,i⟩
    rw [List.foldr_cons,← ih]
    cases hc : atPort φ root <;> cases hd : d.testBit i <;>
      simp [gather,face,hc,hd,Signature.atDots,signsAt,Weight.mul,Int.neg_mul]

theorem signature_at {n : ℕ} (φ : Color n) (a b d : ℕ) :
    (signature φ a b).atDots d = monomial φ a b d := by
  unfold signature monomial
  split
  · exact gather_at ..
  · rfl

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.DiskValue
