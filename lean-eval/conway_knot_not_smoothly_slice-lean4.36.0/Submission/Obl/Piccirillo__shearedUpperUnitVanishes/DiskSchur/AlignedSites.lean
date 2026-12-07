-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/AlignedSites.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.RowView
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Sites

/- Ported from this LOT tree, o059/x0206 at c89802c, DiskSchur/AlignedSites.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur

abbrev RowView.Site (t : RowView) := {i : Fin t.size // t.vertexWord i.val ≠ 0}

def Stage.endIndex (S : Stage) (final : Bool) : ℕ := if final then S.count else 0

theorem Stage.ViewChecked.present_iff {S : Stage} {t : RowView} {final : Bool}
    (h : S.ViewChecked final t) (C : S.Certified) (i : Fin S.size) :
    t.vertexWord i.val ≠ 0 ↔ S.endIndex final ≤ S.retire i.val := by
  rw [h.vertices _ i.isLt]
  cases final with
  | false => simp [expectedVertex,endIndex,h.present _ i.isLt]
  | true =>
    rw [endIndex,ite_eq_left rfl,C.terminal]
    by_cases hz : S.role i.val = 0 <;> simp [expectedVertex,hz,h.present _ i.isLt]

/-- The endpoint reader and the corresponding pivot stage index exactly the
same live generators, with their original integer positions on both sides. -/
def Stage.ViewChecked.siteEquiv {S : Stage} {t : RowView} {final : Bool}
    (h : S.ViewChecked final t) (C : S.Certified) : t.Site ≃ S.Site (S.endIndex final) where
  toFun x := ⟨x.val.cast h.size,(h.present_iff C _).1 x.property⟩
  invFun x := ⟨x.val.cast h.size.symm,(h.present_iff C _).2 x.property⟩
  left_inv _ := Subtype.ext (Fin.ext rfl)
  right_inv _ := Subtype.ext (Fin.ext rfl)

theorem Stage.ViewChecked.live_word {S : Stage} {t : RowView} {final : Bool}
    (h : S.ViewChecked final t) (x : t.Site) :
    t.vertexWord x.val.val = S.rawVertexWord x.val.val := by
  have bound : x.val.val < S.size := h.size ▸ x.val.isLt
  have e := h.vertices _ bound
  by_cases gone : final = true ∧ S.role x.val.val ≠ 0
  · exact False.elim (x.property (by simpa [expectedVertex,gone] using e))
  · simpa [expectedVertex,gone] using e

theorem Stage.rawVertex_fields (S : Stage) (i : ℕ) :
    S.rawVertexWord i >>> 16 = S.rawMatching i ∧
    ((((S.rawVertexWord i / 256) % 256 : ℕ) : ℤ) - 64) = S.hom i ∧
    (((S.rawVertexWord i % 256 : ℕ) : ℤ) - 64) = S.quantum i := by
  unfold rawVertexWord hom quantum
  rw [Nat.shiftRight_eq_div_pow]
  change _ / 65536 = _ ∧ _ ∧ _
  omega

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur
