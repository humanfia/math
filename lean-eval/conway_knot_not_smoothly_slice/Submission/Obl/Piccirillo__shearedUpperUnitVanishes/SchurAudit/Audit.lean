-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/SchurAudit/Audit.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Incidence
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.RowView

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Audit

/-- Indexed access to one term of a sparse row, with its membership proof. -/
structure Access (rows : ℕ → Row) where
  read : ℕ → ℕ → Option Term
  mem : ∀ j k t, read j k = some t → t ∈ rows j

/-- Each byte gives the ordinal of the same differential entry in the
opposite matrix reading. The full triple is checked at the selected position. -/
def visit {rows : ℕ → Row} (dst : Access rows) (keep : ℕ → Bool) (limit i : ℕ) :
    Row → ℕ → Bool
  | [], _ => true
  | a :: r, hints =>
    (if keep a.dest then a.dest < limit &&
      decide (dst.read a.dest (hints % 256) = some ⟨i,a.dots,a.coeff⟩) else true) &&
      visit dst keep limit i r (hints >>> 8)

theorem visit_mem {rows : ℕ → Row} {dst : Access rows} {keep : ℕ → Bool} {limit i : ℕ}
    {r : Row} {hints : ℕ} (h : visit dst keep limit i r hints = true) :
    ∀ a ∈ r, keep a.dest = true → a.dest < limit ∧ (⟨i,a.dots,a.coeff⟩ : Term) ∈ rows a.dest := by
  induction r generalizing hints with
  | nil => simp
  | cons x r ih =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    intro a ha keepA
    rcases List.mem_cons.mp ha with rfl | hm
    · simp only [keepA,ite_true,Bool.and_eq_true,decide_eq_true_eq] at h₁
      exact ⟨h₁.1,dst.mem _ _ _ h₁.2⟩
    · exact ih h₂ a hm keepA

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Audit
