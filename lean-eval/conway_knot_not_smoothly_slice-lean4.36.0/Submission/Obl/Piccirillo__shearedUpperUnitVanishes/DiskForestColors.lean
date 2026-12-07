-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskForestColors.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForest
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointMatrix

/- Ported from this LOT tree, o134/x0351 at 5eaba27, DiskForestColors.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.Forest
open Joint DiskValue

/-- A compatible lift reads at the concrete selector exactly as in the
actual seam chart. The two assumptions are the exposed_color and closed_color
laws of the certified forest. -/
theorem read_eq {n size o : ℕ} {R : Row} {S : Side} (ok : ∀ i < size, selectorOK n o R S i = true)
    (φ : Color n) (free : Color S.count) (θ : ℕ → Bool)
    (outer : ∀ i < size, ∀ j : Fin n, mate R.root i = mate R.root (mate o j.val) → θ i = φ j)
    (inner : ∀ i < size, ∀ j : Fin S.count, mate R.root i = R.closed → θ i = free j)
    (i : ℕ) (hi : i < size) : S.readColors φ free i = θ i := by
  have h := ok i hi
  let j := S.selector.getD i 0
  by_cases hj : j < n
  · have he : mate R.root i = mate R.root (mate o j) := by
      simpa only [selectorOK,show S.selector.getD i 0 < n from hj,ite_true,beq_iff_eq] using h
    exact (show S.readColors φ free i = φ ⟨j,hj⟩ from dite_eq_left hj).trans (outer i hi ⟨j,hj⟩ he).symm
  · have he : j = n ∧ S.count = 1 ∧ mate R.root i = R.closed := by
      simpa only [selectorOK,show ¬ S.selector.getD i 0 < n from hj,ite_false,Bool.and_eq_true,
        decide_eq_true_eq,beq_iff_eq,and_assoc] using h
    have hx : j-n < S.count := by omega
    change (if h : j < n then φ ⟨j,h⟩ else atPort free (j-n)) = θ i
    rw [dite_eq_right hj]
    exact (show atPort free (j-n) = free ⟨j-n,hx⟩ from dite_eq_left hx).trans (inner i hi _ he.2.2).symm

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.Forest
