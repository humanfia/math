-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskJointMatrix.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointSound

/- Ported from this LOT tree, o134/x0351 at 54fca99, DiskJointMatrix.lean. -/

/-! Identify the numerical labels of newly internal circles with all their
color functions. This puts the crossing coefficient in the matrix form
used for the gluing of two marked colored complexes. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
open Submission.Obl.Piccirillo__leeBoundariesAreCycles
namespace DiskValue

def mask {n : ℕ} (φ : Color n) : Fin (2^n) :=
  let v := BitVec.ofBoolListLE (List.ofFn φ)
  ⟨v.toNat,by simpa [v] using v.isLt⟩

theorem labels_mask {n : ℕ} (φ : Color n) : labels n (mask φ) = φ := by
  funext i
  change (BitVec.ofBoolListLE (List.ofFn φ)).getLsbD i.val = _
  rw [BitVec.getLsbD_ofBoolListLE]
  simp [List.getD_eq_getElem?_getD,i.isLt]

theorem labels_injective (n : ℕ) : Function.Injective (fun w : Fin (2^n) => labels n w.val) := by
  intro u v h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact congrFun h ⟨i,hi⟩
  · have hn := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n ≤ i)
    rw [Nat.testBit_lt_two_pow (u.isLt.trans_le hn),Nat.testBit_lt_two_pow (v.isLt.trans_le hn)]

def labelEquiv (n : ℕ) : Fin (2^n) ≃ Color n where
  toFun w := labels n w.val
  invFun := mask
  right_inv := labels_mask
  left_inv w := labels_injective n (labels_mask (labels n w.val))

end DiskValue
namespace Joint
open DiskValue

/-- Color assignments on the old ports and crossing corners, read from the
external assignment and the chosen internal circle colors. -/
def Side.readColors {n : ℕ} (s : Side) (φ : Color n) (free : Color s.count) (i : ℕ) : Bool :=
  let k := s.selector.getD i 0
  if h : k < n then φ ⟨k,h⟩ else atPort free (k-n)

theorem Side.readColors_labels {n : ℕ} (s : Side) (φ : Color n) (u : Fin (2^s.count)) :
    s.readColors φ (labels s.count u.val) = s.color φ u.val := by
  funext i
  unfold readColors color
  dsimp only
  split <;> rename_i h
  · rfl
  · unfold atPort
    split <;> rename_i hk
    · rfl
    · symm
      apply Nat.testBit_lt_two_pow
      exact u.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))

/-- The diagonal joint map in the old boundary coloring before the new
internal circles are converted to their ordinary labels. -/
noncomputable def coloredBlock (l : Layout) (a b r s f : ℕ) (A B : Side)
    (φ : Color l.outerPorts.length) : Matrix (Color B.count) (Color A.count) ℂ := fun v u =>
  let col := A.readColors φ u
  if (List.range l.size).all (fun i => col i == B.readColors φ v i) then
    value (n := l.oldSize) (fun i => col i.val) a b f *
      value (n := l.size-l.oldSize) (fun i => col (l.oldSize+i.val)) r s 0
  else 0

theorem coloredBlock_labels (l : Layout) (a b r s f : ℕ) (A B : Side)
    (φ : Color l.outerPorts.length) (u : Fin (2^A.count)) (v : Fin (2^B.count)) :
    coloredBlock l a b r s f A B φ (labels B.count v.val) (labels A.count u.val) =
      block l a b r s f A B φ u.val v.val := by
  simp only [coloredBlock,Side.readColors_labels,block]

/-- Columns of the tensor basis are colors; rows are standard labels. -/
noncomputable def basis (n : ℕ) : Matrix (Color n) (Color n) ℂ := fun x c => tensorCoeff c x
noncomputable def dual (n : ℕ) : Matrix (Color n) (Color n) ℂ := fun c x => dualTensorCoeff c x

theorem converted (l : Layout) (a b r s f y : ℕ) (A B : Side)
    (terms : List (ℕ × ℕ × ℤ)) (ok : liftCheck l a b r s f y A B terms = true)
    (φ : Color l.outerPorts.length) (ha : fits A.matching φ = true) (hb : fits B.matching φ = true)
    (x : ℕ) (hx : x < 2^A.count) :
    output A B φ x terms =
      (basis B.count * coloredBlock l a b r s f A B φ * dual A.count)
        (labels B.count y) (labels A.count x) := by
  rw [liftCheck_sound _ _ _ _ _ _ _ _ _ _ ok φ ha hb _ hx,Matrix.mul_apply]
  rw [← (labelEquiv A.count).sum_comp]
  apply Finset.sum_congr rfl
  intro u _
  rw [Matrix.mul_apply,Finset.sum_mul,← (labelEquiv B.count).sum_comp]
  apply Finset.sum_congr rfl
  intro v _
  change _ = tensorCoeff (labels B.count v.val) (labels B.count y) *
    coloredBlock l a b r s f A B φ (labels B.count v.val) (labels A.count u.val) *
    dualTensorCoeff (labels A.count u.val) (labels A.count x)
  rw [coloredBlock_labels]
  rfl

end Joint
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
