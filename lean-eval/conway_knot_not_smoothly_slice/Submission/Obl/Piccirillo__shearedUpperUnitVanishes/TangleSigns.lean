-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/TangleSigns.lean.
import Submission.Lib.LeeCubeSigns
import Submission.Lib.LeeMovieRank

/-! Adapted from x0206's TangleSigns on this LOT tree (o059).
The tensor differential at a new crossing uses the homological degree of
the previously scanned crossings. This degree has already been shifted by the
number of negative crossings. The frozen cube uses the original crossing order
and the unshifted number of one-resolutions. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.TangleSigns

open Submission.Lib.LeeCubeSigns
open scoped Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

def before {X : Type*} [Fintype X] [LinearOrder X] (bits : X → Bool) (j : X) : ℕ :=
  Nat.card {k : X // k < j ∧ bits k = true}

/-- Sign from the signed homological degree of the prefix in the scan order. -/
def scanSign (order : I ≃ J) (negative s : I → Bool) (j : I) : ℚ :=
  (-1) ^ ((before (s ∘ order.symm) (order j) : ℤ) - before (negative ∘ order.symm) (order j))

def shiftSign (order : I ≃ J) (negative s : I → Bool) : ℚ :=
  ∏ j ∈ Finset.univ.filter (fun j => s j = true), (-1 : ℚ) ^ before (negative ∘ order.symm) (order j)

/-- Changing signs of basis elements accounts for the negative homological
shifts and the permutation of crossings. -/
def basisSign (order : I ≃ J) (negative s : I → Bool) : ℚ :=
  cubePermutationSign order s * shiftSign order negative s

private theorem sign_sq (n : ℕ) : (-1 : ℚ)^n * (-1)^n = 1 := by
  rw [← mul_pow]; norm_num

theorem basisSign_sq (order : I ≃ J) (negative s : I → Bool) :
    basisSign order negative s * basisSign order negative s = 1 := by
  have h : shiftSign order negative s * shiftSign order negative s = 1 := by
    rw [shiftSign,← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun _ _ => sign_sq _
  calc
    _ = (cubePermutationSign order s * cubePermutationSign order s) *
        (shiftSign order negative s * shiftSign order negative s) := by unfold basisSign; ring
    _ = _ := by rw [cubePermutationSign_sq,h,mul_one]

private theorem shift_edge (order : I ≃ J) (negative s t : I → Bool) (j : I)
    (lo : s j = false) (hi : t j = true) (off : ∀ k ≠ j, s k = t k) :
    shiftSign order negative t = shiftSign order negative s *
      (-1 : ℚ)^before (negative ∘ order.symm) (order j) := by
  have eq : Finset.univ.filter (fun k => t k = true) =
      insert j (Finset.univ.filter (fun k => s k = true)) := by
    ext k
    by_cases h : k = j
    · simp [h,hi]
    · simp [h,off k h]
  have hn : j ∉ Finset.univ.filter (fun k => s k = true) := by simp [lo]
  rw [shiftSign,shiftSign,eq,Finset.prod_insert hn,mul_comm]

omit [Fintype I] [LinearOrder I] in
private theorem scanSign_eq (order : I ≃ J) (negative s : I → Bool) (j : I) :
    scanSign order negative s j = (-1 : ℚ)^before (s ∘ order.symm) (order j) *
      (-1 : ℚ)^before (negative ∘ order.symm) (order j) := by
  rw [scanSign,zpow_sub₀ (by norm_num : (-1 : ℚ) ≠ 0)]
  simp [div_eq_mul_inv,← inv_pow]

theorem basisSign_edge (order : I ≃ J) (negative s t : I → Bool) (j : I)
    (lo : s j = false) (hi : t j = true) (off : ∀ k ≠ j, s k = t k) :
    basisSign order negative t * scanSign order negative s j =
      basisSign order negative s * (-1 : ℚ)^before s j := by
  have h := cube_sign_reindex order s t j lo hi off
  change cubePermutationSign order t * (-1 : ℚ)^before (s ∘ order.symm) (order j) =
    cubePermutationSign order s * (-1 : ℚ)^before s j at h
  unfold basisSign
  rw [shift_edge order negative s t j lo hi off,scanSign_eq]
  calc
    _ = (cubePermutationSign order t * (-1 : ℚ)^before (s ∘ order.symm) (order j)) *
        shiftSign order negative s *
        ((-1 : ℚ)^before (negative ∘ order.symm) (order j) *
         (-1 : ℚ)^before (negative ∘ order.symm) (order j)) := by ring
    _ = _ := by rw [h,sign_sq,mul_one]; ring

/-- Normalize at the oriented resolution. Every ordinary or colored label at
this resolution, including the marked unit coordinate, has coefficient one. -/
def markedSign (order : I ≃ J) (negative s : I → Bool) : ℚ :=
  basisSign order negative negative * basisSign order negative s

theorem marked_vertical (order : I ≃ J) (negative : I → Bool) :
    markedSign order negative negative = 1 := basisSign_sq order negative negative

theorem marked_edge (order : I ≃ J) (negative s t : I → Bool) (j : I)
    (lo : s j = false) (hi : t j = true) (off : ∀ k ≠ j, s k = t k) :
    markedSign order negative t * scanSign order negative s j =
      markedSign order negative s * (-1 : ℚ)^before s j := by
  simp only [markedSign,mul_assoc,basisSign_edge order negative s t j lo hi off]

theorem marked_sq (order : I ≃ J) (negative s : I → Bool) :
    markedSign order negative s * markedSign order negative s = 1 := by
  calc
    _ = (basisSign order negative negative * basisSign order negative negative) *
        (basisSign order negative s * basisSign order negative s) := by unfold markedSign; ring
    _ = _ := by rw [basisSign_sq,basisSign_sq,mul_one]

open Submission.Lib.LeeMovieRank Submission.Lib.RibbonPresentation

variable {d : Diagram}

/-- The ordinary-label Lee coefficient with the scan's tensor-product signs. -/
def scanCoefficient (order : Crossing d ≃ J) (a z : Enhancement d) : ℚ :=
  ∑ j : Crossing d, if cubeEdge j a.1 z.1 ∧ saddleLabels j a z then
    scanSign order (oriented d) a.1 j else 0

theorem coefficient_intertwine (order : Crossing d ≃ J) (a z : Enhancement d) :
    markedSign order (oriented d) z.1 * scanCoefficient order a z =
      markedSign order (oriented d) a.1 * coefficient a z := by
  delta scanCoefficient coefficient
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : cubeEdge j a.1 z.1 ∧ saddleLabels j a z
  · simp only [h]
    exact marked_edge order _ _ _ j h.1.1 h.1.2.1 h.1.2.2
  · simp [h]

/-- Both orientation rows are fixed by the sign change, for every labeling of
an arbitrary nonempty braid diagram. -/
theorem orientation_fixed (order : Crossing d ≃ J) (hn : 0 < d.word.length)
    (side : Bool) (a : Basis d 0) :
    orientationRows d hn side a * markedSign order (oriented d) a.val.1 =
      orientationRows d hn side a := by
  by_cases h : a.val.1 = oriented d
  · rw [h,marked_vertical,mul_one]
  · delta orientationRows
    simp [h]

/-- Transport a cochain evaluated on any selected family of enhancements,
including a homogeneous quantum-degree block of the ordinary differential. -/
theorem coboundary_sum {X : Type*} [Fintype X] (order : Crossing d ≃ J)
    (row : X → Enhancement d) (w : X → ℚ) (a : Enhancement d) :
    ∑ x, coefficient a (row x) * (markedSign order (oriented d) (row x).1 * w x) =
      markedSign order (oriented d) a.1 * ∑ x, scanCoefficient order a (row x) * w x := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  let g := markedSign order (oriented d)
  have h := coefficient_intertwine order a (row x)
  change g (row x).1 * scanCoefficient order a (row x) = g a.1 * coefficient a (row x) at h
  change coefficient a (row x) * (g (row x).1 * w x) = g a.1 * (scanCoefficient order a (row x) * w x)
  calc
    _ = g a.1 * (g a.1 * coefficient a (row x)) * (g (row x).1 * w x) := by
      rw [← mul_assoc (g a.1) (g a.1),show g a.1 * g a.1 = 1 from marked_sq _ _ _,one_mul]
    _ = (g (row x).1 * g (row x).1) * (g a.1 * (scanCoefficient order a (row x) * w x)) := by
      rw [← h]; ring
    _ = _ := by rw [show g (row x).1 * g (row x).1 = 1 from marked_sq _ _ _,one_mul]

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.TangleSigns
