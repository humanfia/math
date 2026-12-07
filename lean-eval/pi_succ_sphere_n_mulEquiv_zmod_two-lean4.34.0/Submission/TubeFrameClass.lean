import Mathlib
import Submission.TubeBridgeValues

/-!
# The stable frame class of the explicit tube

This file performs the group-theoretic half of the tube ledger calculation.  The
oriented full frame of the tube is the product of two plane rotations:

* the clockwise turn of the tangent/radial pair, contributing `1`; and
* the clockwise twist of the normal framing, contributing `k`.

Thus the full `SO` frame has class `k + 1`, and the one-component delta
`frameClass + 1` is `k`.  In particular the untwisted tube has delta zero and the
once-twisted tube has delta one.  The remaining geometric statement, proved
downstream, identifies this explicit frame loop with the intrinsic frame loop of
the tube fiber.
-/

noncomputable section

namespace Submission

open scoped Matrix Topology unitInterval

/-! ## Small free-loop calculus -/

variable {r : ℕ}

/-- Multiplication by a constant loop on the left does not change the free-loop
class. -/
theorem loopClassZ2_const_mul_left (g : SOGroup r)
    (γ : C(I, SOGroup r)) (hγ : γ 0 = γ 1) :
    loopClassZ2 (ContinuousMap.const I g * γ) (by
      change g * γ 0 = g * γ 1
      rw [hγ]) =
      loopClassZ2 γ hγ := by
  rw [loopClassZ2_mul (ContinuousMap.const I g) γ rfl hγ]
  simp

/-- Multiplication by a constant loop on the right does not change the
free-loop class. -/
theorem loopClassZ2_mul_const_right
    (γ : C(I, SOGroup r)) (hγ : γ 0 = γ 1) (g : SOGroup r) :
    loopClassZ2 (γ * ContinuousMap.const I g) (by
      change γ 0 * g = γ 1 * g
      rw [hγ]) =
      loopClassZ2 γ hγ := by
  rw [loopClassZ2_mul γ (ContinuousMap.const I g) hγ rfl]
  simp

/-- Pointwise conjugation by a constant preserves the free-loop class. -/
theorem loopClassZ2_const_conj (g : SOGroup r)
    (γ : C(I, SOGroup r)) (hγ : γ 0 = γ 1) :
    loopClassZ2
        ((ContinuousMap.const I g * γ) * ContinuousMap.const I g⁻¹)
        (by
          change (g * γ 0) * g⁻¹ = (g * γ 1) * g⁻¹
          rw [hγ]) =
      loopClassZ2 γ hγ := by
  rw [loopClassZ2_mul_const_right]
  exact loopClassZ2_const_mul_left g γ hγ

/-! ## Clockwise standard rotations -/

/-- The clockwise angle `t ↦ -2πkt`. -/
def tubeClockwiseAngle (k : ℕ) : C(I, ℝ) where
  toFun t := -(2 * Real.pi * (k : ℝ) * (t : ℝ))
  continuous_toFun := by fun_prop

theorem tubeClockwiseAngle_winding (k : ℕ) :
    tubeClockwiseAngle k 1 = tubeClockwiseAngle k 0 +
      2 * Real.pi * (-(k : ℤ)) := by
  change -(2 * Real.pi * (k : ℝ) * (1 : ℝ)) =
    -(2 * Real.pi * (k : ℝ) * (0 : ℝ)) +
      2 * Real.pi * (-(k : ℤ))
  push_cast
  ring

/-- The standard clockwise `k`-turn loop in the first coordinate plane. -/
def tubeClockwiseLoop (r k : ℕ) : C(I, SOGroup r) :=
  so2Loop r (tubeClockwiseAngle k)

theorem tubeClockwiseLoop_closed (r k : ℕ) :
    tubeClockwiseLoop r k 0 = tubeClockwiseLoop r k 1 :=
  so2Loop_closed r (tubeClockwiseAngle k) (-(k : ℤ))
    (by simpa only [Int.cast_neg, Int.cast_natCast] using
      tubeClockwiseAngle_winding k)

/-- A clockwise `k`-turn has the same mod-two class as `k`. -/
theorem loopClassZ2_tubeClockwiseLoop (hr : 3 ≤ r) (k : ℕ) :
    loopClassZ2 (tubeClockwiseLoop r k) (tubeClockwiseLoop_closed r k) =
      (k : ZMod 2) := by
  calc
    loopClassZ2 (tubeClockwiseLoop r k) (tubeClockwiseLoop_closed r k) =
        ((-(k : ℤ) : ℤ) : ZMod 2) :=
      loopClassZ2_so2_winding hr (tubeClockwiseAngle k) (-(k : ℤ))
        (by simpa only [Int.cast_neg, Int.cast_natCast] using
          tubeClockwiseAngle_winding k) _
    _ = (k : ZMod 2) := by
      push_cast
      exact ZMod.neg_eq_self_mod_two (k : ZMod 2)

/-! ## The factored model of the tube frame -/

variable (m k : ℕ)

/-- The angle-zero tube frame, regarded as a constant element of `SO(m+3)`. -/
def tubeInitialSO : SOGroup (m + 3) :=
  ⟨rowsMatrix (tubeFullFrame m 0 0), rowsMatrix_tubeFullFrame_mem m 0 0⟩

lemma tubeInitialSO_apply (i j : Fin (m + 3)) :
    (tubeInitialSO m : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) i j =
      if i = 0 then (if j = 1 then -1 else 0)
      else if i = 1 then (if j = 0 then 1 else 0)
      else if j = i then 1 else 0 := by
  exact tubeFullFrame_zero_apply m 0 i j

lemma tubeInitialSO_mul_apply
    (A : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) (i j : Fin (m + 3)) :
    ((tubeInitialSO m : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) * A) i j =
      if i = 0 then -A 1 j else if i = 1 then A 0 j else A i j := by
  rw [Matrix.mul_apply]
  by_cases hi0 : i = 0
  · subst i
    rw [ite_eq_left rfl]
    rw [Finset.sum_eq_single (1 : Fin (m + 3))]
    · simp [tubeInitialSO_apply]
    · intro c _ hc
      simp_all [tubeInitialSO_apply]
    · exact fun h => absurd (Finset.mem_univ (1 : Fin (m + 3))) h
  · rw [ite_eq_right hi0]
    by_cases hi1 : i = 1
    · subst i
      rw [ite_eq_left rfl]
      rw [Finset.sum_eq_single (0 : Fin (m + 3))]
      · simp [tubeInitialSO_apply]
      · intro c _ hc
        simp_all [tubeInitialSO_apply]
      · exact fun h => absurd (Finset.mem_univ (0 : Fin (m + 3))) h
    · rw [ite_eq_right hi1]
      rw [Finset.sum_eq_single i]
      · simp [tubeInitialSO_apply, hi0, hi1]
      · intro c _ hc
        simp [tubeInitialSO_apply, hi0, hi1, hc]
      · exact fun h => absurd (Finset.mem_univ i) h

lemma mul_tubeInitialSO_transpose_apply
    (A : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) (i j : Fin (m + 3)) :
    (A * (tubeInitialSO m : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ)ᵀ) i j =
      if j = 0 then -A i 1 else if j = 1 then A i 0 else A i j := by
  rw [Matrix.mul_apply]
  by_cases hj0 : j = 0
  · subst j
    rw [ite_eq_left rfl]
    rw [Finset.sum_eq_single (1 : Fin (m + 3))]
    · simp [Matrix.transpose_apply, tubeInitialSO_apply]
    · intro c _ hc
      simp [Matrix.transpose_apply, tubeInitialSO_apply, hc]
    · exact fun h => absurd (Finset.mem_univ (1 : Fin (m + 3))) h
  · rw [ite_eq_right hj0]
    by_cases hj1 : j = 1
    · subst j
      rw [ite_eq_left rfl]
      rw [Finset.sum_eq_single (0 : Fin (m + 3))]
      · simp [Matrix.transpose_apply, tubeInitialSO_apply]
      · intro c _ hc
        simp [Matrix.transpose_apply, tubeInitialSO_apply, hc]
      · exact fun h => absurd (Finset.mem_univ (0 : Fin (m + 3))) h
    · rw [ite_eq_right hj1]
      rw [Finset.sum_eq_single j]
      · simp [Matrix.transpose_apply, tubeInitialSO_apply, hj0, hj1]
      · intro c _ hc
        simp [Matrix.transpose_apply, tubeInitialSO_apply, hj0, hj1, hc]
      · exact fun h => absurd (Finset.mem_univ j) h

lemma mul_tubeInitialSO_apply
    (A : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) (i j : Fin (m + 3)) :
    (A * (tubeInitialSO m : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ)) i j =
      if j = 0 then A i 1 else if j = 1 then -A i 0 else A i j := by
  rw [Matrix.mul_apply]
  by_cases hj0 : j = 0
  · subst j
    rw [ite_eq_left rfl]
    rw [Finset.sum_eq_single (1 : Fin (m + 3))]
    · simp [tubeInitialSO_apply]
    · intro c _ hc
      by_cases hc0 : c = 0
      · subst c; simp [tubeInitialSO_apply]
      · by_cases hc1 : c = 1
        · exact (hc hc1).elim
        · simp [tubeInitialSO_apply, hc0, hc1]
          intro h
          exact (hc0 h.symm).elim
    · exact fun h => absurd (Finset.mem_univ (1 : Fin (m + 3))) h
  · rw [ite_eq_right hj0]
    by_cases hj1 : j = 1
    · subst j
      rw [ite_eq_left rfl]
      rw [Finset.sum_eq_single (0 : Fin (m + 3))]
      · simp [tubeInitialSO_apply]
      · intro c _ hc
        by_cases hc0 : c = 0
        · exact (hc hc0).elim
        · by_cases hc1 : c = 1
          · subst c; simp [tubeInitialSO_apply]
          · simp [tubeInitialSO_apply, hc0, hc1]
            intro h
            exact (hc1 h.symm).elim
      · exact fun h => absurd (Finset.mem_univ (0 : Fin (m + 3))) h
    · rw [ite_eq_right hj1]
      rw [Finset.sum_eq_single j]
      · simp [tubeInitialSO_apply, hj0, hj1]
      · intro c _ hc
        by_cases hc0 : c = 0
        · subst c
          simp [tubeInitialSO_apply]
          intro h
          exact (hj1 h).elim
        · by_cases hc1 : c = 1
          · subst c
            simp [tubeInitialSO_apply]
            intro h
            exact (hj0 h).elim
          · simp [tubeInitialSO_apply, hc0, hc1, hc, Ne.symm hc]
      · exact fun h => absurd (Finset.mem_univ j) h

lemma tubeInitialSO_inv_coe :
    (((tubeInitialSO m)⁻¹ : SOGroup (m + 3)) :
        Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) =
      (tubeInitialSO m : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ)ᵀ := by
  let Q := tubeInitialSO m
  have horth :
      (Q : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) *
          (Q : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin (m + 3)) ℝ).mp
      ((Matrix.mem_specialOrthogonalGroup_iff.mp Q.2).1)
  have htrans :
      (Q : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ)ᵀ ∈
        Matrix.specialOrthogonalGroup (Fin (m + 3)) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    constructor
    · rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
      exact mul_eq_one_comm.mp horth
    · rw [Matrix.det_transpose]
      exact (Matrix.mem_specialOrthogonalGroup_iff.mp Q.2).2
  have hmul : Q * ⟨(Q : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ)ᵀ, htrans⟩ = 1 :=
    Subtype.ext horth
  have hinv := eq_inv_of_mul_eq_one_right hmul
  exact congrArg Subtype.val hinv.symm

lemma sum_two_ite {a b : Fin (m + 3)} (hab : a ≠ b)
    (f g : Fin (m + 3) → ℝ) :
    ∑ x, (if x = a then f x else if x = b then g x else 0) = f a + g b := by
  classical
  calc
    ∑ x, (if x = a then f x else if x = b then g x else 0) =
        ∑ x, ((if x = a then f x else 0) + (if x = b then g x else 0)) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hxa : x = a
      · subst x
        simp [hab]
      · simp [hxa]
    _ = f a + g b := by simp [Finset.sum_add_distrib]

/-- Conjugating the standard first-plane rotation by `swapRotSO` moves it to the
`(e₀,e_last)` plane. -/
def tubeLastPlaneLoop : C(I, SOGroup (m + 3)) :=
  (ContinuousMap.const I (swapRotSO m) * tubeClockwiseLoop (m + 3) k) *
    ContinuousMap.const I (swapRotSO m)⁻¹

theorem tubeLastPlaneLoop_closed :
    tubeLastPlaneLoop m k 0 = tubeLastPlaneLoop m k 1 := by
  simp only [tubeLastPlaneLoop, ContinuousMap.mul_apply, ContinuousMap.const_apply]
  rw [tubeClockwiseLoop_closed]

lemma tubeLastPlaneLoop_coe (t : I) :
    (tubeLastPlaneLoop m k t :
        Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) =
      twistMat m (tubeClockwiseAngle k t) := by
  change swapRotMat m * rotBlock (m + 3) (tubeClockwiseAngle k t) *
      (swapRotMat m)ᵀ = _
  rw [rotBlock_eq_rotAmbient]
  rfl

/-- A second constant conjugation moves the twist plane to `(e₁,e_last)`, the
plane in which the normal vector of the tube twists. -/
def tubeNormalTwistLoop : C(I, SOGroup (m + 3)) :=
  (ContinuousMap.const I (tubeInitialSO m) * tubeLastPlaneLoop m k) *
    ContinuousMap.const I (tubeInitialSO m)⁻¹

theorem tubeNormalTwistLoop_closed :
    tubeNormalTwistLoop m k 0 = tubeNormalTwistLoop m k 1 := by
  simp only [tubeNormalTwistLoop, ContinuousMap.mul_apply,
    ContinuousMap.const_apply]
  rw [tubeLastPlaneLoop_closed]

lemma tubeNormalTwistLoop_coe (t : I) :
    (tubeNormalTwistLoop m k t :
        Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) =
      (tubeInitialSO m : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) *
        twistMat m (tubeClockwiseAngle k t) *
          (tubeInitialSO m : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ)ᵀ := by
  change (tubeInitialSO m : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) *
      (tubeLastPlaneLoop m k t : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) *
        (((tubeInitialSO m)⁻¹ : SOGroup (m + 3)) :
          Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) = _
  rw [tubeLastPlaneLoop_coe, tubeInitialSO_inv_coe]

lemma tubeNormalTwistLoop_apply (t : I) (i j : Fin (m + 3)) :
    (tubeNormalTwistLoop m k t :
        Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) i j =
      if i = 1 then
        (if j = 1 then Real.cos (tubeClockwiseAngle k t)
          else if j = Fin.last (m + 2) then
            -Real.sin (tubeClockwiseAngle k t) else 0)
      else if i = Fin.last (m + 2) then
        (if j = 1 then Real.sin (tubeClockwiseAngle k t)
          else if j = Fin.last (m + 2) then
            Real.cos (tubeClockwiseAngle k t) else 0)
      else if j = i then 1 else 0 := by
  rw [tubeNormalTwistLoop_coe]
  rw [mul_tubeInitialSO_transpose_apply]
  simp_rw [tubeInitialSO_mul_apply]
  by_cases hi0 : i = 0
  · subst i
    by_cases hj0 : j = 0 <;> by_cases hj1 : j = 1 <;>
      by_cases hjl : j = Fin.last (m + 2) <;>
      simp [twistMat_entries, hj0, hj1, hjl, lastA_ne_zero,
        lastA_ne_one, Ne.symm lastA_ne_zero, Ne.symm lastA_ne_one]
  · by_cases hi1 : i = 1
    · subst i
      by_cases hj0 : j = 0 <;> by_cases hj1 : j = 1 <;>
        by_cases hjl : j = Fin.last (m + 2) <;>
        simp [twistMat_entries, hj0, hj1, hjl, lastA_ne_zero,
          lastA_ne_one, Ne.symm lastA_ne_zero, Ne.symm lastA_ne_one]
    · by_cases hil : i = Fin.last (m + 2)
      · subst i
        by_cases hj0 : j = 0 <;> by_cases hj1 : j = 1 <;>
          by_cases hjl : j = Fin.last (m + 2) <;>
          simp [twistMat_entries, hj0, hj1, hjl, lastA_ne_zero,
            lastA_ne_one, Ne.symm lastA_ne_zero, Ne.symm lastA_ne_one]
      · have hi0' : (0 : Fin (m + 3)) ≠ i := Ne.symm hi0
        have hi1' : (1 : Fin (m + 3)) ≠ i := Ne.symm hi1
        by_cases hj0 : j = 0 <;> by_cases hj1 : j = 1 <;>
          by_cases hji : j = i <;>
          simp_all [twistMat_entries]

/-- The clockwise tangent/radial turn, followed by the angle-zero frame. -/
def tubeTangentLoop : C(I, SOGroup (m + 3)) :=
  tubeClockwiseLoop (m + 3) 1 * ContinuousMap.const I (tubeInitialSO m)

theorem tubeTangentLoop_closed :
    tubeTangentLoop m 0 = tubeTangentLoop m 1 := by
  simp only [tubeTangentLoop, ContinuousMap.mul_apply,
    ContinuousMap.const_apply]
  rw [tubeClockwiseLoop_closed]

lemma tubeTangentLoop_coe (t : I) :
    (tubeTangentLoop m t :
        Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) =
      rowsMatrix (tubeFullFrame m 0 (2 * Real.pi * (t : ℝ))) := by
  change rotBlock (m + 3) (tubeClockwiseAngle 1 t) *
      (tubeInitialSO m : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) = _
  rw [rotBlock_eq_rotAmbient]
  ext i j
  rw [mul_tubeInitialSO_apply, rowsMatrix, Matrix.of_apply,
    tubeFullFrame_apply, rotAmbient_apply]
  by_cases hi0 : i = 0 <;> by_cases hi1 : i = 1 <;>
    by_cases hil : i = Fin.last (m + 2) <;>
    by_cases hj0 : j = 0 <;> by_cases hj1 : j = 1 <;>
    by_cases hjl : j = Fin.last (m + 2) <;> by_cases hji : j = i <;>
    simp_all [eq_comm, tubeClockwiseAngle, rotAmbient_apply, Real.sin_neg, Real.cos_neg,
      lastA_ne_zero, lastA_ne_one, Ne.symm lastA_ne_zero,
      Ne.symm lastA_ne_one]

/-- The factorized `SO(m+3)` model of the explicit full tube frame. -/
def tubeFrameModelLoop : C(I, SOGroup (m + 3)) :=
  tubeNormalTwistLoop m k * tubeTangentLoop m

theorem tubeFrameModelLoop_closed :
    tubeFrameModelLoop m k 0 = tubeFrameModelLoop m k 1 := by
  simp only [tubeFrameModelLoop, ContinuousMap.mul_apply]
  rw [tubeNormalTwistLoop_closed, tubeTangentLoop_closed]

lemma tubeNormalTwistLoop_mul_apply (t : I)
    (A : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) (i j : Fin (m + 3)) :
    ((tubeNormalTwistLoop m k t :
        Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) * A) i j =
      if i = 1 then
        Real.cos (tubeClockwiseAngle k t) * A 1 j -
          Real.sin (tubeClockwiseAngle k t) * A (Fin.last (m + 2)) j
      else if i = Fin.last (m + 2) then
        Real.sin (tubeClockwiseAngle k t) * A 1 j +
          Real.cos (tubeClockwiseAngle k t) * A (Fin.last (m + 2)) j
      else A i j := by
  rw [Matrix.mul_apply]
  by_cases hi1 : i = 1
  · subst i
    rw [ite_eq_left rfl]
    simp only [tubeNormalTwistLoop_apply]
    simpa [sub_eq_add_neg] using
      sum_two_ite (m := m) (Ne.symm lastA_ne_one)
        (fun x => Real.cos (tubeClockwiseAngle k t) * A x j)
        (fun x => -(Real.sin (tubeClockwiseAngle k t) * A x j))
  · rw [ite_eq_right hi1]
    by_cases hil : i = Fin.last (m + 2)
    · subst i
      rw [ite_eq_left rfl]
      simp only [tubeNormalTwistLoop_apply]
      simp only [ite_eq_right lastA_ne_one]
      simpa using
        sum_two_ite (m := m) (Ne.symm lastA_ne_one)
          (fun x => Real.sin (tubeClockwiseAngle k t) * A x j)
          (fun x => Real.cos (tubeClockwiseAngle k t) * A x j)
    · rw [ite_eq_right hil]
      simp only [tubeNormalTwistLoop_apply]
      simp [hi1, hil]

/-! ## Identification with the derivative frame -/

/-- The actual derivative frame loop, traversing the standard circle once
counterclockwise while the intrinsic oriented flow points clockwise. -/
def tubeFrameLoop : C(I, SOGroup (m + 3)) where
  toFun t :=
    ⟨rowsMatrix (tubeFullFrame m k (2 * Real.pi * (t : ℝ))),
      rowsMatrix_tubeFullFrame_mem m k _⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_matrix
    intro i j
    simp only [rowsMatrix, Matrix.of_apply, tubeFullFrame_apply]
    split_ifs <;> fun_prop

@[simp] lemma tubeFrameLoop_apply (t : I) :
    (tubeFrameLoop m k t : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) =
      rowsMatrix (tubeFullFrame m k (2 * Real.pi * (t : ℝ))) :=
  rfl

theorem tubeFrameLoop_closed : tubeFrameLoop m k 0 = tubeFrameLoop m k 1 := by
  apply Subtype.ext
  rw [tubeFrameLoop_apply, tubeFrameLoop_apply]
  simp only [Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero, mul_one]
  ext i j
  change tubeFullFrame m k 0 i j = tubeFullFrame m k (2 * Real.pi) i j
  rw [tubeFullFrame_apply, tubeFullFrame_apply]
  have hsin : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
    convert Real.sin_add_nat_mul_two_pi 0 k using 1 <;> simp <;> ring
  have hcos : Real.cos ((k : ℝ) * (2 * Real.pi)) = 1 := by
    simpa using Real.cos_nat_mul_two_pi k
  simp [Real.sin_two_pi, Real.cos_two_pi, hsin, hcos]

/-- Exact matrix factorization of the derivative frame into the normal twist and
the tangent/radial turn. -/
theorem tubeFrameModelLoop_eq_tubeFrameLoop :
    tubeFrameModelLoop m k = tubeFrameLoop m k := by
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  change ((tubeNormalTwistLoop m k t :
      Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) *
        (tubeTangentLoop m t :
          Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ)) =
    rowsMatrix (tubeFullFrame m k (2 * Real.pi * (t : ℝ)))
  ext i j
  rw [tubeNormalTwistLoop_mul_apply, tubeTangentLoop_coe]
  simp only [rowsMatrix, Matrix.of_apply]
  by_cases hi0 : i = 0 <;> by_cases hi1 : i = 1 <;>
    by_cases hil : i = Fin.last (m + 2) <;>
    by_cases hj0 : j = 0 <;> by_cases hj1 : j = 1 <;>
    by_cases hjl : j = Fin.last (m + 2) <;> by_cases hji : j = i <;>
    simp_all [eq_comm, tubeClockwiseAngle, tubeFrameLoop, tubeFullFrame_apply,
      Real.sin_neg, Real.cos_neg, lastA_ne_zero, lastA_ne_one,
      Ne.symm lastA_ne_zero, Ne.symm lastA_ne_one]
  all_goals try ring
  all_goals exact Or.inl True.intro

/-- The factorized tube frame has class `k+1`. -/
theorem loopClassZ2_tubeFrameModelLoop :
    loopClassZ2 (tubeFrameModelLoop m k) (tubeFrameModelLoop_closed m k) =
      (k : ZMod 2) + 1 := by
  have hr : 3 ≤ m + 3 := by omega
  have hlast :
      loopClassZ2 (tubeLastPlaneLoop m k) (tubeLastPlaneLoop_closed m k) =
        (k : ZMod 2) := by
    simpa only [tubeLastPlaneLoop] using
      (loopClassZ2_const_conj (swapRotSO m)
      (tubeClockwiseLoop (m + 3) k)
      (tubeClockwiseLoop_closed (m + 3) k)).trans
        (loopClassZ2_tubeClockwiseLoop hr k)
  have hnormal :
      loopClassZ2 (tubeNormalTwistLoop m k)
          (tubeNormalTwistLoop_closed m k) = (k : ZMod 2) := by
    simpa only [tubeNormalTwistLoop] using
      (loopClassZ2_const_conj (tubeInitialSO m)
      (tubeLastPlaneLoop m k) (tubeLastPlaneLoop_closed m k)).trans hlast
  have htangent :
      loopClassZ2 (tubeTangentLoop m) (tubeTangentLoop_closed m) = 1 := by
    simpa only [tubeTangentLoop] using
      (loopClassZ2_mul_const_right
      (tubeClockwiseLoop (m + 3) 1)
      (tubeClockwiseLoop_closed (m + 3) 1) (tubeInitialSO m)).trans
        (by simpa using loopClassZ2_tubeClockwiseLoop hr 1)
  simpa only [tubeFrameModelLoop, hnormal, htangent] using
    loopClassZ2_mul (tubeNormalTwistLoop m k) (tubeTangentLoop m)
      (tubeNormalTwistLoop_closed m k) (tubeTangentLoop_closed m)
      (tubeFrameModelLoop_closed m k)

/-- Adding the one-component term cancels the tangent turn, leaving precisely
the normal twist parity. -/
theorem tubeFrameModelDelta :
    loopClassZ2 (tubeFrameModelLoop m k) (tubeFrameModelLoop_closed m k) + 1 =
      (k : ZMod 2) := by
  rw [loopClassZ2_tubeFrameModelLoop]
  change (k : ZMod 2) + 1 + 1 = (k : ZMod 2)
  have htwo : (1 + 1 : ZMod 2) = 0 := by decide
  rw [add_assoc, htwo, add_zero]

/-- The genuine tube derivative frame has class `k+1`. -/
theorem loopClassZ2_tubeFrameLoop :
    loopClassZ2 (tubeFrameLoop m k) (tubeFrameLoop_closed m k) =
      (k : ZMod 2) + 1 := by
  apply (loopClassZ2_congr_fun (tubeFrameLoop_closed m k)
    (tubeFrameModelLoop_closed m k)
    (tubeFrameModelLoop_eq_tubeFrameLoop m k).symm).trans
  exact loopClassZ2_tubeFrameModelLoop m k

/-- The one-component delta of the actual tube frame is the twist parity `k`. -/
theorem tubeFrameDelta :
    loopClassZ2 (tubeFrameLoop m k) (tubeFrameLoop_closed m k) + 1 =
      (k : ZMod 2) := by
  rw [loopClassZ2_tubeFrameLoop]
  have htwo : (1 + 1 : ZMod 2) = 0 := by decide
  rw [add_assoc, htwo, add_zero]

end Submission
