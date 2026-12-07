import Submission.ConcreteZeroPairCassiniWinding
import Submission.CodomainEquivDelta

/-!
# The Cassini coefficient as a normal-plane loop in `SO`

The complex coefficient multiplying the first two normal rows acts in the
`(1,2)` row plane of the full intrinsic frame (row `0` is the tangent).  This
file packages that action as an element of `SO(m+3)`, and identifies the
standard angle loops by conjugating the usual `(0,1)` rotation with a fixed
three-cycle of the first three coordinates.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace Submission
namespace ConcreteZeroPairCassiniCoefficientSO

open Set Function Matrix
open scoped Topology Matrix unitInterval

/-! ## A conformal block in the first two normal rows -/

/-- The full-frame block `diag(1, [[a,-b],[b,a]], 1, ..., 1)`.
The natural-number parameter counts the rows after the leading three. -/
def fullCoefficientBlock : (k : ℕ) → ℝ → ℝ →
    Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ
  | 0, a, b => !![(1 : ℝ), 0, 0; 0, a, -b; 0, b, a]
  | k + 1, a, b => incMatrix (fullCoefficientBlock k a b)

theorem fullCoefficientBlock_det : ∀ k a b,
    (fullCoefficientBlock k a b).det = a ^ 2 + b ^ 2
  | 0, a, b => by
      rw [fullCoefficientBlock, Matrix.det_fin_three]
      simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.head_fin_const,
        Matrix.of_apply, Matrix.vecHead, Matrix.vecTail,
        Function.comp_apply, Matrix.cons_val_fin_one, Matrix.empty_val',
        Fin.succ_zero_eq_one]
      ring
  | k + 1, a, b => by
      rw [fullCoefficientBlock, incMatrix_det,
        fullCoefficientBlock_det k a b]

theorem fullCoefficientBlock_mul_transpose_of_normSq_one : ∀ k a b,
    a ^ 2 + b ^ 2 = 1 →
      fullCoefficientBlock k a b * (fullCoefficientBlock k a b)ᵀ = 1
  | 0, a, b, h => by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [fullCoefficientBlock, Matrix.mul_apply, Fin.sum_univ_three,
          Matrix.transpose_apply, Matrix.one_apply] <;> nlinarith
  | k + 1, a, b, h => by
      rw [fullCoefficientBlock, incMatrix_transpose, incMatrix_mul,
        fullCoefficientBlock_mul_transpose_of_normSq_one k a b h,
        incMatrix_one]

theorem fullCoefficientBlock_mem_specialOrthogonalGroup
    (k : ℕ) {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    fullCoefficientBlock k a b ∈
      Matrix.specialOrthogonalGroup (Fin (k + 3)) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  exact ⟨(Matrix.mem_orthogonalGroup_iff _ _).mpr
      (fullCoefficientBlock_mul_transpose_of_normSq_one k a b h),
    (fullCoefficientBlock_det k a b).trans h⟩

theorem continuous_fullCoefficientBlock (k : ℕ) :
    Continuous fun p : ℝ × ℝ => fullCoefficientBlock k p.1 p.2 := by
  induction k with
  | zero =>
      apply continuous_matrix
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [fullCoefficientBlock] <;> fun_prop
  | succ k ih =>
      show Continuous fun p : ℝ × ℝ =>
        incMatrix (fullCoefficientBlock k p.1 p.2)
      exact (ih.matrix_fromBlocks continuous_const continuous_const
        continuous_const).matrix_submatrix _ _

/-! ## Normalization of a nonzero coefficient -/

def coefficientNorm (a b : ℝ) : ℝ := Real.sqrt (a ^ 2 + b ^ 2)

theorem coefficientNorm_pos {a b : ℝ} (h : 0 < a ^ 2 + b ^ 2) :
    0 < coefficientNorm a b :=
  Real.sqrt_pos.2 h

theorem coefficientNorm_sq {a b : ℝ} (h : 0 < a ^ 2 + b ^ 2) :
    coefficientNorm a b ^ 2 = a ^ 2 + b ^ 2 :=
  Real.sq_sqrt h.le

theorem normalized_coefficient_normSq {a b : ℝ}
    (h : 0 < a ^ 2 + b ^ 2) :
    (a / coefficientNorm a b) ^ 2 +
        (b / coefficientNorm a b) ^ 2 = 1 := by
  have hr := coefficientNorm_pos h
  rw [div_pow, div_pow, ← add_div, coefficientNorm_sq h]
  exact div_self h.ne'

/-- A nonzero complex coefficient, normalized and inserted in the first two
normal rows of the full frame. -/
def coefficientSO (k : ℕ) (a b : ℝ) (h : 0 < a ^ 2 + b ^ 2) :
    SOGroup (k + 3) :=
  ⟨fullCoefficientBlock k (a / coefficientNorm a b)
      (b / coefficientNorm a b),
    fullCoefficientBlock_mem_specialOrthogonalGroup k
      (normalized_coefficient_normSq h)⟩

@[simp] theorem coefficientSO_coe (k : ℕ) (a b : ℝ)
    (h : 0 < a ^ 2 + b ^ 2) :
    ((coefficientSO k a b h : SOGroup (k + 3)) :
        Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ) =
      fullCoefficientBlock k (a / coefficientNorm a b)
        (b / coefficientNorm a b) := rfl

theorem continuous_coefficientSO {T : Type*} [TopologicalSpace T]
    (k : ℕ) {a b : T → ℝ} (ha : Continuous a) (hb : Continuous b)
    (h : ∀ t, 0 < a t ^ 2 + b t ^ 2) :
    Continuous fun t => coefficientSO k (a t) (b t) (h t) := by
  apply Continuous.subtype_mk
  have hnorm : Continuous fun t => coefficientNorm (a t) (b t) := by
    unfold coefficientNorm
    fun_prop
  have hp := (ha.div hnorm
      (fun t => (coefficientNorm_pos (h t)).ne')).prodMk
    (hb.div hnorm (fun t => (coefficientNorm_pos (h t)).ne'))
  change Continuous ((fun p : ℝ × ℝ =>
      fullCoefficientBlock k p.1 p.2) ∘ fun t =>
        (a t / coefficientNorm (a t) (b t),
          b t / coefficientNorm (a t) (b t)))
  exact (continuous_fullCoefficientBlock k).comp hp

/-- Continuous-map wrapper for a nonvanishing coefficient.  Keeping the
nonvanishing witness as one named argument avoids expensive proof-term
conversion every time this construction is used as a field of a structure. -/
def coefficientSOMap {T : Type*} [TopologicalSpace T] (k : ℕ)
    (a b : C(T, ℝ)) (h : ∀ t, 0 < a t ^ 2 + b t ^ 2) :
    C(T, SOGroup (k + 3)) where
  toFun t := coefficientSO k (a t) (b t) (h t)
  continuous_toFun := continuous_coefficientSO k a.continuous b.continuous h

/-! ## Moving the standard rotation to the normal row plane -/

/-- The positive three-cycle `e₀ ↦ e₁ ↦ e₂ ↦ e₀`, extended by identities. -/
def coefficientCycleMatrix : (k : ℕ) →
    Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ
  | 0 => !![(0 : ℝ), 0, 1; 1, 0, 0; 0, 1, 0]
  | k + 1 => incMatrix (coefficientCycleMatrix k)

theorem coefficientCycleMatrix_mem : ∀ k,
    coefficientCycleMatrix k ∈
      Matrix.specialOrthogonalGroup (Fin (k + 3)) ℝ
  | 0 => by
      rw [Matrix.mem_specialOrthogonalGroup_iff]
      constructor
      · rw [Matrix.mem_orthogonalGroup_iff]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [coefficientCycleMatrix, Matrix.mul_apply,
            Fin.sum_univ_three, Matrix.transpose_apply, Matrix.one_apply,
            Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.head_fin_const,
            Matrix.of_apply, Matrix.vecHead, Matrix.vecTail,
            Function.comp_apply] <;> norm_num
      · rw [coefficientCycleMatrix, Matrix.det_fin_three]
        simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.head_fin_const,
          Matrix.of_apply, Matrix.vecHead, Matrix.vecTail,
          Function.comp_apply]
        norm_num
  | k + 1 =>
      incMatrix_mem_specialOrthogonalGroup (coefficientCycleMatrix_mem k)

def coefficientCycleSO (k : ℕ) : SOGroup (k + 3) :=
  ⟨coefficientCycleMatrix k, coefficientCycleMatrix_mem k⟩

theorem coefficientCycleMatrix_transpose_mem (k : ℕ) :
    (coefficientCycleMatrix k)ᵀ ∈
      Matrix.specialOrthogonalGroup (Fin (k + 3)) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  constructor
  · rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    have h := (Matrix.mem_specialOrthogonalGroup_iff.mp
      (coefficientCycleMatrix_mem k)).1
    rw [Matrix.mem_orthogonalGroup_iff] at h
    exact mul_eq_one_comm.mp h
  · rw [Matrix.det_transpose]
    exact (Matrix.mem_specialOrthogonalGroup_iff.mp
      (coefficientCycleMatrix_mem k)).2

theorem coefficientCycleSO_inv_coe (k : ℕ) :
    (((coefficientCycleSO k)⁻¹ : SOGroup (k + 3)) :
        Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ) =
      (coefficientCycleMatrix k)ᵀ := by
  have horth := (Matrix.mem_specialOrthogonalGroup_iff.mp
    (coefficientCycleMatrix_mem k)).1
  have hmul : coefficientCycleSO k *
      ⟨(coefficientCycleMatrix k)ᵀ,
        coefficientCycleMatrix_transpose_mem k⟩ = 1 := by
    apply Subtype.ext
    rwa [Matrix.mem_orthogonalGroup_iff] at horth
  have hinv := eq_inv_of_mul_eq_one_right hmul
  exact congrArg Subtype.val hinv.symm

theorem coefficientCycle_conj_rotBlock : ∀ k theta,
    coefficientCycleMatrix k * rotBlock (k + 3) theta *
        (coefficientCycleMatrix k)ᵀ =
      fullCoefficientBlock k (Real.cos theta) (Real.sin theta)
  | 0, theta => by
      rw [rotBlock_three]
      have hleft : coefficientCycleMatrix 0 * rzMatrix theta =
          !![(0 : ℝ), 0, 1;
             Real.cos theta, -Real.sin theta, 0;
             Real.sin theta, Real.cos theta, 0] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [coefficientCycleMatrix, rzMatrix, Matrix.mul_apply,
            Fin.sum_univ_three, Matrix.transpose_apply]
      rw [hleft]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [coefficientCycleMatrix, fullCoefficientBlock,
          Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply]
  | k + 1, theta => by
      change incMatrix (coefficientCycleMatrix k) *
          rotBlock ((k + 3) + 1) theta *
            (incMatrix (coefficientCycleMatrix k))ᵀ =
        incMatrix (fullCoefficientBlock k (Real.cos theta) (Real.sin theta))
      rw [rotBlock_succ (k + 3) (by omega), incMatrix_transpose,
        incMatrix_mul, incMatrix_mul,
        coefficientCycle_conj_rotBlock k theta]

/-- Conjugated angle loop acting in frame rows `(1,2)`. -/
def normalPlaneLoop (k : ℕ) (L : SO2AngleLoop) :
    C(I, SOGroup (k + 3)) :=
  (ContinuousMap.const I (coefficientCycleSO k) * L.frame (k + 3)) *
    ContinuousMap.const I (coefficientCycleSO k)⁻¹

theorem normalPlaneLoop_closed (k : ℕ) (L : SO2AngleLoop) :
    normalPlaneLoop k L 0 = normalPlaneLoop k L 1 := by
  simp only [normalPlaneLoop, ContinuousMap.mul_apply,
    ContinuousMap.const_apply]
  rw [L.frame_closed]

theorem normalPlaneLoop_coe (k : ℕ) (L : SO2AngleLoop) (u : I) :
    (normalPlaneLoop k L u : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ) =
      fullCoefficientBlock k (Real.cos (L.angle u))
        (Real.sin (L.angle u)) := by
  change coefficientCycleMatrix k * rotBlock (k + 3) (L.angle u) *
      (((coefficientCycleSO k)⁻¹ : SOGroup (k + 3)) :
        Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ) = _
  rw [coefficientCycleSO_inv_coe,
    coefficientCycle_conj_rotBlock]

theorem loopClassZ2_normalPlaneLoop (k : ℕ) (L : SO2AngleLoop) :
    loopClassZ2 (normalPlaneLoop k L) (normalPlaneLoop_closed k L) =
      (L.winding : ZMod 2) := by
  have hdim : 3 ≤ k + 3 := by omega
  have hconj := loopClassZ2_const_conj (coefficientCycleSO k)
    (L.frame (k + 3)) (L.frame_closed (k + 3))
  calc
    loopClassZ2 (normalPlaneLoop k L) (normalPlaneLoop_closed k L) =
        loopClassZ2 (L.frame (k + 3)) (L.frame_closed (k + 3)) := by
          simpa only [normalPlaneLoop] using hconj
    _ = (L.winding : ZMod 2) := L.loopClassZ2_frame hdim

/-! ## The explicit source generator -/

/-- One positive turn in the first two normal rows. -/
def sourceCoefficientLoop (k : ℕ) : C(I, SOGroup (k + 3)) :=
  normalPlaneLoop k (SO2AngleLoop.linear 1)

theorem sourceCoefficientLoop_closed (k : ℕ) :
    sourceCoefficientLoop k 0 = sourceCoefficientLoop k 1 :=
  normalPlaneLoop_closed k (SO2AngleLoop.linear 1)

theorem sourceCoefficientLoop_coe (k : ℕ) (u : I) :
    (sourceCoefficientLoop k u :
        Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ) =
      fullCoefficientBlock k
        (Real.cos (2 * Real.pi * (u : ℝ)))
        (Real.sin (2 * Real.pi * (u : ℝ))) := by
  rw [sourceCoefficientLoop, normalPlaneLoop_coe]
  congr 2 <;> simp [SO2AngleLoop.linear, linearAngle]

theorem loopClassZ2_sourceCoefficientLoop (k : ℕ) :
    loopClassZ2 (sourceCoefficientLoop k)
        (sourceCoefficientLoop_closed k) = 1 := by
  simpa [sourceCoefficientLoop, SO2AngleLoop.linear] using
    (loopClassZ2_normalPlaneLoop k (SO2AngleLoop.linear 1))

/-! ## The actual target coefficient and its two-turn homotopy -/

open ConcreteZeroPairCassiniWinding

theorem continuous_targetCoeffRe :
    Continuous fun p : ℝ × ℝ => targetCoeffRe p.1 p.2 := by
  unfold targetCoeffRe
  exact (((StandardSaddle.continuous_targetRadius.comp continuous_snd).pow 2).mul
      (((Real.continuous_cos.comp continuous_snd).pow 2).sub
        ((Real.continuous_sin.comp continuous_snd).pow 2))).sub continuous_fst

theorem continuous_targetCoeffIm : Continuous targetCoeffIm := by
  unfold targetCoeffIm
  exact (((continuous_const.mul
      (StandardSaddle.continuous_targetRadius.pow 2)).mul
        Real.continuous_cos).mul Real.continuous_sin)

theorem targetCoeff_normSq_pos_during_homotopy
    (m : ℕ) {s theta : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < targetCoeffRe s theta ^ 2 + targetCoeffIm theta ^ 2 := by
  rcases targetCoeff_ne_zero_during_homotopy m hs0 hs1 with ha | hb
  · nlinarith [sq_pos_of_ne_zero ha]
  · nlinarith [sq_pos_of_ne_zero hb]

theorem targetCoeffRe_two_pi (m : ℕ) (s : ℝ) :
    targetCoeffRe s (2 * Real.pi) = targetCoeffRe s 0 := by
  have hp := StandardSaddle.targetPoint_two_pi m
  have hre := congrArg
    (fun x => ConcreteZeroPairCassiniTwist.twistRe m (spaceTime x 1)) hp
  rw [twistRe_target m, twistRe_target m] at hre
  calc
    targetCoeffRe s (2 * Real.pi) =
        targetCoeffRe 1 (2 * Real.pi) + (1 - s) := by
          simp only [targetCoeffRe]
          ring
    _ = targetCoeffRe 1 0 + (1 - s) := by rw [hre]
    _ = targetCoeffRe s 0 := by
      simp only [targetCoeffRe]
      ring

theorem targetCoeffIm_two_pi (m : ℕ) :
    targetCoeffIm (2 * Real.pi) = targetCoeffIm 0 := by
  have hp := StandardSaddle.targetPoint_two_pi m
  have him := congrArg
    (fun x => ConcreteZeroPairCassiniTwist.twistIm m (spaceTime x 1)) hp
  rwa [twistIm_target m, twistIm_target m] at him

/-- The normalized coefficient at the actual outgoing endpoint. -/
def targetCoefficientTheta : C(I, ℝ) where
  toFun u := 2 * Real.pi * (u : ℝ)
  continuous_toFun := continuous_const.mul continuous_subtype_val

def targetCoefficientReLoop : C(I, ℝ) where
  toFun u := targetCoeffRe 1 (targetCoefficientTheta u)
  continuous_toFun := by
    change Continuous ((fun p : ℝ × ℝ => targetCoeffRe p.1 p.2) ∘
      fun u : I => ((1 : ℝ), 2 * Real.pi * (u : ℝ)))
    exact continuous_targetCoeffRe.comp
      (continuous_const.prodMk
        (continuous_const.mul continuous_subtype_val))

def targetCoefficientImLoop : C(I, ℝ) where
  toFun u := targetCoeffIm (targetCoefficientTheta u)
  continuous_toFun := by
    change Continuous (targetCoeffIm ∘
      fun u : I => 2 * Real.pi * (u : ℝ))
    exact continuous_targetCoeffIm.comp
      (continuous_const.mul continuous_subtype_val)

theorem targetCoefficientLoop_normSq_pos (m : ℕ) (u : I) :
    0 < targetCoefficientReLoop u ^ 2 + targetCoefficientImLoop u ^ 2 :=
  targetCoeff_normSq_pos_during_homotopy m (by norm_num) (by norm_num)

def targetCoefficientLoop (m : ℕ) : C(I, SOGroup (m + 3)) :=
  coefficientSOMap m targetCoefficientReLoop targetCoefficientImLoop
    (targetCoefficientLoop_normSq_pos m)

@[simp] theorem targetCoefficientLoop_coe (m : ℕ) (u : I) :
    (targetCoefficientLoop m u :
        Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) =
      fullCoefficientBlock m
        (targetCoeffRe 1 (2 * Real.pi * (u : ℝ)) /
          coefficientNorm
            (targetCoeffRe 1 (2 * Real.pi * (u : ℝ)))
            (targetCoeffIm (2 * Real.pi * (u : ℝ))))
        (targetCoeffIm (2 * Real.pi * (u : ℝ)) /
          coefficientNorm
            (targetCoeffRe 1 (2 * Real.pi * (u : ℝ)))
            (targetCoeffIm (2 * Real.pi * (u : ℝ)))) := rfl

theorem targetCoefficientLoop_closed (m : ℕ) :
    targetCoefficientLoop m 0 = targetCoefficientLoop m 1 := by
  apply Subtype.ext
  rw [targetCoefficientLoop_coe, targetCoefficientLoop_coe]
  simp only [Set.Icc.coe_zero, mul_zero, Set.Icc.coe_one, mul_one]
  rw [targetCoeffRe_two_pi m 1, targetCoeffIm_two_pi m]

/-- A positive scalar times a polar unit coefficient normalizes to the
corresponding angle block. -/
theorem coefficientSO_smul_polar (k : ℕ) {c : ℝ} (hc : 0 < c)
    (phi : ℝ) :
    ((coefficientSO k (c * Real.cos phi) (c * Real.sin phi)
        (by
          have htrig := Real.cos_sq_add_sin_sq phi
          nlinarith [sq_pos_of_pos hc]) : SOGroup (k + 3)) :
      Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ) =
        fullCoefficientBlock k (Real.cos phi) (Real.sin phi) := by
  rw [coefficientSO_coe]
  have hnorm : coefficientNorm (c * Real.cos phi) (c * Real.sin phi) = c := by
    unfold coefficientNorm
    have htrig := Real.cos_sq_add_sin_sq phi
    rw [show (c * Real.cos phi) ^ 2 + (c * Real.sin phi) ^ 2 = c ^ 2 by
      nlinarith]
    exact Real.sqrt_sq hc.le
  rw [hnorm]
  congr 2 <;> field_simp [hc.ne']

/-- The interpolation parameter runs from the actual coefficient (`s=1`) to
the polar square (`s=0`). -/
def targetCoefficientHomotopyS : C(I × I, ℝ) where
  toFun p := 1 - (p.1 : ℝ)
  continuous_toFun :=
    continuous_const.sub (continuous_subtype_val.comp continuous_fst)

def targetCoefficientHomotopyTheta : C(I × I, ℝ) where
  toFun p := 2 * Real.pi * (p.2 : ℝ)
  continuous_toFun :=
    continuous_const.mul (continuous_subtype_val.comp continuous_snd)

def targetCoefficientHomotopyRe : C(I × I, ℝ) where
  toFun p := targetCoeffRe (targetCoefficientHomotopyS p)
    (targetCoefficientHomotopyTheta p)
  continuous_toFun := by
    change Continuous ((fun p : ℝ × ℝ => targetCoeffRe p.1 p.2) ∘
      fun p : I × I =>
        (1 - (p.1 : ℝ), 2 * Real.pi * (p.2 : ℝ)))
    exact continuous_targetCoeffRe.comp
      ((continuous_const.sub
          (continuous_subtype_val.comp continuous_fst)).prodMk
        (continuous_const.mul
          (continuous_subtype_val.comp continuous_snd)))

def targetCoefficientHomotopyIm : C(I × I, ℝ) where
  toFun p := targetCoeffIm (targetCoefficientHomotopyTheta p)
  continuous_toFun := by
    change Continuous (targetCoeffIm ∘
      fun p : I × I => 2 * Real.pi * (p.2 : ℝ))
    exact continuous_targetCoeffIm.comp
      (continuous_const.mul
        (continuous_subtype_val.comp continuous_snd))

theorem targetCoefficientHomotopy_normSq_pos (m : ℕ) (p : I × I) :
    0 < targetCoefficientHomotopyRe p ^ 2 +
      targetCoefficientHomotopyIm p ^ 2 := by
  change 0 < targetCoeffRe (1 - (p.1 : ℝ))
      (2 * Real.pi * (p.2 : ℝ)) ^ 2 +
    targetCoeffIm (2 * Real.pi * (p.2 : ℝ)) ^ 2
  exact targetCoeff_normSq_pos_during_homotopy m
    (sub_nonneg.mpr p.1.2.2) (by linarith [p.1.2.1])

def targetCoefficientHomotopyMap (m : ℕ) :
    C(I × I, SOGroup (m + 3)) :=
  coefficientSOMap m targetCoefficientHomotopyRe
    targetCoefficientHomotopyIm (targetCoefficientHomotopy_normSq_pos m)

@[simp] theorem targetCoefficientHomotopyMap_coe (m : ℕ) (p : I × I) :
    (targetCoefficientHomotopyMap m p :
        Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) =
      fullCoefficientBlock m
        (targetCoeffRe (1 - (p.1 : ℝ))
            (2 * Real.pi * (p.2 : ℝ)) /
          coefficientNorm
            (targetCoeffRe (1 - (p.1 : ℝ))
              (2 * Real.pi * (p.2 : ℝ)))
            (targetCoeffIm (2 * Real.pi * (p.2 : ℝ))))
        (targetCoeffIm (2 * Real.pi * (p.2 : ℝ)) /
          coefficientNorm
            (targetCoeffRe (1 - (p.1 : ℝ))
              (2 * Real.pi * (p.2 : ℝ)))
            (targetCoeffIm (2 * Real.pi * (p.2 : ℝ)))) := rfl

def targetCoefficientHomotopy (m : ℕ) :
    ContinuousMap.Homotopy (targetCoefficientLoop m)
      (normalPlaneLoop m (SO2AngleLoop.linear 2)) where
  toFun := targetCoefficientHomotopyMap m
  continuous_toFun := (targetCoefficientHomotopyMap m).continuous
  map_zero_left u := by
    apply Subtype.ext
    rw [targetCoefficientHomotopyMap_coe, targetCoefficientLoop_coe]
    simp only [Set.Icc.coe_zero, sub_zero]
  map_one_left u := by
    apply Subtype.ext
    let theta : ℝ := 2 * Real.pi * (u : ℝ)
    let c : ℝ := StandardSaddle.targetRadius theta ^ 2
    have hc : 0 < c := sq_pos_of_pos (StandardSaddle.targetRadius_pos theta)
    have hre : targetCoeffRe 0 theta = c * Real.cos (2 * theta) := by
      dsimp only [targetCoeffRe, c]
      rw [StandardSaddle.cos_sq_sub_sin_sq]
      ring
    have him : targetCoeffIm theta = c * Real.sin (2 * theta) := by
      dsimp only [targetCoeffIm, c]
      rw [Real.sin_two_mul]
      ring
    rw [targetCoefficientHomotopyMap_coe, normalPlaneLoop_coe]
    simp only [Set.Icc.coe_one, sub_self]
    change fullCoefficientBlock m
      (targetCoeffRe 0 theta / coefficientNorm
        (targetCoeffRe 0 theta) (targetCoeffIm theta))
      (targetCoeffIm theta / coefficientNorm
        (targetCoeffRe 0 theta) (targetCoeffIm theta)) = _
    rw [hre, him]
    have hpolar := coefficientSO_smul_polar m hc (2 * theta)
    rw [coefficientSO_coe] at hpolar
    rw [hpolar]
    have hangle : (SO2AngleLoop.linear 2).angle u = 2 * theta := by
      simp [theta, SO2AngleLoop.linear, linearAngle]
      ring
    rw [hangle]

@[simp] theorem targetCoefficientHomotopy_coe (m : ℕ) (p : I × I) :
    (targetCoefficientHomotopy m p :
        Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) =
      (targetCoefficientHomotopyMap m p :
        Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) := rfl

theorem targetCoefficientHomotopy_closed (m : ℕ) (s : I) :
    targetCoefficientHomotopy m (s, 0) =
      targetCoefficientHomotopy m (s, 1) := by
  apply Subtype.ext
  rw [targetCoefficientHomotopy_coe, targetCoefficientHomotopy_coe,
    targetCoefficientHomotopyMap_coe,
    targetCoefficientHomotopyMap_coe]
  simp only [Set.Icc.coe_zero, mul_zero, Set.Icc.coe_one, mul_one]
  rw [targetCoeffRe_two_pi m (1 - (s : ℝ)), targetCoeffIm_two_pi m]

theorem loopClassZ2_targetCoefficientLoop (m : ℕ) :
    loopClassZ2 (targetCoefficientLoop m)
        (targetCoefficientLoop_closed m) = 0 := by
  let L := normalPlaneLoop m (SO2AngleLoop.linear 2)
  have hcongr := loopClassZ2_congr (targetCoefficientLoop_closed m)
    (normalPlaneLoop_closed m (SO2AngleLoop.linear 2))
    (targetCoefficientHomotopy m) (targetCoefficientHomotopy_closed m)
  calc
    loopClassZ2 (targetCoefficientLoop m) (targetCoefficientLoop_closed m) =
        loopClassZ2 L (normalPlaneLoop_closed m (SO2AngleLoop.linear 2)) :=
      hcongr
    _ = (((2 : ℤ) : ZMod 2)) :=
      loopClassZ2_normalPlaneLoop m (SO2AngleLoop.linear 2)
    _ = 0 := by decide

end ConcreteZeroPairCassiniCoefficientSO
end Submission
