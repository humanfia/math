import Submission.Obl.Clifford__stripRegularity.Descent
import Submission.Lib.CliffordProfile

/-! The test sheet over normalized triples. A triple (x,y,z) and a trial
value a of the unknown give one point in each orbit of the cone, with
one coordinate in each plane block and one axial coordinate. -/
open Set Filter CliffordGaussianReturn
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordPolynomial
open Submission.Lib.CliffordAngular.Angular Submission.Lib.CliffordAngular.BlockGraph
open Submission.Lib.CliffordAngular.Mode
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__stripRegularity.Sheet

/-- Normalized squared radius of the first five coordinates. -/
def R (t : Descent.Triple) : ℝ := (t.1^2 + t.2.1^2) / S t

/-- Normalized difference of the two squared plane radii at a = 0. -/
def Q (t : Descent.Triple) : ℝ := (t.1^2 - t.2.1^2) / S t

/-- The five fixed coordinates of the test point. -/
def jx (p : Descent.Triple × ℝ) : X :=
  ![p.1.1 / √(S p.1) * √(1 - Q p.1 * p.2^2), 0,
    p.1.2.1 / √(S p.1) * √(1 + Q p.1 * p.2^2), 0, Q p.1 * p.2]

/-- The axial coordinates of the test point. -/
def jz (k : ℕ) (p : Descent.Triple × ℝ) : E (Fin k) :=
  fun i => if i.val = 0 then √((k : ℝ) - 1) * (p.1.2.2 / √(S p.1)) else 0

def j (k : ℕ) (p : Descent.Triple × ℝ) : W k := Sum.elim (jx p) (jz k p)

theorem partX_j (k : ℕ) (p : Descent.Triple × ℝ) : partX (j k p) = jx p := rfl

theorem partZ_j (k : ℕ) (p : Descent.Triple × ℝ) : partZ (j k p) = jz k p := rfl

variable {t : Descent.Triple} {a : ℝ}

theorem pos_of_margin (ha : |Q t| * a^2 < 1) :
    0 < 1 - Q t * a^2 ∧ 0 < 1 + Q t * a^2 := by
  have h1 := mul_le_mul_of_nonneg_right (le_abs_self (Q t)) (sq_nonneg a)
  have h2 := mul_le_mul_of_nonneg_right (neg_abs_le (Q t)) (sq_nonneg a)
  constructor <;> nlinarith

theorem R_add (ht : 0 < S t) : R t + t.2.2^2 / S t = 1 := by
  rw [R,← add_div]
  exact div_self ht.ne'

theorem j_smooth (k : ℕ) (ht : 0 < S t) (ha : |Q t| * a^2 < 1) :
    ContDiffAt ℝ ∞ (j k) (t,a) := by
  obtain ⟨h1,h2⟩ := pos_of_margin ha
  have hS : ContDiffAt ℝ ∞ (fun p : Descent.Triple × ℝ => S p.1) (t,a) := by
    unfold S; fun_prop
  have hr : ContDiffAt ℝ ∞ (fun p : Descent.Triple × ℝ => √(S p.1)) (t,a) :=
    hS.sqrt ht.ne'
  have hr0 : √(S t) ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hQ : ContDiffAt ℝ ∞ (fun p : Descent.Triple × ℝ => Q p.1) (t,a) := by
    unfold Q
    exact (show ContDiffAt ℝ ∞ (fun p : Descent.Triple × ℝ => p.1.1^2 - p.1.2.1^2) (t,a) by
      fun_prop).div hS ht.ne'
  have hQa : ContDiffAt ℝ ∞ (fun p : Descent.Triple × ℝ => Q p.1 * p.2^2) (t,a) :=
    hQ.mul (by fun_prop)
  have hm : ContDiffAt ℝ ∞ (fun p : Descent.Triple × ℝ => √(1 - Q p.1 * p.2^2)) (t,a) :=
    (contDiffAt_const.sub hQa).sqrt h1.ne'
  have hp : ContDiffAt ℝ ∞ (fun p : Descent.Triple × ℝ => √(1 + Q p.1 * p.2^2)) (t,a) :=
    (contDiffAt_const.add hQa).sqrt h2.ne'
  have hx : ContDiffAt ℝ ∞ (fun p : Descent.Triple × ℝ => p.1.1 / √(S p.1)) (t,a) :=
    (show ContDiffAt ℝ ∞ (fun p : Descent.Triple × ℝ => p.1.1) (t,a) by fun_prop).div hr hr0
  have hy : ContDiffAt ℝ ∞ (fun p : Descent.Triple × ℝ => p.1.2.1 / √(S p.1)) (t,a) :=
    (show ContDiffAt ℝ ∞ (fun p : Descent.Triple × ℝ => p.1.2.1) (t,a) by fun_prop).div hr hr0
  have hz : ContDiffAt ℝ ∞ (fun p : Descent.Triple × ℝ => p.1.2.2 / √(S p.1)) (t,a) :=
    (show ContDiffAt ℝ ∞ (fun p : Descent.Triple × ℝ => p.1.2.2) (t,a) by fun_prop).div hr hr0
  rw [contDiffAt_pi]
  rintro (i|i)
  · change ContDiffAt ℝ ∞ (fun p => jx p i) (t,a)
    fin_cases i
    · exact hx.mul hm
    · exact contDiffAt_const
    · exact hy.mul hp
    · exact contDiffAt_const
    · exact hQ.mul (by fun_prop)
  · change ContDiffAt ℝ ∞ (fun p => jz k p i) (t,a)
    unfold jz
    by_cases hi : i.val = 0
    · simp only [hi,↓reduceIte]
      exact contDiffAt_const.mul hz
    · simp only [hi,↓reduceIte]
      exact contDiffAt_const

theorem radius_j (ht : 0 < S t) (ha : |Q t| * a^2 < 1) :
    dot (jx (t,a)) (jx (t,a)) = R t := by
  obtain ⟨h1,h2⟩ := pos_of_margin ha
  rw [normX]
  simp only [jx,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  rw [mul_pow,mul_pow,div_pow,div_pow,Real.sq_sqrt ht.le,Real.sq_sqrt h1.le,Real.sq_sqrt h2.le]
  unfold R Q
  field_simp
  ring

theorem bX_j (ht : 0 < S t) (ha : |Q t| * a^2 < 1) :
    bX (jx (t,a)) = Q t * (1 - R t * a^2) := by
  obtain ⟨h1,h2⟩ := pos_of_margin ha
  simp only [bX,jx,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  rw [mul_pow,mul_pow,div_pow,div_pow,Real.sq_sqrt ht.le,Real.sq_sqrt h1.le,Real.sq_sqrt h2.le]
  unfold R Q
  field_simp
  ring

theorem top_j (p : Descent.Triple × ℝ) : jx p 4 = Q p.1 * p.2 := by
  simp [jx]

theorem axial_j {k : ℕ} (hk : 2 ≤ k) (ht : 0 < S t) :
    scale k * dot (jz k (t,a)) (jz k (t,a)) = t.2.2^2 / S t := by
  have hk1 : (0:ℝ) ≤ (k:ℝ) - 1 := by
    have : (2:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h0 : 0 < k := by omega
  have hs : dot (jz k (t,a)) (jz k (t,a)) =
      (√((k : ℝ) - 1) * (t.2.2 / √(S t)))^2 := by
    rw [dot,Finset.sum_eq_single (⟨0,h0⟩ : Fin k)]
    · simp [jz,_root_.sq]
    · intro i _ hi
      have : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [jz,this]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hs,mul_pow,div_pow,Real.sq_sqrt hk1,Real.sq_sqrt ht.le,← mul_assoc,scale_mul hk,one_mul]

/-- The test point lies on the normalized section, with the stated
triangle coordinates. -/
theorem sheet {k : ℕ} (hk : 2 ≤ k) {t : Descent.Triple} {a : ℝ} (ht : 0 < S t)
    (ha : |Q t| * a^2 < 1) :
    ContDiffAt ℝ ∞ (j k) (t,a) ∧
      orbit (scale k) (j k (t,a)) = embed (partX (j k (t,a))) ∧
      coordinates (partX (j k (t,a))) = (R t,Q t * a) ∧
      bX (partX (j k (t,a))) = Q t * (1 - R t * a^2) := by
  refine ⟨j_smooth k ht ha,?_,?_,bX_j ht ha⟩
  · rw [orbit,embed,partX_j,partZ_j,axial_j hk ht,radius_j ht ha]
    exact congrArg (Prod.mk (jx (t,a))) (by linarith [R_add ht])
  · rw [partX_j,coordinates,radius,radius_j ht ha,top_j]

end Submission.Obl.Clifford__stripRegularity.Sheet
