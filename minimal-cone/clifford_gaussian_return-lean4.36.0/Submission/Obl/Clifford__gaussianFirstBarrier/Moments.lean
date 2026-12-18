import Submission.Obl.Clifford__angularJetApproximation.Polynomial
import Submission.Obl.Clifford__trialGrowth.Derivatives
import Submission.Obl.Clifford__gaussianFirstBarrier.Weights
import Submission.Obl.Clifford__trialGrowth.Repair.Short

/-! ## First derivatives of the short table near the rim -/
open Submission.Obl.Clifford__trialGrowth Series Repair
open Set
set_option autoImplicit false
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Weights

def radial (n : ℕ) (L : Rows) :=
  charge n (correct (repeatDiff 1 (L.headD [])) (17*2^39)) + restCharge n 1 L.tail

def angular (n : ℕ) (L : Rows) :=
  4*charge n (correct (L.tail.headD []) (25*2^34)) + angularCharge n 1 L.tail.tail

def lastValue (L : Rows) := total (L.map total)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
theorem costs : radial 6 Short.rows *100 ≤ 11*4^6*2^44 ∧
    angular 6 Short.rows *100 ≤ 3*4^6*2^44 ∧
    (9725:ℤ)*2^44 ≤ 10000*lastValue Short.rows ∧
    10000*lastValue Short.rows ≤ 9735*2^44 := by
  repeat' apply And.intro
  all_goals decide +kernel

noncomputable section
variable {s x : ℝ}

theorem vertex (L : Rows) : func 0 0 L 1 1 = (lastValue L:ℝ) := by
  suffices h : L.map (fun l => scalar 0 l 1) = cast (L.map total) by
    rw [func,repeatDiff,h,run_one,lastValue]
  rw [cast,List.map_map]
  apply List.map_congr_left
  exact fun l _ => run_one l

theorem radial_bound (hs : s ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) (n : ℕ)
    (L : Rows) :
    HasDerivAt (fun u => func 0 0 L u x) (func 1 0 L s x) s ∧
    (4*s)^n * |func 1 0 L s x + 17*2^39| ≤ radial n L := by
  cases L with
  | nil =>
    refine ⟨by simpa [func,run,repeatDiff,rest] using hasDerivAt_const s (0:ℝ),?_⟩
    have hh := corrected hs n 1 [] (17*2^39)
    simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at hh
    simpa [func,scalar,run,repeatDiff,rest,diff,back,radial,restCharge] using hh
  | cons l L =>
    have hd : HasDerivAt (scalar 0 l) (scalar 1 l s) s := derivative _ _
    refine ⟨hd.fun_add (rows_rad 0 0 L s x),?_⟩
    change (4*s)^n * |scalar 1 l s+rest 0 (L.map (atRow s 1)) x+17*2^39| ≤
      ((charge n (correct (repeatDiff 1 l) (17*2^39)) + restCharge n 1 L : ℕ):ℝ)
    rw [add_right_comm,Nat.cast_add]
    have hh := corrected hs n 1 l (17*2^39)
    simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at hh
    apply (mul_le_mul_of_nonneg_left (abs_add_le ..)
      (pow_nonneg (mul_nonneg (by norm_num) hs.1) n)).trans
    rw [mul_add]
    exact add_le_add hh (rest_bound hs hx n 1 0 L)

theorem angular_bound' (hs : s ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) (n : ℕ)
    (L : Rows) (hl : 2 ≤ L.length) :
    ∃ d : ℝ, HasDerivAt (fun u => func 0 0 L s u) d x ∧
      (4*s)^n * |d + 25*2^36| ≤ angular n L := by
  obtain _|⟨a,_|⟨l,L⟩⟩ := L
  · simp at hl
  · simp at hl
  obtain ⟨d,hd,hb⟩ := angular_bound hs hx n 1 L
  have ht := ((term_deriv 0 (scalar 0 l s) x).fun_add hd).const_add (scalar 0 a s)
  refine ⟨_,ht,?_⟩
  have he : aux 0 x = 1 := by simp [aux]
  rw [he,Nat.cast_zero,zero_add,mul_one,one_mul,add_right_comm,
    show 4 * scalar 0 l s + 25*2^36 = 4*(scalar 0 l s+25*2^34) by ring]
  change (4*s)^n * |4*(scalar 0 l s + 25*2^34) + d| ≤
    ((4*charge n (correct l (25*2^34)) + angularCharge n 1 L : ℕ):ℝ)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  have hh := corrected hs n 0 l (25*2^34)
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at hh
  apply (mul_le_mul_of_nonneg_left (abs_add_le ..)
    (pow_nonneg (mul_nonneg (by norm_num) hs.1) n)).trans
  rw [mul_add,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),mul_left_comm]
  exact add_le_add (mul_le_mul_of_nonneg_left hh (by norm_num)) hb


open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordAngularCenter (axis_dt)
open Submission.Lib.CliffordJetTable (base Fits)
open Submission.Obl.Clifford__angularJetApproximation (axis_dr)
open scoped ContDiff

theorem identify : table 44 Short.rows = base := Short.equivalent

theorem regular (L : Rows) : ContDiff ℝ ∞ (table 44 L) := by
  cases L with
  | nil => exact contDiff_const
  | cons a L =>
    have ha : ContDiff ℝ ∞ (scalar 0 a) := smooth _
    exact ((ha.comp contDiff_fst).add (rows_smooth 0 0 L)).div_const _

theorem corner {F : Function2} (hf : Fits F) :
    0.972 ≤ F (1,1) ∧ F (1,1) ≤ 0.9736 := by
  have he := abs_le.mp (hf 1 ⟨zero_le_one,le_rfl⟩ 1 ⟨zero_le_one,le_rfl⟩).1
  rw [← identify,table,Prod.fst,Prod.snd,vertex] at he
  have ha : (9725:ℝ)*2^44 ≤ 10000*(lastValue Short.rows:ℝ) := by
    exact_mod_cast costs.2.2.1
  have hb : 10000*(lastValue Short.rows:ℝ) ≤ (9735:ℝ)*2^44 := by
    exact_mod_cast costs.2.2.2
  constructor <;> linarith only [he.1,he.2,ha,hb]

theorem first_data (hs : s ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    (4*s)^6 * |dr base (s,x)+17/32| ≤ 11*4^6/100 ∧
    (4*s)^6 * |dt base (s,x)+25/256| ≤ 3*4^6/100 := by
  rw [← identify]
  have hr := radial_bound hs hx 6 Short.rows
  obtain ⟨d,hd,hb⟩ := angular_bound' hs hx 6 Short.rows (by decide)
  have ht := regular Short.rows
  rw [(axis_dr ht s x).unique (hr.1.div_const (2^44)),(axis_dt ht s x).unique (hd.div_const (2^44))]
  have ha : (radial 6 Short.rows:ℝ)*100 ≤ 11*4^6*2^44 := by exact_mod_cast costs.1
  have hc : (angular 6 Short.rows:ℝ)*100 ≤ 3*4^6*2^44 := by exact_mod_cast costs.2.1
  constructor
  · rw [show func 1 0 Short.rows s x / 2^44 + 17/32 =
      (func 1 0 Short.rows s x+17*2^39)/2^44 by ring,abs_div,abs_of_pos (by norm_num : 0 < (2:ℝ)^44)]
    rw [← mul_div_assoc,div_le_iff₀ (by norm_num : 0 < (2:ℝ)^44)]
    apply hr.2.trans
    linarith only [ha]
  · rw [show d / 2^44 + 25/256 =
      (d+25*2^36)/2^44 by ring,abs_div,abs_of_pos (by norm_num : 0 < (2:ℝ)^44)]
    rw [← mul_div_assoc,div_le_iff₀ (by norm_num : 0 < (2:ℝ)^44)]
    apply hb.trans
    linarith only [hc]

theorem first {F : Function2} (hf : Fits F)
    (hs : s ∈ Icc (0.98:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    (-0.68 ≤ dr F (s,x) ∧ dr F (s,x) ≤ -0.38) ∧
    (-0.135 ≤ dt F (s,x) ∧ dt F (s,x) ≤ -0.06) := by
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨le_trans (by norm_num) hs.1,hs.2⟩
  obtain ⟨ha,hb⟩ := first_data hs' hx
  have h := hf s hs' x hx
  have he : (3600:ℝ) ≤ (4*s)^6 :=
    le_trans (b := (4*0.98)^6) (by norm_num)
      (pow_le_pow_left₀ (by norm_num) (by linarith [hs.1]) _)
  have har := (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans ha
  have hbr := (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans hb
  constructor
  · obtain ⟨hl,hu⟩ := abs_le.mp h.2.1
    constructor <;> linarith only [har,hl,hu,le_abs_self (dr base (s,x)+17/32),
      neg_le_abs (dr base (s,x)+17/32)]
  · obtain ⟨hl,hu⟩ := abs_le.mp h.2.2
    constructor <;> linarith only [hbr,hl,hu,le_abs_self (dt base (s,x)+25/256),
      neg_le_abs (dt base (s,x)+25/256)]

end
end Submission.Obl.Clifford__gaussianFirstBarrier.Weights
