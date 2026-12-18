import Submission.Obl.Clifford__trialGrowth.Repair.Properties
import Submission.Obl.Clifford__gaussianFirstBarrier.Moments

/-! ## The trial jet in square coordinates -/
open Submission.Obl.Clifford__trialGrowth Series Repair
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordAngularCenter (axis_dt)
open Submission.Lib.CliffordFixed (F)
open Submission.Obl.Clifford__angularJetApproximation (axis_dr)
open Set
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Weights

theorem compare_one {u : ℝ} (hu : u ≤ 1) (g g' : ℝ → ℝ) (m : ℝ)
    (hg : ∀ t, HasDerivAt g (g' t) t)
    (hb : ∀ t ∈ Icc u (1:ℝ), -m ≤ g' t ∧ g' t ≤ 0) :
    g 1 ≤ g u ∧ g u ≤ g 1 + m*(1-u) := by
  rcases hu.eq_or_lt with rfl|hu
  · simp
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope g g' hu
    (fun u _ => (hg u).continuousAt.continuousWithinAt) (fun t _ => hg t)
  have hp := sub_pos.mpr hu
  rw [eq_div_iff hp.ne'] at he
  obtain ⟨hl,hh⟩ := hb t ⟨ht.1.le,ht.2.le⟩
  constructor
  · linarith only [he,mul_nonpos_of_nonpos_of_nonneg hh hp.le]
  · linarith only [he,mul_le_mul_of_nonneg_right hl hp.le]

variable {s x : ℝ}

theorem values_of {u m n : ℝ} (hs : s ∈ Icc u 1) (hx : x ∈ Icc (0:ℝ) 1)
    (h : ∀ s ∈ Icc u 1, ∀ x ∈ Icc (0:ℝ) 1,
      (-m ≤ dr F (s,x) ∧ dr F (s,x) ≤ 0) ∧ (-n ≤ dt F (s,x) ∧ dt F (s,x) ≤ 0)) :
    0.972 ≤ F (s,x) ∧ F (s,x) ≤ 0.9736 + m*(1-s) + n*(1-x) := by
  have hf := fixed_smooth.2.2
  have hr := compare_one hs.2 (fun u => F (u,1)) (fun u => dr F (u,1)) m
    (fun t => axis_dr hf t 1) (fun t ht => (h t ⟨hs.1.trans ht.1,ht.2⟩ 1 ⟨zero_le_one,le_rfl⟩).1)
  have ht := compare_one hx.2 (fun u => F (s,u)) (fun u => dt F (s,u)) n
    (axis_dt hf s) (fun t ht => (h s hs t ⟨hx.1.trans ht.1,ht.2⟩).2)
  have hc := corner fixed_fits
  exact ⟨hc.1.trans (hr.1.trans ht.1),ht.2.trans
    (add_le_add_left (hr.2.trans (add_le_add_left hc.2 _)) _)⟩

theorem values (hs : s ∈ Icc (0.98:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    0.972 ≤ F (s,x) ∧ F (s,x) ≤ 0.9736 + 0.68*(1-s) + 0.135*(1-x) := by
  apply values_of hs hx
  intro s hs x hx
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := first fixed_fits hs hx
  exact ⟨⟨h₁,h₂.trans (by norm_num)⟩,h₃,h₄.trans (by norm_num)⟩

theorem second_bound (hs : s ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1)
    {i j m : ℕ} (hij : i+j ≤ 3)
    (hm : moment i j 0 Rounded.input ≤ m*2^248) :
    |part i j F (s,x)| ≤ m + (0.1:ℝ) := by
  have ha := (tableEstimate hm).bound (s,x) ⟨hs,hx⟩
  have hb := High.change_bound i j s x hs hx
  have he := part_perturb High.smooth (High.table_smooth Rounded.input) (-1) i j
  simp only [neg_one_smul,← sub_eq_add_neg] at he
  rw [High.base,he,Pi.sub_apply] at hb
  rw [← High.corrected_eq]
  have h := (abs_sub_abs_le_abs_sub _ _ |>.trans hb).trans
    ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 180000) hij)
      (by norm_num : (0:ℝ) ≤ 4/10^70)).trans
      (by norm_num : (180000:ℝ)^3 * (4/10^70) ≤ 0.1))
  linarith only [ha,h]

theorem second (hs : s ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    |(jet F (s,x)).c| ≤ 245 ∧ |(jet F (s,x)).d| ≤ 11 ∧ |(jet F (s,x)).e| ≤ 3.1 := by
  obtain ⟨_,_,_,hc,he,hd⟩ := High.bounded
  have h := second_bound hs hx (by decide : 1+1 ≤ (3:ℕ)) hd
  rw [← High.half_d fixed_smooth.2.2,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  exact ⟨(second_bound hs hx (by decide : 2+0 ≤ (3:ℕ)) hc).trans (by norm_num),
    by norm_num at h; linarith only [h],
    (second_bound hs hx (by decide : 0+2 ≤ (3:ℕ)) he).trans (by norm_num)⟩

end Submission.Obl.Clifford__gaussianFirstBarrier.Weights
