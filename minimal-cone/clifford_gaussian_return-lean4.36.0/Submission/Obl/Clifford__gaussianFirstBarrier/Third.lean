import Submission.Obl.Clifford__gaussianFirstBarrier.Levels
import Submission.Obl.Clifford__gaussianFirstBarrier.TransferRim

/-! ## Bounds in square coordinates for the differentiated comparison -/
open Set Filter
open scoped ContDiff Topology
open Submission.Obl.Clifford__trialGrowth Repair
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordFixed (F)
open Submission.Lib.CliffordStripCommute (swap swap_rr swap_tt)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Rim

variable {s x z : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4500000 in
theorem thirds : moment 2 1 0 Rounded.input ≤ 333*2^248 ∧
    moment 1 2 0 Rounded.input ≤ 38*2^248 ∧
    moment 0 3 0 Rounded.input ≤ 40*2^248 := by
  repeat' apply And.intro
  all_goals decide +kernel

theorem wide (hs : s ∈ Icc (0.93:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    (-0.71 ≤ dr F (s,x) ∧ dr F (s,x) ≤ -0.35) ∧
    (-0.15 ≤ dt F (s,x) ∧ dt F (s,x) ≤ -0.04) := by
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨le_trans (by norm_num) hs.1,hs.2⟩
  obtain ⟨ha,hb⟩ := Weights.first_data hs' hx
  have h := fixed_fits s hs' x hx
  have he : (2600:ℝ) ≤ (4*s)^6 := le_trans (b := (4*0.93)^6) (by norm_num)
    (pow_le_pow_left₀ (by norm_num) (by linarith [hs.1]) _)
  have har := (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans ha
  have hbr := (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans hb
  open Submission.Lib.CliffordJetTable in
    constructor
    · obtain ⟨hl,hu⟩ := abs_le.mp h.2.1
      constructor <;> linarith only [har,hl,hu,le_abs_self (dr base (s,x)+17/32),
        neg_le_abs (dr base (s,x)+17/32)]
    · obtain ⟨hl,hu⟩ := abs_le.mp h.2.2
      constructor <;> linarith only [hbr,hl,hu,le_abs_self (dt base (s,x)+25/256),
        neg_le_abs (dt base (s,x)+25/256)]

theorem wide_height (hs : s ∈ Icc (0.93:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    0.972 ≤ F (s,x) ∧ F (s,x) ≤ 0.9736+0.71*(1-s)+0.15*(1-x) := by
  apply Weights.values_of hs hx
  intro s hs x hx
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := wide hs hx
  exact ⟨⟨h₁,h₂.trans (by norm_num)⟩,h₃,h₄.trans (by norm_num)⟩

structure Third (p : Jet) : Prop where
  y : |p.y| ≤ 0.15
  a : |p.a| ≤ 5.5
  b : |p.b| ≤ 3.1
  c : |p.c| ≤ 334
  d : |p.d| ≤ 78
  e : |p.e| ≤ 41

theorem third (hs : s ∈ Icc (0.93:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    Third (jet (dt F) (s,x)) := by
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨le_trans (by norm_num) hs.1,hs.2⟩
  have hn : ∀ᶠ p in 𝓝 ((s,x) : ℝ × ℝ), ContDiffAt ℝ ∞ F p :=
    Eventually.of_forall (fun _ => fixed_smooth.2.2.contDiffAt)
  have hb := Weights.second hs' hx
  have ha := (wide hs hx).2
  have hc := Weights.second_bound hs' hx (by decide : 2+1 ≤ (3:ℕ)) thirds.1
  have hd := Weights.second_bound hs' hx (by decide : 1+2 ≤ (3:ℕ)) thirds.2.1
  have he := Weights.second_bound hs' hx (by decide : 0+3 ≤ (3:ℕ)) thirds.2.2
  refine ⟨abs_le.mpr ⟨ha.1,ha.2.trans (by norm_num)⟩,?_,hb.2.2,?_,?_,he.trans (by norm_num)⟩
  · have hh := (Angle.consistent hn.self_of_nhds).mixed
    have hk := hb.2.1
    rw [hh,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hk
    linarith only [hk]
  · change |dr (dr (dt F)) (s,x)| ≤ _
    rw [← swap_rr hn]
    exact hc.trans (by norm_num)
  · rw [(Angle.consistent (dt_smooth fixed_smooth.2.2).contDiffAt).mixed]
    change |2 * dr (dt (dt F)) (s,x)| ≤ _
    rw [← swap_tt hn,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ)≤2)).trans (by norm_num)

end Submission.Obl.Clifford__gaussianFirstBarrier.Rim
