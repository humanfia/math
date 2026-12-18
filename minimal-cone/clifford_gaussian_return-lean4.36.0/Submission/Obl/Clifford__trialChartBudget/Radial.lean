import Submission.Obl.Clifford__trialChartBudget.Scalar

/-! Polynomial estimates on one radial interval. We use the two cubics
N = 5 v² K and H = −5 v³ K′ to keep the product bounds sharp near the tip. -/
open Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordEllipse.Ellipse (Plane)
open Submission.Lib.CliffordJetTransport (band)
open Submission.Lib.CliffordTrialChart (K X w range_band w_pos K_pos)
open Submission.Lib.CliffordHeightOrder
open Submission.Lib.CliffordHeightOrder.Order (Major)
open Submission.Lib.CliffordHeightOrder.Lift
noncomputable section

namespace Submission.Obl.Clifford__trialChartBudget

theorem cubic_bound {x : ℝ} {a b c d : ℚ} {f : ℝ → ℝ} (A B C D : ℝ)
    (he : ∀ t, f t = A + B*t + C*t^2 + D*t^3)
    (h₁ : |B+2*C*x+3*D*x^2| ≤ (b : ℝ))
    (h₂ : |2*C+6*D*x| ≤ (c : ℝ)) (h₃ : |6*D| ≤ (d : ℝ)) :
    ∀ n : ℕ, 1 ≤ n → n ≤ 9 → |iteratedDeriv n f x| ≤ (cubic a b c d n : ℝ) := by
  have e₁ : deriv f = fun t => B+2*C*t+3*D*t^2 := by
    rw [funext he]
    funext t
    have ht := hasDerivAt_id' t
    exact ((((ht.const_mul B).const_add A).fun_add ((ht.fun_pow 2).const_mul C)).fun_add
      ((ht.fun_pow 3).const_mul D)).congr_deriv (by norm_num; ring) |>.deriv
  have e₂ : deriv (fun t : ℝ => B+2*C*t+3*D*t^2) = fun t => 2*C+6*D*t := by
    funext t
    have ht := hasDerivAt_id' t
    exact (((ht.const_mul (2*C)).const_add B).fun_add
      ((ht.fun_pow 2).const_mul (3*D))).congr_deriv (by norm_num; ring) |>.deriv
  have e₃ : deriv (fun t : ℝ => 2*C+6*D*t) = fun _ => 6*D := by
    funext t
    exact (((hasDerivAt_id' t).const_mul (6*D)).const_add (2*C)).congr_deriv (by ring) |>.deriv
  rintro (_|_|_|_|n) hn _
  · omega
  · rw [iteratedDeriv_succ', e₁, iteratedDeriv_zero]
    exact h₁
  · rw [iteratedDeriv_succ', e₁, iteratedDeriv_succ', e₂, iteratedDeriv_zero]
    exact h₂
  · rw [iteratedDeriv_succ', e₁, iteratedDeriv_succ', e₂, iteratedDeriv_succ', e₃,
      iteratedDeriv_zero]
    exact h₃
  · rw [iteratedDeriv_succ', e₁, iteratedDeriv_succ', e₂, iteratedDeriv_succ', e₃]
    simp [iteratedDeriv_const, cubic]

def N (s : ℝ) := 32 - 27*s + 15*s^2 + 45*s^3/4
def H (s : ℝ) := 128 - 48*s - 5*v s^3

/-- The interval contains the radial coordinate and bounds its absolute value
at its upper end, including the small extension to negative radii. -/
structure Cell (l u : ℚ) (p : Plane) : Prop where
  hb : p ∈ band
  hl : (l : ℝ) ≤ p.1
  hu : p.1 ≤ (u : ℝ)
  abs : |p.1| ≤ (u : ℝ)
  tests : Tests l u

namespace Cell
variable {l u : ℚ} {p : Plane} (h : Cell l u p)
include h

theorem vlow : (vq l : ℝ) ≤ v p.1 := by
  unfold vq v
  push_cast
  linarith [h.hl]

theorem vhigh : v p.1 ≤ (vq u : ℝ) := by
  unfold vq v
  push_cast
  linarith [h.hu]

theorem wlow : (wmin l u : ℝ) ≤ w p.1 := by
  unfold wmin wq w
  push_cast
  rcases le_total p.1 (3/4) with hs|hs
  · apply min_le_of_left_le
    nlinarith [h.hl]
  · apply min_le_of_right_le
    nlinarith [h.hu]

theorem Nlow : (lower l u : ℝ) ≤ N p.1 := by
  have he : (max (l : ℝ) 0)^2 ≤ p.1^2 := by
    rcases le_total (l : ℝ) 0 with he|he
    · rw [max_eq_right he]
      nlinarith
    · rw [max_eq_left he]
      exact pow_le_pow_left₀ he h.hl 2
  unfold lower N
  push_cast
  linarith [h.hu, (show Odd 3 by decide).strictMono_pow.monotone h.hl]

theorem N16 : 16 ≤ N p.1 := by
  exact le_trans (by exact_mod_cast h.tests.2.2.1) h.Nlow

theorem Nhigh : |N p.1| ≤ (upper l u : ℝ) := by
  rw [abs_of_nonneg (by linarith [h.N16] : 0 ≤ N p.1)]
  have hs := pow_le_pow_left₀ (abs_nonneg _) h.abs 2
  rw [sq_abs] at hs
  unfold upper N
  push_cast
  linarith [h.hl, (show Odd 3 by decide).strictMono_pow.monotone h.hu]

theorem Hhigh : |H p.1| ≤ ((128 - 48*l - 5*(vq l)^3 : ℚ) : ℝ) := by
  have hs := (range_band h.hb).2
  have h₁ : v p.1 ≤ 2501/1000 := by unfold v; linarith
  have h₂ := (show Odd 3 by decide).strictMono_pow.monotone h₁
  rw [abs_of_nonneg (by unfold H; linarith : 0 ≤ H p.1)]
  unfold H
  push_cast
  linarith [h.hl, (show Odd 3 by decide).strictMono_pow.monotone h.vlow]

theorem Ubound : Scalar (uv l) v⁻¹ p.1 := by
  apply recip_bound _ h.vlow (by unfold v; fun_prop)
  · refine cubic_bound 1 (3/2) 0 0 (fun t => by unfold v; ring) ?_ ?_ ?_ <;> norm_num
  · exact_mod_cast h.tests.1

theorem Wbound : Scalar (wv l u) w⁻¹ p.1 := by
  obtain ⟨hs,hs'⟩ := range_band h.hb
  apply recip_bound _ h.wlow (by unfold w; fun_prop)
  · refine cubic_bound 1 (9/2) (-3) 0 (fun t => by unfold w; ring) ?_ ?_ ?_ <;> norm_num
    rw [abs_le]
    constructor <;> linarith
  · exact_mod_cast h.tests.2.1

theorem Nbound : Scalar (nv l u) N p.1 := by
  obtain ⟨hs,hs'⟩ := range_band h.hb
  refine ⟨by unfold N; fun_prop, ?_⟩
  rintro (_|n) hn
  · rw [iteratedDeriv_zero]
    exact h.Nhigh
  refine cubic_bound 32 (-27) 15 (45/4) (fun t => by unfold N; ring) ?_ ?_ ?_ _
    (Nat.succ_pos n) hn
  all_goals norm_num
  all_goals rw [abs_le]; constructor <;> nlinarith

theorem Hbound : Scalar (hv l) H p.1 := by
  obtain ⟨hs,hs'⟩ := range_band h.hb
  refine ⟨by unfold H v; fun_prop, ?_⟩
  rintro (_|n) hn
  · rw [iteratedDeriv_zero]
    exact h.Hhigh
  refine cubic_bound 123 (-141/2) (-135/4) (-135/8) (fun t => by unfold H v; ring)
    ?_ ?_ ?_ _ (Nat.succ_pos n) hn
  all_goals norm_num
  all_goals rw [abs_le]; constructor <;> nlinarith

end Cell
end Submission.Obl.Clifford__trialChartBudget
