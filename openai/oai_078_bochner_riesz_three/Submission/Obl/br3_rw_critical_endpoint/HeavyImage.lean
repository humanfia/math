import Submission.Lib.BR3Incidence

namespace Submission.Obl.br3_rw_critical_endpoint

open scoped BigOperators
open Submission.Lib.BR3Incidence

/-- Populated fibers transfer ball counts to their nearby representatives. -/
theorem heavy_image_ball_card_le {E : Type*} [PseudoMetricSpace E] [DecidableEq E]
    (S Q : Finset E) (f : E → E) {v R : ℝ}
    (hclose : ∀ x ∈ S, dist x (f x) ≤ R)
    (hpop : ∀ y ∈ Q, v ≤ ((S.filter (fun x => f x = y)).card : ℝ))
    (z : E) (r : ℝ) :
    v * ((Q.filter (fun y => dist y z ≤ r)).card : ℝ) ≤
      ((S.filter (fun x => dist x z ≤ r + R)).card : ℝ) := by
  classical
  let B := Q.filter (fun y => dist y z ≤ r)
  have hsum : (∑ y ∈ B, ((S.filter (fun x => f x = y)).card : ℝ)) =
      ((S.filter (fun x => f x ∈ B)).card : ℝ) := by
    exact_mod_cast Finset.sum_card_fiberwise_eq_card_filter S B f
  have hsub : S.filter (fun x => f x ∈ B) ⊆
      S.filter (fun x => dist x z ≤ r + R) := by
    intro x hx
    obtain ⟨hxS, hxB⟩ := Finset.mem_filter.mp hx
    have hxball := (Finset.mem_filter.mp hxB).2
    refine Finset.mem_filter.mpr ⟨hxS, ?_⟩
    have hh := dist_triangle x (f x) z
    linarith [hclose x hxS]
  calc
    _ = ∑ _y ∈ B, v := by simp [B, mul_comm]
    _ ≤ ∑ y ∈ B, ((S.filter (fun x => f x = y)).card : ℝ) :=
      Finset.sum_le_sum fun y hy => hpop y (Finset.mem_filter.mp hy).1
    _ = ((S.filter (fun x => f x ∈ B)).card : ℝ) := hsum
    _ ≤ _ := Nat.cast_le.mpr (Finset.card_le_card hsub)

/-- Flat coarse populations preserve normalized nonconcentration. The factor B
records only the retained mass and the comparison of minimum to average population. -/
theorem nonconcentrated_heavy_image {E : Type*} [PseudoMetricSpace E] [DecidableEq E]
    {δ R d C B v : ℝ} {S Q : Finset E} {f : E → E}
    (hR : 0 < R) (hδR : δ ≤ R) (hd : 0 ≤ d) (hC : 1 ≤ C)
    (_hB : 0 ≤ B) (hv : 0 < v) (h : Nonconcentrated δ d C S)
    (hclose : ∀ x ∈ S, dist x (f x) ≤ R)
    (hpop : ∀ y ∈ Q, v ≤ ((S.filter (fun x => f x = y)).card : ℝ))
    (hmass : (S.card : ℝ) ≤ B * v * Q.card) :
    Nonconcentrated R d ((2 : ℝ) ^ d * C * B) Q := by
  classical
  intro z r hRr hr1
  have hr : 0 < r := hR.trans_le hRr
  have hpow : (r + R) ^ d ≤ (2 * r) ^ d :=
    Real.rpow_le_rpow (by positivity) (by linarith) hd
  have hh := heavy_image_ball_card_le S Q f hclose hpop z r
  have hcount := h.count_le hC hd z (r + R) (by linarith)
  have hmain : v * ((Q.filter (fun y => dist y z ≤ r)).card : ℝ) ≤
      v * (((2 : ℝ) ^ d * C * B) * r ^ d * Q.card) := by
    calc
      _ ≤ ((S.filter (fun x => dist x z ≤ r + R)).card : ℝ) := hh
      _ ≤ C * (r + R) ^ d * S.card := hcount
      _ ≤ C * (2 * r) ^ d * (B * v * Q.card) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow (by linarith)) hmass
          (Nat.cast_nonneg _) (by positivity)
      _ = _ := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
        ring
  exact (mul_le_mul_iff_right₀ hv).mp hmain

end Submission.Obl.br3_rw_critical_endpoint
