import Submission.Obl.iharm_step_drift_from_optimizers.Supports
import Submission.Obl.iharm_step_drift_from_optimizers.Drift
import Submission.Obl.iharm_step_drift_from_optimizers.Steps

open Set

namespace Submission.Obl.iharm_step_drift_from_optimizers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The analytic envelope data imply the quantitative one-step inequality. -/
lemma drift_of_envelope_data (f v : E × ℝ → ℝ) (P M : ℝ → E × ℝ → ℝ)
    (hP : ∀ r z, P r z = sSup (Set.range fun w : E =>
      f (w, z.2 + r) - ‖w - z.1‖ ^ 2 / (2 * r)))
    (hM : ∀ r z, M r z = sInf (Set.range fun w : E =>
      v (w, z.2 - r) + ‖w - z.1‖ ^ 2 / (2 * r)))
    (hPc : ∀ r, 0 < r → ∀ z : E × ℝ, 0 < z.2 → ∀ w : E,
      f (w, z.2 + r) - ‖w - z.1‖ ^ 2 / (2 * r) ≤ P r z)
    (hMc : ∀ r, 0 < r → ∀ z : E × ℝ, ∀ w : E,
      M r z ≤ v (w, z.2 - r) + ‖w - z.1‖ ^ 2 / (2 * r))
    (hconc : ∀ s : ℝ, 0 < s → ConcaveOn ℝ Set.univ
      (fun w : E => f (w, s) - ‖w‖ ^ 2 / (2 * s)))
    (eps t : ℝ) (x Qp Qm Q0 : E) (heps : 0 < eps) (ht : eps < t)
    (hQp : P (2 * eps) (x, t) = f (x + (2 * eps) • Qp, t + 2 * eps) -
      ‖(x + (2 * eps) • Qp) - x‖ ^ 2 / (4 * eps))
    (hQm : M (2 * eps) (x, t) = v (x + (2 * eps) • (-Qm), t - 2 * eps) +
      ‖(x + (2 * eps) • (-Qm)) - x‖ ^ 2 / (4 * eps))
    (hQ0 : P eps (x, t) = f (x + eps • Q0, t + eps) -
      ‖(x + eps • Q0) - x‖ ^ 2 / (2 * eps))
    (hpath : ∀ b d : E, -(Real.log 2 / (2 * eps)) * ‖b - d‖ ^ 2 ≤
      f (x + d, t) + P (2 * eps) (x + b, t) -
        2 * P eps (x + (1 / 2 : ℝ) • (b + d), t))
    (hback : v (x, t) + M (2 * eps) (x, t) ≤ 2 * M eps (x, t)) :
    (P eps (x, t) - M eps (x, t)) / (2 * eps) +
        (1 / 32 : ℝ) * (‖Qp - Q0‖ ^ 2 + ‖Qm - Q0‖ ^ 2) ≤
      (((P eps (x + eps • Qp, t + eps) - M eps (x + eps • Qp, t + eps)) / (2 * eps)) +
        ((P eps (x - eps • Qm, t - eps) - M eps (x - eps • Qm, t - eps)) / (2 * eps))) / 2 := by
  have ht0 : 0 < t := heps.trans ht
  have htwo : 0 < 2 * eps := by positivity
  have hpmax (w : E) : f (w, t + 2 * eps) - ‖w - x‖ ^ 2 / (4 * eps) ≤
      f (x + (2 * eps) • Qp, t + 2 * eps) -
        ‖(x + (2 * eps) • Qp) - x‖ ^ 2 / (4 * eps) := by
    have h := hPc (2 * eps) htwo (x, t) ht0 w
    rw [hQp] at h
    convert h using 1 <;> congr 1 <;> ring
  have hmmin (w : E) : v (x + (2 * eps) • (-Qm), t - 2 * eps) +
      ‖(x + (2 * eps) • (-Qm)) - x‖ ^ 2 / (4 * eps) ≤
        v (w, t - 2 * eps) + ‖w - x‖ ^ 2 / (4 * eps) := by
    have h := hMc (2 * eps) htwo (x, t) w
    rw [hQm] at h
    convert h using 1 <;> congr 1 <;> ring
  have hpstep : P (2 * eps) (x, t) = P eps (x + eps • Qp, t + eps) -
      eps / 2 * ‖Qp‖ ^ 2 := by
    have h := maximizing_half_step (f := fun w => f (w, t + 2 * eps)) heps x Qp hpmax
    have hhalf : P eps (x + eps • Qp, t + eps) =
        f (x + (2 * eps) • Qp, t + 2 * eps) - eps / 2 * ‖Qp‖ ^ 2 := by
      rw [hP]
      change sSup (range fun w : E => f (w, t + eps + eps) -
        ‖w - (x + eps • Qp)‖ ^ 2 / (2 * eps)) = _
      rw [show t + eps + eps = t + 2 * eps by ring]
      exact h
    rw [twice_step_cost heps] at hQp
    linarith only [hQp, hhalf]
  have hmstep : M (2 * eps) (x, t) = M eps (x - eps • Qm, t - eps) +
      eps / 2 * ‖Qm‖ ^ 2 := by
    have h := minimizing_half_step (f := fun w => v (w, t - 2 * eps)) heps x (-Qm) hmmin
    have hhalf : M eps (x - eps • Qm, t - eps) =
        v (x + (2 * eps) • (-Qm), t - 2 * eps) + eps / 2 * ‖Qm‖ ^ 2 := by
      rw [hM]
      change sInf (range fun w : E => v (w, (t - eps) - eps) +
        ‖w - (x - eps • Qm)‖ ^ 2 / (2 * eps)) = _
      rw [show (t - eps) - eps = t - 2 * eps by ring]
      simpa only [smul_neg, ← sub_eq_add_neg, norm_neg] using h
    rw [twice_step_cost heps, norm_neg] at hQm
    linarith only [hQm, hhalf]
  have hupper (b : E) : P (2 * eps) (x + b, t) ≤
      P (2 * eps) (x, t) + inner ℝ Qp b + ‖b‖ ^ 2 / (2 * t) := by
    have hm (w : E) : f (w, t + 2 * eps) - ‖w - x‖ ^ 2 / (2 * (2 * eps)) ≤
        f (x + (2 * eps) • Qp, t + 2 * eps) -
          ‖(x + (2 * eps) • Qp) - x‖ ^ 2 / (2 * (2 * eps)) := by
      convert hpmax w using 1 <;> congr 1 <;> ring
    have h := (forward_supports htwo (by linarith : 2 * eps < t + 2 * eps)
      (hconc _ (by positivity : 0 < t + 2 * eps)) hm b).2
    have hq : (2 * eps)⁻¹ • ((x + (2 * eps) • Qp) - x) = Qp := by
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ htwo.ne', one_smul]
    simp only [hq, show t + 2 * eps - 2 * eps = t by ring] at h
    simpa only [hP] using h
  have hlower (h : E) : P eps (x, t) + inner ℝ Q0 h - ‖h‖ ^ 2 / (2 * eps) ≤
      P eps (x + h, t) := by
    have hm (w : E) : f (w, t + eps) - ‖w - x‖ ^ 2 / (2 * eps) ≤
        f (x + eps • Q0, t + eps) - ‖(x + eps • Q0) - x‖ ^ 2 / (2 * eps) := by
      have hw := hPc eps heps (x, t) ht0 w
      rwa [hQ0] at hw
    have hh := (forward_supports heps (by linarith : eps < t + eps)
      (hconc _ (by positivity : 0 < t + eps)) hm h).1
    have hq : eps⁻¹ • ((x + eps • Q0) - x) = Q0 := by
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ heps.ne', one_smul]
    simp only [hq] at hh
    simpa only [hP] using hh
  let e := P eps (x - eps • Qm, t - eps) + eps / 2 * ‖Qm‖ ^ 2 - f (x, t)
  have hcomp (d : E) : f (x + d, t) ≤ f (x, t) + e + inner ℝ Qm d + ‖d‖ ^ 2 / (2 * eps) := by
    have h := hPc eps heps (x - eps • Qm, t - eps) (by dsimp; linarith) (x + d)
    have htime : (t - eps) + eps = t := by ring
    have hspace : (x + d) - (x - eps • Qm) = d + eps • Qm := by abel
    change f (x + d, (t - eps) + eps) -
      ‖(x + d) - (x - eps • Qm)‖ ^ 2 / (2 * eps) ≤ _ at h
    rw [htime, hspace, competitor_cost heps] at h
    dsimp [e]
    linarith only [h]
  have hgap := velocity_gap_of_path_midpoint (f := fun w => f (w, t))
    (F1 := fun w => P eps (w, t)) (F2 := fun w => P (2 * eps) (w, t))
    heps ht hpath hcomp hupper hlower
  have hgap' : eps / 8 * (‖Qp - Q0‖ ^ 2 + ‖Qm - Q0‖ ^ 2) ≤
      P (2 * eps) (x, t) + P eps (x - eps • Qm, t - eps) - 2 * P eps (x, t) +
        eps / 2 * ‖Qm‖ ^ 2 := by
    dsimp [e] at hgap
    linarith only [hgap]
  have hmc := hMc eps heps (x + eps • Qp, t + eps) x
  have hcost : ‖x - (x + eps • Qp)‖ ^ 2 / (2 * eps) = eps / 2 * ‖Qp‖ ^ 2 := by
    simp only [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp
    <;> ring
  change M eps (x + eps • Qp, t + eps) ≤
    v (x, (t + eps) - eps) + ‖x - (x + eps • Qp)‖ ^ 2 / (2 * eps) at hmc
  rw [show (t + eps) - eps = t by ring, hcost] at hmc
  apply one_step_algebra heps hpstep hmstep hgap' (by linarith only [hmc, hback]) rfl rfl rfl

end Submission.Obl.iharm_step_drift_from_optimizers
