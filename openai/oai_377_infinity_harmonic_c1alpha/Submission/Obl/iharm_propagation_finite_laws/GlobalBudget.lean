import Submission.Obl.iharm_propagation_finite_laws.WalkBudgets

namespace Submission.Obl.iharm_propagation_finite_laws

open WalkTools

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem stopped_all_budgets {ε R C c H D U : ℝ} {lo hi q : ℤ}
    {J : E × ℝ → ℝ} {qp qm q0 : E × ℝ → E}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hR : 0 < R) (hc : 0 < c)
    (hlo : 1 ≤ lo) (hloq : lo ≤ q) (hqhi : q ≤ hi)
    (hq : (q : ℝ) * ε = 1) (hhi : (hi : ℝ) * ε = 16)
    (hshort : ∀ s, StoppedWalk.live lo hi R s →
      ε * ‖qp (StoppedWalk.point ε s)‖ ≤ 1 ∧ ε * ‖qm (StoppedWalk.point ε s)‖ ≤ 1)
    (hJ : ∀ s, StoppedWalk.live lo hi R s →
      J (StoppedWalk.point ε s) + c *
        (‖qp (StoppedWalk.point ε s) - q0 (StoppedWalk.point ε s)‖ ^ 2 +
          ‖qm (StoppedWalk.point ε s) - q0 (StoppedWalk.point ε s)‖ ^ 2) ≤
      (J ((StoppedWalk.point ε s).1 + ε • qp (StoppedWalk.point ε s),
          (StoppedWalk.point ε s).2 + ε) +
        J ((StoppedWalk.point ε s).1 - ε • qm (StoppedWalk.point ε s),
          (StoppedWalk.point ε s).2 - ε)) / 2)
    (hU : ∀ h, J (StoppedWalk.point ε (StoppedWalk.run ε R lo hi qp qm (0, q) h)) ≤ U)
    (hstart : H - 1 ≤ J (0, 1)) (hUD : U - H + 1 ≤ c * D)
    (hvel : ∀ h, StoppedWalk.live lo hi R (StoppedWalk.run ε R lo hi qp qm (0, q) h) →
      ‖q0 (StoppedWalk.point ε (StoppedWalk.run ε R lo hi qp qm (0, q) h))‖ ≤
        C * ((1 + Real.log (R + 18)) ^ 2 +
          |Real.log (StoppedWalk.point ε (StoppedWalk.run ε R lo hi qp qm (0, q) h)).2|))
    (hcut : initialPotential C R + (R + 1) * D ≤ R ^ 2 / 8) (n : ℕ) :
    FairWalk.reward (List.cons true) (List.cons false) n
        (StoppedWalk.energy ε R lo hi qp qm q0 (0, q)) [] ≤ D ∧
      (2048 ≤ ε ^ 2 * (n : ℝ) → (5 / 8 : ℝ) ≤
        FairWalk.mean (List.cons true) (List.cons false) n
          (fun h => if (StoppedWalk.run ε R lo hi qp qm (0, q) h).2 = lo then 1 else 0) []) := by
  have hinit : StoppedWalk.point ε ((0, q) : E × ℤ) = (0, 1) := by
    simp [StoppedWalk.point, hq]
  have he := StoppedWalk.stopped_energy_budget ε R c U lo hi J qp qm q0 (0, q) hJ hU n
  rw [hinit] at he
  have henergy : FairWalk.reward (List.cons true) (List.cons false) n
      (StoppedWalk.energy ε R lo hi qp qm q0 (0, q)) [] ≤ D := by
    apply le_of_mul_le_mul_left (a := c) _ hc
    linarith
  refine ⟨henergy, fun hn => ?_⟩
  have hs₀ : lo ≤ ((0, q) : E × ℤ).2 ∧ ((0, q) : E × ℤ).2 ≤ hi ∧
      ‖((0, q) : E × ℤ).1‖ ≤ R + 1 := ⟨hloq, hqhi, by simpa using (by linarith : (0 : ℝ) ≤ R + 1)⟩
  have ht : ∀ h, ε ≤ (StoppedWalk.point ε
        (StoppedWalk.run ε R lo hi qp qm (0, q) h)).2 ∧
      (StoppedWalk.point ε (StoppedWalk.run ε R lo hi qp qm (0, q) h)).2 ≤ 16 := by
    intro h
    have hb := StoppedWalk.run_bounds hε.le hs₀ hshort h
    constructor
    · have hk : (1 : ℝ) ≤ (StoppedWalk.run ε R lo hi qp qm (0, q) h).2 := by
        exact_mod_cast hlo.trans hb.1
      simpa only [one_mul, StoppedWalk.point] using mul_le_mul_of_nonneg_right hk hε.le
    · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hb.2.1) hε.le).trans_eq hhi
  have hspace := stopped_spatial_budget hε hε1 hR.le hq ht hvel n henergy
  have hprob := horizontal_probability_bound hR
    (fun h => (StoppedWalk.run ε R lo hi qp qm (0, q) h).1) n hspace hcut
  exact stopped_success_probability hε.le (by omega) hs₀ hshort hq hhi n hn hprob

end Submission.Obl.iharm_propagation_finite_laws
