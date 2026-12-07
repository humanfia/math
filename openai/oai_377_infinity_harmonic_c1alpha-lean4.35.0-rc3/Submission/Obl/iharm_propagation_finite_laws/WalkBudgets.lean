import Submission.Obl.iharm_propagation_finite_laws.WalkTools
import Submission.Obl.iharm_propagation_finite_laws.Potentials

namespace Submission.Obl.iharm_propagation_finite_laws

open WalkTools

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem potential_average_bound {C R B : ℝ} (hR : 0 ≤ R)
    (x : List Bool → E) (t cost : List Bool → ℝ)
    (ht : ∀ h, 0 ≤ t h ∧ t h ≤ 16) (hx0 : x [] = 0) (ht0 : t [] = 1)
    (hstep : ∀ h, (potential C R (x (true :: h)) (t (true :: h)) +
      potential C R (x (false :: h)) (t (false :: h))) / 2 ≤
      potential C R (x h) (t h) + (R + 1) * cost h)
    (n : ℕ)
    (hbudget : FairWalk.reward (List.cons true) (List.cons false) n cost [] ≤ B) :
    FairWalk.mean (List.cons true) (List.cons false) n (fun h => ‖x h‖ ^ 2) [] ≤
      initialPotential C R + (R + 1) * B := by
  have hm := FairWalk.mean_mono (List.cons true) (List.cons false) n
    (fun h => norm_sq_le_potential hR (ht h).1 (ht h).2 (C := C) (x := x h)) []
  have hp := FairWalk.potential_upper (List.cons true) (List.cons false) n
    (F := fun h => potential C R (x h) (t h)) (cost := fun h => (R + 1) * cost h) hstep []
  rw [FairWalk.reward_smul, hx0, ht0, potential_initial] at hp
  have hb := mul_le_mul_of_nonneg_left hbudget (by linarith : 0 ≤ R + 1)
  linarith

theorem stopped_spatial_budget {ε R C B : ℝ} {lo hi q : ℤ}
    {qp qm q0 : E × ℝ → E} (hε : 0 < ε) (hε1 : ε ≤ 1) (hR : 0 ≤ R)
    (hq : (q : ℝ) * ε = 1)
    (ht : ∀ h, ε ≤ (StoppedWalk.point ε
        (StoppedWalk.run ε R lo hi qp qm (0, q) h)).2 ∧
      (StoppedWalk.point ε (StoppedWalk.run ε R lo hi qp qm (0, q) h)).2 ≤ 16)
    (hvel : ∀ h, StoppedWalk.live lo hi R (StoppedWalk.run ε R lo hi qp qm (0, q) h) →
      ‖q0 (StoppedWalk.point ε (StoppedWalk.run ε R lo hi qp qm (0, q) h))‖ ≤
        C * ((1 + Real.log (R + 18)) ^ 2 +
          |Real.log (StoppedWalk.point ε (StoppedWalk.run ε R lo hi qp qm (0, q) h)).2|))
    (n : ℕ)
    (hbudget : FairWalk.reward (List.cons true) (List.cons false) n
      (StoppedWalk.energy ε R lo hi qp qm q0 (0, q)) [] ≤ B) :
    FairWalk.mean (List.cons true) (List.cons false) n
      (fun h => ‖(StoppedWalk.run ε R lo hi qp qm (0, q) h).1‖ ^ 2) [] ≤
      initialPotential C R + (R + 1) * B := by
  apply potential_average_bound hR
    (fun h => (StoppedWalk.run ε R lo hi qp qm (0, q) h).1)
    (fun h => (StoppedWalk.point ε (StoppedWalk.run ε R lo hi qp qm (0, q) h)).2)
    (StoppedWalk.energy ε R lo hi qp qm q0 (0, q))
    (fun h => ⟨hε.le.trans (ht h).1, (ht h).2⟩) rfl
    (by simpa [StoppedWalk.run, StoppedWalk.point] using hq) _ n hbudget
  intro h
  by_cases hl : StoppedWalk.live lo hi R (StoppedWalk.run ε R lo hi qp qm (0, q) h)
  · have hp := potential_drift hε.le hε1 (hε.trans_le (ht h).1) (ht h).1
      (ht h).2 hl.2.2.le (hvel h hl)
      (qp := qp (StoppedWalk.point ε (StoppedWalk.run ε R lo hi qp qm (0, q) h)))
      (qm := qm (StoppedWalk.point ε (StoppedWalk.run ε R lo hi qp qm (0, q) h)))
    simpa [StoppedWalk.energy, StoppedWalk.run, StoppedWalk.next, StoppedWalk.point,
      hl, Int.cast_add, Int.cast_sub, add_mul, sub_mul] using hp
  · simp [StoppedWalk.energy, StoppedWalk.run, StoppedWalk.next, hl]

theorem horizontal_probability_bound {R A : ℝ} (hR : 0 < R)
    (x : List Bool → E) (n : ℕ)
    (hx : FairWalk.mean (List.cons true) (List.cons false) n (fun h => ‖x h‖ ^ 2) [] ≤ A)
    (hA : A ≤ R ^ 2 / 8) :
    FairWalk.mean (List.cons true) (List.cons false) n
      (fun h => if R ≤ ‖x h‖ then 1 else 0) [] ≤ 1 / 8 := by
  classical
  have hpoint : ∀ h, R ^ 2 * (if R ≤ ‖x h‖ then 1 else 0) ≤ ‖x h‖ ^ 2 := by
    intro h
    split_ifs with hh
    · simpa using pow_le_pow_left₀ hR.le hh 2
    · simp
  have hm := FairWalk.mean_mono (List.cons true) (List.cons false) n hpoint []
  rw [FairWalk.mean_smul] at hm
  have hs : 0 < R ^ 2 := sq_pos_of_pos hR
  apply (mul_le_mul_iff_right₀ hs).mp
  calc
    _ ≤ A := hm.trans hx
    _ ≤ R ^ 2 / 8 := hA
    _ = _ := by ring

theorem stopped_success_probability {ε R : ℝ} {lo hi : ℤ} {qp qm : E × ℝ → E}
    {s₀ : E × ℤ} (hε : 0 ≤ ε) (hlo : 0 ≤ lo)
    (hs₀ : lo ≤ s₀.2 ∧ s₀.2 ≤ hi ∧ ‖s₀.1‖ ≤ R + 1)
    (hshort : ∀ s, StoppedWalk.live lo hi R s →
      ε * ‖qp (StoppedWalk.point ε s)‖ ≤ 1 ∧ ε * ‖qm (StoppedWalk.point ε s)‖ ≤ 1)
    (hstart : (s₀.2 : ℝ) * ε = 1) (hupper : (hi : ℝ) * ε = 16) (n : ℕ)
    (hn : 2048 ≤ ε ^ 2 * (n : ℝ))
    (hsp : FairWalk.mean (List.cons true) (List.cons false) n
      (fun h => if R ≤ ‖(StoppedWalk.run ε R lo hi qp qm s₀ h).1‖ then 1 else 0) [] ≤ 1 / 8) :
    (5 / 8 : ℝ) ≤ FairWalk.mean (List.cons true) (List.cons false) n
      (fun h => if (StoppedWalk.run ε R lo hi qp qm s₀ h).2 = lo then 1 else 0) [] := by
  classical
  have hu := StoppedWalk.upper_exit_budget hε hlo hs₀ hshort n
  rw [hstart, hupper] at hu
  have hv := StoppedWalk.survival_horizon_budget hε hlo hs₀ hshort n
  rw [hupper] at hv
  have hv0 := FairWalk.mean_nonneg (List.cons true) (List.cons false) n
    (StoppedWalk.survival_nonneg ε R lo hi qp qm s₀) []
  have hvn := mul_le_mul_of_nonneg_right hn hv0
  have hp : ∀ h, (1 : ℝ) ≤
      (if (StoppedWalk.run ε R lo hi qp qm s₀ h).2 = lo then 1 else 0) +
      (if (StoppedWalk.run ε R lo hi qp qm s₀ h).2 = hi then 1 else 0) +
      (if R ≤ ‖(StoppedWalk.run ε R lo hi qp qm s₀ h).1‖ then 1 else 0) +
      StoppedWalk.survival ε R lo hi qp qm s₀ h := by
    intro h
    have hb := StoppedWalk.run_bounds hε hs₀ hshort h
    dsimp [StoppedWalk.survival]
    split_ifs <;> simp_all [StoppedWalk.live] <;> omega
  have hm := FairWalk.mean_mono (List.cons true) (List.cons false) n hp []
  simp only [FairWalk.mean_const, FairWalk.mean_add] at hm
  nlinarith only [hu, hv, hvn, hm, hsp]

end Submission.Obl.iharm_propagation_finite_laws
