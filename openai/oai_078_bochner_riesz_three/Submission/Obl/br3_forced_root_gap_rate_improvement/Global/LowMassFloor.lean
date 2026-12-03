/-
Adapted from this LOT tree, obligation o139, session x0595, branch x0595 at
6d23a5f, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Global/LowMassFloor.lean
(the session's own notes there credit x0504/x0506/x0476 for inherited parts).
Only the namespace and the module paths were changed (Systems/Interface -> Model).
-/

/-
Adapted from this LOT tree, obligation o133, session x0474, branch x0474
at 2296c69786ea70f0892adb1e13a86ba9c966da3f, file Submission/Obl/br3_critical_rate_exclusion_of_normal_strip_l2/LowMassFloor.lean.
The accepted o110 physical model is used directly; its counting/low-score
proofs are imported, not copied. Only the namespace and adapter calls changed.
-/

import Submission.Obl.br3_packet_preliminary_rate.Smallness
import Submission.Obl.br3_packet_preliminary_rate.ScoreBounds
import Submission.Obl.br3_packet_preliminary_rate.Main
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.Selection

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Lib.BR3PacketScore

/-- A quantitative output floor fixed by the analytic class. -/
noncomputable def outputFloor (B : ClassBounds) (S : PacketSystem) : ℝ :=
  S.ε ^ (4 * B.Hhi + 4) * ∑ i, ‖S.co i‖ ^ 2

/-- The low-mass law is separated from saturation by three units. The
site count and its precision dependence come from the ACCEPTED o110
smallness lemma through the literal-system adapter. -/
theorem PacketSystem.low_mass_score_le {B : ClassBounds} {S : PacketSystem}
    (hB : B.Valid) (hS : S.InClass B) {γ K E : ℝ}
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hE : 0 < E)
    (hK : (3 / 2 : ℝ) * Real.log E ≤ K * S.ℓ)
    (hℓ : (1 / 2 : ℝ) * Real.log (2 * 180 ^ 2 * B.J * B.R ^ 4) ≤ S.ℓ)
    {k : ℕ} {p : Fin S.m → Fin k → ℝ} {D : Fin k → Aperture}
    (hlaw : S.EndpointLaw p D)
    (hfloor : ∀ o j, 0 < p o j → S.mass o ≤ S.ε ^ (4 * B.Hhi + 4) * E) :
    S.scoreNat γ p D ≤ (K - 3) * S.ℓ := by
  have hell := PacketSystem.ℓ_pos_of_inClass hS
  have hm : 0 < S.m := by
    by_contra h
    have hm0 : S.m = 0 := by omega
    have hz : (∑ o, ∑ j, p o j) = 0 := by
      apply Finset.sum_eq_zero
      intro o _
      have ho := o.isLt
      omega
    linarith [hlaw.2.1]
  have hpre := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.low_condition
    hB hS hm hE hK hℓ
  change (3 / 2 : ℝ) * Real.log S.m +
    (3 / 2 : ℝ) * Real.log (S.ε ^ (4 * B.Hhi + 2) * E) +
    (S.ℓ / 2) * (S.HP - S.t) ≤ K * S.ℓ at hpre
  have hlogeps := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.log_eps_eq
    hS
  change Real.log S.ε = -S.ℓ at hlogeps
  have hlog : Real.log (S.ε ^ (4 * B.Hhi + 4) * E) =
      Real.log (S.ε ^ (4 * B.Hhi + 2) * E) - 2 * S.ℓ := by
    rw [Real.log_mul (Real.rpow_pos_of_pos hS.1 _).ne' hE.ne',
      Real.log_mul (Real.rpow_pos_of_pos hS.1 _).ne' hE.ne',
      Real.log_rpow hS.1, Real.log_rpow hS.1, hlogeps]
    ring
  have hscore := Submission.Obl.br3_packet_preliminary_rate.frozenScore_le_of_mass_bound
    p hlaw.1 hlaw.2.1 S.mass (fun j => apWeight γ (D j).b (D j).a) S.ℓ hell.le
    (B := S.ε ^ (4 * B.Hhi + 4) * E) (W := S.HP - S.t)
    (mul_pos (Real.rpow_pos_of_pos hS.1 _) hE)
    (fun o j h => ⟨(hlaw.2.2 o j h).2.2, hfloor o j h⟩)
    (fun o j h => (Submission.Obl.br3_packet_preliminary_rate.PacketSystem.apWeight_le hγ hγ1
      (hlaw.2.2 o j h).1.1 (hlaw.2.2 o j h).1.2.1).trans
      (by linarith [(hlaw.2.2 o j h).1.2.2]))
  change S.scoreNat γ p D ≤ (3 / 2 : ℝ) * Real.log (Fintype.card (Fin S.m)) +
    (3 / 2 : ℝ) * Real.log (S.ε ^ (4 * B.Hhi + 4) * E) +
    (S.ℓ / 2) * (S.HP - S.t) at hscore
  rw [Fintype.card_fin, hlog] at hscore
  nlinarith

namespace ScoreTest

noncomputable def highMassTag (T : ScoreTest) (B : ClassBounds)
    (o : Fin T.system.m) (_ : Fin T.labels) : Bool :=
  decide (outputFloor B T.system ≤ T.system.mass o)

theorem energy_pos {T : ScoreTest} {B : ClassBounds} {γ : ℝ} (hT : T.Valid B γ) :
    0 < ∑ i, ‖T.system.co i‖ ^ 2 := by
  have hsum : 0 < ∑ o, ∑ j, T.law o j := by rw [hT.2.2.2.1]; norm_num
  obtain ⟨o, _, ho⟩ := (Finset.sum_pos_iff_of_nonneg (fun o _ =>
    Finset.sum_nonneg (fun j _ => hT.2.2.1 o j))).mp hsum
  obtain ⟨j, _, hj⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => hT.2.2.1 o j)).mp ho
  exact Submission.Obl.br3_packet_preliminary_rate.PacketSystem.energy_pos_of_mass_pos (hT.2.2.2.2 o j hj).2.2

/-- Every law supported below the fixed floor has a definite deficit. -/
theorem low_mass_deficit_ge {T : ScoreTest} {B : ClassBounds} {γ β : ℝ}
    (hB : B.Valid) (hT : T.Valid B γ) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ : 0 ≤ β)
    (hE : 0 < ∑ i, ‖T.system.co i‖ ^ 2)
    (hℓ : (1 / 2 : ℝ) * Real.log (2 * 180 ^ 2 * B.J * B.R ^ 4) ≤ T.system.ℓ)
    (hfloor : ∀ o j, 0 < T.law o j → T.system.mass o ≤ outputFloor B T.system) :
    3 ≤ T.deficit γ β := by
  have hell := PacketSystem.ℓ_pos_of_inClass hT.1
  have hscore := PacketSystem.low_mass_score_le hB hT.1 hγ hγ1 hE hT.2.1.2 hℓ hT.2.2 hfloor
  have hnorm : T.nscore γ ≤ T.rootBound - 3 := (div_le_iff₀ hell).mpr hscore
  have ht : 0 ≤ T.system.t := hB.2.1.le.trans hT.1.2.2.2.2.2.1
  have hβt := mul_nonneg hβ ht
  unfold deficit
  linarith

/-- A saturated law assigns little probability to outputs below the
class floor. This permits the physical decomposition order to be fixed
before the system and current law are chosen. -/
theorem low_mass_probability_le {T : ScoreTest} {B : ClassBounds} {γ β δ ω : ℝ}
    (hB : B.Valid) (hT : T.Valid B γ) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ : 0 ≤ β)
    (hE : 0 < ∑ i, ‖T.system.co i‖ ^ 2)
    (hℓ : (1 / 2 : ℝ) * Real.log (2 * 180 ^ 2 * B.J * B.R ^ 4) ≤ T.system.ℓ)
    (hω : 0 ≤ ω) (hdef : T.deficit γ β ≤ δ)
    (hall : ∀ j, 0 < T.tagProb (T.highMassTag B) j →
      -ω ≤ (T.condTag (T.highMassTag B) j).deficit γ β) :
    T.tagProb (T.highMassTag B) false ≤
      (δ + ω + (3 / 2 : ℝ) * Real.log 2 / T.system.ℓ) / (3 + ω) := by
  classical
  have hbad : ∀ j : Bool, j = false → 0 < T.tagProb (T.highMassTag B) j →
      3 ≤ (T.condTag (T.highMassTag B) j).deficit γ β := by
    intro j hj hp
    subst j
    apply low_mass_deficit_ge hB (valid_condTag hT _ hp) hγ hγ1 hβ hE hℓ
    intro o a h
    change 0 < tagTable T.law (T.highMassTag B) false o a at h
    by_contra hmass
    have hf : outputFloor B T.system ≤ T.system.mass o := le_of_lt (lt_of_not_ge hmass)
    simp [tagTable, highMassTag, hf] at h
  have h := bad_tag_prob_le hT (T.highMassTag B) (fun j => j = false)
    (by linarith : 0 < 3 + ω) hdef hall hbad
  simpa using h

end ScoreTest

/-- The output floor is available on a law of arbitrarily large current
probability, with a precision threshold uniform over all physical data.
Only the valid-rate estimate is used to bound the conditional deficits. -/
theorem PacketGrowth.low_mass_probability_small {γ β : ℝ} (hG : PacketGrowth γ β)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ : 0 ≤ β)
    (B : ClassBounds) (hB : B.Valid) (θ : ℝ) (hθ : 0 < θ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ T : ScoreTest, T.Valid B γ → T.system.ε < ε₀ →
      T.deficit γ β ≤ θ → T.tagProb (T.highMassTag B) false ≤ θ := by
  have hH : 0 < B.Hhi := hB.2.1.trans_le (hB.2.2.1.trans hB.2.2.2.1)
  let ν := θ / B.Hhi
  have hν : 0 < ν := div_pos hθ hH
  obtain ⟨εG, hεG, hdeficit⟩ := PacketGrowth.deficit_ge hG hB hν
  let L := max ((1 / 2 : ℝ) * Real.log (2 * 180 ^ 2 * B.J * B.R ^ 4))
    ((3 / 2 : ℝ) * Real.log 2 / θ)
  refine ⟨min εG (Real.exp (-L)), lt_min hεG (Real.exp_pos _), ?_⟩
  intro T hT hε hdef
  have hell := PacketSystem.ℓ_pos_of_inClass hT.1
  have hεG' := hε.trans_le (min_le_left _ _)
  have hεL := hε.trans_le (min_le_right _ _)
  have hlarge : L < T.system.ℓ := by
    have hlog := Real.log_lt_log hT.1.1 hεL
    rw [Real.log_exp] at hlog
    have hl : T.system.ℓ = -Real.log T.system.ε := by
      unfold PacketSystem.ℓ
      rw [one_div, Real.log_inv]
    linarith
  have hclass : (1 / 2 : ℝ) * Real.log (2 * 180 ^ 2 * B.J * B.R ^ 4) ≤
      T.system.ℓ := (le_max_left _ _).trans hlarge.le
  have hcost : (3 / 2 : ℝ) * Real.log 2 / T.system.ℓ ≤ θ := by
    have hL : (3 / 2 : ℝ) * Real.log 2 / θ ≤ T.system.ℓ :=
      (le_max_right _ _).trans hlarge.le
    rw [div_le_iff₀ hθ] at hL
    rw [div_le_iff₀ hell]
    nlinarith
  have ht : T.system.t ≤ B.Hhi := hT.1.2.2.2.2.2.2.1.trans hT.1.2.2.2.2.1
  have hνt : ν * T.system.t ≤ θ := by
    calc
      _ ≤ ν * B.Hhi := mul_le_mul_of_nonneg_left ht hν.le
      _ = θ := div_mul_cancel₀ _ hH.ne'
  have hall : ∀ j, 0 < T.tagProb (T.highMassTag B) j →
      -θ ≤ (T.condTag (T.highMassTag B) j).deficit γ β := by
    intro j hj
    have h := hdeficit _ (ScoreTest.valid_condTag hT _ hj) hεG'
    exact (neg_le_neg hνt).trans h
  have hprob := ScoreTest.low_mass_probability_le hB hT hγ hγ1 hβ
    (ScoreTest.energy_pos hT) hclass hθ.le hdef hall
  apply hprob.trans
  rw [div_le_iff₀ (by linarith : 0 < 3 + θ)]
  nlinarith [sq_nonneg θ]

end Submission.Obl.br3_forced_root_gap_rate_improvement
