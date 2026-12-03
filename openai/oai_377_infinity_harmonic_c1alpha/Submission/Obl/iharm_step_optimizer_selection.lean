import Mathlib
import ChallengeDeps
import Submission.Obl.iharm_propagation_envelope_tests.Growth
import Submission.Obl.iharm_propagation_envelope_tests.Attainment
import Submission.Obl.iharm_constant_slope_comparison.Envelopes
import Submission.Obl.iharm_step_optimizer_selection.Velocities
set_option linter.unusedVariables false

/-!
# `Submission.iharm_step_optimizer_selection`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.iharm_step_optimizer_selection`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/iharm_step_optimizer_selection/`
belong to this obligation.
-/

theorem Submission.iharm_step_optimizer_selection : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (κ G : ℝ) (P M : ℝ → (E × ℝ → ℝ) → E × ℝ → ℝ) (v W : E × ℝ → ℝ), (∀ (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ), P r f z = sSup (Set.range fun y : E => f (y, z.2 + r) - ‖y - z.1‖ ^ 2 / (2 * r))) → (∀ (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ), M r f z = sInf (Set.range fun y : E => f (y, z.2 - r) + ‖y - z.1‖ ^ 2 / (2 * r))) → (0 < G) → (Continuous v) → (∀ K : ℝ, 2 ≤ K → ∀ (x : E) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K → |v (x, t)| ≤ G * K * (1 + Real.log K) ^ 2) → (ContinuousOn W {z : E × ℝ | 0 < z.2}) → (∀ z : E × ℝ, 0 < z.2 → v z - κ ^ 2 * z.2 / 2 ≤ W z ∧ W z ≤ v z) → ∃ Qp Qm Q0 : ℝ → E × ℝ → E, (∀ ε : ℝ, 0 < ε → ∀ z : E × ℝ, 0 < z.2 → P (2 * ε) W z = W (z.1 + (2 * ε) • (Qp ε z), z.2 + 2 * ε) - ε * ‖(Qp ε z)‖ ^ 2) ∧ (∀ ε : ℝ, 0 < ε → ∀ z : E × ℝ, 0 < z.2 → M (2 * ε) v z = v (z.1 - (2 * ε) • (Qm ε z), z.2 - 2 * ε) + ε * ‖(Qm ε z)‖ ^ 2) ∧ (∀ ε : ℝ, 0 < ε → ∀ z : E × ℝ, 0 < z.2 → P ε W z = W (z.1 + ε • (Q0 ε z), z.2 + ε) - ε * ‖(Q0 ε z)‖ ^ 2 / 2) ∧ (∀ B : ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ z : E × ℝ, ‖z.1‖ ≤ B → 0 < z.2 → z.2 ≤ B → ε * ‖Qp ε z‖ ≤ 1 ∧ ε * ‖Qm ε z‖ ≤ 1) := by
  classical
  intro E _ _ _ κ G P M v W hP hM hG hvc hg hWc hW
  let hg' : Submission.Obl.iharm_propagation_envelope_tests.Growth v := ⟨G, hG, hg⟩
  have hvg := hg'.subquadratic
  have hng : Submission.Obl.iharm_propagation_envelope_tests.Subquadratic
      (fun z => -v z) Set.univ := by
    intro δ hδ B
    obtain ⟨A, hA, ha⟩ := hvg δ hδ B
    exact ⟨A, hA, fun x t ht hB => by simpa only [abs_neg] using ha x t ht hB⟩
  have hWg : Submission.Obl.iharm_propagation_envelope_tests.Subquadratic W
      (Set.Ioi 0) := by
    apply hvg.sandwich (c := κ ^ 2 / 2) (by positivity)
    intro z hz
    obtain ⟨hlo, hhi⟩ := hW z hz
    rw [abs_of_pos hz]
    exact ⟨by nlinarith only [hlo], hhi⟩
  have hquartic : Submission.Obl.iharm_constant_slope_comparison.HasQuarticGrowth v :=
    (show Submission.Obl.iharm_constant_slope_comparison.HasLogGrowth v from
      ⟨G, hG, hg⟩).quartic
  -- Choose spatial optimizers first, keeping their comparison with the base point.
  have hfp : ∀ (r : ℝ) (z : E × ℝ), ∃ y : E, 0 < r → 0 < z.2 →
      (P r W z = W (y, z.2 + r) - ‖y - z.1‖ ^ 2 / (2 * r)) ∧
      W (z.1, z.2 + r) ≤ W (y, z.2 + r) - ‖y - z.1‖ ^ 2 / (2 * r) := by
    intro r z
    by_cases hr : 0 < r
    · by_cases ht : 0 < z.2
      · obtain ⟨y, hy, hall⟩ :=
          Submission.Obl.iharm_propagation_envelope_tests.Penv_attains hWc hWg hr
            (show z.2 + r ∈ Set.Ioi 0 by change 0 < z.2 + r; linarith)
        refine ⟨y, fun _ _ => ⟨?_, ?_⟩⟩
        · rw [hP]
          exact hy
        · simpa using (hall z.1).trans_eq hy
      · exact ⟨0, fun _ ht' => (ht ht').elim⟩
    · exact ⟨0, fun hr' => (hr hr').elim⟩
  have hfm : ∀ (r : ℝ) (z : E × ℝ), ∃ y : E, 0 < r →
      (M r v z = v (y, z.2 - r) + ‖y - z.1‖ ^ 2 / (2 * r)) ∧
      -v (z.1, z.2 - r) ≤ -v (y, z.2 - r) - ‖y - z.1‖ ^ 2 / (2 * r) := by
    intro r z
    by_cases hr : 0 < r
    · obtain ⟨y, hy⟩ :=
        Submission.Obl.iharm_constant_slope_comparison.backwardEnvelope_attained
          hquartic hvc z.1 z.2 r hr
      refine ⟨y, fun _ => ⟨?_, ?_⟩⟩
      · rw [hM]
        exact hy
      · have hb := Submission.Obl.iharm_constant_slope_comparison.backwardEnvelope_le
          hquartic hvc z.1 z.1 z.2 r hr
        rw [hy] at hb
        simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div,
          add_zero] at hb
        linarith
    · exact ⟨0, fun hr' => (hr hr').elim⟩
  choose Yp hYp using hfp
  choose Ym hYm using hfm
  let Qp : ℝ → E × ℝ → E := fun ε z => (2 * ε)⁻¹ • (Yp (2 * ε) z - z.1)
  let Qm : ℝ → E × ℝ → E := fun ε z => (2 * ε)⁻¹ • (z.1 - Ym (2 * ε) z)
  let Q0 : ℝ → E × ℝ → E := fun ε z => ε⁻¹ • (Yp ε z - z.1)
  refine ⟨Qp, Qm, Q0, ?_, ?_, ?_, ?_⟩
  · intro ε hε z hz
    have h2ε : 0 < 2 * ε := by positivity
    change P (2 * ε) W z =
      W (z.1 + (2 * ε) • ((2 * ε)⁻¹ • (Yp (2 * ε) z - z.1)), z.2 + 2 * ε) -
        ε * ‖(2 * ε)⁻¹ • (Yp (2 * ε) z - z.1)‖ ^ 2
    rw [Submission.Obl.iharm_step_optimizer_selection.forward_endpoint h2ε,
      (hYp (2 * ε) z h2ε hz).1]
    have hc := Submission.Obl.iharm_step_optimizer_selection.velocity_cost h2ε
      (Yp (2 * ε) z - z.1)
    nlinarith only [hc]
  · intro ε hε z hz
    have h2ε : 0 < 2 * ε := by positivity
    change M (2 * ε) v z =
      v (z.1 - (2 * ε) • ((2 * ε)⁻¹ • (z.1 - Ym (2 * ε) z)), z.2 - 2 * ε) +
        ε * ‖(2 * ε)⁻¹ • (z.1 - Ym (2 * ε) z)‖ ^ 2
    rw [Submission.Obl.iharm_step_optimizer_selection.backward_endpoint h2ε,
      (hYm (2 * ε) z h2ε).1]
    have hc := Submission.Obl.iharm_step_optimizer_selection.velocity_cost h2ε
      (z.1 - Ym (2 * ε) z)
    rw [norm_sub_rev z.1 (Ym (2 * ε) z)] at hc
    nlinarith only [hc]
  · intro ε hε z hz
    change P ε W z =
      W (z.1 + ε • (ε⁻¹ • (Yp ε z - z.1)), z.2 + ε) -
        ε * ‖ε⁻¹ • (Yp ε z - z.1)‖ ^ 2 / 2
    rw [Submission.Obl.iharm_step_optimizer_selection.forward_endpoint hε,
      (hYp ε z hε hz).1,
      Submission.Obl.iharm_step_optimizer_selection.velocity_cost hε]
  · intro B
    let T : ℝ := |B| + 2
    have hT : 0 ≤ T := by dsimp [T]; positivity
    obtain ⟨Cp, hCp, hpb⟩ := hWg.optimizer_distance_bound (R := 2) (B := T)
      (by norm_num) hT
    obtain ⟨Cm, hCm, hmb⟩ := hng.optimizer_distance_bound (R := 2) (B := T)
      (by norm_num) hT
    have hC : 0 < Cp + Cm + 1 := by linarith
    refine ⟨min 1 (1 / (Cp + Cm + 1)), lt_min zero_lt_one (by positivity), ?_⟩
    intro ε hε hε₀ z hx ht htB
    have hε1 : ε ≤ 1 := hε₀.trans (min_le_left _ _)
    have hεC : ε * (Cp + Cm + 1) ≤ 1 :=
      (le_div_iff₀ hC).mp (hε₀.trans (min_le_right _ _))
    have hpC : Cp * (2 * ε) ≤ 2 := by nlinarith [mul_nonneg hε.le hCm]
    have hmC : Cm * (2 * ε) ≤ 2 := by nlinarith [mul_nonneg hε.le hCp]
    have h2ε : 0 < 2 * ε := by positivity
    have hr : 2 * ε ≤ 2 := by linarith
    have hxT : ‖z.1‖ ≤ T := by dsimp [T]; linarith [le_abs_self B]
    have htp : |z.2 + 2 * ε| ≤ T := by
      rw [abs_le]
      dsimp [T]
      constructor <;> linarith [le_abs_self B, abs_nonneg B]
    have htm : |z.2 - 2 * ε| ≤ T := by
      rw [abs_le]
      dsimp [T]
      constructor <;> linarith [le_abs_self B, abs_nonneg B]
    have hdp := hpb (2 * ε) z.1 (z.2 + 2 * ε) (Yp (2 * ε) z)
      h2ε hr hxT (by change 0 < z.2 + 2 * ε; linarith) htp
      (hYp (2 * ε) z h2ε ht).2
    have hdm := hmb (2 * ε) z.1 (z.2 - 2 * ε) (Ym (2 * ε) z)
      h2ε hr hxT (Set.mem_univ _) htm (hYm (2 * ε) z h2ε).2
    have hnp : ‖Yp (2 * ε) z - z.1‖ ≤ 2 := by nlinarith
    have hnm : ‖Ym (2 * ε) z - z.1‖ ≤ 2 := by nlinarith
    constructor
    · have hn := Submission.Obl.iharm_step_optimizer_selection.velocity_norm h2ε
        (Yp (2 * ε) z - z.1)
      change ε * ‖(2 * ε)⁻¹ • (Yp (2 * ε) z - z.1)‖ ≤ 1
      linarith
    · have hn := Submission.Obl.iharm_step_optimizer_selection.velocity_norm h2ε
        (z.1 - Ym (2 * ε) z)
      rw [norm_sub_rev z.1 (Ym (2 * ε) z)] at hn
      change ε * ‖(2 * ε)⁻¹ • (z.1 - Ym (2 * ε) z)‖ ≤ 1
      linarith
