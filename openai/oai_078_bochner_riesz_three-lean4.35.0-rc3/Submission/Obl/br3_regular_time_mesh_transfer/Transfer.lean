import Submission.Obl.br3_regular_time_mesh_transfer.CrudeBound
import Submission.Obl.br3_regular_time_mesh_transfer.Restriction

open Finset

namespace Submission.Obl.br3_regular_time_mesh_transfer

open Submission.Lib.BR3RateModel

/-- A bound on a positive event transfers to the original table with a loss
proportional to the exceptional mass, and an absolute logarithmic error. -/
theorem score_transfer_event {n m : ℕ} (p : Fin n → Fin m → ℝ) (c : Fin m → ℝ)
    (E : Fin n → Fin m → Prop) {ρ h b δ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hp : ∀ i j, 0 ≤ p i j)
    (hprob : (∑ i, ∑ j, p i j) = 1)
    (hc : ∀ j, c j ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ j k, c j ≠ c k → ρ ≤ |c j - c k|)
    (hE : 0 < eventMass p E) (hδ : 0 ≤ δ)
    (hlower : -(Real.log 16 / Real.log (1 / ρ)) ≤ h)
    (hgood : score c (Real.log (1 / ρ)) (eventRestr p E) ≤
      h + Real.log (1 / eventMass p E) / Real.log (1 / ρ) + b + δ) :
    score c (Real.log (1 / ρ)) p ≤ h + b + δ +
      eventMass p (fun i j => ¬ E i j) * (2 + |b|) +
      (Real.log 16 + 6 * Real.log 2 + 1) / Real.log (1 / ρ) := by
  classical
  let P := eventMass p E
  let q := eventMass p (fun i j => ¬ E i j)
  let ℓ := Real.log (1 / ρ)
  have hell : 0 < ℓ := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hP : 0 < P := hE
  have hq : 0 ≤ q := eventMass_nonneg hp _
  have hPq : P + q = 1 := by simpa only [P, q, hprob] using eventMass_add_compl p E
  have hP1 : P ≤ 1 := by linarith
  have hq1 : q ≤ 1 := by linarith
  have hbad : q * score c ℓ (eventRestr p (fun i j => ¬ E i j)) ≤
      q * (2 + 2 * Real.log 2 / ℓ) := by
    rcases hq.eq_or_lt with hz | hpos
    · simp [← hz]
    · apply mul_le_mul_of_nonneg_left _ hq
      exact score_le_two _ c hρ hρ1 (eventRestr_nonneg hp _)
        (eventRestr_prob _ _ hpos) hc hsep
  have hsplit := score_event_split c hell p E hp hprob
  have hgood' := mul_le_mul_of_nonneg_left hgood hP.le
  change P * score c ℓ (eventRestr p E) ≤
    P * (h + Real.log (1 / P) / ℓ + b + δ) at hgood'
  change score c ℓ p ≤ _ at hsplit ⊢
  have hlog : P * Real.log (1 / P) ≤ 1 := by
    rw [one_div, Real.log_inv]
    have hh := Real.self_sub_one_le_mul_log hP.le
    nlinarith
  have hnorm : P * (Real.log (1 / P) / ℓ) ≤ 1 / ℓ := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hlog hell.le
  have hlog16 : 0 ≤ Real.log 16 / ℓ := div_nonneg (Real.log_nonneg (by norm_num)) hell.le
  have hqh : -q * h ≤ Real.log 16 / ℓ := by
    calc
      -q * h = q * (-h) := by ring
      _ ≤ q * (Real.log 16 / ℓ) := mul_le_mul_of_nonneg_left (by linarith) hq
      _ ≤ 1 * (Real.log 16 / ℓ) := mul_le_mul_of_nonneg_right hq1 hlog16
      _ = _ := one_mul _
  have hqb : -q * b ≤ q * |b| := by
    have hh := mul_le_mul_of_nonneg_left (neg_le_abs b) hq
    nlinarith
  have hPδ : P * δ ≤ δ := by simpa using mul_le_mul_of_nonneg_right hP1 hδ
  have hlog2 : 0 ≤ 2 * Real.log 2 / ℓ := by positivity
  have hqlog : q * (2 * Real.log 2 / ℓ) ≤ 2 * Real.log 2 / ℓ := by
    simpa using mul_le_mul_of_nonneg_right hq1 hlog2
  have hPh : P * h = h - q * h := by nlinarith [congrArg (fun x => x * h) hPq]
  have hPb : P * b = b - q * b := by nlinarith [congrArg (fun x => x * b) hPq]
  change score c ℓ p ≤ h + b + δ + q * (2 + |b|) +
    (Real.log 16 + 6 * Real.log 2 + 1) / ℓ
  change score c ℓ p ≤ P * score c ℓ (eventRestr p E) +
    q * score c ℓ (eventRestr p (fun i j => ¬ E i j)) + 4 * Real.log 2 / ℓ at hsplit
  calc
    _ ≤ P * (h + Real.log (1 / P) / ℓ + b + δ) +
        q * (2 + 2 * Real.log 2 / ℓ) + 4 * Real.log 2 / ℓ :=
      hsplit.trans (add_le_add (add_le_add hgood' hbad) le_rfl)
    _ ≤ (h - q * h) + (b - q * b) + δ + 1 / ℓ +
        2 * q + 2 * Real.log 2 / ℓ + 4 * Real.log 2 / ℓ := by
      rw [mul_add, mul_add, mul_add, mul_add]
      rw [hPh, hPb]
      linarith
    _ ≤ h + b + δ + q * (2 + |b|) +
        (Real.log 16 + 6 * Real.log 2 + 1) / ℓ := by
      simp only [add_div, mul_div_assoc] at *
      nlinarith

lemma score_eq_data {γ ρ : ℝ} (F : FiniteCapData γ ρ 0) :
    score F.c (Real.log (1 / ρ)) F.p = F.h + F.excess := by
  unfold score FiniteCapData.excess logTransport
  simp only [← F.row, ← F.col, mul_zero, zero_sub]
  ring

/-- The exceptional mass and precision can be chosen before all finite data. -/
theorem exists_event_stability (b κ : ℝ) (hκ : 0 < κ) :
    ∃ δ ρ₀ : ℝ, 0 < δ ∧ 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 →
      ∀ γ : ℝ, ∀ F : FiniteCapData γ ρ 0, ∀ E : Fin F.n → Fin F.m → Prop,
      1 - δ ≤ eventMass F.p E →
      score F.c (Real.log (1 / ρ)) (eventRestr F.p E) ≤
        F.h + Real.log (1 / eventMass F.p E) / Real.log (1 / ρ) + b + κ / 2 →
      score F.c (Real.log (1 / ρ)) F.p ≤ F.h + b + κ := by
  classical
  let A := 2 + |b|
  have hA : 0 < A := by dsimp [A]; positivity
  let δ := min (1 / 4 : ℝ) (κ / (8 * A))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hκ (by positivity))
  have hδ1 : δ ≤ 1 / 4 := min_le_left _ _
  have hδκ : δ * A ≤ κ / 8 := by
    have hh := mul_le_mul_of_nonneg_right (min_le_right (1 / 4 : ℝ) (κ / (8 * A))) hA.le
    dsimp only [δ]
    calc
      min (1 / 4 : ℝ) (κ / (8 * A)) * A ≤ κ / (8 * A) * A := hh
      _ = κ / 8 := by field_simp
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := Submission.Lib.BR3Transport.exists_precision_threshold
    (C := Real.log 16 + 6 * Real.log 2 + 1) (κ := κ / 4) (by positivity)
  refine ⟨δ, ρ₀, hδ, hρ₀, fun ρ hρ hρ₀ γ F E hmass hgood => ?_⟩
  have hρ1 : ρ < 1 := hρ₀.trans_le (min_le_right _ _)
  have hE : 0 < eventMass F.p E := by linarith
  have hμ (i : Fin F.n) : 0 ≤ F.μ i := by
    rw [F.row]
    exact sum_nonneg fun j _ => F.nonneg i j
  have hprob : (∑ i, F.μ i) = 1 := by simp only [F.row, F.prob]
  have hlower := cap_level_lower hρ hρ1 F.μ F.V F.A₀ hμ hprob F.norm
    (by simpa only [add_zero] using F.cap)
  have hh := score_transfer_event F.p F.c E hρ hρ1 F.nonneg F.prob
    (fun j => (F.time j).1) F.sep hE (by positivity : 0 ≤ κ / 2) hlower hgood
  have hsum := eventMass_add_compl F.p E
  rw [F.prob] at hsum
  have hq : eventMass F.p (fun i j => ¬ E i j) ≤ δ := by linarith
  have hqA : eventMass F.p (fun i j => ¬ E i j) * (2 + |b|) ≤ κ / 8 :=
    (mul_le_mul_of_nonneg_right hq hA.le).trans hδκ
  have herr := Hρ ρ hρ hρ₀
  linarith

end Submission.Obl.br3_regular_time_mesh_transfer
