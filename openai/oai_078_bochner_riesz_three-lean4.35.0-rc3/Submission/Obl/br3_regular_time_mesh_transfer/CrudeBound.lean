import Submission.Obl.br3_regular_time_mesh_transfer.ScoreTransfer
import Submission.Lib.BR3RateModel

open Finset

namespace Submission.Obl.br3_regular_time_mesh_transfer

open Submission.Lib.BR3Transport Submission.Lib.BR3RateModel

/-- The elementary rate-two bound needs only the separated time labels. -/
lemma score_le_two {n m : ℕ} (p : Fin n → Fin m → ℝ) (c : Fin m → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hp : ∀ i j, 0 ≤ p i j)
    (hprob : (∑ i, ∑ j, p i j) = 1)
    (hc : ∀ j, c j ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ j k, c j ≠ c k → ρ ≤ |c j - c k|) :
    score c (Real.log (1 / ρ)) p ≤ 2 + 2 * Real.log 2 / Real.log (1 / ρ) := by
  classical
  let μ : Fin n → ℝ := fun i => ∑ j, p i j
  let ν : Fin m → ℝ := fun j => ∑ i, p i j
  have hμ : ∀ i, 0 ≤ μ i := fun i => sum_nonneg fun j _ => hp i j
  have hν : ∀ j, 0 ≤ ν j := fun j => sum_nonneg fun i _ => hp i j
  have hμsum : ∑ i, μ i = 1 := hprob
  have hνsum : ∑ j, ν j = 1 := by
    dsimp only [ν]
    rw [sum_comm]
    exact hprob
  have hI : 0 ≤ tableInformation p := by
    rw [tableInformation_eq_sum p hp, ← sum_product']
    refine Submission.Obl.br3_transport_score_row_conditioning.gibbs_sum
      (univ ×ˢ univ) (fun ij => p ij.1 ij.2) (fun ij => μ ij.1 * ν ij.2)
      (fun ij _ => hp ij.1 ij.2) (fun ij _ => mul_nonneg (hμ _) (hν _))
      ?_ ?_
    · intro ij _ hij
      exact mul_pos (hij.trans_le (single_le_sum (fun j _ => hp ij.1 j) (mem_univ ij.2)))
        (hij.trans_le (single_le_sum (fun i _ => hp i ij.2) (mem_univ ij.1)))
    · rw [sum_product, sum_product]
      simp only [← mul_sum, hνsum, mul_one, hμsum, hprob, μ]
      norm_num
  have htime := table_conditional_time_le p μ c hp hprob (fun _ => rfl)
  have hcard := distinct_time_log_card_le c hρ hρ1 (t := 1) (by norm_num) hc
    (by simpa only [Real.rpow_one] using hsep)
  have hell : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have ht := div_le_div_of_nonneg_right (htime.trans hcard) hell.le
  rw [add_div, one_mul, div_self hell.ne'] at ht
  rw [score_eq_information c _ p hp]
  simp only [μ] at ht
  have hi := div_nonneg hI hell.le
  simp only [fiberMass, neg_div, mul_div_assoc] at *
  linarith

/-- Sixteen depth-zero caps cover the norm-two particle domain. -/
lemma cap_level_lower {n : ℕ} {ρ γ h : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (μ : Fin n → ℝ) (V A₀ : Fin n → ℂ)
    (hμ : ∀ i, 0 ≤ μ i) (hprob : (∑ i, μ i) = 1)
    (hnorm : ∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2)
    (hcap : CapMassBound ρ γ 1 μ V A₀ h) :
    -(Real.log 16 / Real.log (1 / ρ)) ≤ h := by
  classical
  let center : Bool × Bool → ℂ := fun s =>
    Complex.mk (if s.1 then 1 else -1) (if s.2 then 1 else -1)
  have cover (v : ℂ) (hv : ‖v‖ ≤ 2) : ∃ s : Bool × Bool,
      |(v - center s).re| ≤ 1 ∧ |(v - center s).im| ≤ 1 := by
    have hh : InRectangle v 0 1 (2 * (1 : ℝ)) (2 * (1 : ℝ)) := by
      simpa [InRectangle] using And.intro
        ((Complex.abs_re_le_norm v).trans hv) ((Complex.abs_im_le_norm v).trans hv)
    obtain ⟨s, hs⟩ := rectangle_four_cover (by norm_num : (1 : ℂ) ≠ 0) hh
    exact ⟨s, by simpa [InRectangle, center] using hs⟩
  let P : ((Bool × Bool) × (Bool × Bool)) → Fin n → Prop := fun st i =>
    |(V i - center st.1).re| ≤ 1 ∧ |(V i - center st.1).im| ≤ 1 ∧
    |(A₀ i - center st.2).re| ≤ 1 ∧ |(A₀ i - center st.2).im| ≤ 1
  have hcover (i : Fin n) : ∃ st, P st i := by
    obtain ⟨s, hs⟩ := cover (V i) (hnorm i).1
    obtain ⟨t, ht⟩ := cover (A₀ i) (hnorm i).2
    exact ⟨(s, t), hs.1, hs.2, ht.1, ht.2⟩
  have hi (i : Fin n) : μ i ≤ ∑ st, if P st i then μ i else 0 := by
    obtain ⟨st, hst⟩ := hcover i
    have hh := single_le_sum (s := (univ : Finset ((Bool × Bool) × (Bool × Bool))))
      (f := fun st => if P st i then μ i else 0)
      (fun st _ => by split_ifs <;> simp [hμ i]) (mem_univ st)
    simpa [hst] using hh
  have hst (st : (Bool × Bool) × (Bool × Bool)) :
      (∑ i, if P st i then μ i else 0) ≤ ρ ^ (-h) := by
    have hh := hcap 0 0 1 (center st.1) (center st.2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simpa [P, sum_filter] using hh
  have hmass : (1 : ℝ) ≤ 16 * ρ ^ (-h) := by
    calc
      1 = ∑ i, μ i := hprob.symm
      _ ≤ ∑ i, ∑ st, if P st i then μ i else 0 := sum_le_sum fun i _ => hi i
      _ = ∑ st, ∑ i, if P st i then μ i else 0 := sum_comm
      _ ≤ ∑ _st : (Bool × Bool) × (Bool × Bool), ρ ^ (-h) := sum_le_sum fun st _ => hst st
      _ = _ := by norm_num
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 1) hmass
  rw [Real.log_one, Real.log_mul (by norm_num) (by positivity), Real.log_rpow hρ] at hl
  have hell : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have heq : Real.log ρ = -Real.log (1 / ρ) := by simp
  rw [heq] at hl
  rw [← neg_div]
  apply (div_le_iff₀ hell).mpr
  nlinarith

end Submission.Obl.br3_regular_time_mesh_transfer
