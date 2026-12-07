import Submission.Obl.k4_cap_class_terminal_charts.Charts

namespace Submission.Obl.k4_cap_class_terminal_charts

open MeasureTheory Set
open scoped BigOperators

/-- A selected packet cannot exceed block duration times its assigned prior mass. -/
theorem packet_mass_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (T : ℕ) (j : Fin (2 ^ T)) (A : Set α) (F : Set (α × ℝ))
    (hF : F ⊆ A ×ˢ timeBlock T j) :
    (ν.prod volume) F ≤ ν A * ENNReal.ofReal (1 / (2 : ℝ) ^ T) := by
  calc
    (ν.prod volume) F ≤ (ν.prod volume) (A ×ˢ timeBlock T j) := measure_mono hF
    _ = ν A * ENNReal.ofReal (1 / (2 : ℝ) ^ T) := by
      rw [Measure.prod_prod, timeBlock, Real.volume_Icc]
      congr 2
      ring

/-- The assignment budget within one world and one time block. -/
theorem block_assignment_budget {W T : ℕ} (s : ChartSystem W T)
    (ν : Fin W → Measure Trajectory)
    (hA : ∀ b, MeasurableSet (s.assignment b))
    (hdisj : ∀ b b', b ≠ b' → s.world b = s.world b' → s.block b = s.block b' →
      Disjoint (s.assignment b) (s.assignment b'))
    (hF : ∀ b, s.event b ⊆ s.assignment b ×ˢ timeBlock T (s.block b))
    (γ : Fin W) (j : Fin (2 ^ T)) :
    ∑ b ∈ Finset.univ.filter (fun b => s.world b = γ ∧ s.block b = j),
      ((ν γ).prod volume) (s.event b) ≤
        (ν γ) univ * ENNReal.ofReal (1 / (2 : ℝ) ^ T) := by
  classical
  let I := Finset.univ.filter (fun b => s.world b = γ ∧ s.block b = j)
  have hpair : (↑I : Set (Fin s.count)).PairwiseDisjoint s.assignment := by
    intro b hb b' hb' hbb'
    have hb0 := (Finset.mem_filter.mp hb).2
    have hb1 := (Finset.mem_filter.mp hb').2
    exact hdisj b b' hbb' (hb0.1.trans hb1.1.symm) (hb0.2.trans hb1.2.symm)
  calc
    _ ≤ ∑ b ∈ I, (ν γ) (s.assignment b) * ENNReal.ofReal (1 / (2 : ℝ) ^ T) := by
      apply Finset.sum_le_sum
      intro b hb
      have hbγ := (Finset.mem_filter.mp hb).2.1
      simpa only [hbγ] using packet_mass_le (ν (s.world b)) T (s.block b)
        (s.assignment b) (s.event b) (hF b)
    _ = (∑ b ∈ I, (ν γ) (s.assignment b)) * ENNReal.ofReal (1 / (2 : ℝ) ^ T) :=
      (Finset.sum_mul ..).symm
    _ ≤ (ν γ) univ * ENNReal.ofReal (1 / (2 : ℝ) ^ T) := by
      apply mul_le_mul' ?_ le_rfl
      rw [← measure_biUnion_finset hpair (fun b _ => hA b)]
      exact measure_mono (subset_univ _)

/-- There is exactly one unit of total duration in a common dyadic time partition. -/
theorem dyadic_total_duration (T : ℕ) :
    (2 ^ T : ℕ) * ENNReal.ofReal (1 / (2 : ℝ) ^ T) = 1 := by
  have hq : (0 : ℝ) < (2 : ℝ) ^ T := by positivity
  calc
    _ = ENNReal.ofReal ((2 : ℝ) ^ T) * ENNReal.ofReal (1 / (2 : ℝ) ^ T) := by
      norm_cast
    _ = ENNReal.ofReal ((2 : ℝ) ^ T * (1 / (2 : ℝ) ^ T)) :=
      (ENNReal.ofReal_mul hq.le).symm
    _ = 1 := by rw [mul_one_div_cancel hq.ne']; norm_num

/-- Summing over disjoint assignments in each world and block gives the
original prior budget; this does not require the incidence laws to be normalized. -/
theorem assignment_budget {W T : ℕ} (s : ChartSystem W T)
    (ω : Fin W → ℝ) (ν : Fin W → Measure Trajectory)
    (hA : ∀ b, MeasurableSet (s.assignment b))
    (hdisj : ∀ b b', b ≠ b' → s.world b = s.world b' → s.block b = s.block b' →
      Disjoint (s.assignment b) (s.assignment b'))
    (hF : ∀ b, s.event b ⊆ s.assignment b ×ˢ timeBlock T (s.block b)) :
    ∑ b, ENNReal.ofReal (ω (s.world b)) * ((ν (s.world b)).prod volume) (s.event b) ≤
      ∑ γ, ENNReal.ofReal (ω γ) * (ν γ) univ := by
  classical
  let q := ENNReal.ofReal (1 / (2 : ℝ) ^ T)
  have hq : ∑ _j : Fin (2 ^ T), q = 1 := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using dyadic_total_duration T
  have hgroup (γ : Fin W) (j : Fin (2 ^ T)) :
      ∑ b ∈ Finset.univ.filter (fun b => s.world b = γ ∧ s.block b = j),
        ENNReal.ofReal (ω (s.world b)) * ((ν (s.world b)).prod volume) (s.event b) ≤
      (ENNReal.ofReal (ω γ) * (ν γ) univ) * q := by
    calc
      _ = ENNReal.ofReal (ω γ) *
          ∑ b ∈ Finset.univ.filter (fun b => s.world b = γ ∧ s.block b = j),
            ((ν γ).prod volume) (s.event b) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b hb
        rw [(Finset.mem_filter.mp hb).2.1]
      _ ≤ ENNReal.ofReal (ω γ) * ((ν γ) univ * q) := by
        apply mul_le_mul' le_rfl
        exact block_assignment_budget s ν hA hdisj hF γ j
      _ = _ := (mul_assoc ..).symm
  calc
    _ = ∑ γ, ∑ j, ∑ b ∈ Finset.univ.filter
        (fun b => s.world b = γ ∧ s.block b = j),
        ENNReal.ofReal (ω (s.world b)) * ((ν (s.world b)).prod volume) (s.event b) := by
      simpa only [Fintype.sum_prod_type, Prod.mk.injEq] using
        (Finset.sum_fiberwise Finset.univ (fun b => (s.world b, s.block b))
          (fun b => ENNReal.ofReal (ω (s.world b)) *
            ((ν (s.world b)).prod volume) (s.event b))).symm
    _ ≤ ∑ γ, ∑ _j : Fin (2 ^ T), (ENNReal.ofReal (ω γ) * (ν γ) univ) * q := by
      exact Finset.sum_le_sum (fun γ _ => Finset.sum_le_sum (fun j _ => hgroup γ j))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro γ _
      rw [← Finset.mul_sum, hq, mul_one]

/-- With probability priors and normalized nonnegative world weights the
entire selected incidence mass is at most one. -/
theorem assignment_budget_le_one {W T : ℕ} (s : ChartSystem W T)
    (ω : Fin W → ℝ) (ν : Fin W → Measure Trajectory)
    (hω : ∀ γ, 0 ≤ ω γ) (hωsum : ∑ γ, ω γ = 1)
    (hν : ∀ γ, IsProbabilityMeasure (ν γ))
    (hA : ∀ b, MeasurableSet (s.assignment b))
    (hdisj : ∀ b b', b ≠ b' → s.world b = s.world b' → s.block b = s.block b' →
      Disjoint (s.assignment b) (s.assignment b'))
    (hF : ∀ b, s.event b ⊆ s.assignment b ×ˢ timeBlock T (s.block b)) :
    ∑ b, ENNReal.ofReal (ω (s.world b)) * ((ν (s.world b)).prod volume) (s.event b) ≤ 1 := by
  have h := assignment_budget s ω ν hA hdisj hF
  have hmass : ∀ γ, (ν γ) univ = 1 := by
    intro γ
    let := hν γ
    exact measure_univ
  rw [show (∑ γ, ENNReal.ofReal (ω γ) * (ν γ) univ) = 1 by
    simp only [hmass, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun γ _ => hω γ), hωsum]
    norm_num] at h
  exact h

end Submission.Obl.k4_cap_class_terminal_charts
