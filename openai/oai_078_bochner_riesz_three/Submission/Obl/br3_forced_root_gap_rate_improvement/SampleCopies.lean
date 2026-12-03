import Submission.Obl.br3_forced_root_gap_rate_improvement.SampleBudget
import Submission.Lib.BR3PacketCut.ConditionalCopies

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Lib.BR3Homogenization
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3PacketCut

namespace ExtendedLaw

variable {S : PacketSystem} {k : ℕ} {D : Fin k → Aperture}
  {Ω P : Type*} [Fintype Ω] [Fintype P] (p : ExtendedLaw S D Ω) (coarse : Ω → P)

noncomputable def copyTable (c : P) (ω : Ω) : ℝ := by
  classical
  exact if coarse ω = c then p.probability ω else 0

theorem copyTable_nonneg (c : P) (ω : Ω) : 0 ≤ p.copyTable coarse c ω := by
  classical
  unfold copyTable
  split_ifs <;> first | exact p.nonneg _ | exact le_rfl

theorem copyTable_total : (∑ c, ∑ ω, p.copyTable coarse c ω) = 1 := by
  classical
  rw [Finset.sum_comm]
  simpa [copyTable] using p.total

/-- Positivity of the actual conditional product gives positivity of both
original samples and equality of their assigned coarse cells. -/
theorem copy_support {z : (P × Ω) × Ω}
    (hz : 0 < conditionalCopyLaw (p.copyTable coarse) z) :
    coarse z.1.2 = z.1.1 ∧ coarse z.2 = z.1.1 ∧
      0 < p.probability z.1.2 ∧ 0 < p.probability z.2 := by
  classical
  have hleft : 0 < p.copyTable coarse z.1.1 z.1.2 := by
    by_contra! hn
    have heq := le_antisymm hn (p.copyTable_nonneg coarse _ _)
    rw [conditionalCopyLaw_eq, heq, zero_mul, zero_div] at hz
    exact (lt_irrefl 0 hz)
  have hright : 0 < p.copyTable coarse z.1.1 z.2 := by
    by_contra! hn
    have heq := le_antisymm hn (p.copyTable_nonneg coarse _ _)
    rw [conditionalCopyLaw_eq, heq, mul_zero, zero_div] at hz
    exact (lt_irrefl 0 hz)
  unfold copyTable at hleft hright
  split_ifs at hleft with hl
  · split_ifs at hright with hr
    · exact ⟨hl, hr, hleft, hright⟩
    · exact (lt_irrefl 0 hright).elim
  · exact (lt_irrefl 0 hleft).elim

/-- The first physical observation of two conditionally independent full
samples. Incoming labels remain in each sample, rather than being erased. -/
noncomputable def copyLeft : ExtendedLaw S D ((P × Ω) × Ω) where
  probability := conditionalCopyLaw (p.copyTable coarse)
  site z := p.site z.1.2
  label z := p.label z.1.2
  nonneg := conditionalCopyLaw_nonneg _ (p.copyTable_nonneg coarse)
  total := conditionalCopyLaw_sum _ (p.copyTable_nonneg coarse) (p.copyTable_total coarse)
  support z hz := p.support z.1.2 (p.copy_support coarse hz).2.2.1

/-- The second physical observation of the same actual copy probability. -/
noncomputable def copyRight : ExtendedLaw S D ((P × Ω) × Ω) where
  probability := conditionalCopyLaw (p.copyTable coarse)
  site z := p.site z.2
  label z := p.label z.2
  nonneg := conditionalCopyLaw_nonneg _ (p.copyTable_nonneg coarse)
  total := conditionalCopyLaw_sum _ (p.copyTable_nonneg coarse) (p.copyTable_total coarse)
  support z hz := p.support z.2 (p.copy_support coarse hz).2.2.2

/-- Every first-sample observable has exactly its original distribution. -/
theorem copyLeft_fiber {T : Type*} (f : Ω → T) (v : T) :
    fiberMass (p.copyLeft coarse).probability (fun z => f z.1.2) v =
      fiberMass p.probability f v := by
  classical
  unfold fiberMass
  simp only [copyLeft, Fintype.sum_prod_type]
  calc
    _ = ∑ c, ∑ ω, if f ω = v then p.copyTable coarse c ω else 0 := by
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro ω _
      by_cases h : f ω = v
      · simp only [h, ite_true, conditionalCopyLaw_row _ (p.copyTable_nonneg coarse)]
      · simp [h]
    _ = _ := by rw [Finset.sum_comm]; simp [copyTable, Finset.sum_ite_irrel]

/-- The two physical sample marginals agree, including all old randomness. -/
theorem copyRight_fiber {T : Type*} (f : Ω → T) (v : T) :
    fiberMass (p.copyRight coarse).probability (fun z => f z.2) v =
      fiberMass p.probability f v := by
  classical
  have hswap : fiberMass (p.copyRight coarse).probability (fun z => f z.2) v =
      fiberMass (p.copyLeft coarse).probability (fun z => f z.1.2) v := by
    unfold fiberMass
    simp only [copyLeft, copyRight, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ω _
    apply Finset.sum_congr rfl
    intro ω' _
    simp only [conditionalCopyLaw_eq]
    split_ifs <;> ring
  exact hswap.trans (p.copyLeft_fiber coarse f v)

theorem copyLeft_physicalTable : (p.copyLeft coarse).physicalTable = p.physicalTable := by
  funext O j
  exact p.copyLeft_fiber coarse (fun ω => (p.site ω, p.label ω)) (O, j)

theorem copyRight_physicalTable : (p.copyRight coarse).physicalTable = p.physicalTable := by
  funext O j
  exact p.copyRight_fiber coarse (fun ω => (p.site ω, p.label ω)) (O, j)

@[simp] theorem copyLeft_score (γ : ℝ) : (p.copyLeft coarse).score γ = p.score γ := by
  unfold score
  rw [p.copyLeft_physicalTable coarse]

@[simp] theorem copyRight_score (γ : ℝ) : (p.copyRight coarse).score γ = p.score γ := by
  unfold score
  rw [p.copyRight_physicalTable coarse]

@[simp] theorem copyLeft_deficit (K γ β : ℝ) :
    ((p.copyLeft coarse).toTest K).deficit γ β = (p.toTest K).deficit γ β := by
  change K + β * S.t - (p.copyLeft coarse).score γ / S.ℓ =
    K + β * S.t - p.score γ / S.ℓ
  rw [p.copyLeft_score coarse]

@[simp] theorem copyRight_deficit (K γ β : ℝ) :
    ((p.copyRight coarse).toTest K).deficit γ β = (p.toTest K).deficit γ β := by
  change K + β * S.t - (p.copyRight coarse).score γ / S.ℓ =
    K + β * S.t - p.score γ / S.ℓ
  rw [p.copyRight_score coarse]

/-- The conditional-dependence cost of a stochastic event in the actual
copy extension is at most the log reciprocal of its actual probability. -/
theorem copy_event_information_increment
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace P] [MeasurableSingletonClass P]
    {B : Type*} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (base : P → B) (A : ((P × Ω) × Ω) → Prop) [DecidablePred A]
    (hA : 0 < (p.copyLeft coarse).eventMass A) :
    let q := ((p.copyLeft coarse).condition A hA).probability
    information (tableMeasure q) (fun z => z.1.1) (fun z => p.label z.2)
        (fun z => (p.label z.1.2, base z.1.1)) -
      information (tableMeasure q) (fun z => z.1.1) (fun z => p.label z.2)
        (fun z => base z.1.1) ≤ Real.log (1 / (p.copyLeft coarse).eventMass A) := by
  exact conditionalCopyLaw_event_information_increment (p.copyTable coarse)
    (p.copyTable_nonneg coarse) (p.copyTable_total coarse) A hA rfl
    (fun _ ω => p.label ω) (fun _ ω => p.label ω) base

/-- Small far-copy probability gives one actual aperture label for every
coarse cell, including cells carrying no current probability. -/
theorem exists_aperture_predictor (near : Fin k → Fin k → Prop) [DecidableRel near]
    (hfar : (p.copyLeft coarse).eventMass
      (fun z => ¬ near (p.label z.1.2) (p.label z.2)) < (1 / 4 : ℝ)) :
    ∃ predict : P → Fin k, (3 / 4 : ℝ) ≤ p.eventMass
      (fun ω => near (predict (coarse ω)) (p.label ω)) := by
  classical
  haveI : Nonempty Ω := by
    by_contra! he
    haveI : IsEmpty Ω := he
    have h := p.total
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at h
    norm_num at h
  obtain ⟨predict, hpredict⟩ := exists_predictor_of_small_far_copy_mass
    (p.copyTable coarse) (p.copyTable_nonneg coarse) (p.copyTable_total coarse)
    (fun ω ω' => near (p.label ω) (p.label ω')) hfar
  refine ⟨fun c => p.label (predict c), ?_⟩
  have hsum : (∑ c, ∑ ω, if near (p.label (predict c)) (p.label ω) then
      p.copyTable coarse c ω else 0) =
      p.eventMass (fun ω => near (p.label (predict (coarse ω))) (p.label ω)) := by
    rw [Finset.sum_comm]
    unfold eventMass
    apply Finset.sum_congr rfl
    intro ω _
    simp only [copyTable]
    trans ∑ c, if coarse ω = c then
      (if near (p.label (predict c)) (p.label ω) then p.probability ω else 0) else 0
    · apply Finset.sum_congr rfl
      intro c _
      split_ifs <;> rfl
    · simp
  rwa [hsum] at hpredict

end ExtendedLaw

end Submission.Obl.br3_forced_root_gap_rate_improvement
