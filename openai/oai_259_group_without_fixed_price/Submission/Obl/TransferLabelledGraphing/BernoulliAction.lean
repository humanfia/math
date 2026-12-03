import ChallengeDeps
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Constructions.UnitInterval

namespace Submission.Obl.TransferLabelledGraphing

open MeasureTheory Set

variable {Γ Ω : Type*} [Group Γ] [MeasurableSpace Ω] [MulAction Γ (Γ → Ω)]

/-- Coordinate permutations preserve the Bernoulli product probability. -/
theorem bernoulli_isPMP (P : Measure Ω) [IsProbabilityMeasure P]
    (hact : ∀ (g : Γ) (x : Γ → Ω) (h : Γ), (g • x) h = x (g⁻¹ * h)) :
    FixedPrice.IsPMPAction Γ (Measure.infinitePi (fun _ : Γ => P)) := by
  intro g
  have hfun : (fun x : Γ → Ω => g • x) = (fun x h => x (g⁻¹ * h)) := by
    funext x h
    exact hact g x h
  rw [hfun]
  refine ⟨by fun_prop, ?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj (fun a b hab => mul_left_cancel hab)

private theorem measure_prod_eq_zero [MeasurableEq Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [NullSingletonClass P] :
    P.prod P {p : Ω × Ω | p.1 = p.2} = 0 := by
  rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
  have hsection (x : Ω) : Prod.mk x ⁻¹' {p : Ω × Ω | p.1 = p.2} = {x} := by
    ext y
    simp [eq_comm]
  simp only [hsection, measure_singleton, lintegral_zero]

/-- A nonidentity shift fixes a null set, since it equates two independent nonatomic coordinates. -/
theorem bernoulli_fixed_null [MeasurableEq Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [NullSingletonClass P]
    (hact : ∀ (g : Γ) (x : Γ → Ω) (h : Γ), (g • x) h = x (g⁻¹ * h))
    (g : Γ) (hg : g ≠ 1) :
    (Measure.infinitePi (fun _ : Γ => P)) {x : Γ → Ω | g • x = x} = 0 := by
  have hne : (1 : Γ) ≠ g⁻¹ := by
    intro heq
    exact hg (by simpa only [inv_inv, inv_one] using congrArg (fun q : Γ => q⁻¹) heq.symm)
  have hmap := Measure.infinitePi_map_eval_prod (P := fun _ : Γ => P) hne
  have hdiag : MeasurableSet {p : Ω × Ω | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hzero : (Measure.infinitePi (fun _ : Γ => P))
      ((fun x : Γ → Ω => (x 1, x g⁻¹)) ⁻¹' {p : Ω × Ω | p.1 = p.2}) = 0 := by
    rw [← Measure.map_apply (by fun_prop) hdiag, hmap, measure_prod_eq_zero P]
  apply measure_mono_null (t := (fun x : Γ → Ω => (x 1, x g⁻¹)) ⁻¹'
      {p : Ω × Ω | p.1 = p.2}) _ hzero
  intro x hx
  have heq := congrFun hx 1
  simpa only [Set.mem_preimage, Set.mem_ofPred_eq, hact, mul_one, eq_comm] using heq

/-- Countability turns the individual null fixed sets into essential freeness. -/
theorem bernoulli_isEssentiallyFree [Countable Γ] [MeasurableEq Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NullSingletonClass P]
    (hact : ∀ (g : Γ) (x : Γ → Ω) (h : Γ), (g • x) h = x (g⁻¹ * h)) :
    FixedPrice.IsEssentiallyFree Γ (Measure.infinitePi (fun _ : Γ => P)) := by
  rw [FixedPrice.IsEssentiallyFree, ae_all_iff]
  intro g
  by_cases hg : g = 1
  · simp [hg]
  · have hnull := bernoulli_fixed_null P hact g hg
    have hae : ∀ᵐ x ∂Measure.infinitePi (fun _ : Γ => P), g • x ≠ x := by
      apply ae_iff.2
      simpa only [not_not] using hnull
    filter_upwards [hae] with x hx hfix
    exact False.elim (hx hfix)

/-- Essential freeness for the Lebesgue unit-interval Bernoulli action used in the challenge. -/
theorem bernoulli_unitInterval_free [Countable Γ] [MulAction Γ (Γ → unitInterval)]
    (hact : ∀ (g : Γ) (x : Γ → unitInterval) (h : Γ), (g • x) h = x (g⁻¹ * h)) :
    FixedPrice.IsEssentiallyFree Γ
      (Measure.infinitePi (fun _ : Γ => (volume : Measure unitInterval))) :=
  bernoulli_isEssentiallyFree volume hact

end Submission.Obl.TransferLabelledGraphing
