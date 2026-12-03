import Submission.Obl.br3_forced_root_gap_rate_improvement.ReplacementBudget

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open MeasureTheory
open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information

/-- A physical coarse label is determined by its observation even when
other conditioning data are stochastic. -/
theorem conditional_function_of_observation
    {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [Fintype X] [Fintype Y] [Fintype Z]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [MeasurableSingletonClass Z]
    (μ : Measure Ω) (x : Ω → X) (y : Ω → Y) (f : X → Z)
    (hx : Measurable x) (hy : Measurable y) :
    conditional μ (fun ω => f (x ω)) (fun ω => (x ω, y ω)) = 0 := by
  have h := entropy_comp_injective μ (hx.prodMk hy) (fun p : X × Y => (f p.1, p))
    (by intro p q hp; exact congrArg Prod.snd hp)
  change entropy μ (fun ω => (f (x ω), x ω, y ω)) = entropy μ (fun ω => (x ω, y ω)) at h
  unfold conditional
  rw [h, sub_self]

namespace ExtendedLaw

variable {S : PacketSystem} {k : ℕ} {D : Fin k → Aperture}
  {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  (p : ExtendedLaw S D Ω)

/-- Shape bounds on the occupied current law give the actual mean weight
bound, including zero-mass samples and stochastic aperture labels. -/
theorem meanWeight_upper {γ b η u : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hshape : ∀ ω, 0 < p.probability ω → (D (p.label ω)).b ≤ b + η ∧ (D (p.label ω)).a ≤ u) :
    p.meanWeight γ ≤ (1 + γ) * (b + η) + (1 - γ) * u := by
  have hpoint (ω : Ω) : p.probability ω * apWeight γ (D (p.label ω)).b (D (p.label ω)).a ≤
      p.probability ω * ((1 + γ) * (b + η) + (1 - γ) * u) := by
    rcases (p.nonneg ω).eq_or_lt with hz | hp
    · simp only [← hz, zero_mul, le_refl]
    · apply mul_le_mul_of_nonneg_left _ hp.le
      unfold apWeight
      exact add_le_add (mul_le_mul_of_nonneg_left (hshape ω hp).1 (by linarith))
        (mul_le_mul_of_nonneg_left (hshape ω hp).2 (by linarith))
  have h := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => hpoint ω)
  rw [← Finset.sum_mul, p.total, one_mul] at h
  exact h

/-- The large isotropic replacement gives its full eccentricity gain in
coarse conditional entropy on this same current physical law. -/
theorem coarse_lower_of_big_replacement
    {P : Type*} [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P]
    (coarse : Ω → P) {γ b η u error : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hℓ : 0 < S.ℓ) (I : IsotropicMenu S u)
    (hshape : ∀ ω, 0 < p.probability ω → (D (p.label ω)).b ≤ b + η ∧ (D (p.label ω)).a ≤ u)
    (hreplace : conditional (tableMeasure p.probability) p.site (fun ω => I.index (p.site ω)) -
      conditional (tableMeasure p.probability) p.site p.label +
      S.ℓ * (2 * u - p.meanWeight γ) ≤ 2 * error * S.ℓ) :
    ((1 + γ) * (u - b) - (1 + γ) * η - 2 * error) * S.ℓ -
        conditional (tableMeasure p.probability) p.site coarse ≤
      conditional (tableMeasure p.probability) coarse p.label := by
  have hw := mul_le_mul_of_nonneg_right (p.meanWeight_upper hγ hγ1 hshape) hℓ.le
  have h := p.coarse_entropy_of_isotropic_replacement coarse I (error := error * S.ℓ)
    (by nlinarith only [hreplace])
  nlinarith only [h, hw]

/-- The small isotropic replacement bounds the information in the original
aperture. The physical geometry may then supply the displayed list costs. -/
theorem coarse_information_upper_of_small_replacement
    {P B : Type*} [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (coarse : Ω → P) (base : Ω → B) {γ b η u error : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hℓ : 0 < S.ℓ) (I : IsotropicMenu S b)
    (hshape : ∀ ω, 0 < p.probability ω → (D (p.label ω)).b ≤ b + η ∧ (D (p.label ω)).a ≤ u)
    (hreplace : conditional (tableMeasure p.probability) p.site (fun ω => I.index (p.site ω)) -
      conditional (tableMeasure p.probability) p.site p.label +
      S.ℓ * (2 * b - p.meanWeight γ) ≤ 2 * error * S.ℓ) :
    information (tableMeasure p.probability) coarse p.label base ≤
      ((1 - γ) * (u - b) + (1 + γ) * η + 2 * error) * S.ℓ +
        conditional (tableMeasure p.probability) (fun ω => I.index (p.site ω)) base +
        conditional (tableMeasure p.probability) base p.label +
        conditional (tableMeasure p.probability) coarse (fun ω => (p.site ω, base ω)) := by
  have hw := mul_le_mul_of_nonneg_right (p.meanWeight_upper hγ hγ1 hshape) hℓ.le
  have h := p.coarse_information_of_isotropic_replacement coarse base I (error := error * S.ℓ)
    (by nlinarith only [hreplace])
  nlinarith only [h, hw]

end ExtendedLaw

end Submission.Obl.br3_forced_root_gap_rate_improvement
