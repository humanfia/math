import Mathlib

/-! Fatou limits for weighted comparison on sets that eventually exhaust a region. -/

open Set MeasureTheory Filter
open scoped Topology ENNReal

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.Root.FatouComparison

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}

/-- An eventual exhaustion suffices; the sets need not be nested. -/
theorem lintegral_le_of_eventual_exhaustion {A : Set X} {Aₙ : ℕ → Set X}
    (hA : MeasurableSet A) (hAₙ : ∀ n, MeasurableSet (Aₙ n))
    (hsub : ∀ n, Aₙ n ⊆ A)
    {w : X → ℝ≥0∞} {wₙ : ℕ → X → ℝ≥0∞}
    (hwm : ∀ n, AEMeasurable (wₙ n) μ)
    (hlim : ∀ᵐ x ∂μ, x ∈ A → Tendsto (fun n => wₙ n x) atTop (𝓝 (w x)))
    (hexhaust : ∀ᵐ x ∂μ, x ∈ A → ∀ᶠ n in atTop, x ∈ Aₙ n)
    (hbound : ∀ n, (∫⁻ x in Aₙ n, wₙ n x ∂μ) ≤ ν (Aₙ n)) :
    (∫⁻ x in A, w x ∂μ) ≤ ν A := by
  let u : ℕ → X → ℝ≥0∞ := fun n => (Aₙ n).indicator (wₙ n)
  have hu : ∀ n, AEMeasurable (u n) μ := fun n => (hwm n).indicator (hAₙ n)
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (A.indicator w x)) := by
    filter_upwards [hlim,hexhaust] with x hx he
    by_cases hxa : x ∈ A
    · rw [indicator_of_mem hxa]
      apply Tendsto.congr' _ (hx hxa)
      filter_upwards [he hxa] with n hn
      exact (indicator_of_mem hn (wₙ n)).symm
    · have heq : (fun n => u n x) = fun _ => 0 := by
        funext n
        exact indicator_of_notMem (fun hn => hxa (hsub n hn)) _
      rw [heq, indicator_of_notMem hxa]
      exact tendsto_const_nhds
  have hb : ∀ n, (∫⁻ x, u n x ∂μ) ≤ ν A := by
    intro n
    rw [show u n = (Aₙ n).indicator (wₙ n) from rfl, lintegral_indicator (hAₙ n)]
    exact (hbound n).trans (measure_mono (hsub n))
  calc
    _ = ∫⁻ x, A.indicator w x ∂μ := (lintegral_indicator hA w).symm
    _ = ∫⁻ x, liminf (fun n => u n x) atTop ∂μ :=
      lintegral_congr_ae (ht.mono fun _ hx => hx.liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ x, u n x ∂μ) atTop := lintegral_liminf_le' hu
    _ ≤ ν A := by
      have hh := liminf_le_liminf (f := atTop) (Eventually.of_forall hb)
      simpa only [liminf_const] using hh

/-- A limiting density strictly larger than the comparison measure forces the
region to have zero mass. No integrability assumption on the weights is needed. -/
theorem measure_eq_zero_of_strict_density [IsFiniteMeasure ν]
    {ρ : X → ℝ≥0∞} (hν : ν = μ.withDensity ρ)
    {A : Set X} {Aₙ : ℕ → Set X}
    (hA : MeasurableSet A) (hAₙ : ∀ n, MeasurableSet (Aₙ n)) (hsub : ∀ n, Aₙ n ⊆ A)
    {w : X → ℝ≥0∞} {wₙ : ℕ → X → ℝ≥0∞}
    (hwm : ∀ n, AEMeasurable (wₙ n) μ)
    (hlim : ∀ᵐ x ∂μ, x ∈ A → Tendsto (fun n => wₙ n x) atTop (𝓝 (w x)))
    (hexhaust : ∀ᵐ x ∂μ, x ∈ A → ∀ᶠ n in atTop, x ∈ Aₙ n)
    (hbound : ∀ n, (∫⁻ x in Aₙ n, wₙ n x ∂μ) ≤ ν (Aₙ n))
    {c : ℝ≥0∞} (hc : 1 < c) (hcfin : c ≠ ⊤)
    (hdom : ∀ᵐ x ∂μ.restrict A, c*ρ x ≤ w x) : ν A = 0 := by
  have hlimbound := lintegral_le_of_eventual_exhaustion hA hAₙ hsub hwm hlim hexhaust hbound
  have hmass : c*ν A ≤ ν A := by
    calc
      _ = c*(∫⁻ x in A, ρ x ∂μ) := by rw [hν, withDensity_apply _ hA]
      _ = ∫⁻ x in A, c*ρ x ∂μ := (lintegral_const_mul' c ρ hcfin).symm
      _ ≤ ∫⁻ x in A, w x ∂μ := lintegral_mono_ae hdom
      _ ≤ _ := hlimbound
  by_contra hz
  have hs := ENNReal.mul_lt_mul_left hz (measure_ne_top ν A) hc
  rw [one_mul] at hs
  exact (not_lt_of_ge hmass) hs

/-- Full support turns the zero-mass conclusion into emptiness of an open region. -/
theorem isOpen_eq_empty_of_strict_density [TopologicalSpace X] [OpensMeasurableSpace X]
    [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
    {ρ : X → ℝ≥0∞} (hν : ν = μ.withDensity ρ)
    {A : Set X} {Aₙ : ℕ → Set X}
    (hA : IsOpen A) (hAₙ : ∀ n, MeasurableSet (Aₙ n)) (hsub : ∀ n, Aₙ n ⊆ A)
    {w : X → ℝ≥0∞} {wₙ : ℕ → X → ℝ≥0∞}
    (hwm : ∀ n, AEMeasurable (wₙ n) μ)
    (hlim : ∀ᵐ x ∂μ, x ∈ A → Tendsto (fun n => wₙ n x) atTop (𝓝 (w x)))
    (hexhaust : ∀ᵐ x ∂μ, x ∈ A → ∀ᶠ n in atTop, x ∈ Aₙ n)
    (hbound : ∀ n, (∫⁻ x in Aₙ n, wₙ n x ∂μ) ≤ ν (Aₙ n))
    {c : ℝ≥0∞} (hc : 1 < c) (hcfin : c ≠ ⊤)
    (hdom : ∀ᵐ x ∂μ.restrict A, c*ρ x ≤ w x) : A = ∅ := by
  exact (hA.measure_eq_zero_iff ν).mp
    (measure_eq_zero_of_strict_density hν hA.measurableSet hAₙ hsub hwm hlim hexhaust hbound hc hcfin hdom)

end Submission.Obl.Root.FatouComparison
