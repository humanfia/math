import Mathlib

open MeasureTheory Filter Set Topology TopologicalSpace
open scoped ENNReal

namespace Submission.Obl.iharm_propagation_joint_limit

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

lemma continuous_integrable {f : X → ℝ} (hf : Continuous f)
    (μ : ProbabilityMeasure X) : Integrable f (μ : Measure X) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma weak_integral {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (hμ : Tendsto μ atTop (𝓝 ν)) {f : X → ℝ} (hf : Continuous f) :
    Tendsto (fun n => ∫ x, f x ∂(μ n : Measure X)) atTop
      (𝓝 (∫ x, f x ∂(ν : Measure X))) :=
  (ProbabilityMeasure.continuous_integral_continuousMap (⟨f, hf⟩ : C(X, ℝ))).tendsto ν |>.comp hμ

lemma continuous_success {η : X → Bool} (hη : Continuous η) {f : X → ℝ}
    (hf : Continuous f) : Continuous (fun x => if η x = true then f x else 0) := by
  apply Continuous.if _ hf continuous_const
  have hs : IsClopen {x | η x = true} := (continuous_bool_rng true).mp hη
  rw [hs.frontier_eq]
  simp

/-- A uniformly approximated family of tests passes its lower moment bound to the weak limit. -/
lemma weak_nonneg_of_uniform_lower {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (hμ : Tendsto μ atTop (𝓝 ν)) {f : X → ℝ} (hf : Continuous f)
    {F : ℕ → X → ℝ} {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hint : ∀ᶠ n in atTop, Integrable (F n) (μ n : Measure X) ∧
      a n ≤ ∫ x, F n x ∂(μ n : Measure X))
    (happrox : ∀ δ > 0, ∀ᶠ n in atTop, ∀ x, F n x ≤ f x + δ) :
    0 ≤ ∫ x, f x ∂(ν : Measure X) := by
  by_contra hneg
  have hneg' : (∫ x, f x ∂(ν : Measure X)) < 0 := lt_of_not_ge hneg
  let δ := -(∫ x, f x ∂(ν : Measure X)) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hineq : ∀ᶠ n in atTop,
      a n ≤ (∫ x, f x ∂(μ n : Measure X)) + δ := by
    filter_upwards [hint, happrox δ hδ] with n hn hn'
    refine hn.2.trans ?_
    calc
      (∫ x, F n x ∂(μ n : Measure X)) ≤
          ∫ x, f x + δ ∂(μ n : Measure X) :=
        integral_mono hn.1 ((continuous_integrable hf (μ n)).add (integrable_const δ)) hn'
      _ = (∫ x, f x ∂(μ n : Measure X)) + δ := by
        rw [integral_add (continuous_integrable hf (μ n)) (integrable_const δ)]
        simp
  have hh := le_of_tendsto_of_tendsto ha ((weak_integral hμ hf).add_const δ) hineq
  dsimp [δ] at hh
  linarith

variable [MetrizableSpace X]

lemma weak_closed_lower {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (hμ : Tendsto μ atTop (𝓝 ν)) {F : Set X} (hF : IsClosed F) {a : ℝ≥0∞}
    (ha : ∀ᶠ n in atTop, a ≤ (μ n : Measure X) F) : a ≤ (ν : Measure X) F := by
  apply le_trans _ (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ hF)
  exact le_limsup_of_frequently_le ha.frequently

lemma limsup_mass_pos {ν : ProbabilityMeasure X} {F : ℕ → Set X}
    (hF : ∀ n, MeasurableSet (F n)) {a : ℝ≥0∞} (ha : 0 < a)
    (h : ∀ n, a ≤ (ν : Measure X) (F n)) :
    (ν : Measure X) {x | ∃ᶠ n in atTop, x ∈ F n} ≠ 0 := by
  let G : ℕ → Set X := fun n => ⋃ k ≥ n, F k
  have hG : ∀ n, MeasurableSet (G n) := fun n => .iUnion (fun k => .iUnion (fun _ => hF k))
  have hanti : Antitone G := by
    intro n m hnm x hx
    rcases mem_iUnion.mp hx with ⟨k, hk⟩
    rcases mem_iUnion.mp hk with ⟨hmk, hx⟩
    exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hnm.trans hmk, hx⟩⟩
  have hb : ∀ n, a ≤ (ν : Measure X) (G n) := by
    intro n
    exact (h n).trans (measure_mono (subset_iUnion_of_subset n (subset_iUnion_of_subset le_rfl subset_rfl)))
  have hlim := tendsto_measure_iInter_atTop (μ := (ν : Measure X))
    (fun n => (hG n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have hpos : a ≤ (ν : Measure X) (⋂ n, G n) :=
    ge_of_tendsto hlim (Eventually.of_forall hb)
  have heq : (⋂ n, G n) = {x | ∃ᶠ n in atTop, x ∈ F n} := by
    ext x
    simp [G, frequently_atTop, mem_iInter, mem_iUnion]
  rw [heq] at hpos
  exact ne_of_gt (ha.trans_le hpos)

end Submission.Obl.iharm_propagation_joint_limit
