import Submission.Obl.iharm_propagation_finite_laws.Carrier
import Submission.Obl.iharm_propagation_finite_laws.WalkTools

namespace Submission.Obl.iharm_propagation_finite_laws

open MeasureTheory Set
open iharm_fit_compactness (Fit)
open WalkTools

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The finite combinatorial construction, before its outputs are put in a common carrier. -/
structure FiniteData (C H B K ε : ℝ) (v : E × ℝ → ℝ) (J : E × ℝ → ℝ)
    (r : ℕ → ℝ) (N : ℕ) where
  horizon : ℕ
  endpoint : List Bool → E × ℝ
  flag : List Bool → Bool
  mark : ℕ → List Bool → (E × ℝ) × E × ℝ
  endpoint_bounds : ∀ h, ‖(endpoint h).1‖ ≤ B ∧ 0 < (endpoint h).2 ∧ (endpoint h).2 ≤ B
  mark_bounds : ∀ j h, ‖(mark j h).1.1‖ ≤ B ∧ r j ≤ (mark j h).1.2 ∧
    (mark j h).1.2 ≤ B ∧ Fit C v (mark j h).1.1 (mark j h).1.2 (r j) (mark j h).2.1 (mark j h).2.2
  endpoint_expectation : H - 1 ≤ FairWalk.mean (List.cons true) (List.cons false) horizon
    (fun h => J (endpoint h)) []
  mark_expectation : ∀ j, j ≤ N → H - 1 ≤
    FairWalk.mean (List.cons true) (List.cons false) horizon (fun h => J (mark j h).1) []
  endpoint_time : ∀ h, flag h = true → (endpoint h).2 = r N
  mark_time : ∀ j, j ≤ N → ∀ h, flag h = true → (mark j h).1.2 = r j
  localization : ∀ j, j ≤ N → (1 / 4 : ℝ) ≤
    FairWalk.mean (List.cons true) (List.cons false) horizon (fun h =>
      if flag h = true ∧ ‖(endpoint h).1 - (mark j h).1.1 -
        ((endpoint h).2 - r j) • (mark j h).2.1‖ ≤ K * r j then 1 else 0) []

variable [MeasurableSpace E] [BorelSpace E]

/-- The common compact carrier and its coordinate laws. -/
structure CompactLaws (C H B K : ℝ) (ε r : ℕ → ℝ) (v : E × ℝ → ℝ)
    (J : ℝ → E × ℝ → ℝ) where
  S : Set ((E × ℝ) × Bool × (ℕ → (E × ℝ) × E × ℝ))
  μ : ℕ → ProbabilityMeasure S
  e : S → E × ℝ
  η : S → Bool
  z : ℕ → S → E × ℝ
  p : ℕ → S → E
  a : ℕ → S → ℝ
  compact : IsCompact S
  continuous_e : Continuous e
  continuous_η : Continuous η
  continuous_z : ∀ j, Continuous (z j)
  continuous_p : ∀ j, Continuous (p j)
  continuous_a : ∀ j, Continuous (a j)
  endpoint_bounds : ∀ ω, ‖(e ω).1‖ ≤ B ∧ 0 ≤ (e ω).2 ∧ (e ω).2 ≤ B
  mark_bounds : ∀ j ω, ‖(z j ω).1‖ ≤ B ∧ r j ≤ (z j ω).2 ∧ (z j ω).2 ≤ B ∧
    Fit C v (z j ω).1 (z j ω).2 (r j) (p j ω) (a j ω)
  endpoint_law : ∀ N, Integrable (fun ω => J (ε N) (e ω)) (μ N : Measure S) ∧
    H - 1 ≤ ∫ ω, J (ε N) (e ω) ∂(μ N : Measure S) ∧
    (∀ᵐ ω ∂(μ N : Measure S), 0 < (e ω).2 ∧ (η ω = true → (e ω).2 = r N))
  mark_law : ∀ N j, j ≤ N → Integrable (fun ω => J (ε N) (z j ω)) (μ N : Measure S) ∧
    H - 1 ≤ ∫ ω, J (ε N) (z j ω) ∂(μ N : Measure S) ∧
    (∀ᵐ ω ∂(μ N : Measure S), η ω = true → (z j ω).2 = r j) ∧
    (1 / 4 : ENNReal) ≤ (μ N : Measure S)
      {ω | η ω = true ∧ ‖(e ω).1 - (z j ω).1 - ((e ω).2 - r j) • p j ω‖ ≤ K * r j}

variable {E}

noncomputable def package [FiniteDimensional ℝ E] {C H B K : ℝ} {ε r : ℕ → ℝ}
    {v : E × ℝ → ℝ} {J : ℝ → E × ℝ → ℝ}
    (hv : Continuous v) (hr : ∀ j, 0 < r j)
    (hfitbound : ∀ j, ∃ G : ℝ, ∀ z : E × ℝ, ‖z.1‖ ≤ B → |z.2| ≤ B →
      ∀ p a, Fit C v z.1 z.2 (r j) p a → ‖p‖ ≤ G ∧ |a| ≤ G)
    (d : ∀ N, FiniteData E C H B K (ε N) v (J (ε N)) r N) :
    CompactLaws E C H B K ε r v J := by
  classical
  choose G hG using hfitbound
  let S := carrier C B r G v
  letI : BorelSpace S := inferInstance
  letI : MeasurableSingletonClass S := OpensMeasurableSpace.toMeasurableSingletonClass
  let e : S → E × ℝ := fun ω => ω.val.1
  let η : S → Bool := fun ω => ω.val.2.1
  let z : ℕ → S → E × ℝ := fun j ω => (ω.val.2.2 j).1
  let p : ℕ → S → E := fun j ω => (ω.val.2.2 j).2.1
  let a : ℕ → S → ℝ := fun j ω => (ω.val.2.2 j).2.2
  have he : Continuous e := by fun_prop
  have hη : Continuous η := by fun_prop
  have hz : ∀ j, Continuous (z j) := by intro j; fun_prop
  have hp : ∀ j, Continuous (p j) := by intro j; fun_prop
  have ha : ∀ j, Continuous (a j) := by intro j; fun_prop
  let out : ℕ → List Bool → S := fun N h =>
    ⟨((d N).endpoint h, (d N).flag h, fun j => (d N).mark j h), by
      refine ⟨⟨(d N).endpoint_bounds h |>.1, (d N).endpoint_bounds h |>.2.1.le,
        (d N).endpoint_bounds h |>.2.2⟩, mem_univ _, ?_⟩
      intro j _
      obtain ⟨h1, h2, h3, h4⟩ := (d N).mark_bounds j h
      have ht0 : 0 ≤ ((d N).mark j h).1.2 := (hr j).le.trans h2
      obtain ⟨h5, h6⟩ := hG j ((d N).mark j h).1 h1
        (by simpa only [abs_of_nonneg ht0] using h3) _ _ h4
      exact ⟨h1, h2, h3, h5, h6, h4⟩⟩
  let μ : ℕ → ProbabilityMeasure S := fun N =>
    FairWalk.law (List.cons true) (List.cons false) (out N) (d N).horizon []
  refine ⟨S, μ, e, η, z, p, a, isCompact_carrier hv (fun j => (hr j).le),
    he, hη, hz, hp, ha, ?_, ?_, ?_, ?_⟩
  · intro ω
    exact ω.property.1
  · intro j ω
    have h := ω.property.2.2 j (mem_univ _)
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩
  · intro N
    dsimp only [μ, FairWalk.law, ProbabilityMeasure.coe_mk]
    refine ⟨FairWalk.integrable_measure _ _ _ _ _ _, ?_, ?_⟩
    · rw [FairWalk.integral_measure]
      exact (d N).endpoint_expectation
    · apply FairWalk.ae_measure_of_forall
      intro h
      exact ⟨(d N).endpoint_bounds h |>.2.1, (d N).endpoint_time h⟩
  · intro N j hj
    dsimp only [μ, FairWalk.law, ProbabilityMeasure.coe_mk]
    refine ⟨FairWalk.integrable_measure _ _ _ _ _ _, ?_, ?_, ?_⟩
    · rw [FairWalk.integral_measure]
      exact (d N).mark_expectation j hj
    · apply FairWalk.ae_measure_of_forall
      intro h
      exact (d N).mark_time j hj h
    · let A : Set S := {ω | η ω = true ∧
        ‖(e ω).1 - (z j ω).1 - ((e ω).2 - r j) • p j ω‖ ≤ K * r j}
      have hA : MeasurableSet A := by
        apply IsClosed.measurableSet
        exact (isClosed_eq hη continuous_const).inter
          (isClosed_le (by fun_prop : Continuous (fun ω : S =>
            ‖(e ω).1 - (z j ω).1 - ((e ω).2 - r j) • p j ω‖)) continuous_const)
      have hm : (1 / 4 : ℝ) ≤ (μ N : Measure S).real A := by
        dsimp only [μ, FairWalk.law, ProbabilityMeasure.coe_mk]
        rw [FairWalk.event_probability _ _ _ _ _ hA]
        simpa only [Set.indicator, A, mem_setOf_eq, out, e, η, z, p] using
          (d N).localization j hj
      have hh := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top (μ N : Measure S) A)).mpr hm
      rw [ENNReal.ofReal_div_of_pos (by norm_num)] at hh
      norm_num only [ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at hh
      exact hh

end Submission.Obl.iharm_propagation_finite_laws
