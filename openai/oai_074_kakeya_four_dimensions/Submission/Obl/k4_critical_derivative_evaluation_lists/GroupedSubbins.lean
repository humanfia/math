import Submission.Obl.k4_critical_derivative_evaluation_lists.SubbinPruning

namespace Submission.Obl.k4_critical_derivative_evaluation_lists

open MeasureTheory Set Finset
open scoped ENNReal
open Submission.Obl.k4_scalar_coefficient_clustering

noncomputable section

/-- Stored full coefficient bins give scalar derivative lists after one
original-law time-subbin deletion. The deleted mass is the sum of the old
floors, with no normalization by a selected true label. -/
theorem grouped_subbin_derivative_lists
    {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    [MeasurableSingletonClass Γ] [Countable Γ] [DecidableEq Γ]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (a : Ω → Coeff) (ha : Measurable a) (time : Ω → ℝ)
    (group : Ω → Γ) (hg : Measurable group)
    (subbin : Ω → ℤ) (hu : Measurable subbin)
    (D : Set Ω) (hD : MeasurableSet D) (hfull : μ Dᶜ = 0)
    (C : Γ → Finset (Fin 3 → ℤ))
    (F : Finset (Γ × ℤ × (Fin 3 → ℤ)))
    (p B h L : ℝ) (θ M : Γ → ℝ)
    (hp : 0 < p) (hL : 0 ≤ L)
    (hθ : ∀ q ∈ F, 0 < θ q.1)
    (hM : ∀ q ∈ F, M q.1 ≤ L * θ q.1)
    (hcode : ∀ q ∈ F, q.2.2 ∈ C q.1)
    (hcover : ∀ᵐ e ∂μ, (group e, subbin e, coefficientCode p (a e)) ∈ F)
    (hB : ∀ e ∈ D, ‖a e‖ ≤ B)
    (hunit : ∀ e ∈ D, time e ∈ Icc (0 : ℝ) 1)
    (htime : ∀ e ∈ D, ∀ e' ∈ D, subbin e = subbin e' → |time e - time e'| ≤ h)
    (hband : ∀ g u, (∃ c, (g, u, c) ∈ F) → ∀ j : ℤ,
      (μ.restrict {e | group e = g ∧ subbin e = u}).real
        {e | |quadratic (a e) (time e) - p * (j : ℝ)| ≤ 10 * p + 3 * B * h} ≤ M g) :
    ∃ (σ : Measure Ω) (lists : Γ → ℤ → ℤ → Finset ℤ),
      σ ≤ μ ∧ μ univ ≤ σ univ + ∑ q ∈ F, ENNReal.ofReal (θ q.1) ∧
      (∀ g u j, ((lists g u j).card : ℝ) ≤ L) ∧
      ∀ᵐ e ∂σ, ⌊a e 1 / p⌋ ∈ lists (group e) (subbin e) ⌊quadratic (a e) (time e) / p⌋ := by
  classical
  let state : Ω → Γ × ℤ × (Fin 3 → ℤ) :=
    fun e => (group e, subbin e, coefficientCode p (a e))
  have hstate : Measurable state := hg.prodMk (hu.prodMk ((measurable_coefficientCode p).comp ha))
  have hDae : ∀ᵐ e ∂μ, e ∈ D := by rwa [ae_iff]
  have haux (g : Γ) (u : ℤ) (hactive : ∃ c, (g, u, c) ∈ F) :
      ∃ lists : ℤ → Finset (Fin 3 → ℤ),
        (∀ j, ((lists j).card : ℝ) ≤ L) ∧
        ∀ e ∈ D, group e = g → subbin e = u → coefficientCode p (a e) ∈ C g →
          θ g ≤ μ.real {e' | state e' = (g, u, coefficientCode p (a e))} →
          coefficientCode p (a e) ∈ lists ⌊quadratic (a e) (time e) / p⌋ := by
    obtain ⟨c, hc⟩ := hactive
    have hθg : 0 < θ g := hθ (g, u, c) hc
    let U : Set Ω := {e | group e = g ∧ subbin e = u}
    have hU : MeasurableSet U :=
      (hg (measurableSet_singleton g)).inter (hu (measurableSet_singleton u))
    have hDU : MeasurableSet (D ∩ U) := hD.inter hU
    have hmass (c' : Fin 3 → ℤ) :
        (μ.restrict U).real {e | e ∈ D ∩ U ∧ coefficientCode p (a e) = c'} =
          μ.real {e | state e = (g, u, c')} := by
      have hcell : MeasurableSet {e | e ∈ D ∩ U ∧ coefficientCode p (a e) = c'} :=
        hDU.inter (measurableSet_eq_fun ((measurable_coefficientCode p).comp ha) measurable_const)
      rw [measureReal_restrict_apply hcell]
      apply congrArg ENNReal.toReal
      apply measure_congr
      filter_upwards [hDae] with e he
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, state, Prod.mk.injEq, U, he, true_and]
      apply propext
      tauto
    obtain ⟨lists, hcard, hmem⟩ := coefficient_lists_on_one_subbin (μ.restrict U) (D ∩ U) hDU
      a ha time (C g) p B h (θ g) (M g) hp hθg
      (fun e he => hB e he.1) (fun e he => hunit e he.1)
      (fun e he e' he' => htime e he.1 e' he'.1 (he.2.2.trans he'.2.2.symm))
      (hband g u ⟨c, hc⟩)
    refine ⟨lists, (fun j => (hcard j).trans ((div_le_iff₀ hθg).mpr (hM (g, u, c) hc))), ?_⟩
    intro e he hge hue hce hfe
    apply hmem e ⟨he, hge, hue⟩ hce
    simpa only [hmass] using hfe
  let coeffLists : Γ → ℤ → ℤ → Finset (Fin 3 → ℤ) := fun g u =>
    if hactive : ∃ c, (g, u, c) ∈ F then Classical.choose (haux g u hactive) else fun _ => ∅
  have hcount (g : Γ) (u : ℤ) (j : ℤ) : ((coeffLists g u j).card : ℝ) ≤ L := by
    dsimp only [coeffLists]
    split_ifs with hactive
    · exact (Classical.choose_spec (haux g u hactive)).1 j
    · simpa only [Finset.card_empty, Nat.cast_zero] using hL
  have hmem (e : Ω) (he : e ∈ D) (hstateF : state e ∈ F)
      (hf : θ (group e) ≤ μ.real {e' | state e' = state e}) :
      coefficientCode p (a e) ∈ coeffLists (group e) (subbin e) ⌊quadratic (a e) (time e) / p⌋ := by
    have hactive : ∃ c, (group e, subbin e, c) ∈ F := ⟨coefficientCode p (a e), hstateF⟩
    dsimp only [coeffLists]
    rw [dif_pos hactive]
    exact (Classical.choose_spec (haux (group e) (subbin e) hactive)).2
      e he rfl rfl (hcode (state e) hstateF) hf
  obtain ⟨σ, hσ, hbudget, _, hfloor⟩ := finite_state_floor_pruning μ state hstate F hcover
    (fun q => θ q.1)
  let lists : Γ → ℤ → ℤ → Finset ℤ :=
    fun g u j => (coeffLists g u j).image (fun c => c 1)
  refine ⟨σ, lists, hσ, hbudget, ?_, ?_⟩
  · intro g u j
    exact (Nat.cast_le.mpr Finset.card_image_le).trans (hcount g u j)
  · have hDσ : ∀ᵐ e ∂σ, e ∈ D := ae_mono hσ hDae
    filter_upwards [hfloor, hDσ] with e he hDe
    have hf : θ (group e) ≤ μ.real {e' | state e' = state e} := by
      have hh := ENNReal.toReal_mono (measure_ne_top μ _) (he.2.trans (hσ _))
      have hfib : state ⁻¹' {state e} = {e' | state e' = state e} := by
        ext e'
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      rw [hfib] at hh
      simpa only [measureReal_def, ENNReal.toReal_ofReal (hθ (state e) he.1).le] using hh
    exact Finset.mem_image.mpr ⟨coefficientCode p (a e), hmem e hDe he.1 hf, rfl⟩

end
end Submission.Obl.k4_critical_derivative_evaluation_lists
