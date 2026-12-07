import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_orbit_meets_basin.Repelling

open Complex Set Filter Topology Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.repelling_equator_orbit_meets_basin

open parabolic_characteristic_component_properties

lemma repellingContinuation_half {c : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (he : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2)) (ξ : ℂ) :
    repellingContinuation c Ψ R (conj ξ + 1 / 2) =
      (Tantibar c)^[5] (repellingContinuation c Ψ R ξ) := by
  obtain ⟨n, hn⟩ := exists_translate_left (-R - 2) (ξ + 1)
  have hleft : (ξ - n).re < -R - 2 := by
    simp only [sub_re, add_re, one_re, natCast_re] at hn ⊢
    linarith
  have hhalf : (conj ξ + 1 / 2 - n).re < -R - 2 := by
    simp only [sub_re, add_re, one_re, conj_re, div_ofNat_re, natCast_re] at hn ⊢
    linarith
  have harg : conj ξ + 1 / 2 - n = conj (ξ - n) + 1 / 2 := by
    simp only [map_sub, map_natCast]
    ring
  rw [repellingContinuation, continuation_eq (fun _ hξ => repelling_step he hξ) hhalf,
    harg, ← he (ξ - n) (by
      simp only [sub_re, natCast_re] at hleft ⊢; linarith)]
  rw [continuation_eq (fun _ hξ => repelling_step he hξ) hleft,
    returnMap_iterate]
  exact (Commute.iterate_iterate_self (Tantibar c) (10 * n) 5) _

lemma repellingContinuation_left_limit {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (he : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    (ht : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z)) :
    Tendsto (fun t : ℝ => repellingContinuation c Ψ R t) atBot (𝓝 z) := by
  have hnorm : Tendsto (fun t : ℝ => ‖(t : ℂ)‖) atBot atTop := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using
      (tendsto_abs_atBot_atTop : Tendsto (abs : ℝ → ℝ) atBot atTop)
  have hc : Tendsto (fun t : ℝ => (t : ℂ)) atBot (cocompact ℂ) :=
    normalized_fatou_coordinates_five.tendsto_cocompact_of_norm hnorm
  have hp : Tendsto (fun t : ℝ => (t : ℂ)) atBot (𝓟 {ξ : ℂ | ξ.re < -R}) :=
    tendsto_principal.mpr (eventually_lt_atBot (-R))
  have h := ht.comp (tendsto_inf.mpr ⟨hc, hp⟩)
  apply h.congr'
  filter_upwards [eventually_lt_atBot (-R - 2)] with t ht
  exact (repellingContinuation_of_left he ht).symm

lemma repellingContinuation_nonconstant {c : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (hi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (he : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2)) :
    ¬ ∃ v : ℂ, ∀ ξ : ℂ, repellingContinuation c Ψ R ξ = v := by
  rintro ⟨v, hv⟩
  have h1 : ((-R - 3 : ℝ) : ℂ).re < -R - 2 := by simp; linarith
  have h2 : ((-R - 4 : ℝ) : ℂ).re < -R - 2 := by simp; linarith
  have hsame : Ψ ((-R - 3 : ℝ) : ℂ) = Ψ ((-R - 4 : ℝ) : ℂ) := by
    rw [← repellingContinuation_of_left he h1, ← repellingContinuation_of_left he h2,
      hv, hv]
  have hx := hi (x₁ := ((-R - 3 : ℝ) : ℂ)) (x₂ := ((-R - 4 : ℝ) : ℂ))
    (by change -R - 3 < -R; linarith) (by change -R - 4 < -R; linarith) hsame
  have hr := congrArg Complex.re hx
  simp only [ofReal_re] at hr
  linarith

/-- The filled set in the frozen statement is closed. -/
lemma isClosed_bounded_orbits (c : ℂ) :
    IsClosed {w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M} := by
  have heq : {w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M} =
      ⋂ n : ℕ, {w : ℂ | ‖(Tantibar c)^[n] w‖ ≤ ‖c‖ + 2} := by
    ext w
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · rintro ⟨M, hM⟩ n
      apply norm_le_of_bounded_orbit
      refine ⟨M, fun k => ?_⟩
      rw [← iterate_add_apply]
      exact hM _
    · intro hw
      exact ⟨‖c‖ + 2, hw⟩
  rw [heq]
  exact isClosed_iInter fun n => isClosed_le ((continuous_tantibar c).iterate n).norm continuous_const

lemma real_curve_compact_connected {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (hΨ : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (he : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    (ht : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (hb : ∀ x : ℝ, x < -R → ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] (Ψ (x : ℂ))‖ ≤ M) :
    let C := closure (range (fun t : ℝ => repellingContinuation c Ψ R t))
    IsCompact C ∧ IsConnected C ∧ z ∈ C ∧
      C ⊆ {w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M} := by
  have hcont : Continuous (fun t : ℝ => repellingContinuation c Ψ R t) :=
    (repellingContinuation_differentiable hΨ he).continuous.comp continuous_ofReal
  have hbound : Bornology.IsBounded (range (fun t : ℝ => repellingContinuation c Ψ R t)) :=
    isBounded_iff_forall_norm_le.mpr ⟨‖c‖ + 2, by
      rintro w ⟨t, rfl⟩; exact repellingContinuation_real_norm_le he hb t⟩
  refine ⟨isCompact_of_isClosed_isBounded isClosed_closure hbound.closure,
    (isConnected_range hcont).closure, ?_, ?_⟩
  · exact mem_closure_of_tendsto (repellingContinuation_left_limit he ht)
      (Eventually.of_forall fun t => mem_range_self t)
  · apply closure_minimal ?_ (isClosed_bounded_orbits c)
    rintro w ⟨t, rfl⟩
    exact repellingContinuation_real_bounded he hb t


/-- The odd return maps the full real curve onto itself. -/
lemma real_curve_image {c : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (he : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2)) :
    (Tantibar c)^[5] '' range (fun t : ℝ => repellingContinuation c Ψ R t) =
      range (fun t : ℝ => repellingContinuation c Ψ R t) := by
  ext w
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    refine ⟨t + 1 / 2, ?_⟩
    simpa using repellingContinuation_half he (t : ℂ)
  · rintro ⟨t, rfl⟩
    refine ⟨repellingContinuation c Ψ R ((t - 1 / 2 : ℝ) : ℂ), ⟨t - 1 / 2, rfl⟩, ?_⟩
    have hh := (repellingContinuation_half he ((t - 1 / 2 : ℝ) : ℂ)).symm
    simpa only [ofReal_sub, ofReal_div, ofReal_one, ofReal_ofNat, map_sub, map_div₀,
      map_one, map_ofNat, conj_ofReal, sub_add_cancel] using hh

/-- Compactness promotes invariance of the real curve to invariance of its closure. -/
lemma real_curve_closure_image {c : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (he : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    (hb : ∀ x : ℝ, x < -R → ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] (Ψ (x : ℂ))‖ ≤ M) :
    (Tantibar c)^[5] '' closure (range (fun t : ℝ => repellingContinuation c Ψ R t)) =
      closure (range (fun t : ℝ => repellingContinuation c Ψ R t)) := by
  let S := range (fun t : ℝ => repellingContinuation c Ψ R t)
  have hbound : Bornology.IsBounded S := isBounded_iff_forall_norm_le.mpr
    ⟨‖c‖ + 2, by rintro w ⟨t, rfl⟩; exact repellingContinuation_real_norm_le he hb t⟩
  have hcompact : IsCompact (closure S) :=
    isCompact_of_isClosed_isBounded isClosed_closure hbound.closure
  have hc := (continuous_tantibar c).iterate 5
  have him : (Tantibar c)^[5] '' S = S := real_curve_image he
  apply subset_antisymm
  · exact (image_closure_subset_closure_image hc).trans (by rw [him])
  · apply closure_minimal ?_ (hcompact.image hc).isClosed
    calc
      S = (Tantibar c)^[5] '' S := him.symm
      _ ⊆ (Tantibar c)^[5] '' closure S := image_mono subset_closure

end Submission.Obl.repelling_equator_orbit_meets_basin
