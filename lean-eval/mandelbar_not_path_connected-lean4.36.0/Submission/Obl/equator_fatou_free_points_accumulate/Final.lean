import Submission.Port.RealIrreducible
import Submission.Obl.equator_fatou_free_points_accumulate.NoFix
import Submission.Obl.equator_fatou_free_points_accumulate.Assembly

/-!
# o073 from the separation statement of o070

`fcomp_closures_disjoint_of_dynamics` gives disjoint closures of distinct Fatou components; with
the separation statement (the frozen type of o070
`Submission.parabolic_point_separates_basin_from_equator`) the reduction
`equator_accumulation_of_disjoint_closures_and_separation` gives o073's exact conclusion.
-/

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.equator_fatou_free_points_accumulate

open Submission.Obl.parabolic_basin_jordan_boundary (filledJulia)

/-- The characteristic component is invariant under `f^5`, from the attracting data `(U, Φ)`. -/
theorem char_mapsTo_five {c z : ℂ} {U : Set ℂ}
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hU5 : MapsTo ((Tantibar c)^[5]) U U)
    (hUz : ∀ w ∈ U, Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z))
    (hUev : ∀ᶠ n : ℕ in atTop, (Tantibar c)^[10 * n] c ∈ U) :
    MapsTo ((Tantibar c)^[5]) (fcomp c c) (fcomp c c) := by
  have hc : c ∈ interior (filledJulia c) := ca_c_mem_interior hinj hfix hd hd2 ht
  obtain ⟨U₁, hU₁eq, -, -, -, -, -, h10⟩ :=
    Submission.parabolic_characteristic_component_properties c z hinj hfix hper hd hd2 ht
  rw [hU₁eq, basin_component_eq_fcomp hinj hfix hper hd hd2 ht] at h10
  have hiter : ∀ n : ℕ, (Tantibar c)^[10 * n] c ∈ fcomp c c := by
    intro n
    induction n with
    | zero => simpa using mem_fcomp hc
    | succ n ih =>
      have h := h10 ih
      rwa [← Function.iterate_add_apply, show 10 + 10 * n = 10 * (n + 1) by ring] at h
  obtain ⟨n₀, hn₀⟩ := hUev.exists
  have hUK : U ⊆ interior (filledJulia c) := by
    apply interior_maximal _ hUo
    intro w hw
    have hb : w ∈ Submission.Obl.parabolic_characteristic_component_properties.basin
        (Submission.Obl.parabolic_characteristic_component_properties.returnMap c) z := by
      rw [Submission.Obl.parabolic_characteristic_component_properties.basin_returnMap]
      exact hUz w hw
    exact basin_subset_filledSet c z hb
  have hUsub : U ⊆ fcomp c c := by
    have h : U ⊆ fcomp c ((Tantibar c)^[10 * n₀] c) := hUc.subset_connectedComponentIn hn₀ hUK
    rwa [fcomp_eq_of_mem (hiter n₀)] at h
  have h5 : (Tantibar c)^[5] ((Tantibar c)^[10 * n₀] c) ∈ fcomp c c := hUsub (hU5 hn₀)
  have h5' : (Tantibar c)^[5] ((Tantibar c)^[10 * n₀] c) ∈ fcomp c ((Tantibar c)^[5] c) :=
    mapsTo_fcomp c hc 5 (hiter n₀)
  have heq : fcomp c ((Tantibar c)^[5] c) = fcomp c c :=
    (fcomp_eq_of_mem h5').symm.trans (fcomp_eq_of_mem h5)
  intro w hw
  have h := mapsTo_fcomp c hc 5 hw
  rwa [heq] at h

/-- **o073 from o070.** -/
theorem equator_fatou_free_points_accumulate_of_separation
    (hsep : ∀ (c z : ℂ) (Φ Ψ : ℂ → ℂ) (U : Set ℂ) (R : ℝ), Complex.im (c ^ 3) ≠ 0 → Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (0)) → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (z) = z → (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (z) ≠ z) → deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 → deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 → Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) Filter.atTop (nhds z) → ¬ IsPreconnected ({w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (w)‖ ≤ M} \ {z}) → (IsOpen U ∧ IsPreconnected U ∧ Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5) U U ∧ (∀ w ∈ U, Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (w)) Filter.atTop (nhds z)) ∧ DifferentiableOn ℂ Φ U ∧ Set.InjOn Φ U ∧ (∀ w ∈ U, Φ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (w)) = starRingEnd ℂ (Φ w) + 1 / 2) ∧ (∃ R₀ : ℝ, ∀ ξ : ℂ, R₀ < ξ.re → ∃ w ∈ U, Φ w = ξ) ∧ Filter.Eventually (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (c) ∈ U) Filter.atTop) → (DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R} ∧ Set.InjOn Ψ {ξ : ℂ | ξ.re < -R} ∧ (∀ ξ : ℂ, ξ.re < -R - 1 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2)) ∧ Filter.Tendsto Ψ (Filter.cocompact ℂ ⊓ Filter.principal {ξ : ℂ | ξ.re < -R}) (nhds z)) → Filter.Eventually (fun n : ℕ => (Φ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (c))).im = 0) Filter.atTop → (∀ x : ℝ, x < -R → ∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (Ψ (x : ℂ))‖ ≤ M) → ∀ C : Set ℂ, C ⊆ {w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (w)‖ ≤ M} → IsPreconnected C → (∃ w : ℂ, w ∈ C ∧ w ∈ connectedComponentIn (interior {w : ℂ | Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) w) Filter.atTop (nhds z)}) c) → (∃ x : ℝ, x < -R ∧ Ψ (x : ℂ) ∈ C) → z ∈ C) :
    ∀ (c z : ℂ) (Φ Ψ : ℂ → ℂ) (U : Set ℂ) (R : ℝ), Complex.im (c ^ 3) ≠ 0 → Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (0)) → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (z) = z → (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (z) ≠ z) → deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 → deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 → Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) Filter.atTop (nhds z) → ¬ IsPreconnected ({w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (w)‖ ≤ M} \ {z}) → (IsOpen U ∧ IsPreconnected U ∧ Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5) U U ∧ (∀ w ∈ U, Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (w)) Filter.atTop (nhds z)) ∧ DifferentiableOn ℂ Φ U ∧ Set.InjOn Φ U ∧ (∀ w ∈ U, Φ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (w)) = starRingEnd ℂ (Φ w) + 1 / 2) ∧ (∃ R₀ : ℝ, ∀ ξ : ℂ, R₀ < ξ.re → ∃ w ∈ U, Φ w = ξ) ∧ Filter.Eventually (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (c) ∈ U) Filter.atTop) → (DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R} ∧ Set.InjOn Ψ {ξ : ℂ | ξ.re < -R} ∧ (∀ ξ : ℂ, ξ.re < -R - 1 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2)) ∧ Filter.Tendsto Ψ (Filter.cocompact ℂ ⊓ Filter.principal {ξ : ℂ | ξ.re < -R}) (nhds z)) → Filter.Eventually (fun n : ℕ => (Φ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (c))).im = 0) Filter.atTop → (∀ x : ℝ, x < -R → ∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (Ψ (x : ℂ))‖ ≤ M) → ∀ X : ℝ, ∃ b : ℝ, b < X ∧ Filter.Frequently (fun x : ℝ => x < -R - 1 ∧ (∀ v : ℂ, v ∈ interior {w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (w)‖ ≤ M} → Ψ (x : ℂ) ∉ closure (connectedComponentIn (interior {w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (w)‖ ≤ M}) v))) (nhdsWithin b ({b}ᶜ : Set ℝ)) := by
  intro c z Φ Ψ U R h1 hinj hfix hper hd hd2 ht hnpc hU hΨ hht hE
  have hsepC := hsep c z Φ Ψ U R h1 hinj hfix hper hd hd2 ht hnpc hU hΨ hht hE
  obtain ⟨hUo, hUc, hU5, hUz, -, -, -, -, hUev⟩ := hU
  have hg := char_mapsTo_five hinj hfix hper hd hd2 ht hUo hUc hU5 hUz hUev
  have hdis : ∀ v ∈ interior (filledSet c), ∀ w ∈ interior (filledSet c),
      connectedComponentIn (interior (filledSet c)) v ≠
        connectedComponentIn (interior (filledSet c)) w →
      Disjoint (closure (connectedComponentIn (interior (filledSet c)) v))
        (closure (connectedComponentIn (interior (filledSet c)) w)) :=
    fun v hv w hw hne => fcomp_closures_disjoint_of_dynamics hinj hfix hper hd hd2 ht hg hv hw hne
  exact equator_accumulation_of_disjoint_closures_and_separation hinj hfix hper hd hd2 ht
    hΨ.1 hΨ.2.1 hΨ.2.2.2 hE hdis hsepC

end Submission.Obl.equator_fatou_free_points_accumulate
