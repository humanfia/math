import Submission.Port.RealIrreducible
import Mathlib
import Submission.Obl.root_characteristic_loop_common_access.NoBandFatou
import Submission.Obl.root_characteristic_loop_common_access.Escaping

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.root_characteristic_loop_common_access

open parabolic_basin_jordan_boundary

lemma filledSet_eq_filledJulia (c : ℂ) : filledSet c = filledJulia c := rfl

/-- **Common closure point of the two lifted ray components**, from the exact root portrait,
given the null-sequence property of the Fatou components. This is the form used by the final
assembly: `η` is the lifted characteristic ray, `E` the saturated escaping set, and `hEU` the
statement that `E` is the union of the two paired components. -/
theorem common_closure_of_null {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ} {b : OpenPartialHomeomorph ℂ ℂ}
    {η : ℝ → ℂ} {ξA ξB : Circle}
    (him : Complex.im (c ^ 3) ≠ 0)
    (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hroot : ¬ IsPreconnected (filledSet c \ {z}))
    (h : RepellingData c Ψ R) (hΨt : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (hb : BoettcherData c b)
    (hfib : ∀ ξ : Circle, externalLanding b.symm ξ = z ↔ ξ = ξA ∨ ξ = ξB)
    (hAB : ξA ≠ ξB) (hBA : ξB = ξA⁻¹ ^ 32)
    (hηc : Continuous η) (hη1 : ∀ s, η (s + 1) = η s + 1)
    (hηE : ∀ s, η s ∈ escapingCoordinates c Ψ R)
    (hEU : escapingCoordinates c Ψ R ⊆
      pathComponentIn (escapingCoordinates c Ψ R) (η 0) ∪
        pathComponentIn (escapingCoordinates c Ψ R) (conj (η 0) + 1 / 2))
    (hNull : ∀ d : ℝ, 0 < d → {U : Set ℂ | (∃ w₀ ∈ interior (filledSet c),
      U = connectedComponentIn (interior (filledSet c)) w₀) ∧ d ≤ Metric.diam U}.Finite) :
    (closure (pathComponentIn (escapingCoordinates c Ψ R) (η 0)) ∩
      closure (pathComponentIn (escapingCoordinates c Ψ R) (conj (η 0) + 1 / 2))).Nonempty := by
  set E := escapingCoordinates c Ψ R with hEdef
  have hη : UnitCurve η := ⟨hηc, hη1⟩
  have hEo : IsOpen E := h.escapingCoordinates_open
  have hηE' : range η ⊆ E := by rintro _ ⟨s, rfl⟩; exact hηE s
  have hτE : range (tauCurve η) ⊆ E := by
    rintro _ ⟨s, rfl⟩
    exact (h.mem_escapingCoordinates_half_iff (η s)).mpr (hηE s)
  have hEdeep : ∀ ξ : ℂ, ξ.re < -R → ξ ∉ E → Ψ ξ ∈ filledJulia c := by
    intro ξ hξ hξE
    by_contra hK
    exact hξE ⟨0, by simpa using hξ, by simpa [filledSet_eq_filledJulia] using hK⟩
  have hesc : ∀ ξ ∈ range η ∪ range (tauCurve η), ξ.re < -R → Ψ ξ ∉ filledJulia c := by
    intro ξ hξ hre
    have hξE : ξ ∈ E := hξ.elim (fun h' => hηE' h') (fun h' => hτE h')
    rw [hEdef, h.escapingCoordinates_eq_preimage] at hξE
    have hx : repellingExtension c Ψ R ξ ∉ filledSet c := hξE
    rw [h.extension_eq hre] at hx
    exact hx
  have hτ0 : tauCurve η 0 = conj (η 0) + 1 / 2 := rfl
  rw [← hτ0] at hEU ⊢
  set C₁ := pathComponentIn E (η 0)
  set C₂ := pathComponentIn E (tauCurve η 0)
  by_cases hC : (C₁ ∩ C₂).Nonempty
  · obtain ⟨x, hx1, hx2⟩ := hC
    exact ⟨x, subset_closure hx1, subset_closure hx2⟩
  have hdisjC : Disjoint C₁ C₂ := Set.disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hC)
  have hηC : range η ⊆ C₁ := (isPathConnected_range hη.cont).subset_pathComponentIn
    (mem_range_self 0) hηE'
  have hτC : range (tauCurve η) ⊆ C₂ :=
    (isPathConnected_range hη.tau.cont).subset_pathComponentIn (mem_range_self 0) hτE
  have hdisj : Disjoint (range η) (range (tauCurve η)) := hdisjC.mono hηC hτC
  have hNFZ := no_fatou_deep_band him hinj hfix hper hd hd2 ht hroot h.diff h.inj h.half hΨt hb
    hfib hAB hBA hη hdisj hesc
  exact closure_inter_of_dynamics hfix h.diff h.inj h.half hΨt hη hηE' hτE hEo hEdeep hEU hNFZ
    hNull

end Submission.Obl.root_characteristic_loop_common_access
