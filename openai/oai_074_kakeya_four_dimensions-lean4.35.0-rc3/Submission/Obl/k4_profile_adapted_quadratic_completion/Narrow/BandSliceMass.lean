import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.BandProjectionLength

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set MvPolynomial

noncomputable section

/-- Fubini transports the ACTUAL coefficient-uniform band projection bound
to an arbitrary measurable family of slices. No regularity or density of a
projection set is assumed, since each measurable source slice is dominated
by its literal existential band projection. -/
theorem uniform_band_slice_mass (D : ℕ) :
    ∃ M : ℕ, 0 < M ∧
      ∀ {α : Type*} [MeasurableSpace α] (μ : Measure α)
        (Q R : α → MvPolynomial (Fin 3) ℝ),
      (∀ a, (Q a).totalDegree ≤ D) → (∀ a, (R a).totalDegree ≤ D) →
      ∀ (S : Set (α × ℝ)) (A : Set α), MeasurableSet S → MeasurableSet A →
      S ⊆ A ×ˢ univ →
      ∀ eQ eR U V G : ℝ, 0 ≤ eQ → 0 ≤ eR → 0 ≤ U → 0 ≤ V → 0 ≤ G →
      (∀ z ∈ S, ∃ w, bandPlaneRegion (Q z.1) (R z.1) eQ eR U V G z.2 w) →
      ENNReal.ofReal G * (μ.prod volume) S ≤
        (ENNReal.ofReal U * ((M : ENNReal) * ENNReal.ofReal (2 * eR)) +
          ENNReal.ofReal V * ((M : ENNReal) * ENNReal.ofReal (2 * eQ))) * μ A := by
  obtain ⟨M, hM, hbound⟩ := uniform_band_projection_length D
  refine ⟨M, hM, ?_⟩
  intro α _ μ Q R hQ hR S A hS hA hsub eQ eR U V G heQ heR hU hV hG hband
  let C : ENNReal :=
    ENNReal.ofReal U * ((M : ENNReal) * ENNReal.ofReal (2 * eR)) +
      ENNReal.ofReal V * ((M : ENNReal) * ENNReal.ofReal (2 * eQ))
  have hpoint (a : α) :
      ENNReal.ofReal G * volume (Prod.mk a ⁻¹' S) ≤ A.indicator (fun _ => C) a := by
    by_cases ha : a ∈ A
    · rw [indicator_of_mem ha]
      have hinc : Prod.mk a ⁻¹' S ⊆
          {x : ℝ | ∃ w, bandPlaneRegion (Q a) (R a) eQ eR U V G x w} := by
        intro x hx
        exact hband (a, x) hx
      exact (mul_le_mul_right (measure_mono hinc) _).trans
        (hbound (Q a) (R a) (hQ a) (hR a) eQ eR U V G heQ heR hU hV hG)
    · have hempty : Prod.mk a ⁻¹' S = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact ha (hsub hx).1
      simp only [hempty, measure_empty, mul_zero, indicator_of_notMem ha]
      exact le_rfl
  calc
    ENNReal.ofReal G * (μ.prod volume) S =
        ∫⁻ a, ENNReal.ofReal G * volume (Prod.mk a ⁻¹' S) ∂μ := by
      rw [Measure.prod_apply hS,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ∫⁻ a, A.indicator (fun _ => C) a ∂μ := lintegral_mono hpoint
    _ = C * μ A := lintegral_indicator_const hA C

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
