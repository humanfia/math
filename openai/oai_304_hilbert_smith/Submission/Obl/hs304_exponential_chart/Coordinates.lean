import Submission.Obl.hs304_exponential_chart.OneParameter

namespace Submission.Obl.hs304_exponential_chart

open Filter Topology

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Finite-dimensional coordinates on the full space of curves automatically
classify all continuous one-parameter subgroups. -/
lemma coordinates_of_vector_structure
    [AddCommGroup (OneParameter G)] [Module ℝ (OneParameter G)]
    [IsTopologicalAddGroup (OneParameter G)] [ContinuousSMul ℝ (OneParameter G)]
    [FiniteDimensional ℝ (OneParameter G)] [T2Space G]
    (hz : ∀ t : ℝ, (0 : OneParameter G) (Multiplicative.ofAdd t) = 1)
    (hs : ∀ (v : OneParameter G) (s t : ℝ),
      (s • v) (Multiplicative.ofAdd t) = v (Multiplicative.ofAdd (s * t)))
    (ht : ∀ (v w : OneParameter G) (t : ℝ),
      Tendsto (fun n : ℕ =>
        (v (Multiplicative.ofAdd (t / ((n + 1 : ℕ) : ℝ))) *
          w (Multiplicative.ofAdd (t / ((n + 1 : ℕ) : ℝ)))) ^ (n + 1))
        atTop (nhds ((v + w) (Multiplicative.ofAdd t)))) :
    ∃ (k : ℕ) (γ : EuclideanSpace ℝ (Fin k) → ℝ → G),
      Continuous (fun p : EuclideanSpace ℝ (Fin k) × ℝ => γ p.1 p.2) ∧
      (∀ v s t, γ v (s + t) = γ v s * γ v t) ∧
      (∀ t, γ 0 t = 1) ∧
      (∀ v s t, γ (s • v) t = γ v (s * t)) ∧
      (∀ φ : ℝ → G, Continuous φ → (∀ s t, φ (s + t) = φ s * φ t) →
        ∃! v : EuclideanSpace ℝ (Fin k), ∀ t, φ t = γ v t) ∧
      (∀ v w t, Tendsto (fun n : ℕ =>
        (γ v (t / ((n + 1 : ℕ) : ℝ)) * γ w (t / ((n + 1 : ℕ) : ℝ))) ^ (n + 1))
        atTop (nhds (γ (v + w) t))) := by
  let k := Module.finrank ℝ (OneParameter G)
  let L : EuclideanSpace ℝ (Fin k) ≃L[ℝ] OneParameter G :=
    (EuclideanSpace.equiv (Fin k) ℝ).trans (Module.finBasis ℝ (OneParameter G)).equivFunL.symm
  let γ : EuclideanSpace ℝ (Fin k) → ℝ → G := fun v t => (L v).value t
  refine ⟨k, γ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OneParameter.continuous_values.comp
      ((L.continuous.comp continuous_fst).prodMk continuous_snd)
  · exact fun v s t => (L v).value_add s t
  · intro t
    change (L 0) (Multiplicative.ofAdd t) = 1
    rw [map_zero]
    exact hz t
  · intro v s t
    change (L (s • v)) (Multiplicative.ofAdd t) = (L v) (Multiplicative.ofAdd (s * t))
    rw [map_smul]
    exact hs (L v) s t
  · intro φ hc ha
    let p := OneParameter.ofFunction φ hc ha
    refine ⟨L.symm p, ?_, ?_⟩
    · intro t
      change p.value t = (L (L.symm p)).value t
      rw [L.apply_symm_apply]
    · intro w hw
      apply L.injective
      rw [L.apply_symm_apply]
      apply ContinuousMonoidHom.ext
      intro x
      exact (hw x.toAdd).symm
  · intro v w t
    simpa only [γ, OneParameter.value, map_add] using ht (L v) (L w) t

end Submission.Obl.hs304_exponential_chart
