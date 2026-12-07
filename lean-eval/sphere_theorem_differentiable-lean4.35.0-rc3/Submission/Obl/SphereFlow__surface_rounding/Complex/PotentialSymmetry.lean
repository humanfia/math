import Submission.Obl.SphereFlow__surface_rounding.Complex.RoundPotentialGlue
import Submission.Obl.SphereFlow__surface_rounding.Complex.AntipodalConjugation

open Set Filter
open scoped Manifold ContDiff Topology OnePoint ComplexConjugate

namespace Submission.Obl.SphereFlow__surface_rounding.Complex

/-- Opposite stereographic charts turn the antipodal map into negative conjugation. -/
theorem exists_opposite_sphere_chart {e : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
    (he : e ∈ atlas ℂ (OnePoint ℂ)) :
    ∃ e' : OpenPartialHomeomorph (OnePoint ℂ) ℂ, e' ∈ atlas ℂ (OnePoint ℂ) ∧
      (∀ p, sphereAntipodal p ∈ e'.source ↔ p ∈ e.source) ∧
      (∀ p, e' (sphereAntipodal p) = -conj (e p)) := by
  simp only [RS.P1.atlas_eq, mem_insert_iff, mem_singleton_iff] at he
  rcases he with rfl | rfl
  · refine ⟨RS.P1.invChart, by simp, ?_, ?_⟩
    · intro p
      induction p using OnePoint.rec with
      | infty => simp
      | coe z =>
        by_cases hz : z = 0
        · simp [hz]
        · simp [sphereAntipodal_coe hz, hz]
    · intro p
      induction p using OnePoint.rec with
      | infty => simp
      | coe z =>
        by_cases hz : z = 0
        · simp [hz]
        · simp [sphereAntipodal_coe hz, div_eq_mul_inv]
  · refine ⟨RS.P1.coeChart, by simp, ?_, ?_⟩
    · intro p
      induction p using OnePoint.rec with
      | infty => simp
      | coe z =>
        by_cases hz : z = 0
        · simp [hz]
        · simp [sphereAntipodal_coe hz, hz]
    · intro p
      induction p using OnePoint.rec with
      | infty => simp
      | coe z =>
        by_cases hz : z = 0
        · simp [hz]
        · simp [sphereAntipodal_coe hz, div_eq_mul_inv]

/-- Compatibility of the potential with an antiholomorphic isometry in local coordinates. -/
theorem roundPotential_eq_of_anti_transition {φ ψ τ : ℂ → ℂ} {z w : ℂ} {a b : ℝ}
    (hψ : DifferentiableAt ℂ ψ w) (hτ : DifferentiableAt ℂ τ (conj z))
    (hψ' : deriv ψ w ≠ 0) (hτ' : deriv τ (conj z) ≠ 0)
    (ht : τ (conj z) = w) (hs : Real.log ‖deriv τ (conj z)‖ = b - a)
    (hg : (fun ζ => ψ (τ ζ)) =ᶠ[𝓝 (conj z)] (fun ζ => -conj (φ (conj ζ)))) :
    a + sphPot φ z = b + sphPot ψ w := by
  have h := sphPot_congr_nhds hg
  rw [sphPot_comp_formula (by simpa only [ht] using hψ) hτ
    (by simpa only [ht] using hψ') hτ', ht, hs, sphPot_neg_formula,
    sphPot_conj_conj_formula, starRingEnd_self_apply] at h
  linarith

section Invariant
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : M → OnePoint ℂ}

/-- The global potential is invariant under an anti-isothermal symmetry intertwining the
sphere map with the antipodal involution. -/
theorem RoundPotentialData.potential_invariant (D : RoundPotentialData (I := I) F)
    (σ : M ≃ₜ M) (hFσ : ∀ p, F (σ p) = sphereAntipodal (F p))
    (hσ : ∀ p : M,
      let τ : ℂ → ℂ := fun z => D.chart (σ p) (σ ((D.chart p).symm (conj z)))
      DifferentiableAt ℂ τ (conj (D.chart p p)) ∧
        deriv τ (conj (D.chart p p)) ≠ 0 ∧
        Real.log ‖deriv τ (conj (D.chart p p))‖ = D.conf (σ p) (σ p) - D.conf p p)
    (u : M → ℝ)
    (hu : ∀ x (e : OpenPartialHomeomorph (OnePoint ℂ) ℂ), e ∈ atlas ℂ (OnePoint ℂ) →
      ∀ y, y ∈ (D.chart x).source → F y ∈ e.source → u y = D.localPotential x e y) :
    ∀ p, u (σ p) = u p := by
  intro p
  let e := chartAt ℂ (F p)
  have he : e ∈ atlas ℂ (OnePoint ℂ) := chart_mem_atlas _ _
  have hep : F p ∈ e.source := mem_chart_source _ _
  obtain ⟨e', he', hsource, hanti⟩ := exists_opposite_sphere_chart he
  have hep' : F (σ p) ∈ e'.source := by
    rw [hFσ]
    exact (hsource _).2 hep
  rw [hu p e he p (D.mem_source p) hep,
    hu (σ p) e' he' (σ p) (D.mem_source (σ p)) hep']
  unfold RoundPotentialData.localPotential
  let τ : ℂ → ℂ := fun z => D.chart (σ p) (σ ((D.chart p).symm (conj z)))
  obtain ⟨hτ, hτ', hs⟩ := hσ p
  have hleft : (D.chart p).symm (D.chart p p) = p :=
    (D.chart p).left_inv (D.mem_source p)
  have ht : τ (conj (D.chart p p)) = D.chart (σ p) (σ p) := by
    simp only [τ, starRingEnd_self_apply, hleft]
  apply (roundPotential_eq_of_anti_transition
    (D.analytic (σ p) e' he' (σ p) (D.mem_source (σ p)) hep').differentiableAt
    hτ (D.regular (σ p) e' he' (σ p) (D.mem_source (σ p)) hep') hτ' ht hs ?_).symm
  have hcont : ContinuousAt (fun z : ℂ => σ ((D.chart p).symm (conj z)))
      (conj (D.chart p p)) := by
    apply σ.continuous.continuousAt.comp
    apply ContinuousAt.comp _ Complex.continuous_conj.continuousAt
    rw [starRingEnd_self_apply]
    exact (D.chart p).symm.toOpenPartialHomeomorph.continuousAt ((D.chart p).map_source (D.mem_source p))
  have hev : ∀ᶠ z in 𝓝 (conj (D.chart p p)),
      σ ((D.chart p).symm (conj z)) ∈ (D.chart (σ p)).source :=
    hcont.preimage_mem_nhds ((D.chart (σ p)).open_source.mem_nhds (by
      simp only [starRingEnd_self_apply, hleft]
      exact D.mem_source (σ p)))
  filter_upwards [hev] with z hz
  have hi : (D.chart (σ p)).symm (D.chart (σ p)
      (σ ((D.chart p).symm (conj z)))) = σ ((D.chart p).symm (conj z)) :=
    (D.chart (σ p)).left_inv hz
  rw [hi, hFσ, hanti]

end Invariant
end Submission.Obl.SphereFlow__surface_rounding.Complex
