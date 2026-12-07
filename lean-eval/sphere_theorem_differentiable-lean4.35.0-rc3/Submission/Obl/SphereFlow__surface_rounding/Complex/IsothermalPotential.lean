import Submission.Obl.SphereFlow__surface_rounding.Complex.Atlas
import Submission.Obl.SphereFlow__surface_rounding.Complex.IsothermalScale
import Submission.Obl.SphereFlow__surface_rounding.Complex.BiholomorphicPotential

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__surface_rounding.Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)}
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- A biholomorphism from the complex atlas of isothermal charts gives a global smooth
round conformal factor with its formula in every isothermal and sphere chart. -/
theorem exists_roundPotential_of_isothermal_biholomorph
    (hdim : Module.finrank ℝ E = 2) (c : ∀ x : M, IsothermalChart g₀ cov x)
    (hor : ∀ x y p, p ∈ (c x).chart.source → p ∈ (c y).chart.source →
      0 < orientDet (c x) (c y) p) :
    letI := isoAtlas c
    ∀ (F : M ≃ₜ OnePoint ℂ), ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F →
      ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F.symm →
      ∃ u : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ u ∧
        ∀ x (e : OpenPartialHomeomorph (OnePoint ℂ) ℂ), e ∈ atlas ℂ (OnePoint ℂ) →
        ∀ y, y ∈ (c x).chart.source → F y ∈ e.source →
          u y = (c x).conf y +
            sphPot (fun ζ => e (F ((c x).chart.symm ζ))) ((c x).chart y) := by
  letI : ChartedSpace ℂ M := isoAtlas c
  letI : IsManifold 𝓘(ℂ) ω M := isManifold_isoAtlas hdim c hor
  intro F hF hFi
  have hatlas (x : M) : (c x).chart.toOpenPartialHomeomorph ∈ atlas ℂ M := by
    exact ⟨x, rfl⟩
  have htrans : ∀ x y p, p ∈ (c x).chart.source → p ∈ (c y).chart.source →
      DifferentiableAt ℂ ((c y).chart ∘ (c x).chart.symm) ((c x).chart p) ∧
      deriv ((c y).chart ∘ (c x).chart.symm) ((c x).chart p) ≠ 0 ∧
      Real.log ‖deriv ((c y).chart ∘ (c x).chart.symm) ((c x).chart p)‖ =
        (c y).conf p - (c x).conf p := by
    intro x y p hx hy
    have hd := transition_differentiableAt hdim (c x) (c y) hx hy (hor x y p hx hy)
    exact ⟨hd, isothermal_transition_scale hdim (c x) (c y) hx hy hd⟩
  let D : RoundPotentialData (I := I) F :=
    roundPotentialDataOfBiholomorph (fun x => (c x).chart) (fun x => (c x).mem_source)
      hatlas (fun x => (c x).conf) (fun x => (c x).conf_smooth) htrans F hF hFi
  exact D.exists_global_potential F.continuous

end Submission.Obl.SphereFlow__surface_rounding.Complex
