import Submission.Obl.SphereFlow__surface_rounding.Complex.RoundPotential

open Filter
open scoped Topology ContDiff

open Set
open scoped Manifold

namespace Submission.Obl.SphereFlow__surface_rounding.Complex

section Glue
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Isothermal coordinate data and a locally unramified map to the Riemann sphere. -/
structure RoundPotentialData (F : M → OnePoint ℂ) where
  chart : M → PartialDiffeomorph I 𝓘(ℝ, ℂ) M ℂ ∞
  mem_source : ∀ x, x ∈ (chart x).source
  conf : M → M → ℝ
  conf_smooth : ∀ x, ContMDiff I 𝓘(ℝ, ℝ) ∞ (conf x)
  transition : ∀ x y p, p ∈ (chart x).source → p ∈ (chart y).source →
    DifferentiableAt ℂ ((chart y) ∘ (chart x).symm) (chart x p) ∧
    deriv ((chart y) ∘ (chart x).symm) (chart x p) ≠ 0 ∧
    Real.log ‖deriv ((chart y) ∘ (chart x).symm) (chart x p)‖ = conf y p - conf x p
  analytic : ∀ x (e : OpenPartialHomeomorph (OnePoint ℂ) ℂ), e ∈ atlas ℂ (OnePoint ℂ) →
    ∀ y, y ∈ (chart x).source → F y ∈ e.source →
    AnalyticAt ℂ (fun ζ => e (F ((chart x).symm ζ))) (chart x y)
  regular : ∀ x (e : OpenPartialHomeomorph (OnePoint ℂ) ℂ), e ∈ atlas ℂ (OnePoint ℂ) →
    ∀ y, y ∈ (chart x).source → F y ∈ e.source →
    deriv (fun ζ => e (F ((chart x).symm ζ))) (chart x y) ≠ 0

namespace RoundPotentialData
variable {F : M → OnePoint ℂ} (D : RoundPotentialData (I := I) F)

noncomputable def localPotential (x : M) (e : OpenPartialHomeomorph (OnePoint ℂ) ℂ)
    (y : M) : ℝ :=
  D.conf x y + sphPot (fun ζ => e (F ((D.chart x).symm ζ))) (D.chart x y)

/-- Potentials agree across both source and target changes of coordinates. -/
theorem localPotential_eq (x y p : M) (e e' : OpenPartialHomeomorph (OnePoint ℂ) ℂ)
    (he : e ∈ atlas ℂ (OnePoint ℂ)) (he' : e' ∈ atlas ℂ (OnePoint ℂ))
    (hxp : p ∈ (D.chart x).source) (hyp : p ∈ (D.chart y).source)
    (hep : F p ∈ e.source) (he'p : F p ∈ e'.source) :
    D.localPotential x e p = D.localPotential y e' p := by
  have hxleft : (D.chart x).symm (D.chart x p) = p := (D.chart x).left_inv hxp
  have hyan := D.analytic y e' he' p hyp he'p
  have hxr := D.analytic x e he p hxp hep
  have hxr' := D.analytic x e' he' p hxp he'p
  have htarget : sphPot (fun ζ => e (F ((D.chart x).symm ζ))) (D.chart x p) =
      sphPot (fun ζ => e' (F ((D.chart x).symm ζ))) (D.chart x p) := by
    apply sphPot_target_chart_eq he he'
      (by simpa only [hxleft] using hep) (by simpa only [hxleft] using he'p)
      hxr.differentiableAt hxr'.differentiableAt
  let τ : ℂ → ℂ := (D.chart y) ∘ (D.chart x).symm
  have hτpoint : τ (D.chart x p) = D.chart y p := by
    exact congrArg (D.chart y) hxleft
  obtain ⟨hτ, hτreg, hτlog⟩ := D.transition x y p hxp hyp
  have hgerm : (fun ζ => e' (F ((D.chart x).symm ζ))) =ᶠ[𝓝 (D.chart x p)]
      (fun ζ => e' (F ((D.chart y).symm (τ ζ)))) := by
    have hcont := (D.chart x).symm.toOpenPartialHomeomorph.continuousAt
      ((D.chart x).map_source hxp)
    have hg : ∀ᶠ ζ in 𝓝 (D.chart x p), (D.chart x).symm ζ ∈ (D.chart y).source :=
      hcont.preimage_mem_nhds ((D.chart y).open_source.mem_nhds (by
        change (D.chart x).symm (D.chart x p) ∈ (D.chart y).source
        rw [hxleft]
        exact hyp))
    filter_upwards [hg] with ζ hζ
    exact congrArg (fun q => e' (F q)) ((D.chart y).left_inv hζ).symm
  have hsph := sphPot_comp_formula
    (φ := fun ζ => e' (F ((D.chart y).symm ζ))) (τ := τ) (z := D.chart x p)
    (by simpa only [hτpoint] using hyan.differentiableAt) hτ
    (by simpa only [hτpoint] using D.regular y e' he' p hyp he'p) hτreg
  rw [hτpoint, hτlog] at hsph
  unfold localPotential
  rw [htarget, sphPot_congr_nhds hgerm, hsph]
  ring

/-- Each local potential is smooth on the overlap of its source and target charts. -/
theorem contMDiffAt_localPotential (x y : M) (e : OpenPartialHomeomorph (OnePoint ℂ) ℂ)
    (he : e ∈ atlas ℂ (OnePoint ℂ)) (hy : y ∈ (D.chart x).source) (hey : F y ∈ e.source) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (D.localPotential x e) y := by
  apply (D.conf_smooth x y).add
  apply (contDiffAt_sphPot (D.analytic x e he y hy hey)
    (D.regular x e he y hy hey)).contMDiffAt.comp y
  exact (D.chart x).contMDiffOn.contMDiffAt ((D.chart x).open_source.mem_nhds hy)

/-- A map with isothermal source coordinates and nonzero holomorphic derivative gives a
smooth global round conformal potential, including at its poles. -/
theorem exists_global_potential (hF : Continuous F) :
    ∃ u : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ u ∧
      ∀ x (e : OpenPartialHomeomorph (OnePoint ℂ) ℂ), e ∈ atlas ℂ (OnePoint ℂ) →
      ∀ y, y ∈ (D.chart x).source → F y ∈ e.source → u y = D.localPotential x e y := by
  let e : M → OpenPartialHomeomorph (OnePoint ℂ) ℂ := fun x => chartAt ℂ (F x)
  let u : M → ℝ := fun x => D.localPotential x (e x) x
  have he (x : M) : e x ∈ atlas ℂ (OnePoint ℂ) := chart_mem_atlas ℂ (F x)
  have hem (x : M) : F x ∈ (e x).source := mem_chart_source ℂ (F x)
  have hu : ∀ x (e' : OpenPartialHomeomorph (OnePoint ℂ) ℂ), e' ∈ atlas ℂ (OnePoint ℂ) →
      ∀ y, y ∈ (D.chart x).source → F y ∈ e'.source → u y = D.localPotential x e' y := by
    intro x e' he' y hy hey
    exact D.localPotential_eq y x y (e y) e' (he y) he' (D.mem_source y) hy (hem y) hey
  refine ⟨u, ?_, hu⟩
  intro x
  have hp := D.contMDiffAt_localPotential x x (e x) (he x) (D.mem_source x) (hem x)
  apply hp.congr_of_eventuallyEq
  filter_upwards [(D.chart x).open_source.mem_nhds (D.mem_source x),
    hF.continuousAt.preimage_mem_nhds ((e x).open_source.mem_nhds (hem x))] with y hy hey
  exact hu x (e x) (he x) y hy hey

end RoundPotentialData
end Glue
end Submission.Obl.SphereFlow__surface_rounding.Complex
