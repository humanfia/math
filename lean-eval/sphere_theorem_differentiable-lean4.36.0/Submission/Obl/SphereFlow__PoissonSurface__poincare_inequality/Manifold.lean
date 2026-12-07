import Submission.Obl.SphereFlow__PoissonSurface__poincare_inequality.Local

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ContDiff Manifold

namespace Submission.Obl.SphereFlow__PoissonSurface__poincare_inequality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless]

/-- Boundaryless extended charts are open partial homeomorphisms. -/
noncomputable def modelChart (x : M) : OpenPartialHomeomorph M E where
  toPartialEquiv := extChartAt I x
  continuousOn_toFun := continuousOn_extChartAt x
  continuousOn_invFun := continuousOn_extChartAt_symm x
  open_source := isOpen_extChartAt_source x
  open_target := isOpen_extChartAt_target x

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
lemma chart_smooth {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (x : M) :
    ContDiffOn ℝ 1 (fun y => u ((extChartAt I x).symm y)) (extChartAt I x).target :=
  ((hu.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn).of_le (by simp)

variable [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace E] [BorelSpace E]
  {J : Type*} {μ : Measure M} [IsFiniteMeasure μ]

/-- Poincare uses only the positive density and positive inverse-metric chart formulas. -/
theorem manifold_poincare {d : ℕ} [NeZero d] (e : E ≃L[ℝ] (Fin d → ℝ))
    {u P : J → M → ℝ} (hu : ∀ j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u j))
    (hdata : ∀ x₀ : M, ∃ (ρ : E → ℝ) (Q : E → (E →L[ℝ] ℝ) →L[ℝ] E),
      ContinuousOn ρ (extChartAt I x₀).target ∧
      (∀ y ∈ (extChartAt I x₀).target, 0 < ρ y) ∧
      (μ.restrict (extChartAt I x₀).source).map (extChartAt I x₀) =
        (Measure.addHaar.restrict (extChartAt I x₀).target).withDensity (fun y => ENNReal.ofReal (ρ y)) ∧
      ContinuousOn Q (extChartAt I x₀).target ∧
      (∀ y ∈ (extChartAt I x₀).target, ∀ l : E →L[ℝ] ℝ, l ≠ 0 → 0 < l (Q y l)) ∧
      ∀ j x, x ∈ (extChartAt I x₀).source → P j x =
        fderiv ℝ (fun y => u j ((extChartAt I x₀).symm y)) (extChartAt I x₀ x)
          (Q (extChartAt I x₀ x)
            (fderiv ℝ (fun y => u j ((extChartAt I x₀).symm y)) (extChartAt I x₀ x)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ j, (∫ x, u j x ∂μ) = 0 →
      ∫ x, u j x ^ 2 ∂μ ≤ C * ∫ x, P j x ∂μ := by
  have hP : ∀ j, Continuous (P j) := by
    intro j
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨ρ, Q, hρ, hρpos, hmap, hQ, hQpos, hformula⟩ := hdata x
    let φ := modelChart (I := I) x
    let D := fderiv ℝ (fun y => u j (φ.symm y))
    have hD : ContinuousOn D φ.target :=
      (chart_smooth (hu j) x).continuousOn_fderiv_of_isOpen φ.open_target le_rfl
    have hlocal : ContinuousOn (fun y => D y (Q y (D y))) φ.target :=
      hD.clm_apply (hQ.clm_apply hD)
    have hc : ContinuousOn (fun y => D (φ y) (Q (φ y) (D (φ y)))) φ.source :=
      hlocal.comp φ.continuousOn (fun y hy => φ.map_source hy)
    have hcP : ContinuousOn (P j) φ.source := hc.congr (fun y hy => hformula j y hy)
    exact hcP.continuousAt (φ.open_source.mem_nhds (mem_extChartAt_source x))
  have hPpos : ∀ j x, 0 ≤ P j x := by
    intro j x
    obtain ⟨ρ, Q, hρ, hρpos, hmap, hQ, hQpos, hformula⟩ := hdata x
    rw [hformula j x (mem_extChartAt_source x)]
    let l := fderiv ℝ (fun y => u j ((extChartAt I x).symm y)) (extChartAt I x x)
    change 0 ≤ l (Q _ l)
    by_cases hl : l = 0
    · simp [hl]
    · exact (hQpos _ (mem_extChartAt_target x) l hl).le
  let : IsOpenPosMeasure μ := ⟨by
    intro U hU hUn
    obtain ⟨x, hx⟩ := hUn
    obtain ⟨ρ, Q, hρ, hρpos, hmap, hQ, hQpos, hformula⟩ := hdata x
    exact chart_measure_ne_zero (modelChart (I := I) x) hρ hρpos hmap hU hx
      (mem_extChartAt_source x)⟩
  apply poincare_of_local_control (fun j => (hu j).continuous)
    (fun j => integral_nonneg (hPpos j))
  intro x
  obtain ⟨ρ, Q, hρ, hρpos, hmap, hQ, hQpos, hformula⟩ := hdata x
  exact chart_local_control e (modelChart (I := I) x) (mem_extChartAt_source x)
    hρ hρpos hmap hQ hQpos (fun j => (hu j).continuous) hP hPpos
    (fun j => chart_smooth (hu j) x) hformula

end Submission.Obl.SphereFlow__PoissonSurface__poincare_inequality
