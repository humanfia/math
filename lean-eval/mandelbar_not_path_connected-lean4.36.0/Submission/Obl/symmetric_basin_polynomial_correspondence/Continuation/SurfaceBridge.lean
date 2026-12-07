import Submission.Port.RealIrreducible
import Mathlib
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.DiskExclusion

/-!
# Bridges between Mathlib's analytic manifold maps and chartwise holomorphy

For Riemann surfaces modelled on `ℂ`, `ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω` is chartwise analyticity
(Radó's `HolomorphicOn` for functions to `ℂ`, `IsHolomorphicMap` for maps between surfaces), and
`mfderiv` is the chart derivative.
-/

open Set Filter Topology Rado
open scoped Manifold ContDiff

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]

theorem writtenInExtChartAt_complex (x : X) (H : X → Y) :
    writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) x H = chartAt ℂ (H x) ∘ H ∘ (chartAt ℂ x).symm := by
  simp only [writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id]

theorem extChartAt_complex_self (x : X) : extChartAt 𝓘(ℂ) x x = chartAt ℂ x x := by
  simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]

theorem contMDiffAt_omega_iff_analyticAt {H : X → Y} {x : X} :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω H x ↔ ContinuousAt H x ∧
      AnalyticAt ℂ (chartAt ℂ (H x) ∘ H ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
  rw [contMDiffAt_iff]
  have h1 : extChartAt 𝓘(ℂ) (H x) ∘ H ∘ (extChartAt 𝓘(ℂ) x).symm =
      chartAt ℂ (H x) ∘ H ∘ (chartAt ℂ x).symm := writtenInExtChartAt_complex x H
  rw [h1, extChartAt_complex_self, modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ]
  exact and_congr Iff.rfl ⟨ContDiffAt.analyticAt, fun h ↦ h.contDiffAt⟩

/-- Analytic self-maps are chartwise holomorphic maps. -/
theorem isHolomorphicMap_iff_contMDiff {H : X → X} :
    IsHolomorphicMap H ↔ ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω H :=
  ⟨fun h x ↦ contMDiffAt_omega_iff_analyticAt.mpr (h x),
    fun h x ↦ contMDiffAt_omega_iff_analyticAt.mp (h x)⟩

theorem contMDiffAt_omega_iff_analyticAt_complex {f : X → ℂ} {x : X} :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f x ↔ AnalyticAt ℂ (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
  rw [contMDiffAt_omega_iff_analyticAt]
  have hc : (chartAt ℂ (f x) : ℂ → ℂ) = id := by rw [chartAt_self_eq]; rfl
  rw [hc, Function.id_comp]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  have hx : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  have h1 : ContinuousAt ((f ∘ (chartAt ℂ x).symm) ∘ chartAt ℂ x) x :=
    ContinuousAt.comp_of_eq h.continuousAt ((chartAt ℂ x).continuousAt hx) rfl
  refine h1.congr ?_
  filter_upwards [(chartAt ℂ x).open_source.mem_nhds hx] with y hy
  simp only [Function.comp_apply, (chartAt ℂ x).left_inv hy]

/-- Analytic functions to `ℂ` are holomorphic in Radó's sense. -/
theorem holomorphicOn_univ_iff_contMDiff {f : X → ℂ} :
    HolomorphicOn f univ ↔ ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f :=
  ⟨fun h x ↦ contMDiffAt_omega_iff_analyticAt_complex.mpr (h x trivial),
    fun h x _ ↦ contMDiffAt_omega_iff_analyticAt_complex.mp (h x)⟩

theorem holomorphicOn_iff_contMDiffAt {f : X → ℂ} {s : Set X} :
    HolomorphicOn f s ↔ ∀ x ∈ s, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f x :=
  ⟨fun h x hx ↦ contMDiffAt_omega_iff_analyticAt_complex.mpr (h x hx),
    fun h x hx ↦ contMDiffAt_omega_iff_analyticAt_complex.mp (h x hx)⟩

/-- The manifold derivative of a function to `ℂ`, evaluated at `1`, is the chart derivative. -/
theorem mfderiv_apply_one {f : X → ℂ} {x : X} (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) :
    mfderiv 𝓘(ℂ) 𝓘(ℂ) f x (show TangentSpace 𝓘(ℂ, ℂ) x from (1 : ℂ)) =
      deriv (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
  rw [hf.mfderiv]
  have hc : (chartAt ℂ (f x) : ℂ → ℂ) = id := by rw [chartAt_self_eq]; rfl
  rw [writtenInExtChartAt_complex, hc, Function.id_comp, extChartAt_complex_self,
    modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rfl

theorem mfderiv_ne_zero_iff {f : X → ℂ} {x : X} (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) :
    mfderiv 𝓘(ℂ) 𝓘(ℂ) f x ≠ 0 ↔ deriv (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 := by
  rw [← mfderiv_apply_one hf]
  constructor
  · intro h h1
    apply h
    ext
    exact h1
  · intro h h0
    apply h
    rw [h0]
    rfl

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
