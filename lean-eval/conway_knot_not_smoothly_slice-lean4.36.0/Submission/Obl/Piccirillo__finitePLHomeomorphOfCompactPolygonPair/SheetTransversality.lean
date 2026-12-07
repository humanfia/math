import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SheetBoundaryCoordinates

open Set Function Filter Metric Topology LeanEval.KnotTheory
open scoped ContDiff Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

noncomputable section
namespace DiskSheetChart

variable {S : Set R3} (D : DiskSheetChart S)

/-- The two patched scalar equations of a sheet and its boundary have
independent differentials along the rim, and cut out its exact germ. -/
theorem rim_submersion {x : R3} (hx : x ∈ D.chart.source) (xs : x ∈ S)
    (half : D.allowed = {z | z.re ≤ 0}) {g ρ : R3 → ℝ}
    (sg : ContDiff ℝ ∞ g) (g0 : ∀ y ∈ S, g y = 0) (gr : fderiv ℝ g x ≠ 0)
    (sρ : ContDiff ℝ ∞ ρ) (reg : fderiv ℝ ρ x ≠ 0) (boundary : ρ x = 0)
    (side : ∀ y ∈ S, ρ y ≤ 0) (level : ∀ y ∈ D.chart.source, ρ y = 0 ↔ (D.chart y).1.re = 0) :
    Surjective (fderiv ℝ (fun y => (⟨g y,ρ y⟩ : ℂ)) x) ∧
      ∀ᶠ y in 𝓝 x, y ∈ S ↔ g y = 0 ∧ ρ y ≤ 0 := by
  obtain ⟨b,bpos,row2,sign⟩ := D.boundary_factor hx xs half sρ reg boundary side level
  have dg := (sg.differentiable (by simp)) x
  have dr := (sρ.differentiable (by simp)) x
  let a := fderiv ℝ (g ∘ D.chart.symm) (D.chart x) (0,1)
  have row1 := D.height_factor hx xs dg g0
  have nz : a ≠ 0 := by
    intro h
    apply D.pulled_nonzero hx dg gr
    apply ContinuousLinearMap.ext
    intro w
    change fderiv ℝ (g ∘ D.chart.symm) (D.chart x) w = 0
    exact (row1 w).trans (by change w.2 * a = 0; rw [h,mul_zero])
  constructor
  · intro z
    let w : ℂ × ℝ := ((z.im/b:ℝ), z.re/a)
    refine ⟨fderiv ℝ D.chart.symm (D.chart x) w,?_⟩
    let C := Complex.equivRealProdCLM.symm
    have derivatives := C.hasFDerivAt.comp x (dg.hasFDerivAt.prodMk dr.hasFDerivAt)
    change fderiv ℝ (C ∘ fun y => (g y,ρ y)) x _ = z
    rw [derivatives.fderiv]
    apply Complex.ext
    · change fderiv ℝ g x (fderiv ℝ D.chart.symm (D.chart x) w) = z.re
      rw [←D.pulled_derivative hx dg,row1]
      exact div_mul_cancel₀ _ nz
    · change fderiv ℝ ρ x (fderiv ℝ D.chart.symm (D.chart x) w) = z.im
      rw [←D.pulled_derivative hx dr,row2]
      exact div_mul_cancel₀ _ bpos.ne'
  · filter_upwards [D.equation_germ hx xs sg g0 gr,sign] with y hy sig
    rw [hy,half]
    exact and_congr_right' sig.symm

end DiskSheetChart
end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
