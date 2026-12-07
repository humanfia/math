import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SheetTangents
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.NormalLineDivision

open Set Function Filter Metric Topology LeanEval.KnotTheory
open scoped ContDiff Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

noncomputable section
namespace DiskSheetChart
variable {S : Set R3} (D : DiskSheetChart S)

theorem pulled_derivative {g : R3 → ℝ} {x : R3} (hx : x ∈ D.chart.source)
    (dg : DifferentiableAt ℝ g x) (w : ℂ × ℝ) :
    fderiv ℝ (g ∘ D.chart.symm) (D.chart x) w =
      fderiv ℝ g x (fderiv ℝ D.chart.symm (D.chart x) w) := by
  have di := (D.backward.contDiffAt (D.chart.open_target.mem_nhds (D.chart.map_source hx))).differentiableAt (by simp)
  have dg' : DifferentiableAt ℝ g (D.chart.symm (D.chart x)) := by rwa [D.chart.left_inv hx]
  rw [fderiv_comp _ dg' di,D.chart.left_inv hx]
  rfl

theorem pulled_nonzero {g : R3 → ℝ} {x : R3} (hx : x ∈ D.chart.source)
    (dg : DifferentiableAt ℝ g x) (regular : fderiv ℝ g x ≠ 0) :
    fderiv ℝ (g ∘ D.chart.symm) (D.chart x) ≠ 0 := by
  intro hz
  apply regular
  ext w
  have h := D.pulled_derivative hx dg (fderiv ℝ D.chart x w)
  simpa only [hz,zero_apply,D.invert_deriv hx] using h.symm

theorem height_factor {g : R3 → ℝ} {x : R3} (hx : x ∈ D.chart.source) (xs : x ∈ S)
    (dg : DifferentiableAt ℝ g x) (zero : ∀ y ∈ S, g y = 0) :
    ∀ w : ℂ × ℝ, fderiv ℝ (g ∘ D.chart.symm) (D.chart x) w =
      w.2 * fderiv ℝ (g ∘ D.chart.symm) (D.chart x) (0,1) := by
  let A := fderiv ℝ D.chart.symm (D.chart x)
  have sub := D.tangent_le_kernel hx xs dg (Eventually.of_forall zero)
  have coord (w : ℂ × ℝ) : D.form x (A w) = w.2 := congrArg Prod.snd (D.deriv_invert hx w)
  intro w
  rw [D.pulled_derivative hx dg w,D.pulled_derivative hx dg (0,1)]
  exact (scalar_form_factor (D.form x) (fderiv ℝ g x) (coord (0,1)) sub (A w)).trans
    (congrArg (· * fderiv ℝ g x (A (0,1))) (coord w))

/-- Replacing the chart height by any regular smooth function vanishing on
the sheet gives the same sheet on its allowed plane parameters. -/
theorem equation_germ {g : R3 → ℝ} {x : R3} (hx : x ∈ D.chart.source) (xs : x ∈ S)
    (smooth : ContDiff ℝ ∞ g) (zero : ∀ y ∈ S, g y = 0) (reg : fderiv ℝ g x ≠ 0) :
    ∀ᶠ y in 𝓝 x, y ∈ S ↔ g y = 0 ∧ (D.chart y).1 ∈ D.allowed := by
  let F := g ∘ D.chart.symm
  let c := D.chart x
  have tx : c ∈ D.chart.target := D.chart.map_source hx
  have hz : c.2 = 0 := ((D.member x hx).mp xs).1
  have ds := (smooth.differentiable (by simp)) x
  have nz := D.pulled_nonzero hx ds reg
  have nv : fderiv ℝ F c (0,1) ≠ 0 := by
    intro hn
    apply nz
    apply ContinuousLinearMap.ext
    intro w
    rw [D.height_factor hx xs ds zero w]
    simp only [show fderiv ℝ (g ∘ D.chart.symm) (D.chart x) (0,1) = 0 from hn,mul_zero,zero_apply]
  have cs : ContDiffAt ℝ ∞ F c := smooth.contDiffAt.comp _ (D.backward.contDiffAt (D.chart.open_target.mem_nhds tx))
  have unit : ‖((0:ℂ),(1:ℝ))‖ = 1 := by simp [Prod.norm_def]
  have sign := strict_derivative_normal_sign (cs.hasStrictFDerivAt_fderiv (by simp)) unit nv
    (ContinuousLinearMap.snd ℝ ℂ ℝ) hz
  let foot (z : ℂ × ℝ) := (z.1,(0:ℝ))
  have atFoot : foot c = c := Prod.ext rfl hz.symm
  have fc : Continuous foot := continuous_fst.prodMk continuous_const
  have footIn : ∀ᶠ z in 𝓝 c, foot z ∈ D.chart.target :=
    fc.continuousAt (x := c) (by rw [atFoot]; exact D.chart.open_target.mem_nhds tx)
  have rel : ∀ᶠ z in 𝓝 c, (F z = F (foot z) ↔ z.2 = 0) := by
    filter_upwards [sign] with z h
    have eq : z - z.2 • ((0:ℂ),(1:ℝ)) = foot z := by ext <;> simp [foot]
    rw [←eq]
    exact h.1
  have dc := D.chart.continuousAt hx
  filter_upwards [D.chart.open_source.mem_nhds hx,dc footIn,dc rel] with y hy ft hr
  constructor
  · intro ys
    exact ⟨zero y ys,((D.member y hy).mp ys).2⟩
  · rintro ⟨gy,allowed⟩
    have ss : D.chart.symm (foot (D.chart y)) ∈ S := by
      apply (D.member _ (D.chart.map_target ft)).mpr
      rw [D.chart.right_inv ft]
      exact ⟨rfl,allowed⟩
    apply (D.member y hy).mpr
    refine ⟨hr.mp ?_,allowed⟩
    simp only [F,comp_apply,D.chart.left_inv hy,gy,zero _ ss]

end DiskSheetChart
end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
