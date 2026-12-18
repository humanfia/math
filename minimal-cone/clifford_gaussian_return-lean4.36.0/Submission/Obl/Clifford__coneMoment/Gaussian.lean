import Mathlib
import Submission.Lib.RadialIntegration
import Submission.Obl.Clifford__areaFormulas

/-! # Gaussian comparison on the punctured source -/
open MeasureTheory MeasureTheory.Measure Module Filter Set
open scoped ContDiff Topology ENNReal RealInnerProductSpace
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__coneMoment

open Submission.Obl.Clifford__areaFormulas Submission.Lib.CliffordReturn
  Submission.Lib.RadialIntegration

/-- A pointwise divergence upper bound between two tests gives the same comparison
for their integrals under the coordinate Gaussian law. -/
theorem radialGaussianComparison (m : ℕ) (Z : Rn m → Rn m) (f g : Rn m → ℝ) (a b : ℝ)
    (hm : 0 < m) (ha : 0 < a) (hb : 0 ≤ b)
    (h : ∀ u, u ≠ 0 → ContDiffAt ℝ 1 Z u ∧ ⟪u, Z u⟫ = 0 ∧
      ContinuousAt f u ∧ ContinuousAt g u ∧ 0 ≤ f u ∧ 0 ≤ g u ∧
      LinearMap.trace ℝ (Rn m) (fderiv ℝ Z u).toLinearMap ≤ b * g u - a * f u) :
    (∫⁻ x, ENNReal.ofReal (f (WithLp.toLp 2 x)) ∂standard m) ≤
      ENNReal.ofReal (b / a) * ∫⁻ x, ENNReal.ofReal (g (WithLp.toLp 2 x)) ∂standard m := by
  let μ := (μH[m] : Measure (Rn m))
  have : μ.IsAddHaarMeasure := by
    have he : μ = μH[finrank ℝ (Rn m)] := by simp [μ, Rn]
    rw [he]
    infer_instance
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have h0 := Measure.ae_ne μ 0
  have hc := radial_comparison (p := fun t : ℝ => Real.exp (-t / 2))
    (Z := Z) (f := f) (g := g) h0 ha hb (by fun_prop) (fun _ => (Real.exp_pos _).le)
    (fun u hu => ⟨(h u hu).1, (h u hu).2.1⟩)
    (fun u hu => by obtain ⟨_, _, hfc, _, hfn, _⟩ := h u hu; exact ⟨hfc, hfn⟩)
    (fun u hu => by obtain ⟨_, _, _, hgc, _, hgn, _⟩ := h u hu; exact ⟨hgc, hgn⟩)
    (fun u hu => by obtain ⟨_, _, _, _, _, _, hl⟩ := h u hu; exact hl)
  have hf : Measurable f := measurable_of_continuousOn_compl_singleton 0 fun u hu =>
    (h u hu).2.2.1.continuousWithinAt
  have hg : Measurable g := measurable_of_continuousOn_compl_singleton 0 fun u hu =>
    (h u hu).2.2.2.1.continuousWithinAt
  obtain ⟨c, he⟩ := standard_by_weight m
  rw [he (fun x => ENNReal.ofReal (f (WithLp.toLp 2 x)))
        (hf.comp (forget m).symm.continuous.measurable).ennreal_ofReal,
      he (fun x => ENNReal.ofReal (g (WithLp.toLp 2 x)))
        (hg.comp (forget m).symm.continuous.measurable).ennreal_ofReal, mul_left_comm _ c]
  exact mul_le_mul_right hc c

end Submission.Obl.Clifford__coneMoment
