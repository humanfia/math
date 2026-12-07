-- Adapted from this LOT tree, o070/x0183 at fb27250, CollarBudget.lean.
-- Adapted from this LOT tree, o060/9d078db at 9d078db, CollarBudget.lean.
-- Adapted from this LOT tree, o060/x0156 at e7784ef, CollarBudget.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.IntervalAction
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Integrating the relative kinetic comparison with a possibly additional loss -/

noncomputable section
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings

open Set MeasureTheory
open scoped Interval

/-- A pointwise kinetic bound by a relative factor times the available dissipation
gives the same factor on every collar interval. The action can contain additional
dissipative coordinates. -/
theorem collar_budget {A k w : ℝ → ℝ} {α l v s t : ℝ} (hα : 0 ≤ α) (hst : s ≤ t)
    (ck : Continuous k) (cw : Continuous w)
    (der : ∀ u ∈ Icc s t, ∃ b, HasDerivAt A b u ∧ k u ≤ α*(w u-b))
    (left : A s ≤ l) (right : v ≤ A t) :
    (∫ u in s..t, k u) ≤ α*((∫ u in s..t, w u) - (v-l)) := by
  let K := fun u => ∫ z in s..u, k z
  let W := fun u => ∫ z in s..u, w z
  have dK u : HasDerivAt K (k u) u := intervalIntegral.integral_hasDerivAt_right (ck.intervalIntegrable ..)
    ck.stronglyMeasurable.stronglyMeasurableAtFilter ck.continuousAt
  have dW u : HasDerivAt W (w u) u := intervalIntegral.integral_hasDerivAt_right (cw.intervalIntegrable ..)
    cw.stronglyMeasurable.stronglyMeasurableAtFilter cw.continuousAt
  let f := fun u => K u + α*(A u-W u)
  have df (u : ℝ) (hu : u ∈ Icc s t) : ∃ d ≤ 0, HasDerivAt f d u := by
    obtain ⟨b,hb,le⟩ := der u hu
    exact ⟨k u+α*(b-w u),by linarith only [le],(dK u).add ((hb.sub (dW u)).const_mul α)⟩
  have cf : ContinuousOn f (Icc s t) := by
    intro u hu
    obtain ⟨_,_,d⟩ := df u hu
    exact d.continuousAt.continuousWithinAt
  let b := fun u => deriv f u
  have mono := antitoneOn_of_hasDerivWithinAt_nonpos (f := f) (f' := b) (convex_Icc s t) cf
    (fun u hu => by
      obtain ⟨z,_,dz⟩ := df u (interior_subset hu)
      simpa only [b,dz.deriv] using dz.hasDerivWithinAt)
    (fun u hu => by
      obtain ⟨z,hz,dz⟩ := df u (interior_subset hu)
      simpa only [b,dz.deriv] using hz)
  have drop := mono (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst
  simp only [f,K,W,intervalIntegral.integral_same,zero_add,sub_zero] at drop
  have levels := mul_le_mul_of_nonneg_left (sub_le_sub right left) hα
  linarith only [drop,levels]

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings
