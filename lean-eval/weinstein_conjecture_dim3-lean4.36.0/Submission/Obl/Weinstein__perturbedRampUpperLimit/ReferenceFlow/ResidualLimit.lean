-- Adapted from this LOT tree, o058/x0146 at fb4a70a, ResidualLimit.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.LocalFlowEnergy
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! # The limiting cylinder equation from locally vanishing L² defects -/

noncomputable section

namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.ResidualLimit

open MeasureTheory Filter Set Metric
open scoped Interval Topology

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace Y] in
/-- The time primitive of an error tending to zero in local space-time L² vanishes
at every fixed time. -/
theorem primitive_small (e : ℕ → C(ℝ,Y))
    (small : ∀ a b : ℝ, a ≤ b → Tendsto (fun n => ∫ s in a..b, ‖e n s‖^2) atTop (𝓝 0))
    (t : ℝ) : Tendsto (fun n => ∫ s in (0:ℝ)..t, e n s) atTop (𝓝 0) := by
  have onInterval (a b : ℝ) (h : a ≤ b) : Tendsto (fun n => ∫ s in a..b, e n s) atTop (𝓝 0) := by
    have hs : Tendsto (fun n => (b-a)*(∫ s in a..b, ‖e n s‖^2)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (small a b h).const_mul (b-a)
    have bound (n : ℕ) : ‖∫ s in a..b, e n s‖^2 ≤ (b-a)*(∫ s in a..b, ‖e n s‖^2) :=
      (pow_le_pow_left₀ (norm_nonneg _) (intervalIntegral.norm_integral_le_integral_norm h) 2).trans
        (KineticCompact.integral_sq (e n).continuous.norm h)
    have sq := squeeze_zero (fun n => sq_nonneg _) bound hs
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using!
      (Real.continuous_sqrt.tendsto 0).comp sq
  rcases le_total 0 t with ht | ht
  · exact onInterval 0 t ht
  · simpa only [← intervalIntegral.integral_symm,neg_zero] using! (onInterval t 0 ht).neg

/-- Strong local limits satisfy the cylinder evolution against every fixed graph test.
The error may oscillate in space or time. -/
theorem weak (J T : X →L[ℝ] Y) (green : ∀ w x, inner ℝ (J w) (T x) = inner ℝ (T w) (J x))
    (x : ℕ → C(ℝ,X)) (f e : ℕ → C(ℝ,Y)) (u g : C(ℝ,Y))
    (flow : ∀ n t, HasDerivAt (fun s => J (x n s)) (-(T (x n t)+f n t)+e n t) t)
    (uc : ∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn (fun n s => J (x n s)) u atTop K)
    (fc : ∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn (fun n s => f n s) g atTop K)
    (small : ∀ a b : ℝ, a ≤ b → Tendsto (fun n => ∫ s in a..b, ‖e n s‖^2) atTop (𝓝 0))
    (w : X) (t : ℝ) : HasDerivAt (fun s => inner ℝ (J w) (u s))
      (-(inner ℝ (T w) (u t) + inner ℝ (J w) (g t))) t := by
  let z (n : ℕ) (s : ℝ) := J (x n s) - ∫ v in (0:ℝ)..s, e n v
  let A := innerSL ℝ (T w)
  let B := innerSL ℝ (J w)
  let D (n : ℕ) (s : ℝ) := -(A (J (x n s)) + B (f n s))
  have deriv (n : ℕ) (s : ℝ) : HasDerivAt (fun v => B (z n v)) (D n s) s := by
    have de := intervalIntegral.integral_hasDerivAt_right ((e n).continuous.intervalIntegrable (μ := volume) 0 s)
      (e n).continuous.stronglyMeasurable.stronglyMeasurableAtFilter (e n).continuous.continuousAt
    have d := B.hasFDerivAt.comp_hasDerivAt s ((flow n s).sub de)
    simpa only [Function.comp_def,z,add_sub_cancel_right,map_neg,map_add,A,B,
      innerSL_apply_apply,green,D] using! d
  let j (n : ℕ) : C(ℝ,Y) := ⟨fun s => J (x n s),J.continuous.comp (x n).continuous⟩
  have ju : Tendsto j atTop (𝓝 u) := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr uc
  have fg : Tendsto f atTop (𝓝 g) := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr fc
  let p : C(Y,ℝ) := ⟨A,A.continuous⟩
  let q : C(Y,ℝ) := ⟨B,B.continuous⟩
  have lim := (((p.continuous_postcomp.tendsto u).comp ju).add
    ((q.continuous_postcomp.tendsto g).comp fg)).neg
  have dc := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp lim
  apply hasDerivAt_of_tendstoLocallyUniformlyOn (f := fun n s => B (z n s)) (f' := D) isOpen_univ
    (tendstoLocallyUniformlyOn_univ.mpr (tendstoLocallyUniformly_iff_forall_isCompact.mpr dc))
  · exact .of_forall fun n s _ => deriv n s
  · intro s _
    have h := ((uc {s} isCompact_singleton).tendsto_at (mem_singleton s)).sub (primitive_small e small s)
    simpa only [sub_zero] using! (B.continuous.tendsto _).comp h
  · exact mem_univ _

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.ResidualLimit
