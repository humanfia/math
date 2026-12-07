-- Adapted from this LOT tree, o058/x0146 at fb4a70a, SlabElliptic.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.KineticCompact
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Local graph and kinetic estimates for a symmetric first-order cylinder equation -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SlabElliptic

open MeasureTheory Set Filter Topology Metric
open scoped Interval

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  (J T : X →L[ℝ] Y) (green : ∀ x y, inner ℝ (J x) (T y) = inner ℝ (T x) (J y))

include green in
/-- Green's identity differentiates the action of a graph-continuous path, using only its
physical derivative. -/
theorem action_deriv {x : ℝ → X} (cx : Continuous x) {v : Y} {t : ℝ}
    (d : HasDerivAt (fun s => J (x s)) v t) :
    HasDerivAt (fun s => inner ℝ (J (x s)) (T (x s))) (2*inner ℝ v (T (x t))) t := by
  rw [hasDerivAt_iff_tendsto_slope] at d ⊢
  have hc : Tendsto (fun s => T (x s)+T (x t)) (𝓝[≠] t) (𝓝 (T (x t)+T (x t))) :=
    ((T.continuous.comp cx).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add tendsto_const_nhds
  have H := d.inner (𝕜 := ℝ) hc
  rw [inner_add_right,← two_mul] at H
  apply H.congr fun s => ?_
  simp only [slope_def_module,real_inner_smul_left,inner_sub_left,inner_add_right,smul_eq_mul]
  rw [green (x s) (x t),real_inner_comm (T (x s)) (J (x t))]
  ring

include green in
/-- Vanishing endpoint data eliminate the mixed term of the squared elliptic operator. -/
theorem zero_boundary {x : ℝ → X} (cx : Continuous x) {v : ℝ → Y} (cv : Continuous v)
    (d : ∀ t, HasDerivAt (fun s => J (x s)) (v t) t) {a b : ℝ} (ha : x a = 0) (hb : x b = 0) :
    (∫ t in a..b, ‖v t‖^2 + ‖T (x t)‖^2) = ∫ t in a..b, ‖v t+T (x t)‖^2 := by
  let f (t : ℝ) := 2*inner ℝ (v t) (T (x t))
  have cf : Continuous f := continuous_const.mul (cv.inner (T.continuous.comp cx))
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (f := fun t => inner ℝ (J (x t)) (T (x t))) (f' := f)
    (fun t _ => action_deriv J T green cx (d t)) (cf.intervalIntegrable ..)
  simp only [ha,hb,map_zero,inner_zero_left,sub_self] at ftc
  have point (t : ℝ) : ‖v t+T (x t)‖^2 = (‖v t‖^2 + ‖T (x t)‖^2) + f t := by
    rw [norm_add_sq_real]
    dsimp [f]
    ring
  simp_rw [point]
  rw [intervalIntegral.integral_add (f := fun t => ‖v t‖^2 + ‖T (x t)‖^2) (g := f) (((cv.norm.pow 2).add ((T.continuous.comp cx).norm.pow 2)).intervalIntegrable ..)
    (cf.intervalIntegrable ..),ftc,add_zero]

private theorem norm_add (u v : Y) : ‖u+v‖^2 ≤ 2*(‖u‖^2+‖v‖^2) := by
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2,sq_nonneg (‖u‖-‖v‖)]

private theorem scalar_bound (a : ℝ) {b : ℝ} (hab : |a| ≤ b) (x : Y) :
    ‖a • x‖^2 ≤ b^2 * ‖x‖^2 := by
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact sq_le_sq.mpr (hab.trans (le_abs_self b))

include green in
/-- An interior unit interval controls both the physical velocity and spatial action
from just the physical field and the L² residual on the surrounding three units. -/
theorem interior {x : ℝ → X} (cx : Continuous x) {v : ℝ → Y} (cv : Continuous v)
    (d : ∀ t, HasDerivAt (fun s => J (x s)) (v t) t) (s : ℝ) :
    (∫ t in s..s+1, ‖J (x t)‖^2 + ‖v t‖^2 + ‖T (x t)‖^2) ≤
      400*∫ t in s-1..s+2, ‖J (x t)‖^2 + ‖v t+T (x t)‖^2 := by
  let a := s-1
  let b := s+2
  let m (t : ℝ) := (t-a)*(b-t)
  let dm (t : ℝ) := (b-t)-(t-a)
  have cm : Continuous m := (continuous_id.sub continuous_const).mul (continuous_const.sub continuous_id)
  have cdm : Continuous dm := (continuous_const.sub continuous_id).sub (continuous_id.sub continuous_const)
  have mder (t : ℝ) : HasDerivAt m (dm t) t := by
    apply (((hasDerivAt_id t).sub_const a).mul ((hasDerivAt_const t b).sub (hasDerivAt_id t))).congr_deriv
    change 1*(b-t) + (t-a)*(0-1) = (b-t)-(t-a)
    ring
  have dm_bound (t : ℝ) (ht : t ∈ Icc a b) : |dm t| ≤ 3 := by
    have := ht.1
    have := ht.2
    dsimp [dm,a,b] at *
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have m_bound (t : ℝ) (ht : t ∈ Icc a b) : |m t| ≤ 9 := by
    have u : 0 ≤ t-a := sub_nonneg.mpr ht.1
    have v : 0 ≤ b-t := sub_nonneg.mpr ht.2
    rw [abs_of_nonneg (mul_nonneg u v)]
    rw [show (9:ℝ) = 3*3 by norm_num]
    apply mul_le_mul _ _ v (by norm_num)
    · dsimp [a,b] at *; linarith [ht.2]
    · dsimp [a,b] at *; linarith [ht.1]
  have m_inner (t : ℝ) (ht : t ∈ Icc s (s+1)) : 1 ≤ m t := by
    change 1 ≤ (t-a)*(b-t)
    have u : 1 ≤ t-a := by dsimp [a]; linarith [ht.1]
    have v : 1 ≤ b-t := by dsimp [b]; linarith [ht.2]
    simpa using mul_le_mul u v zero_le_one (zero_le_one.trans u)
  let y (t : ℝ) := m t • x t
  let w (t : ℝ) := dm t • J (x t)+m t • v t
  have cy : Continuous y := cm.smul cx
  have cw : Continuous w := (cdm.smul (J.continuous.comp cx)).add (cm.smul cv)
  have dy (t : ℝ) : HasDerivAt (fun r => J (y r)) (w t) t := by
    have H := (mder t).smul (d t)
    simpa only [y,map_smul,w,add_comm] using! H
  have h0 : y a = 0 := by simp [y,m]
  have h1 : y b = 0 := by simp [y,m]
  have e := zero_boundary J T green cy cw dy h0 h1
  let A (t : ℝ) := ‖J (x t)‖^2
  let D (t : ℝ) := ‖v t‖^2
  let H (t : ℝ) := ‖T (x t)‖^2
  let B (t : ℝ) := ‖w t‖^2 + ‖T (y t)‖^2
  let C (t : ℝ) := ‖w t + T (y t)‖^2
  let F (t : ℝ) := ‖v t+T (x t)‖^2
  have cA : Continuous A := (J.continuous.comp cx).norm.pow 2
  have cD : Continuous D := cv.norm.pow 2
  have cH : Continuous H := (T.continuous.comp cx).norm.pow 2
  have cB : Continuous B := (cw.norm.pow 2).add ((T.continuous.comp cy).norm.pow 2)
  have cC : Continuous C := (cw.add (T.continuous.comp cy)).norm.pow 2
  have cF : Continuous F := (cv.add (T.continuous.comp cx)).norm.pow 2
  have inner (t : ℝ) (ht : t ∈ Icc s (s+1)) : A t+D t+H t ≤ 19*A t+2*B t := by
    have pos := m_inner t ht
    have hm0 := zero_le_one.trans pos
    have sqm : 1 ≤ (m t)^2 := by nlinarith only [pos,sq_nonneg (m t-1)]
    have dom (u : Y) : ‖u‖^2 ≤ ‖m t • u‖^2 := by
      rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
      exact le_mul_of_one_le_left (sq_nonneg _) sqm
    have hs : m t • v t = w t + -(dm t • J (x t)) := by dsimp only [w]; abel
    have wi := norm_add (w t) (-(dm t • J (x t)))
    rw [← hs,norm_neg] at wi
    have ds := scalar_bound (dm t) (dm_bound t (show t ∈ Icc a b by
      constructor <;> dsimp [a,b] <;> linarith [ht.1,ht.2])) (J (x t))
    dsimp only [A,D,H,B,y]
    rw [map_smul]
    nlinarith only [dom (v t),dom (T (x t)),wi,ds,sq_nonneg ‖m t • T (x t)‖]
  have outer (t : ℝ) (ht : t ∈ Icc a b) : 19*A t+2*C t ≤ 400*(A t+F t) := by
    have hs : w t+T (y t) = dm t • J (x t) + m t • (v t+T (x t)) := by simp [w,y,smul_add,add_assoc]
    have e₁ := norm_add (dm t • J (x t)) (m t • (v t+T (x t)))
    rw [← hs] at e₁
    dsimp only [A,F,C]
    nlinarith only [e₁,scalar_bound (dm t) (dm_bound t ht) (J (x t)),
      scalar_bound (m t) (m_bound t ht) (v t+T (x t)),sq_nonneg ‖J (x t)‖,sq_nonneg ‖v t+T (x t)‖]
  have hst : s ≤ s+1 := by linarith
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have ci (f : ℝ → ℝ) (cf : Continuous f) : Continuous (fun t => 19*A t+2*f t) :=
    (continuous_const.mul cA).add (continuous_const.mul cf)
  have comb (f : ℝ → ℝ) (cf : Continuous f) : (∫ t in a..b, 19*A t+2*f t) =
      19*(∫ t in a..b, A t)+2*(∫ t in a..b, f t) := by
    rw [intervalIntegral.integral_add (f := fun t => 19*A t) (g := fun t => 2*f t)
      ((continuous_const.mul cA).intervalIntegrable ..) ((continuous_const.mul cf).intervalIntegrable ..),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  calc
    _ ≤ ∫ t in s..s+1, 19*A t+2*B t := intervalIntegral.integral_mono_on hst
      (((cA.add cD).add cH).intervalIntegrable ..) ((ci B cB).intervalIntegrable ..) inner
    _ ≤ ∫ t in a..b, 19*A t+2*B t := intervalIntegral.integral_mono_interval
      (by dsimp [a]; linarith) hst (by dsimp [b]; linarith)
      (.of_forall fun t => by dsimp only [Pi.zero_apply,A,B]; positivity) ((ci B cB).intervalIntegrable ..)
    _ = ∫ t in a..b, 19*A t+2*C t := by rw [comb B cB,comb C cC,show (∫ t in a..b, B t) = ∫ t in a..b, C t from e]
    _ ≤ ∫ t in a..b, 400*(A t+F t) := intervalIntegral.integral_mono_on hab ((ci C cC).intervalIntegrable ..)
      ((continuous_const.mul (cA.add cF)).intervalIntegrable ..) outer
    _ = _ := intervalIntegral.integral_const_mul ..

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SlabElliptic
