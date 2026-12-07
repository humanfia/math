import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.FrameCalculus
import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.SpatialODE
import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.Diffusion

open Set Filter Finset
open scoped Topology ContDiff
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
open Submission.Obl.SphereFlow__PIC__adapted_frame_model

variable {n : ℕ}

/-- The coordinate unit vectors used to initialize a parallel frame. -/
def unitVector (i : Fin n) : Vec n := Pi.single i 1

theorem clm_apply_coordinates (A : Vec n →L[ℝ] Vec n) (v : Vec n) (q : Fin n) :
    A v q = ∑ i, A (unitVector i) q * v i := by
  have hv : (∑ i, v i • unitVector i) = v := by
    ext j
    simp [unitVector, Pi.single_apply]
  calc
    A v q = A (∑ i, v i • unitVector i) q := congrArg (fun z => A z q) hv.symm
    _ = _ := by simp [map_sum, mul_comm]

theorem pull_unitVector (R : Tensor n) : pull R unitVector = R := by
  ext i j k l
  simp [pull, eval₄, unitVector, Pi.single_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Covariant differentiation of tensor components in a fixed coordinate direction. -/
noncomputable def nablaIn (v : E) (A : E → Vec n →L[ℝ] Vec n) (R : E → Tensor n)
    (y : E) : Tensor n := fun i j k l =>
  fderiv ℝ (fun z => R z i j k l) y v - ∑ q,
    (A y (unitVector i) q * R y q j k l + A y (unitVector j) q * R y i q k l +
     A y (unitVector k) q * R y i j q l + A y (unitVector l) q * R y i j k q)

theorem contDiffOn_nablaIn {U : Set E} (hU : IsOpen U) (v : E)
    {A : E → Vec n →L[ℝ] Vec n} (hA : ContDiffOn ℝ ∞ A U)
    {R : E → Tensor n} (hR : ∀ i j k l, ContDiffOn ℝ ∞ (fun y => R y i j k l) U)
    (i j k l : Fin n) : ContDiffOn ℝ ∞ (fun y => nablaIn v A R y i j k l) U := by
  apply ContDiffOn.sub
  · exact (((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp (hR i j k l)).2).clm_apply
      contDiffOn_const
  · apply ContDiffOn.sum
    intro q _
    have hcoef (a : Fin n) : ContDiffOn ℝ ∞ (fun y => A y (unitVector a) q) U :=
      contDiffOn_pi.mp (hA.clm_apply contDiffOn_const) q
    exact ((((hcoef i).mul (hR q j k l)).add ((hcoef j).mul (hR i q k l))).add
      ((hcoef k).mul (hR i j q l))).add ((hcoef l).mul (hR i j k q))

/-- Parallel-frame differentiation along any curve with a prescribed coordinate velocity. -/
theorem hasDerivAt_pull_parallel
    (A : E → Vec n →L[ℝ] Vec n) (R : E → Tensor n)
    (c : ℝ → E) (F : Fin n → ℝ → Vec n) (r : ℝ) (v : E)
    (hc : HasDerivAt c v r)
    (hR : ∀ i j k l, DifferentiableAt ℝ (fun y => R y i j k l) (c r))
    (hF : ∀ i, HasDerivAt (F i) (-A (c r) (F i r)) r) :
    HasDerivAt (fun s => pull (R (c s)) (fun i => F i s))
      (pull (nablaIn v A R (c r)) (fun i => F i r)) r := by
  apply hasDerivAt_pi.mpr; intro i
  apply hasDerivAt_pi.mpr; intro j
  apply hasDerivAt_pi.mpr; intro k
  apply hasDerivAt_pi.mpr; intro l
  apply hasDerivAt_eval₄_parallel
    (fun s => R (c s)) (fun i j k l => fderiv ℝ (fun y => R y i j k l) (c r) v)
    (fun q a => A (c r) (unitVector a) q)
  · intro a b d e
    exact (hR a b d e).hasFDerivAt.comp_hasDerivAt r hc
  all_goals
    intro q
    apply (hasDerivAt_pi.mp (hF _) q).congr_deriv
    exact congrArg Neg.neg (clm_apply_coordinates _ _ _)

/-- A local supporting functional has zero covariant first derivative and
nonpositive second derivative in a parallel coordinate-line frame. -/
theorem supporting_parallel_derivatives [CompleteSpace E]
    {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U) (v : E)
    (G : E → Vec n →L[ℝ] Vec n →L[ℝ] ℝ) (hG : ContDiffOn ℝ ∞ G U)
    (A : E → Vec n →L[ℝ] Vec n) (hA : ContDiffOn ℝ ∞ A U)
    (R : E → Tensor n) (hR : ∀ i j k l, ContDiffOn ℝ ∞ (fun y => R y i j k l) U)
    (hmet : ∀ y ∈ U, ∀ a b, fderiv ℝ G y v a b = G y (A y a) b + G y a (A y b))
    (horth : ∀ i j, G x (unitVector i) (unitVector j) = if i = j then 1 else 0)
    (L : Tensor n →L[ℝ] ℝ)
    (hmax : ∀ y ∈ U, ∀ F : Fin n → Vec n,
      (∀ i j, G y (F i) (F j) = if i = j then 1 else 0) → L (pull (R y) F) ≤ L (R x)) :
    L (nablaIn v A R x) = 0 ∧ L (nablaIn v A (nablaIn v A R) x) ≤ 0 := by
  let c : ℝ → E := fun r => x + r • v
  have hc (r : ℝ) : HasDerivAt c v r := by
    simpa [c] using ((hasDerivAt_id r).smul_const v).const_add x
  have hc0 : c 0 = x := by simp [c]
  have hcin : ∀ᶠ r in 𝓝 (0 : ℝ), c r ∈ U := by
    exact (hc 0).continuousAt.preimage_mem_nhds (by simpa [hc0] using hU.mem_nhds hx)
  let B : ℝ → Vec n →L[ℝ] Vec n := fun r => -A (c r)
  have hB : ContDiffAt ℝ 1 B 0 := by
    have hAx : ContDiffAt ℝ 1 A (c 0) := by
      rw [hc0]
      exact (hA.contDiffAt (hU.mem_nhds hx)).of_le (by simp)
    exact (hAx.comp 0 (by fun_prop : ContDiffAt ℝ 1 c 0)).neg
  choose F hF0 hF using fun i : Fin n => exists_local_linear_solution B hB (unitVector i)
  have hFall : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ i, HasDerivAt (F i) (-A (c r) (F i r)) r := by
    simpa only [B, ContinuousLinearMap.neg_apply] using (Filter.eventually_all.mpr hF)
  have hGder : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (fun s => G (c s))
      (fderiv ℝ G (c r) v) r := by
    filter_upwards [hcin] with r hr
    exact ((hG.contDiffAt (hU.mem_nhds hr)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r (hc r)
  have hmetric : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ a b,
      fderiv ℝ G (c r) v a b + G (c r) (B r a) b + G (c r) a (B r b) = 0 := by
    filter_upwards [hcin] with r hr a b
    rw [hmet _ hr]
    simp [B]
  have hpair (i j : Fin n) : ∀ᶠ r in 𝓝 (0 : ℝ),
      G (c r) (F i r) (F j r) = if i = j then 1 else 0 := by
    have hp := local_parallel_preserves_metric (fun r => G (c r))
      (fun r => fderiv ℝ G (c r) v) B (F i) (F j) hGder (hF i) (hF j) hmetric
    filter_upwards [hp] with r hr
    simpa only [hc0, hF0, horth] using hr
  have hpairall : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ i j,
      G (c r) (F i r) (F j r) = if i = j then 1 else 0 :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hpair i)
  let f := fun r => pull (R (c r)) (fun i => F i r)
  let f' := fun r => pull (nablaIn v A R (c r)) (fun i => F i r)
  have hf : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt f (f' r) r := by
    filter_upwards [hcin, hFall] with r hr hFr
    exact hasDerivAt_pull_parallel A R c F r v (hc r)
      (fun i j k l => ((hR i j k l).contDiffAt (hU.mem_nhds hr)).differentiableAt (by simp)) hFr
  have hf0 : f 0 = R x := by simp only [f, hc0, hF0, pull_unitVector]
  have hf'0 : f' 0 = nablaIn v A R x := by simp only [f', hc0, hF0, pull_unitVector]
  have hf' : HasDerivAt f' (nablaIn v A (nablaIn v A R) x) 0 := by
    have hd := hasDerivAt_pull_parallel A (nablaIn v A R) c F 0 v (hc 0)
      (fun i j k l => ((contDiffOn_nablaIn hU v hA hR i j k l).contDiffAt
        (hU.mem_nhds (by simpa only [hc0] using hx))).differentiableAt (by simp))
      hFall.self_of_nhds
    simpa only [hc0, hF0, pull_unitVector] using hd
  have hm : ∀ᶠ r in 𝓝 (0 : ℝ), L (f r) ≤ L (f 0) := by
    filter_upwards [hcin, hpairall] with r hr hpr
    rw [hf0]
    exact hmax _ hr _ hpr
  refine ⟨?_, linear_second_derivative_nonpos L f f' _ hf hf' hm⟩
  have hd := L.hasFDerivAt.comp_hasDerivAt 0 hf.self_of_nhds
  rw [hf'0] at hd
  exact hd.deriv.symm.trans (show IsLocalMax (fun r => L (f r)) 0 from hm).deriv_eq_zero

/-- Tracing the covariant Hessian preserves the supporting-functional inequality.
The connection terms in the derivative-direction slot vanish because all the
covariant first derivatives vanish at the maximum. -/
theorem supporting_hessian_trace [CompleteSpace E]
    {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U) (b : Fin n → E)
    (G : E → Vec n →L[ℝ] Vec n →L[ℝ] ℝ) (hG : ContDiffOn ℝ ∞ G U)
    (A : Fin n → E → Vec n →L[ℝ] Vec n) (hA : ∀ a, ContDiffOn ℝ ∞ (A a) U)
    (R : E → Tensor n) (hR : ∀ i j k l, ContDiffOn ℝ ∞ (fun y => R y i j k l) U)
    (hmet : ∀ a y, y ∈ U → ∀ v w,
      fderiv ℝ G y (b a) v w = G y (A a y v) w + G y v (A a y w))
    (horth : ∀ i j, G x (unitVector i) (unitVector j) = if i = j then 1 else 0)
    (L : Tensor n →L[ℝ] ℝ)
    (hmax : ∀ y ∈ U, ∀ F : Fin n → Vec n,
      (∀ i j, G y (F i) (F j) = if i = j then 1 else 0) → L (pull (R y) F) ≤ L (R x)) :
    L (∑ a, (nablaIn (b a) (A a) (nablaIn (b a) (A a) R) x -
      ∑ q, A a x (unitVector a) q • nablaIn (b q) (A q) R x)) ≤ 0 := by
  have hd (a : Fin n) := supporting_parallel_derivatives hU hx (b a) G hG (A a) (hA a)
    R hR (hmet a) horth L hmax
  rw [map_sum]
  apply sum_nonpos
  intro a _
  simp only [map_sub, map_sum, map_smul, (hd _).1, smul_zero, sum_const_zero, sub_zero]
  exact (hd a).2

end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
