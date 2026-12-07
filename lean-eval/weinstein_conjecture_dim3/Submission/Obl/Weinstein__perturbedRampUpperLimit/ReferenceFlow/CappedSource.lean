-- Adapted from this LOT tree, o058/x0146 at fb4a70a, CappedSource.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.PhysicalSource
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Strong physical continuity of the monopole source with a bounded spinor -/

noncomputable section

namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CappedSource

open Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open MeasureTheory Filter Set
open scoped Topology NNReal

set_option maxHeartbeats 1000000

variable {M : Type*} [MeasurableSpace M] (μ : Measure M) (S : ℝ≥0)

/-- The closed set of physical fields satisfying the essential spinor bound. -/
def cap : Set (Lp Fiber 2 μ) := {u | ∀ᵐ x ∂μ, ‖(fiberEquiv.symm (u x)).2.1‖ ≤ S}

theorem closed_cap : IsClosed (cap μ S) := by
  apply IsSeqClosed.isClosed
  intro f u hf h
  obtain ⟨φ,hφ,lim⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  have app : ∀ᵐ x ∂μ, ∀ n, ‖(fiberEquiv.symm (f n x)).2.1‖ ≤ S := ae_all_iff.mpr hf
  filter_upwards [lim,app] with x hx hb
  have hrow : Continuous (fun v : Fiber => ‖(fiberEquiv.symm v).2.1‖) := fiberEquiv.symm.continuous.snd.fst.norm
  exact le_of_tendsto ((hrow.tendsto (u x)).comp hx)
    (.of_forall fun n => hb (φ n))

private def raw (v w : Fiber) := quadraticFiber (fiberEquiv.symm v) (fiberEquiv.symm w)

private theorem continuous_raw : Continuous (fun p : Fiber × Fiber => raw p.1 p.2) :=
  (quadraticFiber.continuous.comp (fiberEquiv.symm.continuous.comp continuous_fst)).clm_apply
    (fiberEquiv.symm.continuous.comp continuous_snd)

private theorem bound_raw (v w : Fiber) :
    ‖raw v w‖ ≤ ‖quadraticFiber‖ * ‖(fiberEquiv.symm v).2.1‖ * ‖w‖ := by
  simpa [raw] using PhysicalSource.quadratic_fiber_bound (fiberEquiv.symm v) (fiberEquiv.symm w)

private theorem ae_bound (u : cap μ S) (v : Lp Fiber 2 μ) :
    ∀ᵐ x ∂μ, ‖raw (u.val x) (v x)‖ ≤ (‖quadraticFiber‖ * S) * ‖v x‖ := by
  filter_upwards [u.property] with x hx
  exact (bound_raw _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hx (norm_nonneg quadraticFiber)) (norm_nonneg _))

private theorem mem_pair (u : cap μ S) (v : Lp Fiber 2 μ) :
    MemLp (fun x => raw (u.val x) (v x)) 2 μ := by
    have meas : AEStronglyMeasurable (fun x => raw (u.val x) (v x)) μ :=
      continuous_raw.comp_aestronglyMeasurable (f := fun x => (u.val x,v x))
        ((Lp.aestronglyMeasurable u.val).prodMk (Lp.aestronglyMeasurable v))
    have maj : MemLp (fun x => (‖quadraticFiber‖ * (S:ℝ))*‖v x‖) 2 μ :=
      (Lp.memLp v).norm.const_mul _
    exact maj.mono' meas (ae_bound μ S u v)

/-- The bilinear source evaluated with a bounded spinor in the first argument. -/
def pair (u : cap μ S) (v : Lp Fiber 2 μ) : Lp Fiber 2 μ :=
  (mem_pair μ S u v).toLp _

theorem pair_ae (u : cap μ S) (v : Lp Fiber 2 μ) :
    (fun x => pair μ S u v x) =ᵐ[μ] fun x => quadraticFiber
      (fiberEquiv.symm (u.val x)) (fiberEquiv.symm (v x)) :=
  (mem_pair μ S u v).coeFn_toLp

theorem norm_pair (u : cap μ S) (v : Lp Fiber 2 μ) :
    ‖pair μ S u v‖ ≤ (‖quadraticFiber‖ * S) * ‖v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [pair_ae μ S u v,ae_bound μ S u v] with x hx hb
  simpa only [hx] using! hb

theorem pair_sub (u : cap μ S) (v w : Lp Fiber 2 μ) :
    pair μ S u (v-w) = pair μ S u v - pair μ S u w := by
  apply Lp.ext
  filter_upwards [pair_ae μ S u (v-w),Lp.coeFn_sub v w,
    Lp.coeFn_sub (pair μ S u v) (pair μ S u w),pair_ae μ S u v,pair_ae μ S u w]
    with x hl hd hr hv hw
  simp only [hl,hr,Pi.sub_apply,hd,hv,hw,map_sub]

private theorem norm_sq_integral (v : Lp Fiber 2 μ) :
    ‖v‖^2 = ∫ x, ‖v x‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

/-- For a fixed second factor, strong convergence of the first factor follows from
dominated convergence against the squared norm of the fixed section. -/
theorem continuous_first (v : Lp Fiber 2 μ) : Continuous (fun u : cap μ S => pair μ S u v) := by
  apply continuous_iff_seqContinuous.mpr
  intro z u hz
  apply tendsto_of_subseq_tendsto
  intro φ hφ
  have h : Tendsto (fun n => (z (φ n)).val) atTop (𝓝 u.val) :=
    continuous_subtype_val.continuousAt.tendsto.comp (hz.comp hφ)
  obtain ⟨ψ,hψ,hae⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  refine ⟨ψ,?_⟩
  let w (n : ℕ) := z (φ (ψ n))
  let d (n : ℕ) := pair μ S (w n) v - pair μ S u v
  have rep (n : ℕ) : (fun x => d n x) =ᵐ[μ]
      fun x => raw ((w n).val x) (v x) - raw (u.val x) (v x) := by
    filter_upwards [Lp.coeFn_sub (pair μ S (w n) v) (pair μ S u v),
      pair_ae μ S (w n) v,pair_ae μ S u v] with x hx hy hz
    simp only [d,hx,Pi.sub_apply,hy,hz,raw]
  let c := 2 * (‖quadraticFiber‖*(S:ℝ))
  have dom (n : ℕ) : ∀ᵐ x ∂μ, ‖‖d n x‖^2‖ ≤ c^2*‖v x‖^2 := by
    filter_upwards [rep n, ae_bound μ S (w n) v,ae_bound μ S u v] with x he h₁ h₂
    have hd : ‖d n x‖ ≤ c*‖v x‖ := by
      rw [he]
      exact (norm_sub_le ..).trans (by dsimp [c]; linarith only [h₁,h₂])
    rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hd 2
  have point : ∀ᵐ x ∂μ, Tendsto (fun n => ‖d n x‖^2) atTop (𝓝 0) := by
    filter_upwards [hae,ae_all_iff.mpr rep] with x hx he
    have hp : Tendsto (fun n => ((w n).val x,v x)) atTop (𝓝 (u.val x,v x)) := hx.prodMk_nhds tendsto_const_nhds
    have rawlim := (continuous_raw.tendsto (u.val x,v x)).comp hp
    change Tendsto (fun n => raw ((w n).val x) (v x)) atTop (𝓝 (raw (u.val x) (v x))) at rawlim
    have lim := ((rawlim.sub_const (raw (u.val x) (v x))).norm).pow 2
    simpa only [he,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] using! lim
  have intv : Integrable (fun x => ‖v x‖^2) μ := (Lp.memLp v).integrable_norm_pow (p := 2) (by decide)
  have integ := tendsto_integral_of_dominated_convergence (fun x => c^2*‖v x‖^2)
    (fun n => ((Lp.aestronglyMeasurable (d n)).norm.pow 2)) (intv.const_mul _) dom point
  have sq : Tendsto (fun n => ‖d n‖^2) atTop (𝓝 0) := by
    simpa only [norm_sq_integral,integral_zero] using! integ
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using!
    (Real.continuous_sqrt.tendsto 0).comp sq

/-- The physical quadratic source is a continuous L² function on every fixed spinor cap. -/
theorem continuous_pair : Continuous (fun p : cap μ S × Lp Fiber 2 μ => pair μ S p.1 p.2) := by
  apply continuous_iff_seqContinuous.mpr
  intro z p hz
  have small : Tendsto (fun n => pair μ S (z n).1 ((z n).2-p.2)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => norm_pair μ S _ _)
    have h := (((continuous_snd.tendsto p).comp hz).sub_const p.2).norm.const_mul (‖quadraticFiber‖*(S:ℝ))
    simpa only [sub_self,norm_zero,mul_zero] using! h
  have fixed := ((continuous_first μ S p.2).tendsto p.1).comp ((continuous_fst.tendsto p).comp hz)
  have eq (n : ℕ) : pair μ S (z n).1 (z n).2 =
      pair μ S (z n).1 ((z n).2-p.2) + pair μ S (z n).1 p.2 := by rw [pair_sub,sub_add_cancel]
  simpa only [Function.comp_def,←eq,zero_add] using! small.add fixed

theorem continuous_quadratic : Continuous (fun u : cap μ S => pair μ S u u.val) := by
  have h : Continuous (fun u : cap μ S => (u,u.val)) := continuous_id.prodMk continuous_subtype_val
  have lim := (continuous_pair μ S).comp h
  exact lim

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CappedSource
