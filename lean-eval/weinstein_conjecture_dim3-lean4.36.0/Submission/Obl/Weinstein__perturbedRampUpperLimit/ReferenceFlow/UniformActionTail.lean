-- Adapted from this LOT tree, o058/x0145 at a1a6253, UniformActionTail.lean.
-- Adapted from this LOT tree, o008/x0024 at 4f740b0, UniformActionTail.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.PolarizedTail
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.WindowTails

/-! # Uniform control of high Hessian frequencies along complete trajectories -/

noncomputable section

namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.UniformActionTail

open Submission.Obl.Weinstein__hessianSpectralWindows
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Galerkin
open FlowCoordinates WindowTails Set Metric Filter UniformSpace Topology Real
open scoped RealInnerProductSpace

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {A : V →ₗ[ℝ] V}
  (b : DiscreteSpectral.Resolution A) (F : Completion V ≃ₗᵢ[ℝ] Y)

private theorem short_time (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧ 4*C*h^(1/4:ℝ) < ε := by
  let d (n : ℕ) := 1/((n:ℝ)+1)
  have hz : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hl : Tendsto (fun n => 4*C*(d n)^(1/4:ℝ)) atTop (𝓝 0) := by
    simpa using (hz.rpow_const_nhds_zero (by norm_num : (0:ℝ) < 1/4)).const_mul (4*C)
  obtain ⟨n,hn⟩ := (hl.eventually_lt_const he).exists
  refine ⟨d n,by dsimp [d]; positivity,?_,hn⟩
  dsimp [d]
  apply (div_le_one (by positivity)).mpr
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem damped_atTop {h : ℝ} (hh : 0 < h) (D : ℝ) :
    Tendsto (fun n : ℕ => exp (-(n:ℝ)*h)*D) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)*h) atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const hh
  simpa only [Function.comp_def,neg_mul,zero_mul] using (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)).mul_const D

/-- An entire family in a fixed graph ball with compact, uniformly
quarter-Hölder forcing has arbitrarily small action outside a common
finite window. -/
theorem uniform_tail (hA : A.IsSymmetric) {cut : ℕ → ℕ} (x : ℕ → ℝ → GraphHilbert.Space A) (f : ℕ → ℝ → Y)
    (modes : ∀ n t, x n t ∈ Galerkin.modes b (cut n)) (hf : ∀ n, Continuous (f n))
    {R M C : ℝ} (bound : ∀ n t, ‖F (GraphHilbert.action A (x n t))‖ ≤ R) (fbd : ∀ n t, ‖f n t‖ ≤ M)
    (timebound : ∀ n s t, |s-t| ≤ 1 → ‖f n s-f n t‖ ≤ C*|s-t|^(1/4:ℝ))
    {K : Set Y} (hK : IsCompact K) (inK : ∀ n t, f n t ∈ K)
    (flow : ∀ n t, HasDerivAt (fun s => F (GraphHilbert.inclusion A (x n s)))
      (-(Galerkin.projection b F (cut n) (F (GraphHilbert.action A (x n t))+f n t))) t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n t, ‖F (GraphHilbert.action A (x n t)) -
      Galerkin.projection b F N (F (GraphHilbert.action A (x n t)))‖ ≤ ε := by
  have hsmall : 0 < ε/6 := by positivity
  obtain ⟨h,hh,hh1,hshort⟩ := short_time C hsmall
  obtain ⟨N,hN,qtail⟩ := (((damped_atTop hh (R+M)).eventually_lt_const hsmall).and
    (Metric.tendstoUniformlyOn_iff.mp (compact_tail b F hK) (ε/6) hsmall)).exists
  refine ⟨N,fun n t => ?_⟩
  let p := positive b N (cut n)
  let m := negative b N (cut n)
  let y := F (GraphHilbert.action A (x n t))
  have almost (S : Finset b.Index) (sub : S ⊆ Galerkin.indices b (cut n)) (σ : ℝ)
      (hsign : |σ| = 1) (freq : ∀ i ∈ S, (N:ℝ) ≤ σ*b.value i)
      (out : ∀ i ∈ S, i ∉ Galerkin.indices b N) :
      ‖coordinates b F S y‖ ≤ ε/2 := by
    have ht := PolarizedTail.block_bound b F hA (x n) (f n) (hf n) (bound n) (fbd n)
      (timebound n) (flow n) S sub hsign (Nat.cast_nonneg N) freq hh hh1 t
    have hcoords := coordinates_tail b F S out (f n t)
    have herr : ‖f n t-Galerkin.projection b F N (f n t)‖ < ε/6 := by
      simpa only [id_eq,dist_eq_norm] using qtail _ (inK n t)
    dsimp only [y]
    linarith
  have hp : ‖coordinates b F p y‖ ≤ ε/2 := by
    apply almost p (Finset.filter_subset ..) 1 (by norm_num)
    · intro i hi
      simpa only [one_mul] using (Finset.mem_filter.mp hi).2.le
    · intro i hi hw
      exact (not_lt_of_ge (abs_le.mp ((Galerkin.mem_indices ..).mp hw)).2) (Finset.mem_filter.mp hi).2
  have hm : ‖coordinates b F m y‖ ≤ ε/2 := by
    apply almost m (Finset.filter_subset ..) (-1) (by norm_num)
    · intro i hi
      have h' : b.value i < -(N:ℝ) := (Finset.mem_filter.mp hi).2
      linarith
    · intro i hi hw
      exact (not_lt_of_ge (abs_le.mp ((Galerkin.mem_indices ..).mp hw)).1) (Finset.mem_filter.mp hi).2
  have hmodes := Galerkin.action_mem_target b F (cut n) (modes n t)
  apply le_of_sq_le_sq _ hε.le
  rw [tail_split b F N hmodes]
  change ‖coordinates b F p y‖^2 + ‖coordinates b F m y‖^2 ≤ ε^2
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hp 2,pow_le_pow_left₀ (norm_nonneg _) hm 2,sq_nonneg ε]

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.UniformActionTail
