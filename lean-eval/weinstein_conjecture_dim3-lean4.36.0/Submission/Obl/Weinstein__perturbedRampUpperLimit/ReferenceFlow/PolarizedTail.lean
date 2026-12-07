-- Adapted from this LOT tree, o058/x0145 at 045cb13, PolarizedTail.lean.
-- Adapted from this LOT tree, o008/x0024 at 4f740b0, PolarizedTail.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.FlowPropagation
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.FlowCoordinates

/-! # High spectral coordinates of entire Galerkin trajectories -/

noncomputable section

namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.PolarizedTail

open Submission.Obl.Weinstein__hessianSpectralWindows
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Galerkin
open FlowCoordinates FlowPropagation Real Set Filter Metric UniformSpace Topology
open scoped RealInnerProductSpace

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {A : V →ₗ[ℝ] V}
  (b : DiscreteSpectral.Resolution A) (F : Completion V ≃ₗᵢ[ℝ] Y)

/-- The action on any finite block of one sign is bounded by its forcing
there, an exponentially damped graph bound, and the short-time error. -/
theorem block_bound (hA : A.IsSymmetric) {n : ℕ} (x : ℝ → GraphHilbert.Space A) (f : ℝ → Y)
    (hf : Continuous f) {R M C : ℝ} (bound : ∀ t, ‖F (GraphHilbert.action A (x t))‖ ≤ R)
    (fbd : ∀ t, ‖f t‖ ≤ M) (timebound : ∀ s t, |s-t| ≤ 1 → ‖f s-f t‖ ≤ C*|s-t|^(1/4:ℝ))
    (flow : ∀ t, HasDerivAt (fun s => F (GraphHilbert.inclusion A (x s)))
      (-(Galerkin.projection b F n (F (GraphHilbert.action A (x t))+f t))) t)
    (S : Finset b.Index) (hS : S ⊆ Galerkin.indices b n) {σ N h : ℝ} (hsign : |σ| = 1)
    (hN : 0 ≤ N) (freq : ∀ i ∈ S, N ≤ σ*b.value i) (hh : 0 < h) (hh1 : h ≤ 1) (t : ℝ) :
    ‖coordinates b F S (F (GraphHilbert.action A (x t)))‖ ≤
      exp (-N*h)*(R+M) + 4*C*h^(1/4:ℝ) + ‖coordinates b F S (f t)‖ := by
  let J s := F (GraphHilbert.inclusion A (x s))
  let T s := F (GraphHilbert.action A (x s))
  let τ (s : ℝ) : ℝ := t + σ*(s-h)
  let Z := coordinates b F S
  let ev (i : S) := σ*b.value i
  let u s := Z (J (τ s))
  let H s := σ • Z (f (τ s))
  have ht : τ h = t := by simp [τ]
  have hτ (s : ℝ) : HasDerivAt τ σ s := by
    simpa only [τ,id_eq,mul_one] using (((hasDerivAt_id s).sub_const h).const_mul σ).const_add t
  have hτc : Continuous τ := continuous_iff_continuousAt.mpr fun s => (hτ s).continuousAt
  have hH : Continuous H := by
    dsimp only [H]
    exact (continuous_const (y := σ)).smul (Z.continuous.comp (hf.comp hτc))
  have de (i : S) (s : ℝ) : HasDerivAt (fun v => u v i) (-(ev i*u s i)-H s i) s := by
    let ℓ := innerSL ℝ (F (b.basis i))
    have d := (ℓ.hasFDerivAt.comp_hasDerivAt (τ s) (flow (τ s))).comp s (hτ s)
    change HasDerivAt (fun v => ℓ (J (τ v))) _ _
    apply d.congr_deriv
    change ℓ (- (Galerkin.projection b F n (T (τ s)+f (τ s)))) * σ =
      -(ev i*inner ℝ (F (b.basis i)) (J (τ s))) - σ*inner ℝ (F (b.basis i)) (f (τ s))
    rw [map_neg]
    change -(inner ℝ (F (b.basis i)) (Galerkin.projection b F n (T (τ s)+f (τ s))))*σ = _
    rw [coordinate_projected b F (hS i.2),inner_add_right,action_coordinate b F hA]
    dsimp only [ev,J]
    ring
  have htime (s : ℝ) (hs : s ∈ Icc 0 h) : ‖H h-H s‖ ≤ C*(h-s)^(1/4:ℝ) := by
    have habs : |t-τ s| = h-s := by
      rw [show t-τ s = σ*(h-s) by dsimp [τ]; ring,abs_mul,hsign,one_mul,abs_of_nonneg (sub_nonneg.mpr hs.2)]
    have ds : |t-τ s| ≤ 1 := by rw [habs]; linarith only [hs.1,hh1]
    have step := timebound t (τ s) ds
    rw [habs] at step
    change ‖σ • Z (f (τ h))-σ • Z (f (τ s))‖ ≤ _
    rw [ht,← smul_sub,← Z.map_sub,norm_smul,Real.norm_eq_abs,hsign,one_mul]
    exact (coordinates_bound b F S _).trans step
  have diag (s : ℝ) : diagonal ev (u s) = σ • Z (T (τ s)) := by
    ext i
    change (σ * b.value i) * inner ℝ (F (b.basis i)) (J (τ s)) =
      σ * inner ℝ (F (b.basis i)) (F (GraphHilbert.action A (x (τ s))))
    rw [action_coordinate b F hA]
    ring
  have stable := stable_estimate ev hN (fun i => freq i i.2) hh u H hH de htime
  rw [diag,diag] at stable
  change ‖σ • Z (T (τ h))+σ • Z (f (τ h))‖ ≤
      exp (-N*h)*‖σ • Z (T (τ 0))+σ • Z (f (τ h))‖ + _ at stable
  simp only [ht,← smul_add,norm_smul,Real.norm_eq_abs,hsign,one_mul] at stable
  have start : ‖Z (T (τ 0))+Z (f t)‖ ≤ R+M := (norm_add_le _ _).trans
    (add_le_add ((coordinates_bound b F S _).trans (bound _)) ((coordinates_bound b F S _).trans (fbd t)))
  have endbd := stable.trans (add_le_add_left (mul_le_mul_of_nonneg_left start (exp_pos _).le) _)
  have split : Z (T t) = (Z (T t)+Z (f t))-Z (f t) := by abel
  calc
    ‖Z (T t)‖ ≤ ‖Z (T t)+Z (f t)‖+‖Z (f t)‖ := (congrArg norm split).le.trans (norm_sub_le _ _)
    _ ≤ _ := add_le_add_left endbd _

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.PolarizedTail
