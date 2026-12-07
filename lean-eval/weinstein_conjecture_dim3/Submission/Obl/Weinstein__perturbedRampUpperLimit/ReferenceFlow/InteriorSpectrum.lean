-- Adapted from this LOT tree, o058/x0145 at 24ef1c8, InteriorSpectrum.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.FlowPropagation
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.FlowCoordinates

/-! # Interior action estimates for a polarized graph equation -/

noncomputable section

namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.InteriorSpectrum

open Submission.Obl.Weinstein__hessianSpectralWindows
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Galerkin
open FlowCoordinates FlowPropagation Real Set Filter Metric UniformSpace Topology
open scoped RealInnerProductSpace

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {A : V →ₗ[ℝ] V}
  (b : DiscreteSpectral.Resolution A) (F : Completion V ≃ₗᵢ[ℝ] Y)

/-- A sign block at the center of a time slab is controlled by the
physical field on the slab and the local modulus of its forcing. -/
theorem block_from_field (hA : A.IsSymmetric) (x : ℝ → GraphHilbert.Space A) (f : ℝ → Y)
    (hf : Continuous f)
    (flow : ∀ t, HasDerivAt (fun s => F (GraphHilbert.inclusion A (x s)))
      (-(F (GraphHilbert.action A (x t))+f t)) t)
    (S : Finset b.Index) {σ h α t U M C : ℝ} (hsign : |σ| = 1)
    (freq : ∀ i ∈ S, 0 ≤ σ*b.value i) (hh : 0 < h) (ha : 0 < α)
    (field : ∀ s, |s-t| ≤ h → ‖F (GraphHilbert.inclusion A (x s))‖ ≤ U)
    (force : ‖f t‖ ≤ M)
    (timebound : ∀ s, |t-s| ≤ h → ‖f t-f s‖ ≤ C*|t-s|^α) :
    ‖coordinates b F S (F (GraphHilbert.action A (x t)))‖ ≤
      h⁻¹*U + 2*M + C*(h^α/α) := by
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
    change ℓ (-(T (τ s)+f (τ s))) * σ =
      -(ev i*inner ℝ (F (b.basis i)) (J (τ s))) - σ*inner ℝ (F (b.basis i)) (f (τ s))
    rw [map_neg]
    change -(inner ℝ (F (b.basis i)) (T (τ s)+f (τ s)))*σ = _
    rw [inner_add_right,action_coordinate b F hA]
    dsimp only [ev,J]
    ring
  have htime (s : ℝ) (hs : s ∈ Icc 0 h) : ‖H h-H s‖ ≤ C*(h-s)^α := by
    have habs : |t-τ s| = h-s := by
      rw [show t-τ s = σ*(h-s) by dsimp [τ]; ring,abs_mul,hsign,one_mul,abs_of_nonneg (sub_nonneg.mpr hs.2)]
    have ds : |t-τ s| ≤ h := by rw [habs]; linarith only [hs.1]
    have step := timebound (τ s) ds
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
  have stable := stable_from_field ev (fun i => freq i i.2) hh ha u H hH de htime
  rw [diag] at stable
  change ‖σ • Z (T (τ h))‖ ≤ h⁻¹*‖Z (J (τ 0))‖+2*‖σ • Z (f (τ h))‖+_ at stable
  simp only [ht,norm_smul,Real.norm_eq_abs,hsign,one_mul] at stable
  have atStart : |τ 0-t| ≤ h := by
    simp only [τ,zero_sub,add_sub_cancel_left,abs_mul,hsign,abs_neg,one_mul,abs_of_pos hh]
    exact le_rfl
  have start := (coordinates_bound b F S _).trans (field _ atStart)
  have last := (coordinates_bound b F S _).trans force
  exact stable.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left start (inv_nonneg.mpr hh.le))
    (mul_le_mul_of_nonneg_left last (by norm_num))) le_rfl)

/-- A common bound for the coordinates of every finite block of one sign
controls the full Hilbert norm by Parseval. -/
theorem norm_of_signed_blocks (y : Y) {D : ℝ} (hD : 0 ≤ D)
    (blocks : ∀ (S : Finset b.Index) (σ : ℝ), |σ| = 1 →
      (∀ i ∈ S, 0 ≤ σ*b.value i) → ‖coordinates b F S y‖ ≤ D) : ‖y‖ ≤ 2*D := by
  classical
  let w := F.symm y
  have hs := b.basis.hasSum_inner_mul_inner w w
  rw [real_inner_self_eq_norm_sq] at hs
  have hcoord (i : b.Index) : inner ℝ (F (b.basis i)) y = inner ℝ (b.basis i) w := by
    rw [← F.apply_symm_apply y,F.inner_map_map]
  have hp : HasSum (fun i => (inner ℝ (F (b.basis i)) y)^2) (‖y‖^2) := by
    simpa only [hcoord,sq,real_inner_comm w _,w,F.symm.norm_map] using hs
  apply le_of_sq_le_sq _ (by positivity : 0 ≤ 2*D)
  apply le_of_tendsto hp
  apply Eventually.of_forall
  intro S
  let p := S.filter (fun i => 0 ≤ b.value i)
  let m := S.filter (fun i => ¬0 ≤ b.value i)
  have hpos := blocks p 1 (by norm_num) (fun i hi => by simpa only [one_mul] using (Finset.mem_filter.mp hi).2)
  have hneg := blocks m (-1) (by norm_num) (fun i hi => by
    have v : ¬0 ≤ b.value i := (Finset.mem_filter.mp hi).2
    linarith)
  have hj : (∑ i ∈ p, (inner ℝ (F (b.basis i)) y)^2) + (∑ i ∈ m, (inner ℝ (F (b.basis i)) y)^2) =
      ∑ i ∈ S, (inner ℝ (F (b.basis i)) y)^2 := Finset.sum_filter_add_sum_filter_not .. 
  rw [← coordinates_norm_sq,← coordinates_norm_sq] at hj
  nlinarith only [hj,pow_le_pow_left₀ (norm_nonneg _) hpos 2,pow_le_pow_left₀ (norm_nonneg _) hneg 2,sq_nonneg D]

include b in
theorem action_from_field (hA : A.IsSymmetric) (x : ℝ → GraphHilbert.Space A) (f : ℝ → Y)
    (hf : Continuous f)
    (flow : ∀ t, HasDerivAt (fun s => F (GraphHilbert.inclusion A (x s)))
      (-(F (GraphHilbert.action A (x t))+f t)) t)
    {h α t M C : ℝ} (hh : 0 < h) (ha : 0 < α) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (field : ∀ s, |s-t| ≤ h → ‖F (GraphHilbert.inclusion A (x s))‖ ≤ M)
    (force : ‖f t‖ ≤ M) (timebound : ∀ s, |t-s| ≤ h → ‖f t-f s‖ ≤ C*|t-s|^α) :
    ‖F (GraphHilbert.action A (x t))‖ ≤ 2*(h⁻¹*M+2*M+C*(h^α/α)) :=
  norm_of_signed_blocks b F _ (by positivity) (fun S _ hσ hS =>
    block_from_field b F hA x f hf flow S hσ hS hh ha field force timebound)

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.InteriorSpectrum
