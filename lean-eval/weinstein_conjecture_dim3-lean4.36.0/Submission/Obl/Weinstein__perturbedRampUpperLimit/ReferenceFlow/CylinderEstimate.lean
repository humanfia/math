-- Adapted from this LOT tree, o058/x0145 at cd5bc64, CylinderEstimate.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.PolarizedTail
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.WindowTails

/-! # A uniform interior estimate on entire finite spectral trajectories -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate

open Submission.Obl.Weinstein__hessianSpectralWindows
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Galerkin
open FlowCoordinates WindowTails Set Filter Real UniformSpace
open scoped Topology RealInnerProductSpace

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {A : V →ₗ[ℝ] V}
  (b : DiscreteSpectral.Resolution A) (F : Completion V ≃ₗᵢ[ℝ] Y)

/-- Control the graph norm of an entire finite-window solution from its
physical norm and forcing. The coefficient of the forcing's time Hölder
seminorm can be made arbitrarily small, uniformly in the spectral cutoff. -/
theorem graph_estimate (hA : A.IsSymmetric) {ε : ℝ} (hε : 0 < ε) :
    ∃ D ≥ (1:ℝ), ∀ {n : ℕ} (x : ℝ → GraphHilbert.Space A) (f : ℝ → Y) {U M H : ℝ},
      (∀ t, x t ∈ Galerkin.modes b n) → (∀ t, ‖F (GraphHilbert.inclusion A (x t))‖ ≤ U) →
      Continuous f → (∀ t, ‖f t‖ ≤ M) → 0 ≤ H →
      (∀ s t, |s-t| ≤ 1 → ‖f s-f t‖ ≤ H*|s-t|^(1/4:ℝ)) →
      (∀ t, HasDerivAt (fun s => F (GraphHilbert.inclusion A (x s)))
        (-(Galerkin.projection b F n (F (GraphHilbert.action A (x t)) + f t))) t) →
      ∀ t, ‖x t‖ ≤ D*U + 5*M + ε*H := by
  let h := min 1 ((ε/16)^4)
  have hh : 0 < h := lt_min zero_lt_one (by positivity)
  have hh1 : h ≤ 1 := min_le_left .. 
  have small : h^(1/4:ℝ) ≤ ε/16 := by
    calc
      _ ≤ ((ε/16)^4)^(1/4:ℝ) := Real.rpow_le_rpow hh.le (min_le_right ..) (by norm_num)
      _ = _ := by simpa only [Nat.cast_ofNat,one_div] using Real.pow_rpow_inv_natCast (by positivity : 0 ≤ ε/16) (by decide : 4 ≠ 0)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)*h) atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const hh
  have damp : Tendsto (fun n : ℕ => exp (-(n:ℝ)*h)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul] using tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
  obtain ⟨N,hN⟩ := (damp.eventually_lt_const (by norm_num : (0:ℝ) < 1/4)).exists
  refine ⟨1+2*(N:ℝ),by linarith [Nat.cast_nonneg (α := ℝ) N],?_⟩
  intro n x f U M H modes xu hf fm hH mod flow
  let y (t : ℝ) := F (GraphHilbert.action A (x t))
  have M0 : 0 ≤ M := (norm_nonneg _).trans (fm 0)
  have yb : ∀ t, ‖y t‖ ≤ (n:ℝ)*U := by
    intro t
    have hn := Galerkin.action_mem_target b F n (modes t)
    have q := low_action b F hA n (x t)
    rw [show Galerkin.projection b F n (y t) = y t from (Galerkin.target b F n).starProjection_eq_self_iff.mpr hn] at q
    exact q.trans (mul_le_mul_of_nonneg_left (xu t) (Nat.cast_nonneg _))
  let R := ⨆ t, ‖y t‖
  have yr (t : ℝ) : ‖y t‖ ≤ R := le_ciSup ⟨(n:ℝ)*U,fun _ ⟨t,eq⟩ => eq ▸ yb t⟩ t
  have R0 : 0 ≤ R := (norm_nonneg _).trans (yr 0)
  let C := (R+M)/4 + 4*H*(ε/16) + M
  have C0 : 0 ≤ C := by dsimp [C]; positivity
  have part (t : ℝ) (S : Finset b.Index) (sub : S ⊆ Galerkin.indices b n)
      {σ : ℝ} (sign : |σ|=1) (freq : ∀ i ∈ S, (N:ℝ) ≤ σ*b.value i) : ‖coordinates b F S (y t)‖ ≤ C := by
    have est := PolarizedTail.block_bound b F hA x f hf yr fm mod flow S sub sign (Nat.cast_nonneg N) freq hh hh1 t
    exact est.trans (add_le_add (add_le_add
      ((mul_le_mul_of_nonneg_right hN.le (add_nonneg R0 M0)).trans_eq (by ring))
      (mul_le_mul_of_nonneg_left small (by positivity))) ((coordinates_bound b F S _).trans (fm t)))
  have all (t : ℝ) : ‖y t‖ ≤ (N:ℝ)*U + 2*C := by
    have hp := part t (positive b N n) (Finset.filter_subset ..) (σ := 1) (by norm_num)
      (fun i hi => by simpa only [one_mul] using (Finset.mem_filter.mp hi).2.le)
    have hm := part t (negative b N n) (Finset.filter_subset ..) (σ := -1) (by norm_num)
      (fun i hi => by have h' : b.value i < -(N:ℝ) := (Finset.mem_filter.mp hi).2; linarith)
    have high : ‖y t - Galerkin.projection b F N (y t)‖ ≤ 2*C := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [tail_split b F N (Galerkin.action_mem_target b F n (modes t))]
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hp 2,pow_le_pow_left₀ (norm_nonneg _) hm 2,sq_nonneg C]
    have low := (low_action b F hA N (x t)).trans (mul_le_mul_of_nonneg_left (xu t) (Nat.cast_nonneg _))
    calc
      _ ≤ ‖y t-Galerkin.projection b F N (y t)‖ + ‖Galerkin.projection b F N (y t)‖ := (norm_le_insert' ..).trans_eq (add_comm ..)
      _ ≤ _ := (add_le_add high low).trans_eq (add_comm ..)
  have hb : R ≤ (N:ℝ)*U + 2*C := ciSup_le all
  intro t
  have hn : ‖x t‖ ≤ ‖F (GraphHilbert.inclusion A (x t))‖ + ‖y t‖ := by
    simp only [y,F.norm_map]
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [GraphHilbert.completed_norm_sq A (x t),
      mul_nonneg (norm_nonneg (GraphHilbert.inclusion A (x t))) (norm_nonneg (GraphHilbert.action A (x t)))]
  dsimp only [C] at hb
  linarith only [hn,yr t,hb,xu t]

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate
