-- Adapted from this LOT tree, o058/x0145 at 045cb13, WindowTails.lean.
-- Adapted from this LOT tree, o008/x0024 at 4f740b0, WindowTails.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.FlowCoordinates

/-! # The graph norm of finite spectral sections split at a fixed cutoff -/

noncomputable section

namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.WindowTails

open Submission.Obl.Weinstein__hessianSpectralWindows FlowCoordinates
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Galerkin
open Set Metric Filter UniformSpace Topology
open scoped RealInnerProductSpace

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {A : V →ₗ[ℝ] V}
  (b : DiscreteSpectral.Resolution A) (F : Completion V ≃ₗᵢ[ℝ] Y)

theorem norm_sq_of_support (S : Finset b.Index) (y : Y)
    (hout : ∀ i ∉ S, inner ℝ (F (b.basis i)) y = 0) :
    ‖y‖^2 = ∑ i ∈ S, (inner ℝ (F (b.basis i)) y)^2 := by
  let w := F.symm y
  have hs := b.basis.hasSum_inner_mul_inner w w
  rw [real_inner_self_eq_norm_sq] at hs
  have hcoord (i : b.Index) : inner ℝ (F (b.basis i)) y = inner ℝ (b.basis i) w := by
    rw [← F.apply_symm_apply y,F.inner_map_map]
  have h : HasSum (fun i => (inner ℝ (F (b.basis i)) y)^2) (‖y‖^2) := by
    simpa only [hcoord,sq,real_inner_comm w _,w,F.symm.norm_map] using hs
  rw [← h.tsum_eq,tsum_eq_sum (s := S)]
  intro i hi
  simp [hout i hi]

def positive (N n : ℕ) : Finset b.Index := (Galerkin.indices b n).filter (fun i => (N:ℝ) < b.value i)
def negative (N n : ℕ) : Finset b.Index := (Galerkin.indices b n).filter (fun i => b.value i < -(N:ℝ))

/-- The part above the cutoff is the orthogonal sum of its two high
polarizations on each finite spectral trial space. -/
theorem tail_split {n : ℕ} (N : ℕ) {y : Y} (hy : y ∈ Galerkin.target b F n) :
    ‖y - Galerkin.projection b F N y‖^2 =
      ‖coordinates b F (positive b N n) y‖^2 + ‖coordinates b F (negative b N n) y‖^2 := by
  classical
  let p := positive b N n
  let m := negative b N n
  let P := Galerkin.projection b F N
  have hm : P y ∈ Galerkin.target b F N := (Galerkin.target b F N).starProjection_apply_mem _
  have freq (i : b.Index) (hi : i ∈ p ∪ m) : i ∉ Galerkin.indices b N := by
    intro hw
    have hw' := abs_le.mp ((Galerkin.mem_indices ..).mp hw)
    rcases Finset.mem_union.mp hi with hp | hn
    · exact (not_lt_of_ge hw'.2) (Finset.mem_filter.mp hp).2
    · exact (not_lt_of_ge hw'.1) (Finset.mem_filter.mp hn).2
  have dis : Disjoint p m := Finset.disjoint_left.mpr fun i hi hj => by
    have hp : (N:ℝ) < b.value i := (Finset.mem_filter.mp hi).2
    have hn : b.value i < -(N:ℝ) := (Finset.mem_filter.mp hj).2
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have outside (i : b.Index) (hi : i ∉ p ∪ m) : inner ℝ (F (b.basis i)) (y-P y) = 0 := by
    rw [inner_sub_right]
    by_cases hlo : i ∈ Galerkin.indices b N
    · rw [show inner ℝ (F (b.basis i)) (P y) = _ from coordinate_projected b F hlo y,sub_self]
    have hn : i ∉ Galerkin.indices b n := by
      intro hin
      have he : ¬ (-(N:ℝ) ≤ b.value i ∧ b.value i ≤ N) := by
        simpa only [Galerkin.mem_indices,abs_le] using hlo
      apply hi
      by_cases h : b.value i ≤ N
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hin,lt_of_not_ge (fun z => he ⟨z,h⟩)⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hin,lt_of_not_ge h⟩)
    rw [coordinate_outside b F hn hy,coordinate_outside b F hlo hm,sub_zero]
  rw [norm_sq_of_support b F (p ∪ m) _ outside,coordinates_norm_sq,coordinates_norm_sq,
    ← Finset.sum_union dis]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_sub_right,show inner ℝ (F (b.basis i)) (Galerkin.projection b F N y) = 0 from
    coordinate_outside b F (freq i hi) hm,sub_zero]

/-- The action restricted to any fixed low window is bounded in the physical norm. -/
theorem low_action (hsym : A.IsSymmetric) (N : ℕ) (x : GraphHilbert.Space A) :
    ‖Galerkin.projection b F N (F (GraphHilbert.action A x))‖ ≤ (N:ℝ)*‖F (GraphHilbert.inclusion A x)‖ := by
  let y := F (GraphHilbert.action A x)
  let z := F (GraphHilbert.inclusion A x)
  let S := Galerkin.indices b N
  have hm : Galerkin.projection b F N y ∈ Galerkin.target b F N := (Galerkin.target b F N).starProjection_apply_mem y
  change ‖Galerkin.projection b F N y‖ ≤ (N:ℝ)*‖z‖
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sq_of_support b F S _ (fun i hi => coordinate_outside b F hi hm),mul_pow]
  calc
    _ ≤ ∑ i ∈ S, (N:ℝ)^2 * (inner ℝ (F (b.basis i)) z)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      rw [coordinate_projected b F hi,action_coordinate b F hsym,mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have he := (Galerkin.mem_indices ..).mp hi
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he 2
    _ ≤ _ := by
      rw [← Finset.mul_sum,← coordinates_norm_sq]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (coordinates_bound b F S z) 2) (sq_nonneg _)

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.WindowTails
