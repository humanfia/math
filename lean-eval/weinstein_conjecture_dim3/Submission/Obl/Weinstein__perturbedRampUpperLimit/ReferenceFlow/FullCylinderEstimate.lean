-- Adapted from this LOT tree, o058/x0145 at 42fa836, FullCylinderEstimate.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate

/-! # Spectral truncation of entire strong trajectories -/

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

/-- Lift a finite spectral projection to the smooth core of the graph. -/
def trunc (n : ℕ) (y : Y) : GraphHilbert.Space A :=
  ∑ i ∈ Galerkin.indices b n, inner ℝ (F (b.basis i)) y • GraphHilbert.testGraph A (b.vector i)

theorem trunc_mem (n : ℕ) (y : Y) : trunc b F n y ∈ Galerkin.modes b n :=
  Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi,rfl⟩)

private theorem eq_of_coordinates {v w : Y}
    (h : ∀ i, inner ℝ (F (b.basis i)) v = inner ℝ (F (b.basis i)) w) : v = w := by
  have hp := norm_sq_of_support b F ∅ (v-w) (fun i _ => by rw [inner_sub_right,h i,sub_self])
  apply sub_eq_zero.mp
  simpa using hp

theorem inclusion_trunc (n : ℕ) (y : Y) :
    F (GraphHilbert.inclusion A (trunc b F n y)) = Galerkin.projection b F n y := by
  classical
  apply eq_of_coordinates b F
  intro i
  have orth (j : b.Index) : inner ℝ (F (b.basis i)) (F (b.vector j : Completion V)) = if j = i then 1 else 0 := by
    rw [show (b.vector j : Completion V) = b.basis j from b.included j,F.inner_map_map]
    split_ifs with h
    · subst j
      rw [real_inner_self_eq_norm_sq,b.basis.orthonormal.norm_eq_one,one_pow]
    · exact b.basis.orthonormal.2 (Ne.symm h)
  simp only [trunc,map_sum,map_smul,GraphHilbert.inclusion_testGraph,inner_sum,
    real_inner_smul_right,orth,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq']
  by_cases hi : i ∈ Galerkin.indices b n
  · simpa only [ite_eq_left hi] using (coordinate_projected b F hi y).symm
  · rw [ite_eq_right hi]
    exact (coordinate_outside b F hi (y := Galerkin.projection b F n y) ((Galerkin.target b F n).starProjection_apply_mem y)).symm

theorem action_trunc (hA : A.IsSymmetric) (n : ℕ) (v : GraphHilbert.Space A) :
    F (GraphHilbert.action A (trunc b F n (F (GraphHilbert.inclusion A v)))) =
      Galerkin.projection b F n (F (GraphHilbert.action A v)) := by
  classical
  apply eq_of_coordinates b F
  intro i
  rw [action_coordinate b F hA,inclusion_trunc]
  by_cases hi : i ∈ Galerkin.indices b n
  · rw [coordinate_projected b F hi,coordinate_projected b F hi,action_coordinate b F hA]
  · have out (z : Y) : inner ℝ (F (b.basis i)) (Galerkin.projection b F n z) = 0 :=
      coordinate_outside b F hi ((Galerkin.target b F n).starProjection_apply_mem z)
    rw [out,out,mul_zero]

theorem trunc_tendsto (hA : A.IsSymmetric) (v : GraphHilbert.Space A) :
    Tendsto (fun n => trunc b F n (F (GraphHilbert.inclusion A v))) atTop (𝓝 v) := by
  let u (n : ℕ) := trunc b F n (F (GraphHilbert.inclusion A v))
  have hj := (Galerkin.projection_tendsto b F (F (GraphHilbert.inclusion A v))).sub_const (F (GraphHilbert.inclusion A v))
  have ha := (Galerkin.projection_tendsto b F (F (GraphHilbert.action A v))).sub_const (F (GraphHilbert.action A v))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by
    simpa only [sub_self,norm_zero,zero_add] using hj.norm.add ha.norm)
  change ‖u n-v‖ ≤ _ + _
  rw [← inclusion_trunc,← action_trunc b F hA,← map_sub,← map_sub,← map_sub,← map_sub]
  simp only [F.norm_map]
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [GraphHilbert.completed_norm_sq A (u n-v),
    mul_nonneg (norm_nonneg (GraphHilbert.inclusion A (u n-v))) (norm_nonneg (GraphHilbert.action A (u n-v)))]

include b in
/-- The whole-cylinder graph estimate holds for solutions of the unprojected
equation. Only their physical values enter on the right hand side. -/
theorem full_estimate (hA : A.IsSymmetric) {ε : ℝ} (hε : 0 < ε) :
    ∃ D ≥ (1:ℝ), ∀ (x : ℝ → GraphHilbert.Space A) (f : ℝ → Y) {U M H : ℝ},
      (∀ t, ‖F (GraphHilbert.inclusion A (x t))‖ ≤ U) →
      Continuous f → (∀ t, ‖f t‖ ≤ M) → 0 ≤ H →
      (∀ s t, |s-t| ≤ 1 → ‖f s-f t‖ ≤ H*|s-t|^(1/4:ℝ)) →
      (∀ t, HasDerivAt (fun s => F (GraphHilbert.inclusion A (x s)))
        (-(F (GraphHilbert.action A (x t)) + f t)) t) →
      ∀ t, ‖x t‖ ≤ D*U + 5*M + ε*H := by
  obtain ⟨D,hD,est⟩ := graph_estimate b F hA hε
  refine ⟨D,hD,?_⟩
  intro x f U M H xu hf fm hH mod flow t
  apply le_of_tendsto ((trunc_tendsto b F hA (x t)).norm)
  apply Filter.Eventually.of_forall
  intro n
  refine est (n := n) (fun s => trunc b F n (F (GraphHilbert.inclusion A (x s)))) f
    (fun s => trunc_mem b F n (F (GraphHilbert.inclusion A (x s)))) (fun s => by rw [inclusion_trunc]; exact (Galerkin.projection_bound b F n _).trans (xu s)) hf fm hH mod ?_ t
  intro s
  simp only [inclusion_trunc,action_trunc b F hA,map_add]
  let P := Galerkin.projection b F n
  have idem (y : Y) : P (P y) = P y := (Galerkin.target b F n).starProjection_eq_self_iff.mpr
    ((Galerkin.target b F n).starProjection_apply_mem y)
  simpa only [P,Function.comp_def,map_neg,map_add,idem] using
    P.hasFDerivAt.comp_hasDerivAt s (flow s)

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate
