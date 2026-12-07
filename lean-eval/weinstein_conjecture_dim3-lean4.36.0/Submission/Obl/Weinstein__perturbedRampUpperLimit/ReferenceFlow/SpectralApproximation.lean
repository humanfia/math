-- Adapted from this LOT tree, o058/x0145 at 045cb13, SpectralApproximation.lean.
-- Adapted from this LOT tree, o008/x0024 at 4f740b0, SpectralApproximation.lean.
-- Adapted from o008/x0087 at f36590a, SpectralApproximation.lean.
import Submission.Obl.Weinstein__hessianSpectralWindows.GraphSpectrum
import Submission.Obl.Weinstein__hessianSpectralWindows.PhysicalSections

/-! # Finite spectral projections of the physical Hessian -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Galerkin

open Submission.Obl.Weinstein__hessianSpectralWindows
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open Set Filter Metric UniformSpace Function
open scoped Topology RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {A : V →ₗ[ℝ] V}
  (b : DiscreteSpectral.Resolution A)
  {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (F : Completion V ≃ₗᵢ[ℝ] Y)

/-- Indices in the symmetric spectral window with endpoints `±n`. -/
def indices (n : ℕ) : Finset b.Index := (b.finite n).toFinset

@[simp] theorem mem_indices (n : ℕ) (i : b.Index) : i ∈ indices b n ↔ |b.value i| ≤ n :=
  (b.finite n).mem_toFinset

theorem indices_cofinal : Tendsto (indices b) atTop atTop := by
  apply tendsto_atTop_finset_of_monotone
  · intro n m h i hi
    exact (mem_indices ..).mpr (((mem_indices ..).mp hi).trans (Nat.cast_le.mpr h))
  · intro i
    obtain ⟨n,hn⟩ := exists_nat_ge |b.value i|
    exact ⟨n,(mem_indices ..).mpr hn⟩

/-- Finite-dimensional subspace in the measured codomain. -/
def target (n : ℕ) : Submodule ℝ Y := Submodule.span ℝ ((fun i => F (b.basis i)) '' ↑(indices b n))

scoped instance finiteTarget (n : ℕ) : FiniteDimensional ℝ (target b F n) :=
  FiniteDimensional.span_of_finite ℝ ((indices b n).finite_toSet.image _)

def projection (n : ℕ) : Y →L[ℝ] Y := (target b F n).starProjection

theorem projection_bound (n : ℕ) (y : Y) : ‖projection b F n y‖ ≤ ‖y‖ :=
  (target b F n).norm_starProjection_apply_le y

/-- The orthogonal cutoffs converge strongly to the identity. -/
theorem projection_tendsto (y : Y) : Tendsto (fun n => projection b F n y) atTop (𝓝 y) := by
  let term := fun i => b.basis.repr (F.symm y) i • F (b.basis i)
  have hs : HasSum term y := by
    have h := (b.basis.hasSum_repr (F.symm y)).mapL F.toContinuousLinearEquiv.toContinuousLinearMap
    change HasSum (fun i => F (b.basis.repr (F.symm y) i • b.basis i)) (F (F.symm y)) at h
    simpa only [term,map_smul,F.apply_symm_apply] using h
  have approx := hs.comp (indices_cofinal b)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ (tendsto_iff_dist_tendsto_zero.mp approx)
  intro n
  change dist ((target b F n).starProjection y) y ≤ dist (∑ i ∈ indices b n, term i) y
  rw [dist_comm _ y,(target b F n).dist_starProjection_eq_infDist,dist_comm _ y]
  apply Metric.infDist_le_dist_of_mem
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi,rfl⟩)

/-- The same window lifted to the graph, with all its vectors on the smooth core. -/
def modes (n : ℕ) : Submodule ℝ (GraphHilbert.Space A) :=
  Submodule.span ℝ ((fun i => GraphHilbert.testGraph A (b.vector i)) '' ↑(indices b n))

scoped instance finiteModes (n : ℕ) : FiniteDimensional ℝ (modes b n) :=
  FiniteDimensional.span_of_finite ℝ ((indices b n).finite_toSet.image _)

theorem action_mem_target (n : ℕ) {v : GraphHilbert.Space A} (hv : v ∈ modes b n) :
    F (GraphHilbert.action A v) ∈ target b F n := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,hi,rfl⟩ := hv
    rw [GraphHilbert.action_testGraph,b.eigen,Completion.coe_smul,map_smul]
    exact (target b F n).smul_mem _ (Submodule.subset_span ⟨i,hi,congrArg F (b.included i).symm⟩)
  | zero => simp
  | add v w _ _ hx hy => simpa only [map_add] using (target b F n).add_mem hx hy
  | smul k v _ hx => simpa only [map_smul] using (target b F n).smul_mem k hx

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Galerkin
