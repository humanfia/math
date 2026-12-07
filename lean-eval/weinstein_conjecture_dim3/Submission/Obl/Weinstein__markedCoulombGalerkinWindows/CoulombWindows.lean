-- Adapted from this LOT tree, o070/x0171 at deb4397, CoulombWindows.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, CoulombWindows.lean.
-- Adapted from this LOT tree, o060/x0156 at 93d78b3, CoulombWindows.lean.
-- Adapted from this LOT tree, o058/x0145 at e444467, CoulombWindows.lean.
import Submission.Obl.Weinstein__hessianSpectralWindows.DiscreteSpectral
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # Exhaustion of the physical Hilbert space by the finite trial windows -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__hessianSpectralWindows
open Set Filter UniformSpace Function
open scoped Topology RealInnerProductSpace

variable {D Y : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {A : D →ₗ[ℝ] D} (b : DiscreteSpectral.Resolution A) (F : Completion D ≃ₗᵢ[ℝ] Y)

/-- Physical inclusion of a smooth trial vector. -/
def includeWindow (W : Submodule ℝ D) : W →L[ℝ] Y :=
  F.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((Completion.toComplₗᵢ (𝕜 := ℝ)).toContinuousLinearMap.comp W.subtypeL)

omit [CompleteSpace Y] in
theorem window_inner (W : Submodule ℝ D) (v w : W) :
    ⟪includeWindow F W v,includeWindow F W w⟫ = ⟪v,w⟫ := by
  change ⟪F (v.val : Completion D),F (w.val : Completion D)⟫ = _
  rw [F.inner_map_map,Completion.inner_coe]
  rfl

omit [CompleteSpace Y] in
theorem window_norm (W : Submodule ℝ D) (v : W) : ‖includeWindow F W v‖ = ‖v‖ := by
  change ‖F (v.val : Completion D)‖ = _
  rw [F.norm_map,Completion.norm_coe]
  rfl

abbrev windowRange (W : Submodule ℝ D) := (includeWindow F W).toLinearMap.range

theorem projection_window (W : Submodule ℝ D) [FiniteDimensional ℝ W] (y : Y) :
    (windowRange F W).starProjection y = includeWindow F W ((includeWindow F W).adjoint y) := by
  let j := includeWindow F W
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (LinearMap.mem_range_self j.toLinearMap (j.adjoint y))
  rintro _ ⟨w,rfl⟩
  change ⟪y-j (j.adjoint y),j w⟫ = 0
  rw [inner_sub_left,window_inner,ContinuousLinearMap.adjoint_inner_left,sub_self]

omit [CompleteSpace Y] in
/-- Every increasing family of smooth windows which eventually contains each
eigenvector converges uniformly on physical compact subsets. -/
theorem compact_window (W : ℕ → Submodule ℝ D) [∀ n, FiniteDimensional ℝ (W n)] (mono : Monotone W)
    (cover : ∀ i, ∃ n, b.vector i ∈ W n) {K : Set Y} (hk : IsCompact K) :
    TendstoUniformlyOn (fun n y => (windowRange F (W n)).starProjection y) id atTop K := by
  let U := fun n => windowRange F (W n)
  have hu : Monotone U := by
    rintro n m hn _ ⟨v,rfl⟩
    exact ⟨⟨v.val,mono hn v.property⟩,rfl⟩
  have dense : ⊤ ≤ (⨆ n, U n).topologicalClosure := by
    intro y _
    let H := ⨆ n, U n
    have hs := (b.basis.hasSum_repr (F.symm y)).mapL F.toContinuousLinearEquiv.toContinuousLinearMap
    change HasSum (fun i => F (b.basis.repr (F.symm y) i • b.basis i)) (F (F.symm y)) at hs
    rw [F.apply_symm_apply] at hs
    apply mem_closure_of_tendsto hs
    filter_upwards with s
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    apply H.smul_mem
    obtain ⟨n,hn⟩ := cover i
    apply le_iSup U n
    exact ⟨⟨_,hn⟩,congrArg F (b.included i)⟩
  have pt (y : Y) := Submodule.starProjection_tendsto_self U hu y dense
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let P (n : ℕ) (z : K) := (U n).starProjection z.val
  have hP (n) : LipschitzWith 1 (P n) := LipschitzWith.mk_one fun x y => by
    change dist ((U n).starProjection x.val) ((U n).starProjection y.val) ≤ dist x.val y.val
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact (U n).norm_starProjection_apply_le _
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  exact UniformFun.tendsto_iff_tendstoUniformly.mp
    (((LipschitzWith.uniformEquicontinuous P 1 hP).equicontinuous.tendsto_uniformFun_iff_pi
      atTop (fun z : K => z.val)).mpr (tendsto_pi_nhds.mpr fun z => pt z.val))

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
