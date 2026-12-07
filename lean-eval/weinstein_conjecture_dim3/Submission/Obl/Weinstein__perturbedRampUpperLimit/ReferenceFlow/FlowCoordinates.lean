-- Adapted from this LOT tree, o058/x0145 at 045cb13, FlowCoordinates.lean.
-- Adapted from this LOT tree, o008/x0024 at 4f740b0, FlowCoordinates.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpectralApproximation
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # Finite coordinates of a physical Hessian trajectory -/

noncomputable section

namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.FlowCoordinates

open Submission.Obl.Weinstein__hessianSpectralWindows
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Galerkin
open Set Metric Filter UniformSpace Topology
open scoped RealInnerProductSpace NNReal

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {A : V →ₗ[ℝ] V}
  (b : DiscreteSpectral.Resolution A) (F : Completion V ≃ₗᵢ[ℝ] Y)

/-- Restriction of the Hilbert coordinates to an arbitrary finite index set. -/
def coordinates (S : Finset b.Index) : Y →L[ℝ] EuclideanSpace ℝ S :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : S => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i : S => innerSL ℝ (F (b.basis i))))

@[simp] theorem coordinates_apply (S : Finset b.Index) (y : Y) (i : S) :
    coordinates b F S y i = inner ℝ (F (b.basis i)) y := rfl

theorem coordinates_norm_sq (S : Finset b.Index) (y : Y) :
    ‖coordinates b F S y‖^2 = ∑ i ∈ S, (inner ℝ (F (b.basis i)) y)^2 := by
  rw [PiLp.norm_sq_eq_of_L2,← S.sum_coe_sort]
  simp only [coordinates_apply,Real.norm_eq_abs,sq_abs]

theorem coordinates_bound (S : Finset b.Index) (y : Y) : ‖coordinates b F S y‖ ≤ ‖y‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [coordinates_norm_sq]
  have ho : Orthonormal ℝ (fun i => F (b.basis i)) :=
    ⟨fun i => (F.norm_map _).trans (b.basis.orthonormal.norm_eq_one i),
      fun i j hij => (F.inner_map_map _ _).trans (b.basis.orthonormal.2 hij)⟩
  simpa only [Real.norm_eq_abs,sq_abs] using ho.sum_inner_products_le (s := S) y

theorem coordinate_projected {n : ℕ} {i : b.Index} (hi : i ∈ Galerkin.indices b n) (y : Y) :
    inner ℝ (F (b.basis i)) (Galerkin.projection b F n y) = inner ℝ (F (b.basis i)) y := by
  let K := Galerkin.target b F n
  have he : F (b.basis i) ∈ K := Submodule.subset_span ⟨i,hi,rfl⟩
  change inner ℝ _ (K.starProjection y) = _
  rw [← K.inner_starProjection_left_eq_right,K.starProjection_eq_self_iff.mpr he]

theorem coordinate_outside {n : ℕ} {i : b.Index} (hi : i ∉ Galerkin.indices b n) {y : Y}
    (hy : y ∈ Galerkin.target b F n) : inner ℝ (F (b.basis i)) y = 0 := by
  let ℓ := innerSL ℝ (F (b.basis i))
  have sub : Galerkin.target b F n ≤ ℓ.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    change inner ℝ (F (b.basis i)) (F (b.basis j)) = 0
    rw [F.inner_map_map]
    exact b.basis.orthonormal.2 (fun he => hi (he ▸ hj))
  exact sub hy

/-- Frequencies outside a window see only the orthogonal error from that window. -/
theorem coordinates_tail {n : ℕ} (S : Finset b.Index) (hs : ∀ i ∈ S, i ∉ Galerkin.indices b n) (y : Y) :
    ‖coordinates b F S y‖ ≤ ‖y-Galerkin.projection b F n y‖ := by
  have hz : coordinates b F S (Galerkin.projection b F n y) = 0 := by
    ext i
    exact coordinate_outside b F (hs _ i.2) ((Galerkin.target b F n).starProjection_apply_mem y)
  simpa only [map_sub,hz,sub_zero] using coordinates_bound b F S (y-Galerkin.projection b F n y)

/-- Symmetric cutoffs converge uniformly on any compact set of right hand sides. -/
theorem compact_tail {K : Set Y} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n => Galerkin.projection b F n) id atTop K := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let U (n : ℕ) (z : K) := Galerkin.projection b F n z.val
  have lip (n : ℕ) : LipschitzWith 1 (U n) := LipschitzWith.mk_one fun s t => by
    change dist (Galerkin.projection b F n s.val) (Galerkin.projection b F n t.val) ≤ dist s.val t.val
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact Galerkin.projection_bound b F n _
  have he := (LipschitzWith.uniformEquicontinuous U 1 lip).equicontinuous
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  exact UniformFun.tendsto_iff_tendstoUniformly.mp ((he.tendsto_uniformFun_iff_pi atTop (fun z : K => z.val)).mpr
    (tendsto_pi_nhds.mpr fun z : K => Galerkin.projection_tendsto b F z.val))

/-- Mode coordinates of the graph action are the Hessian eigenvalues times
the mode coordinates of the graph value, even off the smooth core. -/
theorem action_coordinate (hsym : A.IsSymmetric) (w : GraphHilbert.Space A) (i : b.Index) :
    inner ℝ (F (b.basis i)) (F (GraphHilbert.action A w)) =
      b.value i * inner ℝ (F (b.basis i)) (F (GraphHilbert.inclusion A w)) := by
  rw [F.inner_map_map,F.inner_map_map]
  let u := GraphHilbert.testGraph A (b.vector i)
  have hinc : GraphHilbert.inclusion A u = b.basis i := (GraphHilbert.inclusion_testGraph ..).trans (b.included i)
  have hact : GraphHilbert.action A u = b.value i • b.basis i := by
    rw [GraphHilbert.action_testGraph,b.eigen,Completion.coe_smul]
    exact congrArg (b.value i • ·) (b.included i)
  rw [← hinc,← GraphHilbert.green A hsym u w,hact,real_inner_smul_left,hinc]

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.FlowCoordinates
