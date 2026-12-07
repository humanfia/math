-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/BoundaryCollar/Tangent.lean, DifferentialGeometry/Topology/Manifold/BoundaryCollar/Coorientation.lean, DifferentialGeometry/Topology/Manifold/BoundaryCollar/InwardField.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Manifold.BoundaryCollar.Conormal
import Submission.DG.Geometry.Boundary.Model.EuclideanHalfSpace
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/BoundaryCollar/Tangent.lean ======
section


open Set Function Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Manifold.BoundaryCollar

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

theorem range_boundaryInclusionMfderiv_eq_ker_proj
    (y : BoundaryManifold (𝓡∂ n) M) :
    (boundaryInclusionMfderiv y).range =
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).ker := by
  let B : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    boundaryInclusionMfderiv y
  let L := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)
  change B.range = L.ker
  have hcomp : L.comp B = 0 := by
    have heq : (chartHeight (n := n) (y : M)) ∘ boundaryInclusion (𝓡∂ n) M =ᶠ[𝓝 y]
        (fun _ => 0) := by
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
        ((chartAt (EuclideanHalfSpace n) (y : M)).open_source.mem_nhds
          (mem_chart_source (EuclideanHalfSpace n) (y : M)))] with z hz
      exact (chartHeight_eq_zero_iff (n := n) (y : M) hz).mpr z.2
    have hh := mfderiv_comp y
      (((contMDiffOn_chartHeight (n := n) (k := ∞) (y : M)).contMDiffAt
        ((chartAt (EuclideanHalfSpace n) (y : M)).open_source.mem_nhds
          (mem_chart_source _ _))).mdifferentiableAt (by simp))
      ((boundaryInclusion_contMDiff (I := 𝓡∂ n) (M := M) y).mdifferentiableAt (by simp))
    have hchart : mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) (chartHeight (n := n) (y : M)) (y : M) = L := by
      rw [mfderiv_chartHeight (n := n) (y : M) (mem_chart_source _ _), mfderiv_extChartAt_self]
      exact ContinuousLinearMap.comp_id _
    erw [heq.mfderiv_eq, mfderiv_const, hchart] at hh
    exact hh.symm
  have hle : B.range ≤ L.ker := by
    rintro _ ⟨v, rfl⟩
    change L (B v) = 0
    exact congrArg (fun A : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ => A v) hcomp
  have hB : Module.finrank ℝ B.range = n - 1 := by
    have hb : Function.Injective B := dincl_injective y
    rw [LinearMap.finrank_range_of_inj hb]
    exact finrank_euclideanSpace_fin
  have hLrange : L.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro c
    exact ⟨EuclideanSpace.single (0 : Fin n) c, by simp [L, EuclideanSpace.proj]⟩
  have hL : Module.finrank ℝ L.ker = n - 1 := by
    have hh := L.toLinearMap.finrank_range_add_finrank_ker
    rw [hLrange] at hh
    simp only [finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hh
    omega
  exact Submodule.eq_of_le_of_finrank_eq hle (hB.trans hL.symm)

theorem ker_mfderiv_chartHeight_eq_range_boundaryInclusion (p : M)
    (y : BoundaryManifold (𝓡∂ n) M)
    (hy : (y : M) ∈ (chartAt (EuclideanHalfSpace n) p).source) :
    (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) (chartHeight (n := n) p) (y : M)).ker =
      (boundaryInclusionMfderiv y).range := by
  rw [range_boundaryInclusionMfderiv_eq_ker_proj]
  obtain ⟨c, hc, he⟩ := mfderiv_chartHeight_eq_pos_smul_proj (n := n) p hy y.2
  ext v
  change (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) (chartHeight (n := n) p) (y : M)) v = 0 ↔
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)) v = 0
  erw [he]
  change c * (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)) v = 0 ↔
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)) v = 0
  exact mul_eq_zero.trans (or_iff_right (ne_of_gt hc))

end DifferentialGeometry.Manifold.BoundaryCollar
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/BoundaryCollar/Tangent.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/BoundaryCollar/Coorientation.lean ======
section


open Set Function Topology Bundle
open scoped Manifold ContDiff
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Manifold.BoundaryCollar

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

theorem mfderiv_chartHeight_inwardCoordAt
    (p y : BoundaryManifold (𝓡∂ n) M)
    (hy : (y : M) ∈ (chartAt (EuclideanHalfSpace n) (p : M)).source) :
    (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) (chartHeight (n := n) (p : M)) (y : M))
      (inwardCoordAt p y) = (1 : ℝ) := by
  let E := EuclideanSpace ℝ (Fin n)
  let u : E := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  have hv : inwardCoordAt p y =
      (mfderivWithin 𝓘(ℝ, E) (𝓡∂ n) (extChartAt (𝓡∂ n) (p : M)).symm
        (range (𝓡∂ n)) (extChartAt (𝓡∂ n) (p : M) (y : M))) u := by
    unfold inwardCoordAt
    rw [← (trivializationAt E (TangentSpace (𝓡∂ n)) (p : M)).symmL_apply (R := ℝ) hy]
    rw [TangentBundle.symmL_trivializationAt hy]
    rfl
  rw [mfderiv_chartHeight (n := n) (p : M) hy]
  have hcomp := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm'
    (I := 𝓡∂ n) (x := (p : M)) (y := (y : M)) (by simpa only [extChartAt_source] using hy)
  have hh := congrArg (fun A : TangentSpace 𝓘(ℝ, E)
    (extChartAt (𝓡∂ n) (p : M) (y : M)) →L[ℝ] E => A u) hcomp
  rw [hv]
  change (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n))
    ((mfderiv (𝓡∂ n) 𝓘(ℝ, E) (extChartAt (𝓡∂ n) (p : M)) (y : M))
      ((mfderivWithin 𝓘(ℝ, E) (𝓡∂ n) (extChartAt (𝓡∂ n) (p : M)).symm
        (range (𝓡∂ n)) (extChartAt (𝓡∂ n) (p : M) (y : M))) u)) = 1
  change (mfderiv (𝓡∂ n) 𝓘(ℝ, E) (extChartAt (𝓡∂ n) (p : M)) (y : M))
      ((mfderivWithin 𝓘(ℝ, E) (𝓡∂ n) (extChartAt (𝓡∂ n) (p : M)).symm
        (range (𝓡∂ n)) (extChartAt (𝓡∂ n) (p : M) (y : M))) u) = u at hh
  rw [hh]
  simp [u, EuclideanSpace.proj]


theorem proj_inwardCoordAt_pos
    (p y : BoundaryManifold (𝓡∂ n) M)
    (hy : (y : M) ∈ (chartAt (EuclideanHalfSpace n) (p : M)).source) :
    0 < (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)) (inwardCoordAt p y) := by
  obtain ⟨c, hc, he⟩ := mfderiv_chartHeight_eq_pos_smul_proj (n := n) (p : M) hy y.2
  have hh := mfderiv_chartHeight_inwardCoordAt p y hy
  erw [he] at hh
  change c * (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)) (inwardCoordAt p y) = 1 at hh
  have hpos : 0 < c * (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)) (inwardCoordAt p y) := by
    rw [hh]
    exact zero_lt_one
  exact (mul_pos_iff_of_pos_left hc).mp hpos

instance instHasOrientableBoundary : HasOrientableBoundary (I := 𝓡∂ n) M where
  inwardCoord_chart_consistent := by
    intro p q y hp hq
    let v₀ : EuclideanSpace ℝ (Fin n) := inwardCoordAt p y
    let v₁ : EuclideanSpace ℝ (Fin n) := inwardCoordAt q y
    let L := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)
    have hp0 : 0 < L (inwardCoordAt p y) := proj_inwardCoordAt_pos p y hp
    have hq0 : 0 < L (inwardCoordAt q y) := proj_inwardCoordAt_pos q y hq
    let c : ℝ := L (inwardCoordAt p y) / L (inwardCoordAt q y)
    refine ⟨c, div_pos hp0 hq0, ?_⟩
    change inwardCoordAt p y - c • inwardCoordAt q y ∈ (boundaryInclusionMfderiv y).range
    rw [range_boundaryInclusionMfderiv_eq_ker_proj]
    change L (v₀ - c • v₁) = 0
    rw [map_sub, map_smul]
    change L (inwardCoordAt p y) -
      (L (inwardCoordAt p y) / L (inwardCoordAt q y)) * L (inwardCoordAt q y) = 0
    rw [div_mul_cancel₀ _ (ne_of_gt hq0), sub_self]

end DifferentialGeometry.Manifold.BoundaryCollar
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/BoundaryCollar/Coorientation.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/BoundaryCollar/InwardField.lean ======
section


open Set Function Topology Bundle
open scoped Manifold ContDiff
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Manifold.BoundaryCollar

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

private def chartInwardField (p : BoundaryManifold (𝓡∂ n) M)
    (y : M) : TangentSpace (𝓡∂ n) y :=
  (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡∂ n)) (p : M)).symm y
    (EuclideanSpace.single (0 : Fin n) (1 : ℝ))

private theorem contMDiffOn_chartInwardField (p : BoundaryManifold (𝓡∂ n) M) :
    ContMDiffOn (𝓡∂ n) (𝓡∂ n).tangent ∞
      (fun y => (⟨y, chartInwardField p y⟩ : TangentBundle (𝓡∂ n) M))
      (chartAt (EuclideanHalfSpace n) (p : M)).source := by
  let e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡∂ n)) (p : M)
  apply (e.contMDiffOn_section_baseSet_iff (IB := 𝓡∂ n) (n := ∞)).mpr
  apply (contMDiffOn_const (c := EuclideanSpace.single (0 : Fin n) (1 : ℝ))).congr
  intro y hy
  exact congrArg Prod.snd (e.apply_mk_symm hy (EuclideanSpace.single (0 : Fin n) (1 : ℝ)))

theorem exists_smooth_inwardField [T2Space M] [SigmaCompactSpace M]
    (hK : IsCompact ((𝓡∂ n).boundary M)) :
    ∃ V : (y : M) → TangentSpace (𝓡∂ n) y,
      ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞
        (fun y => (⟨y, V y⟩ : TangentBundle (𝓡∂ n) M)) ∧
      IsCompact (tsupport V) ∧
      ∀ y : BoundaryManifold (𝓡∂ n) M,
        0 < (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)) (V y) ∧
          V y ∉ (boundaryInclusionMfderiv y).range := by
  classical
  let _ : LocallyCompactSpace (EuclideanHalfSpace n) := (𝓡∂ n).locallyCompactSpace
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace n) M
  obtain ⟨W, hW, hKW, _, hWc⟩ := exists_open_between_and_isCompact_closure
    hK isOpen_univ (subset_univ _)
  let D : BoundaryManifold (𝓡∂ n) M → Set M := fun p =>
    (chartAt (EuclideanHalfSpace n) (p : M)).source ∩ W
  have hD (p : BoundaryManifold (𝓡∂ n) M) : IsOpen (D p) :=
    (chartAt (EuclideanHalfSpace n) (p : M)).open_source.inter hW
  have hcover : (𝓡∂ n).boundary M ⊆ ⋃ p, D p := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, mem_chart_source (EuclideanHalfSpace n) y, hKW hy⟩
  obtain ⟨a, ha⟩ := hK.elim_finite_subcover D hD hcover
  let A := ↥a
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓡∂ n)
    hK.isClosed (fun i : A => D i.1) (fun i => hD i.1) (by
      intro y hy
      obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (ha hy)
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, hyi⟩)
  let V : (y : M) → TangentSpace (𝓡∂ n) y :=
    fun y => ∑ i : A, ρ i y • chartInwardField i.1 y
  have hV : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞
      (fun y => (⟨y, V y⟩ : TangentBundle (𝓡∂ n) M)) := by
    apply ContMDiff.sum_section
    intro i _
    exact ContMDiffOn.smul_section_of_tsupport (ρ i).contMDiff.contMDiffOn
      (hD i.1) (hρ i) ((contMDiffOn_chartInwardField i.1).mono inter_subset_left)
  have hsupp : Function.support V ⊆ W := by
    intro y hy
    by_contra hn
    apply hy
    apply Finset.sum_eq_zero
    intro i _
    have hh : ρ i y = 0 := image_eq_zero_of_notMem_tsupport (fun hi => hn (hρ i hi).2)
    rw [hh, zero_smul]
    rfl
  refine ⟨V, hV, hWc.of_isClosed_subset (isClosed_tsupport V) (closure_mono hsupp), ?_⟩
  intro y
  let L : TangentSpace (𝓡∂ n) (y : M) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)
  have hpos : 0 < L (V y) := by
    change 0 < L (∑ i : A, ρ i (y : M) • chartInwardField i.1 y)
    rw [map_sum]
    simp_rw [map_smul, smul_eq_mul]
    have hp (i : A) (hi : 0 < ρ i (y : M)) : 0 < L (chartInwardField i.1 y) :=
      proj_inwardCoordAt_pos i.1 y (hρ i (subset_tsupport _ (ne_of_gt hi))).1
    apply Finset.sum_pos'
    · intro i _
      by_cases hi : ρ i (y : M) = 0
      · rw [hi, zero_mul]
      · exact mul_nonneg (ρ.nonneg _ _) (hp i (lt_of_le_of_ne (ρ.nonneg _ _) (Ne.symm hi))).le
    · obtain ⟨i, hi⟩ := ρ.exists_pos_of_mem y.2
      exact ⟨i, Finset.mem_univ _, mul_pos hi (hp i hi)⟩
  refine ⟨hpos, ?_⟩
  rw [range_boundaryInclusionMfderiv_eq_ker_proj]
  exact ne_of_gt hpos

end DifferentialGeometry.Manifold.BoundaryCollar
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/BoundaryCollar/InwardField.lean ======
