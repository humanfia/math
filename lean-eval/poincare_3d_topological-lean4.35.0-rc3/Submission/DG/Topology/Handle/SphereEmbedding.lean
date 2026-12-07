-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Handle/Extension.lean, DifferentialGeometry/Topology/Handle/DiffeomorphExtension.lean, DifferentialGeometry/Topology/Handle/BoundaryEmbedding.lean, DifferentialGeometry/Topology/Handle/SphereEmbedding.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Submission.DG.Topology.Attachment.Basic
import Submission.DG.Topology.Manifold.ImmersionDifferential
import Submission.DG.Topology.Embedding.Extension
import Submission.DG.Topology.Handle.Embedding
import Mathlib.Analysis.Normed.Operator.Banach
import Submission.DG.Topology.Manifold.BallDiffeomorphExtension
import Submission.DG.Topology.Manifold.InverseFunction
import Submission.DG.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere
import Submission.DG.Topology.Embedding.Diffeomorph
import Submission.DG.Topology.Manifold.ClosedBall
import Submission.DG.Topology.Embedding.CompactFrontier
import Submission.DG.Topology.Embedding.LocalDiffeomorph

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Handle/Extension.lean ======
section


open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology.Handle

attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

theorem exists_contDiff_closedCell_extension_bijective_fderiv (m : ℕ)
    {u : ClosedCell (m + 1) → EuclideanSpace ℝ (Fin (m + 1))}
    (hu : Manifold.IsImmersion (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ u) :
    ∃ F : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)),
      ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∀ x : ClosedCell (m + 1), F x.val = u x) ∧
      ∀ x : ClosedCell (m + 1), Function.Bijective (fderiv ℝ F x.val) := by
  obtain ⟨F, hF, hFc, _, hFu⟩ :=
    (closedCellInclusion_isSmoothEmbedding m).exists_contDiff_compact_extension_halfspace
      hu.contMDiff isCompact_univ isOpen_univ (Set.subset_univ _)
  have hcomp : F ∘ (Subtype.val : ClosedCell (m + 1) →
      EuclideanSpace ℝ (Fin (m + 1))) = u := by
    funext x
    exact hFu (Set.mem_univ x)
  refine ⟨F, hF, hFc, fun x => congrFun hcomp x, ?_⟩
  intro x
  let : FiniteDimensional ℝ (TangentSpace (𝓡∂ (m + 1)) x) := by
    change FiniteDimensional ℝ (EuclideanSpace ℝ (Fin (m + 1)))
    infer_instance
  have hi := DifferentialGeometry.Topology.Manifold.injective_mfderiv_of_isImmersionAt
    (𝓡∂ (m + 1)) (𝓡 (m + 1)) u x (hu.isImmersionAt x)
  rw [← hcomp, mfderiv_comp x
    (hF.contMDiff.mdifferentiable (by simp) x.val)
    ((closedCellInclusion_contMDiff m).mdifferentiable (by simp) x),
    mfderiv_eq_fderiv] at hi
  have hs : Function.Surjective ((fderiv ℝ F x.val).comp
      (mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1))
        (Subtype.val : ClosedCell (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) x)) :=
    LinearMap.surjective_of_injective
      (f := ((fderiv ℝ F x.val).comp
        (mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1))
          (Subtype.val : ClosedCell (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) x)).toLinearMap) hi
  change Function.Surjective (fun v : TangentSpace (𝓡∂ (m + 1)) x =>
    fderiv ℝ F x.val (mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1))
      (Subtype.val : ClosedCell (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) x v)) at hs
  have hFsurj : Function.Surjective (fderiv ℝ F x.val) :=
    Function.Surjective.of_comp (f := fderiv ℝ F x.val)
      (g := mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1))
        (Subtype.val : ClosedCell (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) x) hs
  exact ⟨(LinearMap.injective_iff_surjective
    (f := (fderiv ℝ F x.val).toLinearMap)).mpr hFsurj, hFsurj⟩

end DifferentialGeometry.Topology.Handle
end
-- ====== end DifferentialGeometry/Topology/Handle/Extension.lean ======

-- ====== begin DifferentialGeometry/Topology/Handle/DiffeomorphExtension.lean ======
section


open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.Handle

attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

theorem exists_partialDiffeomorph_extension_closedCell (m : ℕ)
    {u : ClosedCell (m + 1) → EuclideanSpace ℝ (Fin (m + 1))}
    (hu : Manifold.IsSmoothEmbedding (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ u) :
    ∃ φ : PartialDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1))
        (EuclideanSpace ℝ (Fin (m + 1))) (EuclideanSpace ℝ (Fin (m + 1))) ∞,
      Metric.closedBall 0 1 ⊆ φ.source ∧ ∀ x : ClosedCell (m + 1), φ x.val = u x := by
  obtain ⟨F, hF, _, hFu, hFd⟩ :=
    exists_contDiff_closedCell_extension_bijective_fderiv m hu.isImmersion
  have hloc : IsLocalDiffeomorphOn (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ F
      (Metric.closedBall 0 1) := by
    intro x
    let y : ClosedCell (m + 1) := ⟨x.val, mem_closedBall_zero_iff.mp x.property⟩
    let A := ContinuousLinearEquiv.ofBijective (fderiv ℝ F x.val)
      (LinearMap.ker_eq_bot.mpr (hFd y).1) (LinearMap.range_eq_top.mpr (hFd y).2)
    exact DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_hasMFDerivAt_equiv
      F hF.contMDiff x.val A ((hF.differentiable (by simp) x.val).hasFDerivAt.hasMFDerivAt)
  have hinj : Set.InjOn F (Metric.closedBall 0 1) := by
    intro x hx y hy hxy
    let a : ClosedCell (m + 1) := ⟨x, mem_closedBall_zero_iff.mp hx⟩
    let b : ClosedCell (m + 1) := ⟨y, mem_closedBall_zero_iff.mp hy⟩
    have h : u a = u b := (hFu a).symm.trans (hxy.trans (hFu b))
    exact congrArg Subtype.val (hu.isEmbedding.injective h)
  obtain ⟨φ, hsrc, hφ⟩ :=
    DifferentialGeometry.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_isCompact
      hloc (isCompact_closedBall _ _) ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hinj
  exact ⟨φ, hsrc, fun x => by rw [hφ, hFu x]⟩

theorem exists_diffeomorph_extension_closedCell (m : ℕ)
    {u : ClosedCell (m + 1) → EuclideanSpace ℝ (Fin (m + 1))}
    (hu : Manifold.IsSmoothEmbedding (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ u) :
    ∃ Φ : EuclideanSpace ℝ (Fin (m + 1)) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin (m + 1)),
      ∀ x : ClosedCell (m + 1), Φ x.val = u x := by
  obtain ⟨φ, hsrc, hφ⟩ := exists_partialDiffeomorph_extension_closedCell m hu
  obtain ⟨Φ, hΦ⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_diffeomorph_eqOn_of_partialDiffeomorph_closedBall
      φ zero_lt_one hsrc
  exact ⟨Φ, fun x => (hΦ (mem_closedBall_zero_iff.mpr x.property)).trans (hφ x)⟩

end DifferentialGeometry.Topology.Handle
end
-- ====== end DifferentialGeometry/Topology/Handle/DiffeomorphExtension.lean ======

-- ====== begin DifferentialGeometry/Topology/Handle/BoundaryEmbedding.lean ======
section


open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.Handle

attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

private local instance (k : ℕ) :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) := ⟨by simp⟩

theorem not_surjective_closedCell_of_isSmoothEmbedding (m : ℕ)
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [BoundarylessManifold I M]
    {n : ℕ∞ω} (hn : n ≠ 0) {u : ClosedCell (m + 1) → M}
    (hu : Manifold.IsSmoothEmbedding (𝓡∂ (m + 1)) I n u) :
    ¬ Function.Surjective u := by
  let x : ClosedCell (m + 1) := ⟨EuclideanSpace.single 0 1, by simp⟩
  apply hu.not_surjective_of_isBoundaryPoint hn (x := x)
  change x ∈ (𝓡∂ (m + 1)).boundary (ClosedCell (m + 1))
  rw [DifferentialGeometry.Topology.Manifold.closedCell_boundary_eq_sphere]
  simp [x]

theorem exists_stereographic_source_superset_range_closedCell (m k : ℕ)
    {n : ℕ∞ω} (hn : n ≠ 0)
    {u : ClosedCell (m + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1}
    (hu : Manifold.IsSmoothEmbedding (𝓡∂ (m + 1)) (𝓡 k) n u) :
    ∃ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
      Set.range u ⊆ (stereographic' k p).source := by
  obtain ⟨p, hp⟩ := not_forall.mp (not_surjective_closedCell_of_isSmoothEmbedding m hn hu)
  refine ⟨p, ?_⟩
  rintro y ⟨x, rfl⟩
  simpa only [stereographic'_source, Set.mem_compl_iff, Set.mem_singleton_iff] using
    (show u x ≠ p from fun h => hp ⟨x, h⟩)

end DifferentialGeometry.Topology.Handle
end
-- ====== end DifferentialGeometry/Topology/Handle/BoundaryEmbedding.lean ======

-- ====== begin DifferentialGeometry/Topology/Handle/SphereEmbedding.lean ======
section


open Set Metric
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.Handle

attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

private local instance (k : ℕ) :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) := ⟨by simp⟩

theorem exists_partialDiffeomorph_extension_closedCell_sphere (m : ℕ)
    {u : ClosedCell (m + 1) →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1}
    (hu : Manifold.IsSmoothEmbedding (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ u) :
    ∃ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1)
      (Φ : PartialDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1))
        (EuclideanSpace ℝ (Fin (m + 1)))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1) ∞),
      Φ.source = Set.univ ∧ Φ.target = {p}ᶜ ∧
      ∀ x : ClosedCell (m + 1), Φ x.val = u x := by
  obtain ⟨p, hp⟩ := exists_stereographic_source_superset_range_closedCell m (m + 1)
    (by simp) hu
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1
  have hchart : chartAt E (-p) = stereographic' (m + 1) p := by
    change stereographic' (m + 1) (-(-p)) = stereographic' (m + 1) p
    rw [neg_neg]
  let e : PartialDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1)) S E ∞ :=
    { toPartialEquiv := (stereographic' (m + 1) p).toPartialEquiv
      open_source := (stereographic' (m + 1) p).open_source
      open_target := (stereographic' (m + 1) p).open_target
      contMDiffOn_toFun := by rw [← hchart]; exact contMDiffOn_chart
      contMDiffOn_invFun := by rw [← hchart]; exact contMDiffOn_chart_symm }
  have he : IsLocalDiffeomorphOn (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ e (Set.range u) := by
    intro y
    exact PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ e
      (hp y.property)
  have himm := hu.isImmersion.isLocalDiffeomorphOn_comp he
  have hinj : Function.Injective (e ∘ u) := by
    intro x y hxy
    apply hu.isEmbedding.injective
    exact e.injOn (hp (Set.mem_range_self x)) (hp (Set.mem_range_self y)) hxy
  have hv : Manifold.IsSmoothEmbedding (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ (e ∘ u) :=
    ⟨himm, (himm.contMDiff.continuous.isClosedEmbedding hinj).isEmbedding⟩
  obtain ⟨D, hD⟩ := exists_diffeomorph_extension_closedCell m hv
  let Φ := D.toPartialDiffeomorph.trans e.symm
  refine ⟨p, Φ, ?_, ?_, ?_⟩
  · change Set.univ ∩ D ⁻¹' (stereographic' (m + 1) p).target = Set.univ
    simp
  · change (stereographic' (m + 1) p).source ∩
      (stereographic' (m + 1) p) ⁻¹' Set.univ = {p}ᶜ
    simp
  · intro x
    change e.symm (D x.val) = u x
    rw [hD x]
    exact e.left_inv (hp (Set.mem_range_self x))

theorem frontier_range_closedCell_sphere (m : ℕ)
    {u : ClosedCell (m + 1) →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1}
    (hu : Manifold.IsSmoothEmbedding (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ u) :
    frontier (range u) = range (u ∘ cellBoundaryInclusion (m + 1)) := by
  obtain ⟨p, Φ, hs, _, hΦ⟩ := exists_partialDiffeomorph_extension_closedCell_sphere m hu
  have hΦu : (Φ : EuclideanSpace ℝ (Fin (m + 1)) → _) ∘ Subtype.val = u := funext hΦ
  have hball : Φ '' closedBall 0 1 = range u := by
    rw [← range_closedCell (m + 1), ← range_comp, hΦu]
  have hboundary : Φ '' sphere 0 1 = range (u ∘ cellBoundaryInclusion (m + 1)) := by
    rw [← range_cellBoundary (m + 1), ← range_comp]
    congr 1
    exact funext (fun x => hΦ (cellBoundaryInclusion (m + 1) x))
  have hopen : _root_.Topology.IsOpenEmbedding (Φ : EuclideanSpace ℝ (Fin (m + 1)) → _) :=
    Φ.toOpenPartialHomeomorph.isOpenEmbedding hs
  rw [← hball, ← Embedding.image_frontier_of_isOpenEmbedding_of_isCompact hopen
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1),
    frontier_closedBall _ (by norm_num : (1 : ℝ) ≠ 0)]
  exact hboundary

theorem closure_interior_range_closedCell_sphere (m : ℕ)
    {u : ClosedCell (m + 1) →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1}
    (hu : Manifold.IsSmoothEmbedding (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ u) :
    closure (interior (range u)) = range u := by
  obtain ⟨p, Φ, hs, _, hΦ⟩ := exists_partialDiffeomorph_extension_closedCell_sphere m hu
  have hΦu : (Φ : EuclideanSpace ℝ (Fin (m + 1)) → _) ∘ Subtype.val = u := funext hΦ
  have hball : Φ '' closedBall 0 1 = range u := by
    rw [← range_closedCell (m + 1), ← range_comp, hΦu]
  have hopen : _root_.Topology.IsOpenEmbedding (Φ : EuclideanSpace ℝ (Fin (m + 1)) → _) :=
    Φ.toOpenPartialHomeomorph.isOpenEmbedding hs
  have hclosed : IsClosed (range u) := (isCompact_range hu.isEmbedding.continuous).isClosed
  apply Subset.antisymm (closure_minimal interior_subset hclosed)
  rw [← hball, ← Embedding.image_interior_of_isOpenEmbedding hopen,
    interior_closedBall _ (by norm_num : (1 : ℝ) ≠ 0), ← closure_ball _ (one_ne_zero : (1 : ℝ) ≠ 0)]
  exact image_closure_subset_closure_image hopen.continuous


theorem isConnected_interior_range_closedCell_sphere (m : ℕ)
    {u : ClosedCell (m + 1) →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1}
    (hu : Manifold.IsSmoothEmbedding (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ u) :
    IsConnected (interior (range u)) := by
  obtain ⟨p, Φ, hs, _, hΦ⟩ := exists_partialDiffeomorph_extension_closedCell_sphere m hu
  have hΦu : (Φ : EuclideanSpace ℝ (Fin (m + 1)) → _) ∘ Subtype.val = u := funext hΦ
  have hball : Φ '' closedBall 0 1 = range u := by
    rw [← range_closedCell (m + 1), ← range_comp, hΦu]
  have hopen : _root_.Topology.IsOpenEmbedding (Φ : EuclideanSpace ℝ (Fin (m + 1)) → _) :=
    Φ.toOpenPartialHomeomorph.isOpenEmbedding hs
  rw [← hball, ← Embedding.image_interior_of_isOpenEmbedding hopen,
    interior_closedBall _ (by norm_num : (1 : ℝ) ≠ 0)]
  exact (convex_ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1).isConnected
    ⟨0, mem_ball_self zero_lt_one⟩ |>.image _ hopen.continuous.continuousOn

theorem isSmoothEmbedding_scaled_closedCell_sphere_chart (m : ℕ)
    (φ : PartialDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1))
      (EuclideanSpace ℝ (Fin (m + 1)))
      (sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1) ∞)
    {R : ℝ} (hR : 0 < R) (hs : closedBall 0 R ⊆ φ.source) :
    _root_.Manifold.IsSmoothEmbedding (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞
      (fun x : ClosedCell (m + 1) => φ (R • x.val)) := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((m + 1) + 1))) = (m + 1) + 1) :=
    ⟨by simp⟩
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let L : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 R hR.ne')
  have hb := (closedCellInclusion_isSmoothEmbedding m).continuousLinearEquiv_comp L
  have hball (x : ClosedCell (m + 1)) : R • x.val ∈ closedBall (0 : E) R := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    exact (mul_le_mul_of_nonneg_left x.property hR.le).trans_eq (mul_one R)
  have hi : _root_.Manifold.IsImmersion (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞
      (fun x : ClosedCell (m + 1) => φ (R • x.val)) := by
    apply hb.isImmersion.isLocalDiffeomorphOn_comp
    intro y
    obtain ⟨x, hx⟩ := y.property
    exact φ.isLocalDiffeomorphAt _ _ _ (hx ▸ hs (hball x))
  refine ⟨hi, (hi.contMDiff.continuous.isClosedEmbedding ?_).isEmbedding⟩
  intro x y hxy
  apply hb.isEmbedding.injective
  exact φ.injOn (hs (hball x)) (hs (hball y)) hxy

end DifferentialGeometry.Topology.Handle
end
-- ====== end DifferentialGeometry/Topology/Handle/SphereEmbedding.lean ======
