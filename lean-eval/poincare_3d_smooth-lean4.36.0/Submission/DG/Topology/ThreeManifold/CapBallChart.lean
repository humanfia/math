-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/ClosedBall/BallChart.lean, DifferentialGeometry/Topology/ThreeManifold/CapBallChart.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Manifold.ClosedBall.Coordinates
import Submission.DG.Topology.Manifold.InverseFunction.ContDiffOn
import Submission.DG.Topology.Manifold.InjectiveLocalDiffeomorph
import Submission.DG.Topology.Manifold.BallChart.Defs
import Submission.DG.Topology.ThreeManifold.CutCap
import Submission.DG.Topology.ThreeManifold.ConnectedSum.Defs

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/ClosedBall/BallChart.lean ======
section


set_option autoImplicit false
noncomputable section

open Set Manifold Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

variable {m : ℕ}
local notation "EuN" => EuclideanSpace ℝ (Fin (m + 1))
private local instance closedCellCharts : ChartedSpace (EuclideanHalfSpace (m + 1)) (ClosedCell (m + 1)) :=
  Handle.closedCellChartedSpaceSucc m
private local instance closedCellSmooth : IsManifold (𝓡∂ (m + 1)) ∞ (ClosedCell (m + 1)) :=
  Handle.closedCellIsManifold m

private def closedCellInsertion (x : EuN) : ClosedCell (m + 1) :=
  if hx : ‖x‖ ≤ 1 then ⟨x, hx⟩ else ⟨0, by simp⟩

private theorem closedCellInsertion_val {x : EuN} (hx : ‖x‖ < 1) :
    (closedCellInsertion x).val = x := by
  rw [closedCellInsertion, dite_eq_left hx.le]

private theorem closedCellInsertion_eventually {x : EuN} (hx : ‖x‖ < 1) :
    (Subtype.val : ClosedCell (m + 1) → EuN) ∘ closedCellInsertion =ᶠ[𝓝 x] id := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
  exact closedCellInsertion_val hy

private theorem closedCellInsertion_contMDiffAt {x : EuN} (hx : ‖x‖ < 1) :
    ContMDiffAt (𝓡 (m + 1)) (𝓡∂ (m + 1)) ∞ closedCellInsertion x := by
  have hi := closedCellInsertion_eventually hx
  apply (ContMDiffAt.iff_comp_isImmersionAt
    ((isSmoothEmbedding_closedCell_inclusion m).isImmersion.isImmersionAt
      (closedCellInsertion x))).mpr
  refine ⟨?_, hi.contMDiffAt_iff.mpr contMDiffAt_id⟩
  exact _root_.Topology.IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr (continuousAt_id.congr hi.symm)

private theorem closedCellInsertion_injective_mfderiv {x : EuN} (hx : ‖x‖ < 1) :
    Function.Injective (mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) closedCellInsertion x) := by
  have hc := mfderiv_comp x
    ((isSmoothEmbedding_closedCell_inclusion m).contMDiff.mdifferentiableAt (by simp))
    ((closedCellInsertion_contMDiffAt hx).mdifferentiableAt (by simp))
  rw [(closedCellInsertion_eventually hx).mfderiv_eq, mfderiv_id] at hc
  intro v w hvw
  have h := congrArg (mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1))
    (Subtype.val : ClosedCell (m + 1) → EuN) (closedCellInsertion x)) hvw
  have heq (u : TangentSpace (𝓡 (m + 1)) x) :=
    congrArg (fun L : EuN →L[ℝ] EuN => L u) hc
  exact (heq v).trans (h.trans (heq w).symm)

section Embedding

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) N]
  [IsManifold (𝓡 (m + 1)) ∞ N]

theorem exists_partialDiffeomorph_of_closedCell_embedding
    (f : ClosedCell (m + 1) → N)
    (hf : IsSmoothEmbedding (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ f) :
    ∃ φ : PartialDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1)) EuN N ∞,
      φ.source = Metric.ball 0 1 ∧
      φ.target = f '' {x : ClosedCell (m + 1) | ‖x.val‖ < 1} ∧
      ∀ (x : EuN) (hx : ‖x‖ < 1), φ x = f ⟨x, hx.le⟩ := by
  let g : EuN → N := f ∘ closedCellInsertion
  have hs : ContMDiffOn (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ g (Metric.ball 0 1) := by
    intro x hx
    have hx' : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    exact (hf.contMDiff.contMDiffAt.comp x (closedCellInsertion_contMDiffAt hx')).contMDiffWithinAt
  have hlocal : IsLocalDiffeomorphOn (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ g
      (Metric.ball 0 1) := by
    intro x
    have hx : ‖x.val‖ < 1 := mem_ball_zero_iff.mp x.property
    have hder : Function.Injective (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) g x.val) := by
      rw [show g = f ∘ closedCellInsertion from rfl,
        mfderiv_comp x.val (hf.contMDiff.mdifferentiableAt (by simp))
          ((closedCellInsertion_contMDiffAt hx).mdifferentiableAt (by simp))]
      exact ((hf.isImmersion.isImmersionAt _).mfderiv_injective (by simp)).comp
        (closedCellInsertion_injective_mfderiv hx)
    let D : EuN →L[ℝ] EuN := mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) g x.val
    have hD : Function.Injective D := hder
    let A : EuN ≃L[ℝ] EuN :=
      (D.toLinearMap.linearEquivOfInjective hD rfl).toContinuousLinearEquiv
    exact isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv g hs Metric.isOpen_ball
      x.val x.property A
      ((hs.contMDiffAt (Metric.isOpen_ball.mem_nhds x.property)).mdifferentiableAt
        (by simp)).hasMFDerivAt
  have hinj : Set.InjOn g (Metric.ball 0 1) := by
    intro x hx y hy h
    have hx' : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hy' : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
    have h' := congrArg Subtype.val (hf.isEmbedding.injective h)
    simpa only [closedCellInsertion_val hx', closedCellInsertion_val hy'] using h'
  obtain ⟨φ, hsource, htarget, hφ⟩ := exists_partialDiffeomorph_of_injOn
    Metric.isOpen_ball hlocal hinj
  refine ⟨φ, hsource, ?_, ?_⟩
  · rw [htarget]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
      exact ⟨closedCellInsertion x, by
        change ‖(closedCellInsertion x).val‖ < 1
        rwa [closedCellInsertion_val hx'], rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x.val, by simpa [Metric.mem_ball, dist_zero_right] using hx, ?_⟩
      change f (closedCellInsertion x.val) = f x
      congr 1
      exact Subtype.ext (closedCellInsertion_val hx)
  · intro x hx
    rw [hφ]
    change f (closedCellInsertion x) = f ⟨x, hx.le⟩
    congr 1
    exact Subtype.ext (closedCellInsertion_val hx)

theorem exists_partialDiffeomorph_smul_of_closedCell_embedding
    (f : ClosedCell (m + 1) → N)
    (hf : IsSmoothEmbedding (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ f)
    (r : ℝ) (hr : 0 < r) :
    ∃ φ : PartialDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1)) EuN N ∞,
      φ.source = Metric.ball 0 r⁻¹ ∧
      φ.target = f '' {x : ClosedCell (m + 1) | ‖x.val‖ < 1} ∧
      ∀ (x : EuN) (hx : ‖r • x‖ < 1), φ x = f ⟨r • x, hx.le⟩ := by
  obtain ⟨φ, hsource, htarget, hφ⟩ := exists_partialDiffeomorph_of_closedCell_embedding f hf
  let A : EuN ≃L[ℝ] EuN :=
    (LinearEquiv.smulOfNeZero ℝ EuN r hr.ne').toContinuousLinearEquiv
  let ψ := A.toDiffeomorph.toPartialDiffeomorph.trans φ
  refine ⟨ψ, ?_, ?_, ?_⟩
  · change Set.univ ∩ A ⁻¹' φ.source = Metric.ball 0 r⁻¹
    rw [hsource, Set.univ_inter]
    ext x
    change (r • x ∈ Metric.ball (0 : EuN) 1) ↔ x ∈ Metric.ball 0 r⁻¹
    simp only [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    rw [← one_div, lt_div_iff₀ hr, mul_comm]
  · change φ.target ∩ φ.symm ⁻¹' Set.univ = _
    rw [Set.preimage_univ, Set.inter_univ, htarget]
  · intro x hx
    exact hφ (r • x) hx

theorem exists_ballChart_of_closedCell_embedding
    (f : ClosedCell (m + 1) → N)
    (hf : IsSmoothEmbedding (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ f)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) :
    ∃ c : BallChart (m + 1) (𝓡 (m + 1)) N,
      c.chart.source = Metric.ball 0 r⁻¹ ∧
      c.chart.target = f '' {x : ClosedCell (m + 1) | ‖x.val‖ < 1} ∧
      ∀ (x : EuN) (hx : ‖r • x‖ < 1), c.chart x = f ⟨r • x, hx.le⟩ := by
  obtain ⟨φ, hs, ht, hφ⟩ := exists_partialDiffeomorph_smul_of_closedCell_embedding f hf r hr
  have hR : (2 : ℝ) < r⁻¹ := by
    rw [← one_div, lt_div_iff₀ hr]
    linarith
  let c : BallChart (m + 1) (𝓡 (m + 1)) N :=
    ⟨φ, by
      rw [hs]
      exact Metric.closedBall_subset_ball hR⟩
  exact ⟨c, hs, ht, hφ⟩

theorem exists_ballChart_quarter_of_closedCell_embedding
    (f : ClosedCell (m + 1) → N)
    (hf : IsSmoothEmbedding (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ f) :
    ∃ c : BallChart (m + 1) (𝓡 (m + 1)) N,
      c.chart.source = Metric.ball 0 4 ∧
      c.chart.target = f '' {x : ClosedCell (m + 1) | ‖x.val‖ < 1} ∧
      ∀ (x : EuN) (hx : ‖(1 / 4 : ℝ) • x‖ < 1),
        c.chart x = f ⟨(1 / 4 : ℝ) • x, hx.le⟩ := by
  simpa only [one_div, inv_inv] using
    exists_ballChart_of_closedCell_embedding f hf (1 / 4) (by norm_num) (by norm_num)

end Embedding

private theorem mfderiv_closedCellInsertion {x : EuN} (hx : ‖x‖ < 1) :
    mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) closedCellInsertion x =
      ContinuousLinearMap.id ℝ EuN := by
  have hc := mfderiv_comp x
    ((isSmoothEmbedding_closedCell_inclusion m).contMDiff.mdifferentiableAt (by simp))
    ((closedCellInsertion_contMDiffAt hx).mdifferentiableAt (by simp))
  have hxi : ‖(closedCellInsertion x).val‖ < 1 := by
    rwa [closedCellInsertion_val hx]
  rw [(closedCellInsertion_eventually hx).mfderiv_eq, mfderiv_id,
    mfderiv_closedCell_inclusion_of_norm_lt_one hxi] at hc
  ext v
  exact (congrArg (fun L : EuN →L[ℝ] EuN => L v) hc).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

theorem mfderiv_eq_of_eq_closedCell_smul
    {f : ClosedCell (m + 1) → N} {F : EuN → N} {r : ℝ} {x : EuN}
    (hx : ‖r • x‖ < 1)
    (hf : MDifferentiableAt (𝓡∂ (m + 1)) I f ⟨r • x, hx.le⟩)
    (hF : ∀ (y : EuN) (hy : ‖r • y‖ < 1), F y = f ⟨r • y, hy.le⟩)
    (v : EuN) :
    mfderiv (𝓡 (m + 1)) I F x v =
      mfderiv (𝓡∂ (m + 1)) I f ⟨r • x, hx.le⟩ (r • v) := by
  have hins : closedCellInsertion (r • x) = (⟨r • x, hx.le⟩ : ClosedCell (m + 1)) :=
    Subtype.ext (closedCellInsertion_val hx)
  have hf' : MDifferentiableAt (𝓡∂ (m + 1)) I f (closedCellInsertion (r • x)) := by
    rw [hins]
    exact hf
  have hs : MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 1)) (fun y : EuN => r • y) x :=
    mdifferentiableAt_iff_differentiableAt.mpr ((hasFDerivAt_id x).const_smul r).differentiableAt
  have hk := (closedCellInsertion_contMDiffAt hx).mdifferentiableAt (by simp)
  have heq : F =ᶠ[𝓝 x] (fun y => f (closedCellInsertion (r • y))) := by
    have hscale : Continuous (fun y : EuN => r • y) := continuous_id.const_smul r
    have hopen : IsOpen {y : EuN | ‖r • y‖ < 1} :=
      isOpen_lt hscale.norm continuous_const
    filter_upwards [hopen.mem_nhds hx] with y hy
    change ‖r • y‖ < 1 at hy
    simpa only [closedCellInsertion, dite_eq_left hy.le] using hF y hy
  have hscale : mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (fun y : EuN => r • y) x v = r • v := by
    have hd : (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1))
        (fun y : EuN => r • y) x : EuN →L[ℝ] EuN) = r • ContinuousLinearMap.id ℝ EuN := by
      rw [mfderiv_eq_fderiv]
      exact ((hasFDerivAt_id x).const_smul r).fderiv
    exact congrArg (fun L : EuN →L[ℝ] EuN => L v) hd
  have hk_apply (w : EuN) :
      mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) closedCellInsertion (r • x) w = w :=
    congrArg (fun L : EuN →L[ℝ] EuN => L w) (mfderiv_closedCellInsertion hx)
  have hinner : mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1))
      (closedCellInsertion ∘ fun y : EuN => r • y) x v = r • v := by
    have h := mfderiv_comp_apply x hk hs v
    exact h.trans ((hk_apply _).trans hscale)
  have hmain := mfderiv_comp_apply x hf' (hk.comp x hs) v
  rw [hinner] at hmain
  have hpoint := congrArg
    (fun y : ClosedCell (m + 1) => (mfderiv (𝓡∂ (m + 1)) I f y : EuN →L[ℝ] E) (r • v)) hins
  have heqm : (mfderiv (𝓡 (m + 1)) I F x : EuN →L[ℝ] E) =
      mfderiv (𝓡 (m + 1)) I (f ∘ (closedCellInsertion ∘ fun y : EuN => r • y)) x :=
    heq.mfderiv_eq
  exact (congrArg (fun L : EuN →L[ℝ] E => L v) heqm).trans (hmain.trans hpoint)

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/ClosedBall/BallChart.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/CapBallChart.lean ======
section


noncomputable section

open Manifold Module
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCapping

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

local instance : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  Handle.closedCellChartedSpaceSucc 2
local instance : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) := Handle.closedCellIsManifold 2

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

private theorem cap_mfderiv_orientation (b : T.Boundary) (x : ClosedCell 3) (hx : ‖x.val‖ < 1) :
    ∃ hj : Function.Bijective (mfderiv (𝓡∂ 3) (𝓡 3) (C.cap b) x),
      Orientation.map (Fin 3)
        (LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) (𝓡 3) (C.cap b) x).toLinearMap hj)
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation =
          (if b.2 then (1 : ℝˣ) else -1) • N.orientation.orientation (C.cap b x) := by
  have hint : (𝓡∂ 3).IsInteriorPoint x := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    change x ∉ (𝓡∂ 3).boundary (ClosedCell 3)
    rw [Manifold.closedCell_boundary_eq_sphere 2]
    exact ne_of_lt hx
  obtain ⟨hi, hj, h⟩ := C.cap_positive b x hint
  refine ⟨hj, ?_⟩
  have heq : (LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) (𝓡 3)
      (Subtype.val : ClosedCell 3 → E3) x).toLinearMap hi).symm.trans
      (LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) (𝓡 3) (C.cap b) x).toLinearMap hj) =
      LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) (𝓡 3) (C.cap b) x).toLinearMap hj := by
    have hinc : LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) (𝓡 3)
        (Subtype.val : ClosedCell 3 → E3) x).toLinearMap hi = LinearEquiv.refl ℝ E3 := by
      ext v
      exact congrArg (fun L : E3 →L[ℝ] E3 => L v)
        (Manifold.mfderiv_closedCell_inclusion_of_norm_lt_one hx)
    rw [hinc]
    rfl
  rwa [heq] at h

private theorem cap_mfderiv_signed_scale_orientation (b : T.Boundary)
    (x : ClosedCell 3) (hx : ‖x.val‖ < 1) (r : ℝ) (hr : 0 < r) :
    ∃ hj : Function.Bijective (mfderiv (𝓡∂ 3) (𝓡 3) (C.cap b) x),
      Orientation.map (Fin 3)
        ((LinearEquiv.smulOfNeZero ℝ E3 (if b.2 then r else -r)
          (by cases b.2 <;> simp [ne_of_gt hr])).trans
          (LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) (𝓡 3) (C.cap b) x).toLinearMap hj))
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation =
          N.orientation.orientation (C.cap b x) := by
  obtain ⟨hj, h⟩ := C.cap_mfderiv_orientation b x hx
  refine ⟨hj, ?_⟩
  erw [Topology.orientation_map_trans]
  cases hb : b.2 with
  | true =>
    simp only [hb, ite_true, one_smul] at h ⊢
    rw [Topology.orientation_map_smulOfNeZero_pos r hr]
    exact h
  | false =>
    simp only [hb, Bool.false_eq_true, ite_false] at h ⊢
    erw [Module.Ray.neg_units_smul, one_smul] at h
    have hs : Orientation.map (Fin 3)
        (LinearEquiv.smulOfNeZero ℝ E3 (-r) (neg_ne_zero.mpr (ne_of_gt hr)))
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation =
        -(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation := by
      apply (Orientation.map_eq_neg_iff_det_neg _ _ (by simp)).mpr
      change LinearMap.det ((-r) • (LinearMap.id : E3 →ₗ[ℝ] E3)) < 0
      rw [LinearMap.det_smul, LinearMap.det_id]
      norm_num
      rw [show (-r : ℝ) ^ 3 = -(r ^ 3) by ring]
      exact neg_lt_zero.mpr (pow_pos hr 3)
    rw [hs]
    erw [Orientation.map_neg, h, neg_neg]

theorem exists_orientedBallChart_cap (b : T.Boundary) :
    ∃ c : OrientedBallChart N,
      c.chart.source = Metric.ball 0 4 ∧
      c.chart.target = C.cap b '' {x : ClosedCell 3 | ‖x.val‖ < 1} ∧
      ∀ (x : E3) (hx : ‖(if b.2 then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) • x‖ < 1),
        c.chart x = C.cap b ⟨(if b.2 then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) • x, hx.le⟩ := by
  obtain ⟨φ, hsource, htarget, hφ⟩ :=
    Manifold.exists_partialDiffeomorph_of_closedCell_embedding (C.cap b) (C.cap_embedding b)
  let r : ℝ := if b.2 then 1 / 4 else -(1 / 4)
  have hr : r ≠ 0 := by dsimp only [r]; cases b.2 <;> norm_num
  let A : E3 ≃L[ℝ] E3 := (LinearEquiv.smulOfNeZero ℝ E3 r hr).toContinuousLinearEquiv
  let ψ := A.toDiffeomorph.toPartialDiffeomorph.trans φ
  have hs : ψ.source = Metric.ball 0 4 := by
    change Set.univ ∩ A ⁻¹' φ.source = _
    rw [hsource, Set.univ_inter]
    ext x
    change r • x ∈ Metric.ball (0 : E3) 1 ↔ x ∈ Metric.ball 0 4
    simp only [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
    have habs : |r| = 1 / 4 := by dsimp only [r]; cases b.2 <;> norm_num
    rw [habs]
    constructor <;> intro h <;> linarith
  have ht : ψ.target = C.cap b '' {x : ClosedCell 3 | ‖x.val‖ < 1} := by
    change φ.target ∩ φ.symm ⁻¹' Set.univ = _
    rw [Set.preimage_univ, Set.inter_univ, htarget]
  have hψ (x : E3) (hx : ‖r • x‖ < 1) : ψ x = C.cap b ⟨r • x, hx.le⟩ :=
    hφ (r • x) hx
  let c : BallChart 3 (𝓡 3) N.Carrier :=
    ⟨ψ, by rw [hs]; exact Metric.closedBall_subset_ball (by norm_num)⟩
  have hor : ∀ x, ∀ hx : x ∈ ψ.source,
      Orientation.map (Fin 3)
        (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv
          (PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ hx) (by simp)).toLinearEquiv
        (((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map
          (NormedSpace.fromTangentSpace x).symm.toLinearEquiv).orientation) =
        N.orientation.orientation (ψ x) := by
    intro x hx
    have hx' : ‖r • x‖ < 1 := by
      have hnorm : ‖x‖ < 4 := by rwa [hs, mem_ball_zero_iff] at hx
      rw [norm_smul, Real.norm_eq_abs]
      have habs : |r| = 1 / 4 := by dsimp only [r]; cases b.2 <;> norm_num
      rw [habs]
      linarith
    let y : ClosedCell 3 := ⟨r • x, hx'.le⟩
    obtain ⟨hj, hp⟩ := C.cap_mfderiv_signed_scale_orientation b y hx' (1 / 4) (by norm_num)
    have hder (v : E3) : mfderiv (𝓡 3) (𝓡 3) ψ x v =
        mfderiv (𝓡∂ 3) (𝓡 3) (C.cap b) y (r • v) :=
      Manifold.mfderiv_eq_of_eq_closedCell_smul hx'
        ((C.cap_embedding b).contMDiff.mdifferentiableAt (by simp)) hψ v
    have heq : (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv
        (PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ hx) (by simp)).toLinearEquiv =
        (LinearEquiv.smulOfNeZero ℝ E3 r hr).trans
          (LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) (𝓡 3) (C.cap b) y).toLinearMap hj) := by
      ext v
      exact hder v
    change Orientation.map (Fin 3) _ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation = _
    erw [heq]
    rw [hψ x hx']
    exact hp
  exact ⟨⟨c, hor⟩, hs, ht, hψ⟩

def capBallChart (b : T.Boundary) : OrientedBallChart N :=
  (C.exists_orientedBallChart_cap b).choose

@[simp] theorem capBallChart_source (b : T.Boundary) :
    (C.capBallChart b).chart.source = Metric.ball 0 4 :=
  (C.exists_orientedBallChart_cap b).choose_spec.1

@[simp] theorem capBallChart_target (b : T.Boundary) :
    (C.capBallChart b).chart.target = C.cap b '' {x : ClosedCell 3 | ‖x.val‖ < 1} :=
  (C.exists_orientedBallChart_cap b).choose_spec.2.1

theorem capBallChart_apply (b : T.Boundary) (x : E3)
    (hx : ‖(if b.2 then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) • x‖ < 1) :
    (C.capBallChart b).chart x =
      C.cap b ⟨(if b.2 then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) • x, hx.le⟩ :=
  (C.exists_orientedBallChart_cap b).choose_spec.2.2 x hx

private theorem norm_cap_scale_lt_one (b : T.Boundary) (x : E3)
    (hx : x ∈ Metric.closedBall (0 : E3) 2) :
    ‖(if b.2 then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) • x‖ < 1 := by
  have hn : ‖x‖ ≤ 2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  rw [norm_smul, Real.norm_eq_abs]
  have ha : |if b.2 then (1 / 4 : ℝ) else -(1 / 4 : ℝ)| = 1 / 4 := by
    cases b.2 <;> norm_num
  rw [ha]
  linarith

theorem capBallChart_closedBall_subset_range_cap (b : T.Boundary) :
    (C.capBallChart b).chart '' Metric.closedBall (0 : E3) 2 ⊆ Set.range (C.cap b) := by
  rintro y ⟨x, hx, rfl⟩
  exact ⟨⟨(if b.2 then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) • x,
    (norm_cap_scale_lt_one b x hx).le⟩, (C.capBallChart_apply b x (norm_cap_scale_lt_one b x hx)).symm⟩

theorem pairwise_disjoint_capBallChart_closedBall :
    Pairwise fun b b' : T.Boundary => Disjoint
      ((C.capBallChart b).chart '' Metric.closedBall (0 : E3) 2)
      ((C.capBallChart b').chart '' Metric.closedBall (0 : E3) 2) :=
  fun _ _ hne => (C.cap_disjoint hne).mono
    (C.capBallChart_closedBall_subset_range_cap _) (C.capBallChart_closedBall_subset_range_cap _)

theorem disjoint_capBallChart_closedBall_core (b : T.Boundary) :
    Disjoint ((C.capBallChart b).chart '' Metric.closedBall (0 : E3) 2)
      (Set.range C.coreInclusion) := by
  apply Set.disjoint_left.mpr
  rintro y ⟨x, hx, rfl⟩ hy
  let p : ClosedCell 3 := ⟨(if b.2 then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) • x,
    (norm_cap_scale_lt_one b x hx).le⟩
  have hp : (C.capBallChart b).chart x = C.cap b p :=
    C.capBallChart_apply b x (norm_cap_scale_lt_one b x hx)
  rw [hp] at hy
  have hboth : C.cap b p ∈ Set.range C.coreInclusion ∩ Set.range (C.cap b) :=
    ⟨hy, ⟨p, rfl⟩⟩
  rw [C.core_cap_intersection b] at hboth
  obtain ⟨z, hz⟩ := hboth
  have hcap : C.cap b (sphereToClosedCell ((C.attaching b).symm z)) = C.cap b p := by
    rw [C.boundary_eq b ((C.attaching b).symm z), Diffeomorph.apply_symm_apply]
    exact hz
  have heq := congrArg (fun q : ClosedCell 3 => ‖q.val‖) ((C.cap_embedding b).isEmbedding.injective hcap)
  have hz1 : ‖(sphereToClosedCell ((C.attaching b).symm z)).val‖ = 1 := by
    exact mem_sphere_zero_iff_norm.mp ((C.attaching b).symm z).property
  rw [hz1] at heq
  have hlt : ‖p.val‖ < 1 := norm_cap_scale_lt_one b x hx
  linarith

end DifferentialGeometry.Topology.SphericalCapping
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/CapBallChart.lean ======
