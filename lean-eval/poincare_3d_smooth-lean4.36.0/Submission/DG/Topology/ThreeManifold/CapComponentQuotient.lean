-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/BallChartRestriction.lean, DifferentialGeometry/Topology/ThreeManifold/CapComponentBallChart.lean, DifferentialGeometry/Topology/ThreeManifold/CapComponentQuotient.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.ThreeManifold.ConnectedSum.Defs
import Submission.DG.Topology.Manifold.Components
import Submission.DG.Topology.Manifold.PartialDiffeomorph
import Submission.DG.Topology.ThreeManifold.CapBallChart
import Submission.DG.Topology.ThreeManifold.CutCapMarkedGraphBridge
import Mathlib.Topology.Homeomorph.Quotient
import Submission.DG.Topology.ThreeManifold.PairedBallGluing
import Submission.DG.Topology.ThreeManifold.UncappingProjection

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/BallChartRestriction.lean ======
section


set_option autoImplicit false
noncomputable section

open Set Manifold Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

namespace BallChart

variable {n : ℕ} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  (c : BallChart n I M) (U : TopologicalSpace.Opens M) (hU : c.chart.target ⊆ U)

include c hU in
private theorem restrictTarget_nonempty : Nonempty U :=
  ⟨⟨c.chart 0, hU (c.chart.map_source
    (c.closedBall_subset_source (Metric.mem_closedBall_self (by norm_num))))⟩⟩

private def restrictTargetChart :
    _root_.PartialDiffeomorph (𝓡 n) I (EuclideanSpace ℝ (Fin n)) U ∞ :=
  c.chart.trans (PartialDiffeomorph.subtypeVal (I := I) U (c.restrictTarget_nonempty U hU)).symm

private theorem restrictTargetChart_source : (c.restrictTargetChart U hU).source = c.chart.source := by
  change c.chart.source ∩ c.chart ⁻¹' (PartialDiffeomorph.subtypeVal (I := I) U (c.restrictTarget_nonempty U hU)).target = _
  have ht : (PartialDiffeomorph.subtypeVal (I := I) U (c.restrictTarget_nonempty U hU)).target = U :=
    U.openPartialHomeomorphSubtypeCoe_target _
  rw [ht]
  exact inter_eq_left.mpr fun x hx => hU (c.chart.map_source hx)

private theorem restrictTargetChart_target : (c.restrictTargetChart U hU).target =
    (Subtype.val : U → M) ⁻¹' c.chart.target := by
  change (PartialDiffeomorph.subtypeVal (I := I) U (c.restrictTarget_nonempty U hU)).source ∩
    (PartialDiffeomorph.subtypeVal (I := I) U (c.restrictTarget_nonempty U hU)) ⁻¹' c.chart.target = _
  have hs : (PartialDiffeomorph.subtypeVal (I := I) U (c.restrictTarget_nonempty U hU)).source = univ :=
    U.openPartialHomeomorphSubtypeCoe_source _
  rw [hs, univ_inter]
  rfl

def restrictTarget : BallChart n I U where
  chart := c.restrictTargetChart U hU
  closedBall_subset_source := by
    rw [c.restrictTargetChart_source U hU]
    exact c.closedBall_subset_source

@[simp] theorem restrictTarget_source : (c.restrictTarget U hU).chart.source = c.chart.source :=
  c.restrictTargetChart_source U hU

@[simp] theorem restrictTarget_target : (c.restrictTarget U hU).chart.target =
    (Subtype.val : U → M) ⁻¹' c.chart.target := c.restrictTargetChart_target U hU

theorem restrictTarget_apply {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ c.chart.source) :
    ((c.restrictTarget U hU).chart x).val = c.chart x := by
  let e := PartialDiffeomorph.subtypeVal (I := I) U (c.restrictTarget_nonempty U hU)
  have het : e.target = U := U.openPartialHomeomorphSubtypeCoe_target _
  have he : c.chart x ∈ e.target := by rw [het]; exact hU (c.chart.map_source hx)
  change (e.symm (c.chart x)).val = c.chart x
  exact e.right_inv' he


theorem restrictTarget_mfderiv {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ c.chart.source) :
    mfderiv (𝓡 n) I ((c.restrictTarget U hU).chart : EuclideanSpace ℝ (Fin n) → U) x =
      mfderiv (𝓡 n) I (c.chart : EuclideanSpace ℝ (Fin n) → M) x := by
  have heq : (fun y : EuclideanSpace ℝ (Fin n) => ((c.restrictTarget U hU).chart y).val)
      =ᶠ[𝓝 x] (c.chart : EuclideanSpace ℝ (Fin n) → M) := by
    filter_upwards [c.chart.open_source.mem_nhds hx] with y hy
    exact c.restrictTarget_apply U hU hy
  rw [← DifferentialGeometry.mfderiv_subtypeVal_comp]
  exact heq.mfderiv_eq

end BallChart

namespace OrientedBallChart

variable {M : ClosedOrientedManifold 3} (c : OrientedBallChart M)
  (K : ConnectedComponents M.Carrier) (hK : c.chart.target ⊆ M.componentSet K)

def component : OrientedBallChart (M.component K).toClosedOrientedManifold where
  toBallChart := c.toBallChart.restrictTarget (M.componentOpen K) hK
  preserves_orientation := by
    intro x hx
    have hx' : x ∈ c.chart.source :=
      (c.toBallChart.restrictTarget_source (M.componentOpen K) hK) ▸ hx
    have heq : (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv
        (PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
          (c.toBallChart.restrictTarget (M.componentOpen K) hK).chart hx) (by simp)).toLinearEquiv =
        (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv
          (PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ c.chart hx') (by simp)).toLinearEquiv := by
      ext v
      exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L v)
        (c.toBallChart.restrictTarget_mfderiv (M.componentOpen K) hK hx')
    erw [heq]
    have ho := c.preserves_orientation x hx'
    change _ = M.componentTangentOrientation K ((c.toBallChart.restrictTarget (M.componentOpen K) hK).chart x)
    rw [M.componentTangentOrientation_apply,
      c.toBallChart.restrictTarget_apply (M.componentOpen K) hK hx']
    exact ho

@[simp] theorem component_source : (c.component K hK).chart.source = c.chart.source :=
  c.toBallChart.restrictTarget_source (M.componentOpen K) hK

@[simp] theorem component_target : (c.component K hK).chart.target =
    (Subtype.val : (M.component K).Carrier → M.Carrier) ⁻¹' c.chart.target :=
  c.toBallChart.restrictTarget_target (M.componentOpen K) hK

theorem component_apply {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ c.chart.source) :
    ((c.component K hK).chart x).val = c.chart x :=
  c.toBallChart.restrictTarget_apply (M.componentOpen K) hK hx

end OrientedBallChart

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/BallChartRestriction.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/CapComponentBallChart.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SphericalCutCapTransition

universe u
local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

private theorem capBallChart_target_subset_componentSet (b : E.tubes.Boundary) :
    (E.capping.capBallChart b).chart.target ⊆ E.capped.componentSet (E.cutCapVertex b.1 b.2) := by
  rw [E.capping.capBallChart_target]
  rintro y ⟨x, _, rfl⟩
  exact E.capRange_subset_componentSet b.1 b.2 ⟨x, rfl⟩

def capComponentBallChart (b : E.tubes.Boundary) :
    OrientedBallChart (E.capped.component (E.cutCapVertex b.1 b.2)).toClosedOrientedManifold :=
  (E.capping.capBallChart b).component (E.cutCapVertex b.1 b.2)
    (E.capBallChart_target_subset_componentSet b)

@[simp] theorem capComponentBallChart_source (b : E.tubes.Boundary) :
    (E.capComponentBallChart b).chart.source = Metric.ball (0 : E3) 4 := by
  rw [capComponentBallChart, OrientedBallChart.component_source, E.capping.capBallChart_source]

@[simp] theorem capComponentBallChart_target (b : E.tubes.Boundary) :
    (E.capComponentBallChart b).chart.target =
      (Subtype.val : (E.capped.component (E.cutCapVertex b.1 b.2)).Carrier → E.capped.Carrier) ⁻¹'
        (E.capping.cap b '' {x : ClosedCell 3 | ‖x.val‖ < 1}) := by
  rw [capComponentBallChart, OrientedBallChart.component_target, E.capping.capBallChart_target]

theorem capComponentBallChart_apply (b : E.tubes.Boundary) {x : E3}
    (hx : x ∈ Metric.ball (0 : E3) 4) :
    ((E.capComponentBallChart b).chart x).val = (E.capping.capBallChart b).chart x := by
  apply OrientedBallChart.component_apply
  rwa [E.capping.capBallChart_source]

theorem capComponentBallChart_apply_closedBall (b : E.tubes.Boundary) {x : E3}
    (hx : x ∈ Metric.closedBall (0 : E3) 2) :
    ((E.capComponentBallChart b).chart x).val = (E.capping.capBallChart b).chart x :=
  E.capComponentBallChart_apply b (Metric.closedBall_subset_ball (by norm_num) hx)

theorem capComponentBallChart_image_closedBall (b : E.tubes.Boundary) :
    (Subtype.val : (E.capped.component (E.cutCapVertex b.1 b.2)).Carrier → E.capped.Carrier) ''
        ((E.capComponentBallChart b).chart '' Metric.closedBall (0 : E3) 2) =
      (E.capping.capBallChart b).chart '' Metric.closedBall (0 : E3) 2 := by
  erw [Set.image_image]
  apply Set.image_congr
  intro x hx
  exact E.capComponentBallChart_apply_closedBall b hx

theorem capComponentBallChart_signed_apply (b : E.tubes.Boundary) (x : E3)
    (hx : ‖(if b.2 then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) • x‖ < 1) :
    ((E.capComponentBallChart b).chart x).val =
      E.capping.cap b ⟨(if b.2 then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) • x, hx.le⟩ := by
  have hx4 : x ∈ Metric.ball (0 : E3) 4 := by
    rw [mem_ball_zero_iff]
    rw [norm_smul, Real.norm_eq_abs] at hx
    have habs : |if b.2 then (1 / 4 : ℝ) else -(1 / 4 : ℝ)| = 1 / 4 := by
      cases b.2 <;> norm_num
    rw [habs] at hx
    linarith
  rw [E.capComponentBallChart_apply b hx4]
  exact E.capping.capBallChart_apply b x hx

end DifferentialGeometry.Topology.SphericalCutCapTransition
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/CapComponentBallChart.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/CapComponentQuotient.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Metric

namespace DifferentialGeometry.Topology.SphericalCutCapTransition

universe u
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

private def capFlagMap (p : E.tubes.Index × Bool) (x : E3) :
    Σ K, (E.capped.component K).Carrier :=
  PairedBallGluing.flagMap E.capped.component E.cutCapVertex
    (fun e t => E.capComponentBallChart (e, t)) p x

private theorem capFlagMap_val (p : E.tubes.Index × Bool) (x : E3)
    (hx : x ∈ closedBall (0 : E3) 2) :
    E.capped.componentUnionHomeomorph (capFlagMap E p x) = (E.capping.capBallChart p).chart x :=
  E.capComponentBallChart_apply_closedBall p hx

theorem pairwise_disjoint_capComponentBallChart_image :
    Pairwise fun p q : E.tubes.Index × Bool =>
      Disjoint (PairedBallGluing.flagMap E.capped.component E.cutCapVertex
        (fun e t => E.capComponentBallChart (e, t)) p '' closedBall (0 : E3) 2)
      (PairedBallGluing.flagMap E.capped.component E.cutCapVertex
        (fun e t => E.capComponentBallChart (e, t)) q '' closedBall (0 : E3) 2) := by
  intro p q hpq
  rw [disjoint_left]
  rintro x ⟨y, hy, hyx⟩ ⟨z, hz, hzx⟩
  have h := congrArg E.capped.componentUnionHomeomorph (hyx.trans hzx.symm)
  change E.capped.componentUnionHomeomorph (capFlagMap E p y) =
    E.capped.componentUnionHomeomorph (capFlagMap E q z) at h
  rw [capFlagMap_val E p y hy, capFlagMap_val E q z hz] at h
  exact disjoint_left.mp (E.capping.pairwise_disjoint_capBallChart_closedBall hpq)
    ⟨y, hy, h⟩ ⟨z, hz, rfl⟩

private theorem capFlagMap_holes (x : Σ K, (E.capped.component K).Carrier) :
    x ∈ ⋃ p, capFlagMap E p '' ball (0 : E3) 1 ↔
      E.capped.componentUnionHomeomorph x ∈
        ⋃ p, (E.capping.capBallChart p).chart '' ball (0 : E3) 1 := by
  have hball : ball (0 : E3) 1 ⊆ closedBall (0 : E3) 2 :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  constructor
  · intro hx
    obtain ⟨p, y, hy, rfl⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨p, y, hy, (capFlagMap_val E p y (hball hy)).symm⟩
  · intro hx
    obtain ⟨p, y, hy, hyx⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨p, y, hy, E.capped.componentUnionHomeomorph.injective
      ((capFlagMap_val E p y (hball hy)).trans hyx)⟩

def puncturedCapComponentHomeomorph :
    (Σ K, PairedBallGluing.PuncturedFactor E.capped.component E.cutCapVertex
      (fun e t => E.capComponentBallChart (e, t)) K) ≃ₜ
    {x : E.capped.Carrier // x ∉ ⋃ p, (E.capping.capBallChart p).chart '' ball (0 : E3) 1} := by
  let X := fun K => PairedBallGluing.PuncturedFactor E.capped.component E.cutCapVertex
    (fun e t => E.capComponentBallChart (e, t)) K
  let Y := {x : E.capped.Carrier // x ∉
    ⋃ p, (E.capping.capBallChart p).chart '' ball (0 : E3) 1}
  letI : ∀ K, TopologicalSpace (X K) := fun K => inferInstanceAs
    (TopologicalSpace (PairedBallGluing.PuncturedFactor E.capped.component E.cutCapVertex
      (fun e t => E.capComponentBallChart (e, t)) K))
  let f : (Σ K, X K) → Y := fun x =>
    ⟨x.snd.val.val, fun h => x.snd.property ((capFlagMap_holes E ⟨x.fst, x.snd.val⟩).mpr h)⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    apply continuous_sigma
    intro K
    have hinner : Continuous (fun x : X K => x.val) := continuous_subtype_val
    have houter : Continuous (fun x : (E.capped.component K).Carrier => x.val) :=
      continuous_subtype_val
    exact houter.comp hinner
  have hi : Function.Injective f := by
    rintro ⟨K, x⟩ ⟨L,y⟩ h
    have hval : x.val.val = y.val.val := congrArg Subtype.val h
    have hK : K = L := x.val.property.symm.trans
      ((congrArg ConnectedComponents.mk hval).trans y.val.property)
    subst L
    have hxy : x = y := Subtype.ext (Subtype.ext hval)
    subst y
    rfl
  have hs : Function.Surjective f := by
    intro y
    let K := ConnectedComponents.mk y.val
    let x : (E.capped.component K).Carrier := ⟨y.val, rfl⟩
    have hx : (⟨K, x⟩ : Σ K, (E.capped.component K).Carrier) ∉
        ⋃ p, capFlagMap E p '' ball (0 : E3) 1 := fun h => y.property
          ((capFlagMap_holes E ⟨K, x⟩).mp h)
    exact ⟨⟨K, ⟨x, hx⟩⟩, rfl⟩
  letI : ∀ K, CompactSpace (X K) := fun K => by
    apply (isCompact_iff_compactSpace (s := {x : (E.capped.component K).Carrier |
      Sigma.mk K x ∉ ⋃ p, PairedBallGluing.flagMap E.capped.component E.cutCapVertex
        (fun e t => E.capComponentBallChart (e, t)) p '' ball (0 : E3) 1})).mp
    apply IsClosed.isCompact
    have hopen : IsOpen {x : (E.capped.component K).Carrier |
        (⟨K, x⟩ : Σ K, (E.capped.component K).Carrier) ∈
          ⋃ p, capFlagMap E p '' ball (0 : E3) 1} := by
      have heq : {x : (E.capped.component K).Carrier |
          (⟨K, x⟩ : Σ K, (E.capped.component K).Carrier) ∈
            ⋃ p, capFlagMap E p '' ball (0 : E3) 1} =
          (Subtype.val : (E.capped.component K).Carrier → E.capped.Carrier) ⁻¹'
            (⋃ p, (E.capping.capBallChart p).chart '' ball (0 : E3) 1) := by
        ext x
        exact capFlagMap_holes E ⟨K, x⟩
      rw [heq]
      exact (isOpen_iUnion fun p => (E.capping.capBallChart
          p).toBallChart.isOpen_chart_image_ball).preimage
        continuous_subtype_val
    exact hopen.isClosed_compl
  let := E.capped.finite_components
  let := Fintype.ofFinite (ConnectedComponents E.capped.Carrier)
  exact IsHomeomorph.homeomorph f (isHomeomorph_iff_continuous_bijective.mpr ⟨hf, hi, hs⟩)

@[simp] theorem puncturedCapComponentHomeomorph_val
    (x : Σ K, PairedBallGluing.PuncturedFactor E.capped.component E.cutCapVertex
      (fun e t => E.capComponentBallChart (e, t)) K) :
    (E.puncturedCapComponentHomeomorph x).val = x.snd.val.val := rfl


private abbrev S2 := sphere (0 : E3) 1

private abbrev hd := E.pairwise_disjoint_capComponentBallChart_image

private theorem puncturedCapComponentHomeomorph_boundary (a : E.tubes.Index) (t : Bool) (z : S2) :
    E.puncturedCapComponentHomeomorph
      ⟨E.cutCapVertex a t, PairedBallGluing.boundaryPoint E.capped.component E.cutCapVertex
        (fun a t => E.capComponentBallChart (a, t)) (hd E) a t z⟩ =
      E.capping.puncturedCapBoundary (a, t) z := by
  apply Subtype.ext
  exact (E.capComponentBallChart_apply_closedBall (a, t)
    (sphere_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)) z.property)).trans
    (E.capping.puncturedCapBoundary_val (a, t) z).symm

private theorem puncturedCapping_symm_boundary (a : E.tubes.Index) (t : Bool) (z : S2) :
    E.capping.puncturedCappingHomeomorph.symm (E.capping.puncturedCapBoundary (a, t) z) =
      E.capping.innerCapBoundary a t (if t then z else -z) :=
  E.capping.puncturedCappingHomeomorph.symm_apply_apply _

private theorem boundaryAttachment_apply (z : S2) : boundaryAttachment.val z = -z := rfl

def pairedBallUncappingHomeomorph :
    Quot (fun x y => ∃ a, PairedBallGluing.seamRel E.capped.component E.cutCapVertex
      (fun a t => E.capComponentBallChart (a, t)) (hd E) a boundaryAttachment x y) ≃ₜ
      E.capping.UncappingQuotient := by
  let J := E.puncturedCapComponentHomeomorph.trans E.capping.puncturedCappingHomeomorph.symm
  have hB (a : E.tubes.Index) (t : Bool) (z : S2) :
      J ⟨E.cutCapVertex a t, PairedBallGluing.boundaryPoint E.capped.component E.cutCapVertex
        (fun a t => E.capComponentBallChart (a, t)) (hd E) a t z⟩ =
      E.capping.innerCapBoundary a t (if t then z else -z) := by
    change E.capping.puncturedCappingHomeomorph.symm (E.puncturedCapComponentHomeomorph _) = _
    rw [puncturedCapComponentHomeomorph_boundary, puncturedCapping_symm_boundary]
  apply Homeomorph.Quot.congr J
  intro x y
  constructor
  · rintro ⟨a, z, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨a, -z, Or.inl ⟨hB a false z, by
        simpa only [ite_true, boundaryAttachment_apply] using
          hB a true (boundaryAttachment.val z)⟩⟩
    · exact ⟨a, -z, Or.inr ⟨hB a false z, by
        simpa only [ite_true, boundaryAttachment_apply] using
          hB a true (boundaryAttachment.val z)⟩⟩
  · rintro ⟨a, z, h | h⟩
    · refine ⟨a, -z, Or.inl ⟨J.injective ?_, J.injective ?_⟩⟩
      · exact h.1.trans (by simpa using (hB a false (-z)).symm)
      · exact h.2.trans (by simpa only [boundaryAttachment_apply, neg_neg, ite_true] using
          (hB a true (boundaryAttachment.val (-z))).symm)
    · refine ⟨a, -z, Or.inr ⟨J.injective ?_, J.injective ?_⟩⟩
      · exact h.1.trans (by simpa using (hB a false (-z)).symm)
      · exact h.2.trans (by simpa only [boundaryAttachment_apply, neg_neg, ite_true] using
          (hB a true (boundaryAttachment.val (-z))).symm)

@[simp] theorem pairedBallUncappingHomeomorph_mk
    (x : Σ K, PairedBallGluing.PuncturedFactor E.capped.component E.cutCapVertex
      (fun a t => E.capComponentBallChart (a, t)) K) :
    E.pairedBallUncappingHomeomorph (Quot.mk _ x) =
      E.capping.uncappingProjection (E.puncturedCapComponentHomeomorph x) := rfl

end DifferentialGeometry.Topology.SphericalCutCapTransition
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/CapComponentQuotient.lean ======
