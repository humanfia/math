-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Order/InfimumAddition.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/SurvivorLocalFlow.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/SurvivorMetricSeam.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/EventAction.lean, DifferentialGeometry/Geometry/Metric/CurveEnergy/FiniteChain.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Estimates/FiniteChain.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/Action/Basic.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Bounds.Lattice
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Monoid.WithTop
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.SurvivorChartMetric
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Solutions.LocalPullback
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Seam
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalClosedSolution
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.SlabJointSmoothness
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Minimizer.RegularizedRepresentation
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.FamilyContinuity
import Submission.DG.Analysis.Integration.Measure.Riemannian.Properties
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Minimizer.CompactSublevel
import Submission.DG.Geometry.Metric.Family.Pullback
import Submission.DG.Topology.Manifold.LocalDiffeomorph.IntervalLift
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.LocalPullback
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CarrierActionJoin
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Estimates.Curvature
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Continuity.CarrierBaseTime
import Mathlib.Analysis.Real.Sqrt
import Submission.DG.Geometry.Metric.CurveEnergy
import Submission.DG.Analysis.Integration.Integral.Comparison
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Submission.DG.Topology.Embedding.CompactFrontier
import Submission.DG.Topology.FirstExit
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.CurvatureMetricComparison
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Restriction
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Joining
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryPartition
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Defs

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Order/InfimumAddition.lean ======
section


namespace WithTop

theorem sInf_coe_image_add {R : Type*} [ConditionallyCompleteLattice R]
    [AddCommGroup R] [IsOrderedAddMonoid R] {A B : Set R} (hAbdd : BddBelow A) (hBbdd : BddBelow B) :
    sInf ((fun r : R => (r : WithTop R)) '' A) + sInf ((fun r : R => (r : WithTop R)) '' B) =
      sInf ((fun r : R => (r : WithTop R)) '' Set.image2 (fun a b : R => a + b) A B) := by
  classical
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · have hAB := hA.image2 (f := fun a b : R => a + b) hB
      have hABbdd : BddBelow (Set.image2 (fun a b : R => a + b) A B) := by
        obtain ⟨a, ha⟩ := hAbdd
        obtain ⟨b, hb⟩ := hBbdd
        refine ⟨a + b, ?_⟩
        rintro z ⟨x, hx, y, hy, rfl⟩
        exact add_le_add (ha hx) (hb hy)
      have hInf : sInf (Set.image2 (fun a b : R => a + b) A B) = sInf A + sInf B :=
        csInf_image2_eq_csInf_csInf
          (u := fun p q : R => p + q)
          (l₁ := fun q p : R => p - q) (l₂ := fun p q : R => q - p)
          (fun _ _ _ => sub_le_iff_le_add) (fun _ _ _ => sub_le_iff_le_add')
          hA hAbdd hB hBbdd
      rw [← WithTop.coe_sInf' hA hAbdd, ← WithTop.coe_sInf' hB hBbdd,
        ← WithTop.coe_sInf' hAB hABbdd, hInf, WithTop.coe_add]
    · have hBe : B = ∅ := Set.not_nonempty_iff_eq_empty.mp hB
      rw [hBe, Set.image_empty, WithTop.sInf_empty, Set.image2_empty_right,
        Set.image_empty, WithTop.sInf_empty, WithTop.add_top]
  · have hAe : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hA
    rw [hAe, Set.image_empty, WithTop.sInf_empty, Set.image2_empty_left,
      Set.image_empty, WithTop.sInf_empty, WithTop.top_add]

end WithTop

namespace WithTop

open Set

section

variable {R : Type*} [ConditionallyCompleteLattice R] [Nonempty R]

private theorem bddBelow_coe_preimage {A : Set (WithTop R)} (hA : BddBelow A) :
    BddBelow ((fun r : R => (r : WithTop R)) ⁻¹' A) := by
  obtain ⟨a, ha⟩ := hA
  cases a using WithTop.recTopCoe with
  | top =>
    refine ⟨Classical.arbitrary R, ?_⟩
    intro r hr
    exact (WithTop.not_top_le_coe r (ha hr)).elim
  | coe a =>
    exact ⟨a, fun r hr => WithTop.coe_le_coe.mp (ha hr)⟩

private theorem sInf_eq_sInf_coe_preimage {A : Set (WithTop R)} (hA : BddBelow A) :
    sInf A = sInf ((fun r : R => (r : WithTop R)) ''
      ((fun r : R => (r : WithTop R)) ⁻¹' A)) := by
  have hB := Monotone.map_bddBelow WithTop.coe_mono (bddBelow_coe_preimage hA)
  have hlower : lowerBounds A = lowerBounds ((fun r : R => (r : WithTop R)) ''
      ((fun r : R => (r : WithTop R)) ⁻¹' A)) := by
    ext x
    constructor
    · intro hx y hy
      obtain ⟨r, hr, rfl⟩ := hy
      exact hx hr
    · intro hx y hy
      cases y using WithTop.recTopCoe with
      | top => exact le_top
      | coe r => exact hx ⟨r, hy, rfl⟩
  apply (WithTop.isGLB_sInf' hA).unique
  change IsGreatest (lowerBounds A) _
  rw [hlower]
  exact WithTop.isGLB_sInf' hB

end

theorem sInf_add {R : Type*} [ConditionallyCompleteLattice R] [AddCommGroup R]
    [IsOrderedAddMonoid R] {A B : Set (WithTop R)} (hA : BddBelow A) (hB : BddBelow B) :
    sInf A + sInf B = sInf (Set.image2 (fun a b : WithTop R => a + b) A B) := by
  let A₀ : Set R := (fun r : R => (r : WithTop R)) ⁻¹' A
  let B₀ : Set R := (fun r : R => (r : WithTop R)) ⁻¹' B
  have hAB : BddBelow (Set.image2 (fun a b : WithTop R => a + b) A B) := by
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    refine ⟨a + b, ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact add_le_add (ha hx) (hb hy)
  have hpre : (fun r : R => (r : WithTop R)) ⁻¹'
      Set.image2 (fun a b : WithTop R => a + b) A B = Set.image2 (fun a b : R => a + b) A₀ B₀ := by
    ext r
    constructor
    · rintro ⟨x, hx, y, hy, hxy⟩
      cases x using WithTop.recTopCoe with
      | top => simp only [WithTop.top_add, WithTop.top_ne_coe] at hxy
      | coe x =>
        cases y using WithTop.recTopCoe with
        | top => simp only [WithTop.add_top, WithTop.top_ne_coe] at hxy
        | coe y => exact ⟨x, hx, y, hy, WithTop.coe_injective hxy⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨(x : WithTop R), hx, (y : WithTop R), hy, rfl⟩
  rw [sInf_eq_sInf_coe_preimage hA, sInf_eq_sInf_coe_preimage hB,
    sInf_eq_sInf_coe_preimage hAB, hpre]
  exact WithTop.sInf_coe_image_add (bddBelow_coe_preimage hA) (bddBelow_coe_preimage hB)

end WithTop
end
-- ====== end DifferentialGeometry/Topology/Order/InfimumAddition.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/SurvivorLocalFlow.lean ======
section


set_option autoImplicit false
noncomputable section

open Set Manifold TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

universe u
variable {P Q : OrientedThreeStage.{u}} {a s b : ℝ} (E : MetricCutCapEvent P Q a s)

private local instance : SigmaCompactSpace E.incoming.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel
      E.incoming.terminalRegularOpen.isOpen)

theorem exists_survivor_local_flow
    (G : Q.IncomingSlab s b) (hmetric : G.flow.base.metric s = E.outputMetric)
    (W : Opens E.incoming.terminalRegularOpen) (x₀ : W)
    (hW : ∀ x ∈ W, x.val ∈ interior (Subtype.val '' E.old)) :
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel W.isOpen)
    ∃ (F : PartialDiffeomorph ThreeModel ThreeModel
          E.incoming.terminalRegularOpen Q.Carrier ∞)
      (S : SolutionOn (I := ThreeModel) (M := W) (RealTimeInterval.closedOpen s b G.lt)),
      F.source = W ∧ IsSolutionOn S ∧
      (∀ x ∈ W, E.RegularCrossing x.val (F x)) ∧
      S.base.metric s = E.terminal.metric.restrictOpen W ∧
      (∀ t (x : W) (v w : TangentSpace ThreeModel x),
        (S.base.metric t).inner x v w =
          (G.flow.base.metric t).inner (F x)
            (mfderiv ThreeModel ThreeModel F x v) (mfderiv ThreeModel ThreeModel F x w)) := by
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel W.isOpen)
  obtain ⟨F, hsource, hcross, _, hinner⟩ := E.exists_survivor_partialDiffeomorph W x₀ hW
  obtain ⟨S, hS, hpull⟩ := exists_local_solution_of_partialDiffeomorph G.flow G.equation F W
    (by rw [hsource])
  have hstart : S.base.metric s = E.terminal.metric.restrictOpen W := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [hpull, hmetric]
    exact hinner x.val x.property v w
  exact ⟨F, S, hsource, hS, hcross, hstart, hpull⟩

variable {V XH X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [TopologicalSpace XH] {I : ModelWithCorners ℝ V XH} [I.Boundaryless]
  [TopologicalSpace X] [ChartedSpace XH X]

theorem exists_survivor_local_flow_of_regularCrossing_chart
    (G : Q.IncomingSlab s b) (hmetric : G.flow.base.metric s = E.outputMetric)
    (φ : X → E.incoming.terminalRegularOpen) (ψ : X → Q.Carrier)
    (hφ : IsSmoothEmbedding I ThreeModel ∞ φ)
    (hdim : Module.finrank ℝ V = Module.finrank ℝ ThreeSpace)
    (hcross : ∀ x, E.RegularCrossing (φ x).val (ψ x)) (x₀ : X) :
    let W : Opens E.incoming.terminalRegularOpen :=
      ⟨range φ, Manifold.isOpen_range_of_isSmoothEmbedding hdim hφ⟩
    letI : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel W.isOpen)
    ∃ (F : PartialDiffeomorph ThreeModel ThreeModel
          E.incoming.terminalRegularOpen Q.Carrier ∞)
      (S : SolutionOn (I := ThreeModel) (M := W) (RealTimeInterval.closedOpen s b G.lt)),
      F.source = W ∧ ψ = (F : _ → _) ∘ φ ∧ IsSolutionOn S ∧
      S.base.metric s = E.terminal.metric.restrictOpen W ∧
      ∀ t (x : W) (v w : TangentSpace ThreeModel x),
        (S.base.metric t).inner x v w =
          (G.flow.base.metric t).inner (F x)
            (mfderiv ThreeModel ThreeModel F x v) (mfderiv ThreeModel ThreeModel F x w) := by
  let W : Opens E.incoming.terminalRegularOpen :=
    ⟨range φ, Manifold.isOpen_range_of_isSmoothEmbedding hdim hφ⟩
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel W.isOpen)
  obtain ⟨F, hsource, hψ, hinner⟩ :=
    E.exists_survivor_partialDiffeomorph_of_regularCrossing_chart φ ψ hφ hdim hcross x₀
  obtain ⟨S, hS, hpull⟩ := exists_local_solution_of_partialDiffeomorph G.flow G.equation F W
    (by rw [hsource]; exact Subset.rfl)
  have hstart : S.base.metric s = E.terminal.metric.restrictOpen W := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [hpull, hmetric]
    exact hinner x.val (by rw [hsource]; exact x.property) v w
  exact ⟨F, S, hsource, hψ, hS, hstart, hpull⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/SurvivorLocalFlow.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/SurvivorMetricSeam.lean ======
section


set_option autoImplicit false
noncomputable section

open Set Filter Manifold Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

universe u
variable {P Q : OrientedThreeStage.{u}} {a s b : ℝ} (E : MetricCutCapEvent P Q a s)

private local instance : SigmaCompactSpace E.incoming.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel
      E.incoming.terminalRegularOpen.isOpen)

private local instance : IsManifold ThreeModel 1 E.incoming.terminalRegularOpen :=
  IsManifold.of_le (n := ∞) (by decide)

private local instance (W : TopologicalSpace.Opens E.incoming.terminalRegularOpen) :
    IsManifold ThreeModel 1 W := IsManifold.of_le (n := ∞) (by decide)


theorem exists_survivor_solution_across_event
    (G : Q.IncomingSlab s b) (hmetric : G.flow.base.metric s = E.outputMetric)
    (W : TopologicalSpace.Opens E.incoming.terminalRegularOpen) (x₀ : W)
    (hW : ∀ x ∈ W, x.val ∈ interior (Subtype.val '' E.old))
    {c d : ℝ} (hac : a ≤ c) (hcs : c < s) (hsd : s < d) (hdb : d < b) :
    letI : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel W.isOpen)
    ∃ (F : PartialDiffeomorph ThreeModel ThreeModel
          E.incoming.terminalRegularOpen Q.Carrier ∞)
      (S : SolutionOn (I := ThreeModel) (M := W) (RealTimeInterval.closedOpen s b G.lt)),
      F.source = W ∧ IsSolutionOn S ∧
      (∀ x ∈ W, E.RegularCrossing x.val (F x)) ∧
      S.base.metric s = E.terminal.metric.restrictOpen W ∧
      (∀ t (x : W) (v w : TangentSpace ThreeModel x),
        (S.base.metric t).inner x v w =
          (G.flow.base.metric t).inner (F x)
            (mfderiv ThreeModel ThreeModel F x v) (mfderiv ThreeModel ThreeModel F x w)) ∧
      IsSolutionOn (E.terminal.closedSolution W hcs.le) ∧
      IsSolutionOn ({ base := { metric := fun t =>
          if t ≤ s then (E.terminal.extendedMetric t).restrictOpen W else S.base.metric t } } :
        SolutionOn (I := ThreeModel) (M := W)
          (RealTimeInterval.closed c d (hcs.trans hsd).le)) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel)
        (ThreeModel.prod 𝓘(ℝ, ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)) ∞
        (fun q : ℝ × W =>
          (⟨q.2, ((if q.1 ≤ s then (E.terminal.extendedMetric q.1).restrictOpen W
            else S.base.metric q.1)).inner q.2⟩ :
            TotalSpace (ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)
              (fun x => TangentSpace ThreeModel x →L[ℝ]
                TangentSpace ThreeModel x →L[ℝ] ℝ)))
        (Icc c d ×ˢ (univ : Set W)) ∧
      ∀ m : ℕ, ∀ x : W,
        iteratedDerivWithin m
          (fun t => Tensor0SBundle.metricTensorField
            ((E.terminal.extendedMetric t).restrictOpen W) x) (Icc c s) s =
        iteratedDerivWithin m
          (fun t => Tensor0SBundle.metricTensorField (S.base.metric t) x) (Icc s d) s := by
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel W.isOpen)
  obtain ⟨F, S, hsource, hS, hcross, hstart, hpull⟩ :=
    E.exists_survivor_local_flow G hmetric W x₀ hW
  let gL := fun t => (E.terminal.extendedMetric t).restrictOpen W
  have hleft : ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel)
      (ThreeModel.prod 𝓘(ℝ, ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)) ∞
      (fun q : ℝ × W => (⟨q.2, (gL q.1).inner q.2⟩ :
        TotalSpace (ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)
          (fun x => TangentSpace ThreeModel x →L[ℝ]
            TangentSpace ThreeModel x →L[ℝ] ℝ))) (Icc c s ×ˢ univ) :=
    E.terminal.extendedMetric_restrictOpen_jointContMDiffOn W hac hcs
  have hright : ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel)
      (ThreeModel.prod 𝓘(ℝ, ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)) ∞
      (fun q : ℝ × W => (⟨q.2, (S.base.metric q.1).inner q.2⟩ :
        TotalSpace (ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)
          (fun x => TangentSpace ThreeModel x →L[ℝ]
            TangentSpace ThreeModel x →L[ℝ] ℝ))) (Icc s d ×ˢ univ) := by
    have hFsmooth : ContMDiff ThreeModel ThreeModel ∞ (fun x : W => F x.val) :=
      F.contMDiffOn.comp_contMDiff contMDiff_subtype_val (by
        intro x
        rw [hsource]
        exact x.property)
    apply metricCLMSection_jointContMDiffOn_of_chartGram_on S.base.metric (Icc s d)
    intro p i j
    apply chartGramMatrix_joint_contMDiffOn_of_pullback G.flow.base.metric (Icc s d)
      (G.smoothUpTo.jointContMDiffOn.mono (fun q hq =>
        ⟨⟨hq.1.1, hq.1.2.trans_lt hdb⟩, hq.2⟩)) S.base.metric
      (fun x : W => F x.val) hFsmooth
    intro t ht x v w
    have hd := mfderiv_restrict_open (I := ThreeModel) (J := ThreeModel)
      (F : E.incoming.terminalRegularOpen → Q.Carrier) W x
    have hv := DFunLike.congr_fun hd v
    have hw := DFunLike.congr_fun hd w
    exact (hpull t x v w).trans
      (congrArg₂ (fun v w : ThreeSpace => (G.flow.base.metric t).inner (F x) v w)
        hv.symm hw.symm)
  have hpdeL : ∀ t ∈ Ioo c s, ∀ x : W, ∀ v w : TangentSpace ThreeModel x,
      HasDerivAt (fun u => (gL u).inner x v w) (-2 * ricciTensor (gL t) x v w) t := by
    intro t ht x v w
    exact E.terminal.extendedMetric_restrictOpen_hasDerivAt W
      ⟨hac.trans_lt ht.1, ht.2⟩ x v w
  have hpdeR : ∀ t ∈ Ioo s d, ∀ x : W, ∀ v w : TangentSpace ThreeModel x,
      HasDerivAt (fun u => (S.base.metric u).inner x v w)
        (-2 * ricciTensor (S.base.metric t) x v w) t := by
    intro t ht x v w
    have hd := metricDerivAt S hS ⟨t, ⟨ht.1, ht.2.trans hdb⟩⟩ x v w
    have hr := metricRicciAt_apply_eq_ricciTensor (S.base.metric t) x v w
    dsimp only [SolutionOn.ricciAt, SolutionFamily.ricciAt] at hd
    erw [hr] at hd
    exact hd
  have hmatch : gL s = S.base.metric s := by
    simpa only [gL, OrientedThreeStage.IncomingSlab.TerminalLimitMetric.extendedMetric_terminal]
      using hstart.symm
  exact ⟨F, S, hsource, hS, hcross, hstart, hpull,
    E.terminal.closedSolution_isSolutionOn W hac hcs,
    isSolutionOn_ite_of_ricciFlow gL S.base.metric hcs hsd hleft hright hpdeL hpdeR hmatch,
    metricCLMSection_jointContMDiffOn_ite_of_ricciFlow gL S.base.metric
      hcs hsd hleft hright hpdeL hpdeR hmatch,
    fun m x => metricTensorField_iteratedDerivWithin_eq_of_ricciFlow gL S.base.metric
      hcs hsd hleft hright hpdeL hpdeR hmatch m x⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/SurvivorMetricSeam.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/EventAction.lean ======
section


noncomputable section
open Set Manifold TopologicalSpace MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

universe u
variable {P Q : OrientedThreeStage.{u}} {a s b : ℝ} (E : MetricCutCapEvent P Q a s)
  (G : Q.IncomingSlab s b)

def eventRegularizedC1ActionValues (T d v : ℝ) (p : Q.Carrier) (q : P.Carrier) : Set ℝ :=
  {r | 0 ≤ d ∧ d ≤ v ∧ T - d ^ 2 = s ∧
    (∀ t ∈ Icc 0 d, T - t ^ 2 ∈ (RealTimeInterval.closedOpen s b G.lt).carrier) ∧
    (∀ t ∈ Ioc d v, T - t ^ 2 ∈ (RealTimeInterval.closedOpen a s E.incoming.lt).carrier) ∧
    ∃ (α : ℝ → Q.Carrier) (β : ℝ → P.Carrier),
    ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 α ∧ ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 β ∧
    IntervalIntegrable (lRegularizedLagrangian G.flow T α) volume 0 d ∧
    IntervalIntegrable (lRegularizedLagrangian E.incoming.flow T β) volume d v ∧
    α 0 = p ∧ β v = q ∧
    (∃ z : E.old, z.val.val = β d ∧ E.oldOutput z = α d) ∧
    lRegularizedAction G.flow T α 0 d + lRegularizedAction E.incoming.flow T β d v = r}

def eventRegularizedC1Cost (T d v : ℝ) (p : Q.Carrier) (q : P.Carrier) : WithTop ℝ :=
  sInf ((fun r : ℝ => (r : WithTop ℝ)) '' E.eventRegularizedC1ActionValues G T d v p q)

theorem eventRegularizedC1Cost_eq_top_of_no_competitor
    (T d v : ℝ) (p : Q.Carrier) (q : P.Carrier)
    (h : E.eventRegularizedC1ActionValues G T d v p q = ∅) :
    E.eventRegularizedC1Cost G T d v p q = ⊤ := by
  rw [eventRegularizedC1Cost, h, image_empty, WithTop.sInf_empty]

theorem eventRegularizedC1ActionValues_bddBelow_of_scalar_lower
    (T : ℝ) {d v B : ℝ} (hd : 0 ≤ d) (hdv : d ≤ v) (hB : 0 ≤ B)
    (hplus : ∀ r ∈ Ioo 0 d, ∀ x : Q.Carrier, -B ≤ G.flow.scalar (T - r ^ 2) x)
    (hminus : ∀ r ∈ Ioo d v, ∀ x : P.Carrier, -B ≤ E.incoming.flow.scalar (T - r ^ 2) x)
    (p : Q.Carrier) (q : P.Carrier) :
    BddBelow (E.eventRegularizedC1ActionValues G T d v p q) := by
  let C := -(2 * B * v ^ 2)
  have hlowPlus (α : ℝ → Q.Carrier) (hint : IntervalIntegrable (lRegularizedLagrangian G.flow T α) volume 0 d) :
      C * d ≤ lRegularizedAction G.flow T α 0 d := by
    have hh := intervalIntegral.integral_mono_on_of_le_Ioo hd (intervalIntegrable_const (c := C)) hint (fun r hr => ?_)
    · simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm, lRegularizedAction] using hh
    have hs2 : r ^ 2 ≤ v ^ 2 := (sq_le_sq₀ hr.1.le (hd.trans hdv)).mpr (hr.2.le.trans hdv)
    have hsc := mul_le_mul_of_nonneg_left (hplus r hr (α r)) (by positivity : 0 ≤ 2 * r ^ 2)
    have hsq := mul_le_mul_of_nonneg_left hs2 (by positivity : 0 ≤ 2 * B)
    have hkin := metric_inner_self_nonneg (G.flow.base.metric (T - r ^ 2)) (α r) (lVelocity α r)
    dsimp only [C, lRegularizedLagrangian]
    nlinarith
  have hlowMinus (β : ℝ → P.Carrier) (hint : IntervalIntegrable (lRegularizedLagrangian E.incoming.flow T β) volume d v) :
      C * (v - d) ≤ lRegularizedAction E.incoming.flow T β d v := by
    have hh := intervalIntegral.integral_mono_on_of_le_Ioo hdv (intervalIntegrable_const (c := C)) hint (fun r hr => ?_)
    · simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm, lRegularizedAction] using hh
    have hs2 : r ^ 2 ≤ v ^ 2 := (sq_le_sq₀ (hd.trans hr.1.le) (hd.trans hdv)).mpr hr.2.le
    have hsc := mul_le_mul_of_nonneg_left (hminus r hr (β r)) (by positivity : 0 ≤ 2 * r ^ 2)
    have hsq := mul_le_mul_of_nonneg_left hs2 (by positivity : 0 ≤ 2 * B)
    have hkin := metric_inner_self_nonneg (E.incoming.flow.base.metric (T - r ^ 2)) (β r) (lVelocity β r)
    dsimp only [C, lRegularizedLagrangian]
    nlinarith
  refine ⟨C * v, ?_⟩
  rintro r ⟨_, _, _, _, _, α, β, _, _, hα, hβ, _, _, _, rfl⟩
  have hαbound := hlowPlus α hα
  have hβbound := hlowMinus β hβ
  nlinarith


theorem eventRegularizedC1Cost_eq_of_minimum
    (T d v A : ℝ) (p : Q.Carrier) (q : P.Carrier)
    (hA : A ∈ E.eventRegularizedC1ActionValues G T d v p q)
    (hmin : ∀ r ∈ E.eventRegularizedC1ActionValues G T d v p q, A ≤ r) :
    E.eventRegularizedC1Cost G T d v p q = (A : WithTop ℝ) := by
  unfold eventRegularizedC1Cost
  let costs := (fun r : ℝ => (r : WithTop ℝ)) '' E.eventRegularizedC1ActionValues G T d v p q
  have hmem : (A : WithTop ℝ) ∈ costs := ⟨A, hA, rfl⟩
  have hlower : ∀ r ∈ costs, (A : WithTop ℝ) ≤ r := by
    rintro r ⟨t, ht, rfl⟩
    exact WithTop.coe_le_coe.mpr (hmin t ht)
  exact le_antisymm (csInf_le ⟨(A : WithTop ℝ), hlower⟩ hmem) (le_csInf ⟨_, hmem⟩ hlower)

theorem eventRegularizedC1Cost_le_of_competitor
    (T : ℝ) {d v B : ℝ} (hd : 0 ≤ d) (hdv : d ≤ v) (hB : 0 ≤ B)
    (hplus : ∀ r ∈ Ioo 0 d, ∀ x : Q.Carrier, -B ≤ G.flow.scalar (T - r ^ 2) x)
    (hminus : ∀ r ∈ Ioo d v, ∀ x : P.Carrier, -B ≤ E.incoming.flow.scalar (T - r ^ 2) x)
    (p : Q.Carrier) (q : P.Carrier) {A : ℝ}
    (hA : A ∈ E.eventRegularizedC1ActionValues G T d v p q) :
    E.eventRegularizedC1Cost G T d v p q ≤ (A : WithTop ℝ) := by
  obtain ⟨L, hL⟩ := E.eventRegularizedC1ActionValues_bddBelow_of_scalar_lower G T hd hdv hB hplus hminus p q
  apply csInf_le
  · refine ⟨(L : WithTop ℝ), ?_⟩
    rintro y ⟨r, hr, rfl⟩
    exact WithTop.coe_le_coe.mpr (hL hr)
  · exact ⟨A, hA, rfl⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

end

noncomputable section
open Set Manifold TopologicalSpace
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

universe u
variable {P Q : OrientedThreeStage.{u}} {a s b : ℝ} (E : MetricCutCapEvent P Q a s)
  (G : Q.IncomingSlab s b)
  {X : Type u} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
  [IsManifold ThreeModel ∞ X] [T2Space X]
  (f : X → P.Carrier) (g : X → Q.Carrier)
  (hf : IsLocalDiffeomorph ThreeModel ThreeModel ∞ f)
  (hg : IsLocalDiffeomorph ThreeModel ThreeModel ∞ g)
  (hfi : Function.Injective f) (hgi : Function.Injective g)
  (hcross : ∀ z : X, E.RegularCrossing (f z) (g z))

include hfi hcross in
omit [TopologicalSpace X] [ChartedSpace ThreeSpace X] [IsManifold ThreeModel ∞ X] [T2Space X] in
private theorem incoming_node_eq_of_admissible
    (z w : X) (hnode : ∃ p : E.old, p.val.val = f w ∧ E.oldOutput p = g z) : z = w := by
  obtain ⟨p, hp, hpout⟩ := hnode
  obtain ⟨q, _, hq, hqout⟩ := hcross z
  have heq : p = q := E.oldOutput_injective (hpout.trans hqout.symm)
  apply hfi
  exact hq.symm.trans ((congrArg (fun p : E.old => p.val.val) heq).symm.trans hp)

private theorem action_eq_of_metric_eqOn_localPullback
    {D D' : RealTimeInterval}
    (S : SolutionOn (I := ThreeModel) (M := X) D)
    (S' : SolutionOn (I := ThreeModel) (M := P.Carrier) D')
    (T u v : ℝ) (β : ℝ → X) (hβ : ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 β)
    (hmet : ∀ r ∈ uIoo u v, S.base.metric (T - r ^ 2) =
      localPullMetric (S'.base.metric (T - r ^ 2)) f hf) :
    lRegularizedAction S T β u v = lRegularizedAction S' T (f ∘ β) u v := by
  unfold lRegularizedAction
  apply intervalIntegral.integral_congr_uIoo
  intro r hr
  have hh : lRegularizedLagrangian S T β r =
      lRegularizedLagrangian (S'.localPullback f hf) T β r := by
    unfold lRegularizedLagrangian SolutionOn.scalar SolutionFamily.scalar
    rw [hmet r hr]
    rfl
  exact hh.trans (lRegularizedLagrangian_localPullback S' f hf T
    (hβ.mdifferentiable one_ne_zero r))

include hfi hgi hcross in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_survivor_curve_action_lt_of_confined_event_competitor
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D)
    (hS : IsSolutionOn S) (T : ℝ) {d v : ℝ} (hd : 0 < d) (hdv : d < v)
    (htime : ∀ r ∈ Icc 0 v, T - r ^ 2 ∈ D.carrier)
    (hbefore : ∀ r ∈ Ioo d v, S.base.metric (T - r ^ 2) =
      localPullMetric (E.incoming.flow.base.metric (T - r ^ 2)) f hf)
    (hafter : ∀ r ∈ Ioo 0 d, S.base.metric (T - r ^ 2) =
      localPullMetric (G.flow.base.metric (T - r ^ 2)) g hg)
    (α : ℝ → Q.Carrier) (β : ℝ → P.Carrier)
    (hα : ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 α)
    (hβ : ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 β)
    (hαstay : MapsTo α (Icc 0 d) (range g))
    (hβstay : MapsTo β (Icc d v) (range f))
    (hnode : ∃ z : E.old, z.val.val = β d ∧ E.oldOutput z = α d)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 γ ∧
      g (γ 0) = α 0 ∧ f (γ v) = β v ∧
      lRegularizedAction S T γ 0 v <
        lRegularizedAction G.flow T α 0 d +
          lRegularizedAction E.incoming.flow T β d v + ε := by
  obtain ⟨α', hα', hαeq⟩ := Topology.Manifold.exists_contMDiff_interval_lift_of_injective_localDiffeomorph
    g hg hgi α hα hd hαstay
  obtain ⟨β', hβ', hβeq⟩ := Topology.Manifold.exists_contMDiff_interval_lift_of_injective_localDiffeomorph
    f hf hfi β hβ hdv hβstay
  have hmatch : α' d = β' d := by
    apply incoming_node_eq_of_admissible E f g hfi hcross
    obtain ⟨z, hzin, hzout⟩ := hnode
    refine ⟨z, hzin.trans (hβeq ⟨le_rfl, hdv.le⟩).symm,
      hzout.trans (hαeq ⟨hd.le, le_rfl⟩).symm⟩
  let : SecondCountableTopology P.Carrier := ChartedSpace.secondCountable_of_sigmaCompact ThreeSpace P.Carrier
  have hemb : _root_.Topology.IsOpenEmbedding f := .of_continuous_injective_isOpenMap hf.contMDiff.continuous hfi hf.isOpenMap
  let : SecondCountableTopology X := hemb.toIsEmbedding.secondCountableTopology
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ThreeSpace X
  let : SigmaCompactSpace X := inferInstance
  let _ : MetrizableSpace X := Manifold.metrizableSpace ThreeModel X
  let _ : PseudoMetricSpace X := pseudoMetrizableSpacePseudoMetric X
  obtain ⟨γ, hγ, hzero, hend, hact⟩ := exists_lRegAction_join_lt_on_carrier
    S hS.smoothMetric ⟨hS.scalarCont⟩ T v hd hdv α' β' hα'.contMDiffOn hβ'.contMDiffOn hmatch
    htime ε hε
  have hin : lRegularizedAction S T β' d v = lRegularizedAction E.incoming.flow T β d v := by
    rw [action_eq_of_metric_eqOn_localPullback f hf S E.incoming.flow T d v β' hβ'
      (by simpa only [uIoo_of_le hdv.le] using hbefore)]
    apply lRegularizedAction_congr
    intro r hr
    rw [uIoo_of_le hdv.le] at hr
    exact hβeq (Ioo_subset_Icc_self hr)
  have hout : lRegularizedAction S T α' 0 d = lRegularizedAction G.flow T α 0 d := by
    have hh : lRegularizedAction S T α' 0 d = lRegularizedAction G.flow T (g ∘ α') 0 d := by
      unfold lRegularizedAction
      apply intervalIntegral.integral_congr_uIoo
      intro r hr
      rw [uIoo_of_le hd.le] at hr
      have hm : lRegularizedLagrangian S T α' r = lRegularizedLagrangian (G.flow.localPullback g hg) T α' r := by
        unfold lRegularizedLagrangian SolutionOn.scalar SolutionFamily.scalar
        rw [hafter r hr]
        rfl
      exact hm.trans (lRegularizedLagrangian_localPullback G.flow g hg T
        (hα'.mdifferentiable one_ne_zero r))
    rw [hh]
    apply lRegularizedAction_congr
    intro r hr
    rw [uIoo_of_le hd.le] at hr
    exact hαeq (Ioo_subset_Icc_self hr)
  refine ⟨γ, hγ, ?_, ?_, ?_⟩
  · rw [hzero]
    exact hαeq ⟨le_rfl, hd.le⟩
  · rw [hend]
    exact hβeq ⟨hdv.le, le_rfl⟩
  · rwa [hin, hout] at hact

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

universe u
variable {P Q : OrientedThreeStage.{u}} {a s b : ℝ} (E : MetricCutCapEvent P Q a s)

private local instance : SigmaCompactSpace E.incoming.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen ThreeModel E.incoming.terminalRegularOpen.isOpen)

private local instance (W : Opens E.incoming.terminalRegularOpen) : SigmaCompactSpace W :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen ThreeModel W.isOpen)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_survivor_solution_approximating_event_competitors
    (G : Q.IncomingSlab s b) (hmetric : G.flow.base.metric s = E.outputMetric)
    (W : Opens E.incoming.terminalRegularOpen) (x₀ : W)
    (hW : ∀ x ∈ W, x.val ∈ interior (Subtype.val '' E.old))
    {c d : ℝ} (hac : a ≤ c) (hcs : c < s) (hsd : s < d) (hdb : d < b) :
    ∃ (F : PartialDiffeomorph ThreeModel ThreeModel E.incoming.terminalRegularOpen Q.Carrier ∞)
      (S : SolutionOn (I := ThreeModel) (M := W) (RealTimeInterval.closed c d (hcs.trans hsd).le)),
      F.source = W ∧ (∀ x ∈ W, E.RegularCrossing x.val (F x)) ∧ IsSolutionOn S ∧
      (∀ t ∈ Icc c s, S.base.metric t = (E.terminal.extendedMetric t).restrictOpen W) ∧
      (∀ t ∈ Ioo s d, ∀ (x : W) (v w : TangentSpace ThreeModel x),
        (S.base.metric t).inner x v w = (G.flow.base.metric t).inner (F x.val)
          (mfderiv ThreeModel ThreeModel F x.val v) (mfderiv ThreeModel ThreeModel F x.val w)) ∧
      ∀ (T ξ v : ℝ), 0 < ξ → ξ < v → T - ξ ^ 2 = s →
      (∀ r ∈ Icc 0 v, T - r ^ 2 ∈ Icc c d) →
      ∀ (α : ℝ → Q.Carrier) (β : ℝ → P.Carrier),
      ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 α → ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 β →
      MapsTo α (Icc 0 ξ) (range (fun z : W => F z.val)) →
      MapsTo β (Icc ξ v) (range (fun z : W => z.val.val)) →
      (∃ z : E.old, z.val.val = β ξ ∧ E.oldOutput z = α ξ) →
      ∀ ε : ℝ, 0 < ε → ∃ γ : ℝ → W,
        ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 γ ∧ F (γ 0).val = α 0 ∧ (γ v).val.val = β v ∧
        lRegularizedAction S T γ 0 v <
          lRegularizedAction G.flow T α 0 ξ +
          lRegularizedAction E.incoming.flow T β ξ v + ε := by
  obtain ⟨F, Splus, hFsource, hSplus, hFcross, hstart, hpull, _, hS, _, _⟩ :=
    E.exists_survivor_solution_across_event G hmetric W x₀ hW hac hcs hsd hdb
  let S : SolutionOn (I := ThreeModel) (M := W) (RealTimeInterval.closed c d (hcs.trans hsd).le) :=
    { base.metric := fun t => if t ≤ s then (E.terminal.extendedMetric t).restrictOpen W else Splus.base.metric t }
  have hleft (t : ℝ) (ht : t ≤ s) : S.base.metric t = (E.terminal.extendedMetric t).restrictOpen W :=
    ite_eq_left ht
  have hright (t : ℝ) (ht : s < t) : S.base.metric t = Splus.base.metric t := ite_eq_right (not_le.mpr ht)
  refine ⟨F, S, hFsource, hFcross, hS, (fun t ht => hleft t ht.2), ?_, ?_⟩
  · intro t ht x v w
    rw [hright t ht.1]
    exact hpull t x v w
  intro T ξ v hξ hξv hclock htime α β hα hβ hαstay hβstay hnode ε hε
  let f : W → P.Carrier := fun z => z.val.val
  let g : W → Q.Carrier := fun z => F z.val
  have hf : IsLocalDiffeomorph ThreeModel ThreeModel ∞ f :=
    isLocalDiffeomorph_comp (isLocalDiffeomorph_subtype_val E.incoming.terminalRegularOpen)
      (isLocalDiffeomorph_subtype_val W)
  have hg : IsLocalDiffeomorph ThreeModel ThreeModel ∞ g := by
    intro z
    have hFz : IsLocalDiffeomorphAt ThreeModel ThreeModel ∞ F z.val :=
      ⟨F, (hFsource ▸ z.property), fun _ _ => rfl⟩
    exact (isLocalDiffeomorph_subtype_val W z).comp ThreeModel _ hFz
  have hfi : Function.Injective f := Subtype.val_injective.comp Subtype.val_injective
  have hgi : Function.Injective g := by
    intro z y heq
    apply Subtype.ext
    exact F.toPartialEquiv.injOn (hFsource ▸ z.property) (hFsource ▸ y.property) heq
  have hcross : ∀ z : W, E.RegularCrossing (f z) (g z) := fun z => hFcross z.val z.property
  apply E.exists_survivor_curve_action_lt_of_confined_event_competitor G f g hf hg hfi hgi hcross
    S hS T hξ hξv htime ?_ ?_ α β hα hβ hαstay hβstay hnode hε
  · intro r hr
    have hts : T - r ^ 2 < s := by nlinarith [hr.1, hclock]
    rw [hleft _ hts.le, E.terminal.extendedMetric_before hts]
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    rw [localPullMetric_inner]
    have hd : mfderiv ThreeModel ThreeModel f z = ContinuousLinearMap.id ℝ ThreeSpace := by
      have hh := mfderiv_subtypeVal_comp (I := ThreeModel) (J := ThreeModel)
        (Subtype.val : W → E.incoming.terminalRegularOpen) z
      exact hh.trans (mfderiv_subtype_val W z)
    rw [hd]
    rfl
  · intro r hr
    have hts : s < T - r ^ 2 := by nlinarith [hr.1, hr.2, hclock]
    rw [hright _ hts]
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    rw [localPullMetric_inner, hpull]
    have hd := mfderiv_restrict_open (I := ThreeModel) (J := ThreeModel)
      (F : E.incoming.terminalRegularOpen → Q.Carrier) W z
    change mfderiv ThreeModel ThreeModel g z = mfderiv ThreeModel ThreeModel F z.val at hd
    rw [hd]
    rfl

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

end

noncomputable section
open Set Manifold TopologicalSpace
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

universe u
variable {P Q : OrientedThreeStage.{u}} {a s b : ℝ} (E : MetricCutCapEvent P Q a s)
  (G : Q.IncomingSlab s b)
  {X : Type u} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
  [IsManifold ThreeModel ∞ X] [T2Space X]
  (f : X → P.Carrier) (g : X → Q.Carrier)
  (hf : IsLocalDiffeomorph ThreeModel ThreeModel ∞ f)
  (hg : IsLocalDiffeomorph ThreeModel ThreeModel ∞ g)
  (hfi : Function.Injective f) (hgi : Function.Injective g)
  (hcross : ∀ z : X, E.RegularCrossing (f z) (g z))

include hfi hgi hcross in
theorem action_le_event_competitor_of_survivor_minimal
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D)
    (hS : IsSolutionOn S) (T : ℝ) {d v : ℝ} (hd : 0 < d) (hdv : d < v)
    (htime : ∀ r ∈ Icc 0 v, T - r ^ 2 ∈ D.carrier)
    (hbefore : ∀ r ∈ Ioo d v, S.base.metric (T - r ^ 2) =
      localPullMetric (E.incoming.flow.base.metric (T - r ^ 2)) f hf)
    (hafter : ∀ r ∈ Ioo 0 d, S.base.metric (T - r ^ 2) =
      localPullMetric (G.flow.base.metric (T - r ^ 2)) g hg)
    (η : ℝ → X)
    (hmin : ∀ γ : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 γ →
      γ 0 = η 0 → γ v = η v → lRegularizedAction S T η 0 v ≤ lRegularizedAction S T γ 0 v)
    (α : ℝ → Q.Carrier) (β : ℝ → P.Carrier)
    (hα : ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 α)
    (hβ : ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 β)
    (hαstay : MapsTo α (Icc 0 d) (range g))
    (hβstay : MapsTo β (Icc d v) (range f))
    (hnode : ∃ z : E.old, z.val.val = β d ∧ E.oldOutput z = α d)
    (hzero : α 0 = g (η 0)) (hend : β v = f (η v)) :
    lRegularizedAction S T η 0 v ≤
      lRegularizedAction G.flow T α 0 d + lRegularizedAction E.incoming.flow T β d v := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨γ, hγ, hgzero, hfend, hact⟩ :=
    E.exists_survivor_curve_action_lt_of_confined_event_competitor G f g hf hg hfi hgi hcross
      S hS T hd hdv htime hbefore hafter α β hα hβ hαstay hβstay hnode hε
  have hγzero : γ 0 = η 0 := hgi (hgzero.trans hzero)
  have hγend : γ v = η v := hfi (hfend.trans hend)
  exact (hmin γ hγ hγzero hγend).trans hact.le

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

end

noncomputable section
open Set Manifold TopologicalSpace MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

universe u
variable {P Q : OrientedThreeStage.{u}} {a s b : ℝ} (E : MetricCutCapEvent P Q a s)
  (G : Q.IncomingSlab s b)
  {X : Type u} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
  [IsManifold ThreeModel ∞ X] [T2Space X]
  (f : X → P.Carrier) (g : X → Q.Carrier)
  (hf : IsLocalDiffeomorph ThreeModel ThreeModel ∞ f)
  (hg : IsLocalDiffeomorph ThreeModel ThreeModel ∞ g)
  (hfi : Function.Injective f) (hgi : Function.Injective g)
  (hcross : ∀ z : X, E.RegularCrossing (f z) (g z))

private theorem lagrangian_eq_localPullback_on_interval
    {D D' : RealTimeInterval} {Y : Type*} [TopologicalSpace Y] [ChartedSpace ThreeSpace Y]
    [IsManifold ThreeModel ∞ Y] [T2Space Y]
    (S : SolutionOn (I := ThreeModel) (M := X) D)
    (S' : SolutionOn (I := ThreeModel) (M := Y) D') (p : X → Y)
    (hp : IsLocalDiffeomorph ThreeModel ThreeModel ∞ p)
    (T u v : ℝ) (γ : ℝ → X) (hγ : ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 γ)
    (hmet : ∀ r ∈ uIoo u v, S.base.metric (T - r ^ 2) =
      localPullMetric (S'.base.metric (T - r ^ 2)) p hp) :
    EqOn (lRegularizedLagrangian S T γ) (lRegularizedLagrangian S' T (p ∘ γ)) (uIoo u v) := by
  intro r hr
  have hm : lRegularizedLagrangian S T γ r = lRegularizedLagrangian (S'.localPullback p hp) T γ r := by
    unfold lRegularizedLagrangian SolutionOn.scalar SolutionFamily.scalar
    rw [hmet r hr]
    rfl
  exact hm.trans (lRegularizedLagrangian_localPullback S' p hp T (hγ.mdifferentiable one_ne_zero r))

include hfi hgi hcross in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem eventRegularizedC1Cost_eq_of_survivor_minimum_and_action_gap
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D)
    (hS : IsSolutionOn S) (T : ℝ) {d v A : ℝ} (hd : 0 < d) (hdv : d < v)
    (hclock : T - d ^ 2 = s)
    (htime : ∀ r ∈ Icc 0 v, T - r ^ 2 ∈ D.carrier)
    (htimePlus : ∀ r ∈ Icc 0 d, T - r ^ 2 ∈ (RealTimeInterval.closedOpen s b G.lt).carrier)
    (htimeMinus : ∀ r ∈ Ioc d v, T - r ^ 2 ∈ (RealTimeInterval.closedOpen a s E.incoming.lt).carrier)
    (hbefore : ∀ r ∈ Ioo d v, S.base.metric (T - r ^ 2) =
      localPullMetric (E.incoming.flow.base.metric (T - r ^ 2)) f hf)
    (hafter : ∀ r ∈ Ioo 0 d, S.base.metric (T - r ^ 2) =
      localPullMetric (G.flow.base.metric (T - r ^ 2)) g hg)
    (η : ℝ → X) (hη : ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 η)
    (hmin : ∀ γ : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 γ →
      γ 0 = η 0 → γ v = η v → lRegularizedAction S T η 0 v ≤ lRegularizedAction S T γ 0 v)
    (hηlow : lRegularizedAction S T η 0 v < A)
    (hgap : ∀ (α : ℝ → Q.Carrier) (β : ℝ → P.Carrier),
      ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 α → ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 β →
      IntervalIntegrable (lRegularizedLagrangian G.flow T α) volume 0 d →
      IntervalIntegrable (lRegularizedLagrangian E.incoming.flow T β) volume d v →
      α 0 = g (η 0) → β v = f (η v) →
      (∃ z : E.old, z.val.val = β d ∧ E.oldOutput z = α d) →
      (¬ MapsTo α (Icc 0 d) (range g) ∨ ¬ MapsTo β (Icc d v) (range f)) →
      A ≤ lRegularizedAction G.flow T α 0 d + lRegularizedAction E.incoming.flow T β d v)
    :
    E.eventRegularizedC1Cost G T d v (g (η 0)) (f (η v)) =
      (lRegularizedAction S T η 0 v : WithTop ℝ) := by
  have hint (u w : ℝ) (hu : 0 ≤ u) (huw : u ≤ w) (hw : w ≤ v) :
      IntervalIntegrable (lRegularizedLagrangian S T η) volume u w := by
    have hc := lRegularizedLagrangian_continuousOn_carrier S hS η hη
    have hh := hc.comp (s := Icc u w) (continuous_const.prodMk continuous_id).continuousOn
      (fun r hr => htime r ⟨hu.trans hr.1, hr.2.trans hw⟩)
    exact hh.intervalIntegrable_of_Icc huw
  have hLagOut := lagrangian_eq_localPullback_on_interval S G.flow g hg T 0 d η hη
    (by simpa only [uIoo_of_le hd.le] using hafter)
  have hLagIn := lagrangian_eq_localPullback_on_interval S E.incoming.flow f hf T d v η hη
    (by simpa only [uIoo_of_le hdv.le] using hbefore)
  have hout : lRegularizedAction S T η 0 d = lRegularizedAction G.flow T (g ∘ η) 0 d :=
    intervalIntegral.integral_congr_uIoo hLagOut
  have hin : lRegularizedAction S T η d v = lRegularizedAction E.incoming.flow T (f ∘ η) d v :=
    intervalIntegral.integral_congr_uIoo hLagIn
  have hηPlus := (hint 0 d le_rfl hd.le hdv.le).congr_uIoo hLagOut
  have hηMinus := (hint d v hd.le hdv.le le_rfl).congr_uIoo hLagIn
  have haction : lRegularizedAction G.flow T (g ∘ η) 0 d +
      lRegularizedAction E.incoming.flow T (f ∘ η) d v = lRegularizedAction S T η 0 v := by
    rw [← hout, ← hin]
    exact lRegularizedAction_add S T η 0 d v (hint 0 d le_rfl hd.le hdv.le) (hint d v hd.le hdv.le le_rfl)
  apply E.eventRegularizedC1Cost_eq_of_minimum G
  · refine ⟨hd.le, hdv.le, hclock, htimePlus, htimeMinus, g ∘ η, f ∘ η,
      (hg.contMDiff.of_le (by norm_num)).comp hη, (hf.contMDiff.of_le (by norm_num)).comp hη,
      hηPlus, hηMinus, rfl, rfl, ?_, haction⟩
    obtain ⟨z, _, hz, hzg⟩ := hcross (η d)
    exact ⟨z, hz, hzg⟩
  · rintro r ⟨_, _, _, _, _, α, β, hα, hβ, hiα, hiβ, hzero, hend, hnode, rfl⟩
    by_cases hαstay : MapsTo α (Icc 0 d) (range g)
    · by_cases hβstay : MapsTo β (Icc d v) (range f)
      · exact E.action_le_event_competitor_of_survivor_minimal G f g hf hg hfi hgi hcross
          S hS T hd hdv htime hbefore hafter η hmin α β hα hβ hαstay hβstay hnode hzero hend
      · exact hηlow.le.trans (hgap α β hα hβ hiα hiβ hzero hend hnode (Or.inr hβstay))
    · exact hηlow.le.trans (hgap α β hα hβ hiα hiβ hzero hend hnode (Or.inl hαstay))

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

end

noncomputable section
open Set Manifold TopologicalSpace MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

universe u
variable {P Q : OrientedThreeStage.{u}} {a s b : ℝ} (E : MetricCutCapEvent P Q a s)
  (G : Q.IncomingSlab s b)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem event_competitor_action_ge_of_leaves_closed_sets
    (T : ℝ) {d v μ B r : ℝ} (hd : 0 < d) (hdv : d < v)
    (hμ : 0 ≤ μ) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (gPlus : Q.Metric) (gMinus : P.Metric)
    {KPlus : Set Q.Carrier} {KMinus : Set P.Carrier}
    (hKPlus : IsClosed KPlus) (hKMinus : IsClosed KMinus)
    (α : ℝ → Q.Carrier) (β : ℝ → P.Carrier)
    (hα : ContMDiffOn 𝓘(ℝ, ℝ) ThreeModel 1 α (Icc 0 d))
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ) ThreeModel 1 β (Icc d v))
    (hαLag : IntervalIntegrable (lRegularizedLagrangian G.flow T α) volume 0 d)
    (hβLag : IntervalIntegrable (lRegularizedLagrangian E.incoming.flow T β) volume d v)
    (hstart : α 0 ∈ interior KPlus) (hend : β v ∈ interior KMinus)
    (hmetricPlus : ∀ t ∈ Ioo 0 d, α t ∈ KPlus →
      μ * gPlus.inner (α t) (lVelocity α t) (lVelocity α t) ≤
        (G.flow.base.metric (T - t ^ 2)).inner (α t) (lVelocity α t) (lVelocity α t))
    (hmetricMinus : ∀ t ∈ Ioo d v, β t ∈ KMinus →
      μ * gMinus.inner (β t) (lVelocity β t) (lVelocity β t) ≤
        (E.incoming.flow.base.metric (T - t ^ 2)).inner (β t) (lVelocity β t) (lVelocity β t))
    (hscalarPlus : ∀ t ∈ Ioo 0 d, -B ≤ G.flow.scalar (T - t ^ 2) (α t))
    (hscalarMinus : ∀ t ∈ Ioo d v, -B ≤ E.incoming.flow.scalar (T - t ^ 2) (β t))
    (hfrontPlus : ∀ y ∈ frontier KPlus, ENNReal.ofReal r ≤ riemannianEDistOf gPlus (α 0) y)
    (hfrontMinus : ∀ y ∈ frontier KMinus, ENNReal.ofReal r ≤ riemannianEDistOf gMinus y (β v))
    (hexit : ¬ MapsTo α (Icc 0 d) KPlus ∨ ¬ MapsTo β (Icc d v) KMinus) :
    μ * r ^ 2 / (2 * v) - 2 * B * v ^ 3 ≤
      lRegularizedAction G.flow T α 0 d + lRegularizedAction E.incoming.flow T β d v := by
  have hv : 0 < v := hd.trans hdv
  rcases hexit with h | h
  · have hgap := lRegularizedAction_ge_of_leaves_closed_set G.flow T α le_rfl hdv.le
      hμ hB hr gPlus hKPlus hα hstart hmetricPlus hscalarPlus hαLag hfrontPlus h
    have hrest := lRegularizedAction_ge_of_scalar_lower_on_interior E.incoming.flow T β
      hd.le hdv.le le_rfl hB hscalarMinus hβLag
    have hratio : μ * r ^ 2 / (2 * v) ≤ μ * r ^ 2 / (2 * d) :=
      div_le_div_of_nonneg_left (mul_nonneg hμ (sq_nonneg r)) (by positivity) (by linarith)
    simp only [sub_zero] at hgap
    nlinarith
  · have hgap := lRegularizedAction_ge_of_enters_closed_set E.incoming.flow T β hd.le le_rfl
      hμ hB hr gMinus hKMinus hβ hend hmetricMinus hscalarMinus hβLag hfrontMinus h
    have hrest := lRegularizedAction_ge_of_scalar_lower_on_interior G.flow T α le_rfl
      hd.le hdv.le hB hscalarPlus hαLag
    have hratio : μ * r ^ 2 / (2 * v) ≤ μ * r ^ 2 / (2 * (v - d)) :=
      div_le_div_of_nonneg_left (mul_nonneg hμ (sq_nonneg r)) (by positivity) (by linarith)
    simp only [sub_zero] at hrest
    nlinarith

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

end

noncomputable section
open Set Manifold TopologicalSpace MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

universe u
variable {P Q : OrientedThreeStage.{u}} {a s b : ℝ} (E : MetricCutCapEvent P Q a s)
  (G : Q.IncomingSlab s b)
  {X : Type u} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
  [IsManifold ThreeModel ∞ X] [T2Space X]
  (f : X → P.Carrier) (g : X → Q.Carrier)
  (hf : IsLocalDiffeomorph ThreeModel ThreeModel ∞ f)
  (hg : IsLocalDiffeomorph ThreeModel ThreeModel ∞ g)
  (hfi : Function.Injective f) (hgi : Function.Injective g)
  (hcross : ∀ z : X, E.RegularCrossing (f z) (g z))

include hfi hgi hcross in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem eventRegularizedC1Cost_eq_of_survivor_minimum_and_frontier_separation
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D)
    (hS : IsSolutionOn S) (T : ℝ) {d v μ B r : ℝ} (hd : 0 < d) (hdv : d < v)
    (hclock : T - d ^ 2 = s)
    (htime : ∀ r ∈ Icc 0 v, T - r ^ 2 ∈ D.carrier)
    (htimePlus : ∀ r ∈ Icc 0 d, T - r ^ 2 ∈ (RealTimeInterval.closedOpen s b G.lt).carrier)
    (htimeMinus : ∀ r ∈ Ioc d v, T - r ^ 2 ∈ (RealTimeInterval.closedOpen a s E.incoming.lt).carrier)
    (hbefore : ∀ r ∈ Ioo d v, S.base.metric (T - r ^ 2) =
      localPullMetric (E.incoming.flow.base.metric (T - r ^ 2)) f hf)
    (hafter : ∀ r ∈ Ioo 0 d, S.base.metric (T - r ^ 2) =
      localPullMetric (G.flow.base.metric (T - r ^ 2)) g hg)
    (η : ℝ → X) (hη : ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 η)
    (hmin : ∀ γ : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 γ →
      γ 0 = η 0 → γ v = η v → lRegularizedAction S T η 0 v ≤ lRegularizedAction S T γ 0 v)
    (hμ : 0 ≤ μ) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (gPlus : Q.Metric) (gMinus : P.Metric)
    {KPlus : Set Q.Carrier} {KMinus : Set P.Carrier}
    (hKPlus : IsClosed KPlus) (hKMinus : IsClosed KMinus)
    (hKPlusRange : KPlus ⊆ range g) (hKMinusRange : KMinus ⊆ range f)
    (hstart : g (η 0) ∈ interior KPlus) (hend : f (η v) ∈ interior KMinus)
    (hmetricPlus : ∀ t ∈ Ioo 0 d, ∀ y ∈ KPlus, ∀ w : TangentSpace ThreeModel y,
      μ * gPlus.inner y w w ≤ (G.flow.base.metric (T - t ^ 2)).inner y w w)
    (hmetricMinus : ∀ t ∈ Ioo d v, ∀ y ∈ KMinus, ∀ w : TangentSpace ThreeModel y,
      μ * gMinus.inner y w w ≤ (E.incoming.flow.base.metric (T - t ^ 2)).inner y w w)
    (hscalarPlus : ∀ t ∈ Ioo 0 d, ∀ y : Q.Carrier, -B ≤ G.flow.scalar (T - t ^ 2) y)
    (hscalarMinus : ∀ t ∈ Ioo d v, ∀ y : P.Carrier, -B ≤ E.incoming.flow.scalar (T - t ^ 2) y)
    (hfrontPlus : ∀ y ∈ frontier KPlus, ENNReal.ofReal r ≤ riemannianEDistOf gPlus (g (η 0)) y)
    (hfrontMinus : ∀ y ∈ frontier KMinus, ENNReal.ofReal r ≤ riemannianEDistOf gMinus y (f (η v)))
    (hηlow : lRegularizedAction S T η 0 v < μ * r ^ 2 / (2 * v) - 2 * B * v ^ 3) :
    E.eventRegularizedC1Cost G T d v (g (η 0)) (f (η v)) =
      (lRegularizedAction S T η 0 v : WithTop ℝ) := by
  apply E.eventRegularizedC1Cost_eq_of_survivor_minimum_and_action_gap G f g hf hg hfi hgi hcross
    S hS T hd hdv hclock htime htimePlus htimeMinus hbefore hafter η hη hmin hηlow
  intro α β hα hβ hαLag hβLag hzero hvend _ hescape
  apply E.event_competitor_action_ge_of_leaves_closed_sets G T hd hdv hμ hB hr gPlus gMinus
    hKPlus hKMinus α β hα.contMDiffOn hβ.contMDiffOn hαLag hβLag
    (hzero.symm ▸ hstart) (hvend.symm ▸ hend)
    (fun t ht hy => hmetricPlus t ht (α t) hy (lVelocity α t))
    (fun t ht hy => hmetricMinus t ht (β t) hy (lVelocity β t))
    (fun t ht => hscalarPlus t ht (α t)) (fun t ht => hscalarMinus t ht (β t))
    (by simpa only [hzero] using hfrontPlus) (by simpa only [hvend] using hfrontMinus)
  rcases hescape with h | h
  · exact Or.inl (fun hstay => h (fun t ht => hKPlusRange (hstay ht)))
  · exact Or.inr (fun hstay => h (fun t ht => hKMinusRange (hstay ht)))

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

end

noncomputable section
open Set Manifold TopologicalSpace MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

universe u
variable {P Q : OrientedThreeStage.{u}} {a s b : ℝ} (E : MetricCutCapEvent P Q a s)
  (G : Q.IncomingSlab s b)
  {X : Type u} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
  [IsManifold ThreeModel ∞ X] [T2Space X]
  (f : X → P.Carrier) (g : X → Q.Carrier)
  (hf : IsLocalDiffeomorph ThreeModel ThreeModel ∞ f)
  (hg : IsLocalDiffeomorph ThreeModel ThreeModel ∞ g)
  (hfi : Function.Injective f) (hgi : Function.Injective g)

include hfi hgi in
theorem exists_compact_balls_metric_lower_across_event
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D)
    (hS : IsSolutionOn S) (T : ℝ) {d v : ℝ} (hd : 0 ≤ d) (hdv : d ≤ v)
    (htime : ∀ r ∈ Icc 0 v, T - r ^ 2 ∈ D.carrier)
    (hbefore : ∀ r ∈ Ioo d v, S.base.metric (T - r ^ 2) =
      localPullMetric (E.incoming.flow.base.metric (T - r ^ 2)) f hf)
    (hafter : ∀ r ∈ Ioo 0 d, S.base.metric (T - r ^ 2) =
      localPullMetric (G.flow.base.metric (T - r ^ 2)) g hg)
    (x y : X) (gPlus : Q.Metric) (gMinus : P.Metric) :
    ∃ r μ : ℝ, 0 < r ∧ 0 < μ ∧
      IsCompact (riemannianClosedBallOf gPlus (g x) r) ∧
      IsCompact (riemannianClosedBallOf gMinus (f y) r) ∧
      riemannianClosedBallOf gPlus (g x) r ⊆ range g ∧
      riemannianClosedBallOf gMinus (f y) r ⊆ range f ∧
      (∀ t ∈ Ioo 0 d, ∀ z ∈ riemannianClosedBallOf gPlus (g x) r,
        ∀ w : TangentSpace ThreeModel z,
        μ * gPlus.inner z w w ≤ (G.flow.base.metric (T - t ^ 2)).inner z w w) ∧
      (∀ t ∈ Ioo d v, ∀ z ∈ riemannianClosedBallOf gMinus (f y) r,
        ∀ w : TangentSpace ThreeModel z,
        μ * gMinus.inner z w w ≤ (E.incoming.flow.base.metric (T - t ^ 2)).inner z w w) := by
  have hclock : ContinuousOn (fun t : ℝ => T - t ^ 2) (Icc 0 v) :=
    (continuous_const.fun_sub (continuous_id.fun_pow 2)).continuousOn
  obtain ⟨rp, cp, hrp, hcp, hKp, hKprange, hboundp⟩ :=
    hS.smoothMetric.exists_pos_isCompact_riemannianClosedBallOf_metric_lower_of_localPullMetric
      G.flow.base.metric g hg hgi (g x) ⟨x, rfl⟩ isCompact_Icc
      (show Ioo 0 d ⊆ Icc 0 v from fun t ht => ⟨ht.1.le, ht.2.le.trans hdv⟩)
      (fun t => T - t ^ 2) hclock htime gPlus hafter
  obtain ⟨rm, cm, hrm, hcm, hKm, hKmrange, hboundm⟩ :=
    hS.smoothMetric.exists_pos_isCompact_riemannianClosedBallOf_metric_lower_of_localPullMetric
      E.incoming.flow.base.metric f hf hfi (f y) ⟨y, rfl⟩ isCompact_Icc
      (show Ioo d v ⊆ Icc 0 v from fun t ht => ⟨hd.trans ht.1.le, ht.2.le⟩)
      (fun t => T - t ^ 2) hclock htime gMinus hbefore
  let r := min rp rm
  let μ := min cp cm
  have hsubp : riemannianClosedBallOf gPlus (g x) r ⊆ riemannianClosedBallOf gPlus (g x) rp :=
    riemannianClosedBallOf_mono gPlus (g x) (min_le_left _ _)
  have hsubm : riemannianClosedBallOf gMinus (f y) r ⊆ riemannianClosedBallOf gMinus (f y) rm :=
    riemannianClosedBallOf_mono gMinus (f y) (min_le_right _ _)
  refine ⟨r, μ, lt_min hrp hrm, lt_min hcp hcm,
    hKp.of_isClosed_subset (isClosed_riemannianClosedBallOf _ _ _) hsubp,
    hKm.of_isClosed_subset (isClosed_riemannianClosedBallOf _ _ _) hsubm,
    hsubp.trans hKprange, hsubm.trans hKmrange, ?_, ?_⟩
  · intro t ht z hz w
    exact (mul_le_mul_of_nonneg_right (min_le_left cp cm)
      (metric_inner_self_nonneg gPlus z w)).trans (hboundp t ht z (hsubp hz) w)
  · intro t ht z hz w
    exact (mul_le_mul_of_nonneg_right (min_le_right cp cm)
      (metric_inner_self_nonneg gMinus z w)).trans (hboundm t ht z (hsubm hz) w)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

end

noncomputable section
open Set Manifold TopologicalSpace MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

universe u
variable {P Q : OrientedThreeStage.{u}} {a s b : ℝ} (E : MetricCutCapEvent P Q a s)
  (G : Q.IncomingSlab s b)
  {X : Type u} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
  [IsManifold ThreeModel ∞ X] [T2Space X]
  (f : X → P.Carrier) (g : X → Q.Carrier)
  (hf : IsLocalDiffeomorph ThreeModel ThreeModel ∞ f)
  (hg : IsLocalDiffeomorph ThreeModel ThreeModel ∞ g)
  (hfi : Function.Injective f) (hgi : Function.Injective g)
  (hcross : ∀ z : X, E.RegularCrossing (f z) (g z))

include hfi hgi hcross in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_eventRegularizedC1Cost_eq_of_low_survivor_minimum
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D)
    (hS : IsSolutionOn S) (T : ℝ) {d v : ℝ} (hd : 0 < d) (hdv : d < v)
    (hclock : T - d ^ 2 = s)
    (htime : ∀ r ∈ Icc 0 v, T - r ^ 2 ∈ D.carrier)
    (htimePlus : ∀ r ∈ Icc 0 d, T - r ^ 2 ∈ (RealTimeInterval.closedOpen s b G.lt).carrier)
    (htimeMinus : ∀ r ∈ Ioc d v, T - r ^ 2 ∈ (RealTimeInterval.closedOpen a s E.incoming.lt).carrier)
    (hbefore : ∀ r ∈ Ioo d v, S.base.metric (T - r ^ 2) =
      localPullMetric (E.incoming.flow.base.metric (T - r ^ 2)) f hf)
    (hafter : ∀ r ∈ Ioo 0 d, S.base.metric (T - r ^ 2) =
      localPullMetric (G.flow.base.metric (T - r ^ 2)) g hg)
    (x y : X) (gPlus : Q.Metric) (gMinus : P.Metric) :
    ∃ r μ : ℝ, 0 < r ∧ 0 < μ ∧ ∀ B : ℝ, 0 ≤ B →
      (∀ t ∈ Ioo 0 d, ∀ z : Q.Carrier, -B ≤ G.flow.scalar (T - t ^ 2) z) →
      (∀ t ∈ Ioo d v, ∀ z : P.Carrier, -B ≤ E.incoming.flow.scalar (T - t ^ 2) z) →
      ∀ η : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 η → η 0 = x → η v = y →
      (∀ γ : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 γ →
        γ 0 = x → γ v = y → lRegularizedAction S T η 0 v ≤ lRegularizedAction S T γ 0 v) →
      lRegularizedAction S T η 0 v < μ * r ^ 2 / (2 * v) - 2 * B * v ^ 3 →
      E.eventRegularizedC1Cost G T d v (g x) (f y) =
        (lRegularizedAction S T η 0 v : WithTop ℝ) := by
  obtain ⟨r, μ, hr, hμ, hKp, hKm, hKprange, hKmrange, hboundp, hboundm⟩ :=
    E.exists_compact_balls_metric_lower_across_event G f g hf hg hfi hgi S hS T hd.le hdv.le
      htime hbefore hafter x y gPlus gMinus
  refine ⟨r, μ, hr, hμ, ?_⟩
  intro B hB hscalarPlus hscalarMinus η hη hηzero hηend hmin hηlow
  have hcost := E.eventRegularizedC1Cost_eq_of_survivor_minimum_and_frontier_separation
    G f g hf hg hfi hgi hcross S hS T hd hdv hclock htime htimePlus htimeMinus
    hbefore hafter η hη
    (fun γ hγ hzero hend => hmin γ hγ (hzero.trans hηzero) (hend.trans hηend))
    hμ.le hB hr.le gPlus gMinus
    (isClosed_riemannianClosedBallOf gPlus (g x) r)
    (isClosed_riemannianClosedBallOf gMinus (f y) r) hKprange hKmrange
    (by simpa only [hηzero] using mem_interior_riemannianClosedBallOf gPlus (g x) hr)
    (by simpa only [hηend] using mem_interior_riemannianClosedBallOf gMinus (f y) hr)
    hboundp hboundm hscalarPlus hscalarMinus ?_ ?_ hηlow
  · simpa only [hηzero, hηend] using hcost
  · intro z hz
    rw [hηzero, riemannianEDistOf_eq_of_mem_frontier_riemannianClosedBallOf gPlus (g x) hz]
  · intro z hz
    rw [hηend, riemannianEDistOf_comm gMinus z (f y),
      riemannianEDistOf_eq_of_mem_frontier_riemannianClosedBallOf gMinus (f y) hz]

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

end

set_option autoImplicit false
noncomputable section
open Set Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

universe u
variable {P Q : OrientedThreeStage.{u}} {a s b : ℝ} (E : MetricCutCapEvent P Q a s)
  (G : Q.IncomingSlab s b)
  {X : Type u} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
  [IsManifold ThreeModel ∞ X] [T2Space X]
  (f : X → P.Carrier) (g : X → Q.Carrier)
  (hf : IsLocalDiffeomorph ThreeModel ThreeModel ∞ f)
  (hg : IsLocalDiffeomorph ThreeModel ThreeModel ∞ g)

private theorem le_on_Icc_of_le_on_split_Ioo
    {F : ℝ → ℝ} {d v C : ℝ} (hd : 0 < d) (hdv : d < v)
    (hF : ContinuousOn F (Icc 0 v))
    (hplus : ∀ t ∈ Ioo 0 d, C ≤ F t) (hminus : ∀ t ∈ Ioo d v, C ≤ F t) :
    ∀ t ∈ Icc 0 v, C ≤ F t := by
  intro t ht
  by_cases htd : t ≤ d
  · have hclosure : closure (Ioo (0 : ℝ) d) = Icc 0 d := closure_Ioo hd.ne
    apply le_on_closure hplus continuousOn_const
      (hF.mono (by rw [hclosure]; exact Icc_subset_Icc le_rfl hdv.le))
    rw [hclosure]
    exact ⟨ht.1, htd⟩
  · have hclosure : closure (Ioo d v) = Icc d v := closure_Ioo hdv.ne
    apply le_on_closure hminus continuousOn_const
      (hF.mono (by rw [hclosure]; exact Icc_subset_Icc hd.le le_rfl))
    rw [hclosure]
    exact ⟨le_of_not_ge htd, ht.2⟩

private theorem scalar_eq_of_metric_eq_localPullMetric
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace ThreeSpace Y]
    [IsManifold ThreeModel ∞ Y] [T2Space Y]
    {D D' : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D)
    (S' : SolutionOn (I := ThreeModel) (M := Y) D')
    (p : X → Y) (hp : IsLocalDiffeomorph ThreeModel ThreeModel ∞ p)
    {t : ℝ} (hmetric : S.base.metric t = localPullMetric (S'.base.metric t) p hp) (z : X) :
    S.scalar t z = S'.scalar t (p z) := by
  simpa only [SolutionOn.scalar, SolutionFamily.scalar, hmetric] using
    metricScalarAt_localPull (S'.base.metric t) p hp z

private theorem scalar_clock_continuousOn
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D)
    (hS : IsSolutionOn S) (T v : ℝ)
    (htime : ∀ r ∈ Icc 0 v, T - r ^ 2 ∈ D.carrier) (z : X) :
    ContinuousOn (fun t : ℝ => S.scalar (T - t ^ 2) z) (Icc 0 v) := by
  have hmap : ContinuousOn (fun t : ℝ => (T - t ^ 2, z)) (Icc 0 v) :=
    ((continuous_const.fun_sub (continuous_id.fun_pow 2)).prodMk continuous_const).continuousOn
  have hmaps : MapsTo (fun t : ℝ => (T - t ^ 2, z)) (Icc 0 v) (D.carrier ×ˢ (univ : Set X)) :=
    fun t ht => ⟨htime t ht, mem_univ z⟩
  exact hS.scalarCont.comp (f := fun t : ℝ => (T - t ^ 2, z)) hmap hmaps

theorem scalar_lower_across_event_of_localPullMetric
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D)
    (hS : IsSolutionOn S) (T : ℝ) {d v C : ℝ} (hd : 0 < d) (hdv : d < v)
    (htime : ∀ r ∈ Icc 0 v, T - r ^ 2 ∈ D.carrier)
    (hbefore : ∀ r ∈ Ioo d v, S.base.metric (T - r ^ 2) =
      localPullMetric (E.incoming.flow.base.metric (T - r ^ 2)) f hf)
    (hafter : ∀ r ∈ Ioo 0 d, S.base.metric (T - r ^ 2) =
      localPullMetric (G.flow.base.metric (T - r ^ 2)) g hg)
    (hscalarPlus : ∀ r ∈ Ioo 0 d, ∀ z : Q.Carrier, C ≤ G.flow.scalar (T - r ^ 2) z)
    (hscalarMinus : ∀ r ∈ Ioo d v, ∀ z : P.Carrier, C ≤ E.incoming.flow.scalar (T - r ^ 2) z) :
    ∀ r ∈ Icc 0 v, ∀ z : X, C ≤ S.scalar (T - r ^ 2) z := by
  intro r hr z
  apply le_on_Icc_of_le_on_split_Ioo hd hdv (scalar_clock_continuousOn S hS T v htime z) _ _ r hr
  · intro t ht
    rw [scalar_eq_of_metric_eq_localPullMetric S G.flow g hg (hafter t ht) z]
    exact hscalarPlus t ht (g z)
  · intro t ht
    rw [scalar_eq_of_metric_eq_localPullMetric S E.incoming.flow f hf (hbefore t ht) z]
    exact hscalarMinus t ht (f z)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

end

noncomputable section
open Set Manifold TopologicalSpace MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

universe u
variable {P Q : OrientedThreeStage.{u}} {a s b : ℝ} (E : MetricCutCapEvent P Q a s)
  (G : Q.IncomingSlab s b)
  {X : Type u} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
  [IsManifold ThreeModel ∞ X] [T2Space X] [TopologicalSpace.MetrizableSpace X]
  (f : X → P.Carrier) (g : X → Q.Carrier)
  (hf : IsLocalDiffeomorph ThreeModel ThreeModel ∞ f)
  (hg : IsLocalDiffeomorph ThreeModel ThreeModel ∞ g)
  (hfi : Function.Injective f) (hgi : Function.Injective g)
  (hcross : ∀ z : X, E.RegularCrossing (f z) (g z))

include hfi hgi hcross in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_eventRegularizedC1Cost_minimizer_of_low_seed
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D)
    (hS : IsSolutionOn S) (T : ℝ) {d v : ℝ} (hd : 0 < d) (hdv : d < v)
    (hclock : T - d ^ 2 = s)
    (hreg : ∀ r ∈ Icc 0 v, T - r ^ 2 ∈ D.regular)
    (htimePlus : ∀ r ∈ Icc 0 d, T - r ^ 2 ∈ (RealTimeInterval.closedOpen s b G.lt).carrier)
    (htimeMinus : ∀ r ∈ Ioc d v, T - r ^ 2 ∈ (RealTimeInterval.closedOpen a s E.incoming.lt).carrier)
    (hbefore : ∀ r ∈ Ioo d v, S.base.metric (T - r ^ 2) =
      localPullMetric (E.incoming.flow.base.metric (T - r ^ 2)) f hf)
    (hafter : ∀ r ∈ Ioo 0 d, S.base.metric (T - r ^ 2) =
      localPullMetric (G.flow.base.metric (T - r ^ 2)) g hg)
    (x y : X) (gPlus : Q.Metric) (gMinus : P.Metric) :
    ∃ r μ : ℝ, 0 < r ∧ 0 < μ ∧ ∀ B : ℝ, 0 ≤ B →
      (∀ t ∈ Ioo 0 d, ∀ z : Q.Carrier, -B ≤ G.flow.scalar (T - t ^ 2) z) →
      (∀ t ∈ Ioo d v, ∀ z : P.Carrier, -B ≤ E.incoming.flow.scalar (T - t ^ 2) z) →
      ∀ α₀ : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 α₀ → α₀ 0 = x → α₀ v = y →
      lRegularizedAction S T α₀ 0 v < μ * r ^ 2 / (2 * v) - 2 * B * v ^ 3 →
      ∃ η : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 η ∧ η 0 = x ∧ η v = y ∧
        E.eventRegularizedC1Cost G T d v (g x) (f y) =
          (lRegularizedAction S T η 0 v : WithTop ℝ) ∧
        ∀ γ : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 γ → γ 0 = x → γ v = y →
          lRegularizedAction S T η 0 v ≤ lRegularizedAction S T γ 0 v := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have htime (r : ℝ) (hr : r ∈ Icc 0 v) := D.regular_subset (hreg r hr)
  have hv : 0 < v := hd.trans hdv
  obtain ⟨re, μe, hre, hμe, hevent⟩ := E.exists_eventRegularizedC1Cost_eq_of_low_survivor_minimum
    G f g hf hg hfi hgi hcross S hS T hd hdv hclock htime htimePlus htimeMinus
    hbefore hafter x y gPlus gMinus
  obtain ⟨rl, μl, hrl, hμl, _, _, hlocal⟩ := exists_compact_ball_lRegularizedMinC1_of_action_lt
    S hS T (a := 0) (b := v) (v := v) le_rfl hv le_rfl hreg x (S.base.metric T)
    (show (univ : Set X) ∈ 𝓝 x from Filter.univ_mem)
  let r := min re rl
  let μ := min μe μl
  refine ⟨r, μ, lt_min hre hrl, lt_min hμe hμl, ?_⟩
  intro B hB hplus hminus α₀ hα₀ hzero hend hseed
  have hbound (r' μ' : ℝ) (hr' : r ≤ r') (hμ' : μ ≤ μ') :
      μ * r ^ 2 / (2 * v) - 2 * B * v ^ 3 ≤ μ' * r' ^ 2 / (2 * v) - 2 * B * v ^ 3 := by
    apply sub_le_sub_right
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul hμ' (pow_le_pow_left₀ (lt_min hre hrl).le hr' 2)
      (sq_nonneg r) (le_trans (lt_min hμe hμl).le hμ')
  have hsmallLocal := hseed.trans_le (hbound rl μl (min_le_right _ _) (min_le_right _ _))
  have hcommon := E.scalar_lower_across_event_of_localPullMetric G f g hf hg S hS T hd hdv
    htime hbefore hafter hplus hminus
  obtain ⟨η, hη, hηzero, hηend, _, hmin⟩ := hlocal B hB
    (fun t ht z => hcommon t (Ioo_subset_Icc_self ht) z) y α₀ hα₀ hzero hend
    (by simpa only [sub_zero, mul_assoc, pow_succ] using hsmallLocal)
  have hηlow : lRegularizedAction S T η 0 v < μe * re ^ 2 / (2 * v) - 2 * B * v ^ 3 :=
    (hmin α₀ hα₀ hzero hend).trans_lt
      (hseed.trans_le (hbound re μe (min_le_left _ _) (min_le_left _ _)))
  exact ⟨η, hη, hηzero, hηend,
    hevent B hB hplus hminus η hη hηzero hηend hmin hηlow, hmin⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

end

noncomputable section
open Set Manifold TopologicalSpace MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

universe u
variable {P Q : OrientedThreeStage.{u}} {a s b : ℝ} (E : MetricCutCapEvent P Q a s)
  (G : Q.IncomingSlab s b)
  {X : Type u} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
  [IsManifold ThreeModel ∞ X] [T2Space X]
  (f : X → P.Carrier) (g : X → Q.Carrier)
  (hf : IsLocalDiffeomorph ThreeModel ThreeModel ∞ f)
  (hg : IsLocalDiffeomorph ThreeModel ThreeModel ∞ g)
  (hcross : ∀ z : X, E.RegularCrossing (f z) (g z))

include hcross in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem action_mem_eventRegularizedC1ActionValues_of_survivor_curve
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D)
    (hS : IsSolutionOn S) (T : ℝ) {d v : ℝ} (hd : 0 < d) (hdv : d < v)
    (hclock : T - d ^ 2 = s)
    (htime : ∀ r ∈ Icc 0 v, T - r ^ 2 ∈ D.carrier)
    (htimePlus : ∀ r ∈ Icc 0 d, T - r ^ 2 ∈ (RealTimeInterval.closedOpen s b G.lt).carrier)
    (htimeMinus : ∀ r ∈ Ioc d v, T - r ^ 2 ∈ (RealTimeInterval.closedOpen a s E.incoming.lt).carrier)
    (hbefore : ∀ r ∈ Ioo d v, S.base.metric (T - r ^ 2) =
      localPullMetric (E.incoming.flow.base.metric (T - r ^ 2)) f hf)
    (hafter : ∀ r ∈ Ioo 0 d, S.base.metric (T - r ^ 2) =
      localPullMetric (G.flow.base.metric (T - r ^ 2)) g hg)
    (η : ℝ → X) (hη : ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 η) :
    lRegularizedAction S T η 0 v ∈ E.eventRegularizedC1ActionValues G T d v (g (η 0)) (f (η v)) := by
  have hint (u w : ℝ) (hu : 0 ≤ u) (huw : u ≤ w) (hw : w ≤ v) :
      IntervalIntegrable (lRegularizedLagrangian S T η) volume u w := by
    have hc := lRegularizedLagrangian_continuousOn_carrier S hS η hη
    have hh := hc.comp (s := Icc u w) (continuous_const.prodMk continuous_id).continuousOn
      (fun r hr => htime r ⟨hu.trans hr.1, hr.2.trans hw⟩)
    exact hh.intervalIntegrable_of_Icc huw
  have hLagOut := lagrangian_eq_localPullback_on_interval S G.flow g hg T 0 d η hη
    (by simpa only [uIoo_of_le hd.le] using hafter)
  have hLagIn := lagrangian_eq_localPullback_on_interval S E.incoming.flow f hf T d v η hη
    (by simpa only [uIoo_of_le hdv.le] using hbefore)
  have hout : lRegularizedAction S T η 0 d = lRegularizedAction G.flow T (g ∘ η) 0 d :=
    intervalIntegral.integral_congr_uIoo hLagOut
  have hin : lRegularizedAction S T η d v = lRegularizedAction E.incoming.flow T (f ∘ η) d v :=
    intervalIntegral.integral_congr_uIoo hLagIn
  have hηPlus := (hint 0 d le_rfl hd.le hdv.le).congr_uIoo hLagOut
  have hηMinus := (hint d v hd.le hdv.le le_rfl).congr_uIoo hLagIn
  have haction : lRegularizedAction G.flow T (g ∘ η) 0 d +
      lRegularizedAction E.incoming.flow T (f ∘ η) d v = lRegularizedAction S T η 0 v := by
    rw [← hout, ← hin]
    exact lRegularizedAction_add S T η 0 d v (hint 0 d le_rfl hd.le hdv.le) (hint d v hd.le hdv.le le_rfl)
  refine ⟨hd.le, hdv.le, hclock, htimePlus, htimeMinus, g ∘ η, f ∘ η,
    (hg.contMDiff.of_le (by norm_num)).comp hη, (hf.contMDiff.of_le (by norm_num)).comp hη,
    hηPlus, hηMinus, rfl, rfl, ?_, haction⟩
  obtain ⟨z, _, hz, hzg⟩ := hcross (η d)
  exact ⟨z, hz, hzg⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

end

noncomputable section
open Set Manifold TopologicalSpace MeasureTheory
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

universe u
variable {P Q : OrientedThreeStage.{u}} {a s b : ℝ} (E : MetricCutCapEvent P Q a s)
  (G : Q.IncomingSlab s b)
  {X : Type u} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
  [IsManifold ThreeModel ∞ X] [T2Space X]
  (f : X → P.Carrier) (g : X → Q.Carrier)
  (hf : IsLocalDiffeomorph ThreeModel ThreeModel ∞ f)
  (hg : IsLocalDiffeomorph ThreeModel ThreeModel ∞ g)
  (hcross : ∀ z : X, E.RegularCrossing (f z) (g z))

include hcross in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_open_pos_volume_eventRegularizedC1Cost_lt_of_survivor_seed
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D)
    (hS : IsSolutionOn S) (T : ℝ) {d v B L : ℝ} (hd : 0 < d) (hdv : d < v) (hB : 0 ≤ B)
    (hclock : T - d ^ 2 = s)
    (hreg : ∀ r ∈ Icc 0 v, T - r ^ 2 ∈ D.regular)
    (htimePlus : ∀ r ∈ Icc 0 d, T - r ^ 2 ∈ (RealTimeInterval.closedOpen s b G.lt).carrier)
    (htimeMinus : ∀ r ∈ Ioc d v, T - r ^ 2 ∈ (RealTimeInterval.closedOpen a s E.incoming.lt).carrier)
    (hbefore : ∀ r ∈ Ioo d v, S.base.metric (T - r ^ 2) =
      localPullMetric (E.incoming.flow.base.metric (T - r ^ 2)) f hf)
    (hafter : ∀ r ∈ Ioo 0 d, S.base.metric (T - r ^ 2) =
      localPullMetric (G.flow.base.metric (T - r ^ 2)) g hg)
    (hscalarPlus : ∀ t ∈ Ioo 0 d, ∀ z : Q.Carrier, -B ≤ G.flow.scalar (T - t ^ 2) z)
    (hscalarMinus : ∀ t ∈ Ioo d v, ∀ z : P.Carrier, -B ≤ E.incoming.flow.scalar (T - t ^ 2) z)
    (η : ℝ → X) (hη : ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 η)
    (hseed : lRegularizedAction S T η 0 v < L) :
    ∃ U : Set P.Carrier, IsOpen U ∧ f (η v) ∈ U ∧ U ⊆ range f ∧
      (∀ y ∈ U, E.eventRegularizedC1Cost G T d v (g (η 0)) y < (L : WithTop ℝ)) ∧
      0 < riemannianVolumeMeasure ThreeModel P.Carrier (E.incoming.flow.base.metric (T - v ^ 2)) U := by
  obtain ⟨V, hV, hηV, α, hα, hstart, hend, _, hact⟩ :=
    exists_open_endpoint_family_of_lRegularizedAction_lt S hS T (hd.trans hdv)
      (fun t ht => D.regular_subset (hreg t ht)) η hη hseed
  have hopen : IsOpen (f '' V) := hf.isOpenMap V hV
  refine ⟨f '' V, hopen, ⟨η v, hηV, rfl⟩, image_subset_range _ _, ?_, ?_⟩
  · rintro y ⟨z, hz, rfl⟩
    have hmem := E.action_mem_eventRegularizedC1ActionValues_of_survivor_curve G f g hf hg hcross
      S hS T hd hdv hclock (fun t ht => D.regular_subset (hreg t ht)) htimePlus htimeMinus
      hbefore hafter (α z) (hα z hz)
    rw [hstart z hz, hend z hz] at hmem
    have hcost := E.eventRegularizedC1Cost_le_of_competitor G T hd.le hdv.le hB
      hscalarPlus hscalarMinus (g (η 0)) (f z) hmem
    exact hcost.trans_lt (WithTop.coe_lt_coe.mpr (hact z hz))
  · let _ : (riemannianVolumeMeasure ThreeModel P.Carrier
        (E.incoming.flow.base.metric (T - v ^ 2))).IsOpenPosMeasure :=
      riemannianVolumeMeasure_isOpenPosMeasure _
    exact hopen.measure_pos _ ⟨_, ⟨η v, hηV, rfl⟩⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

end

noncomputable section
open Set Manifold TopologicalSpace MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

universe u
variable {P Q : OrientedThreeStage.{u}} {a s b : ℝ} (E : MetricCutCapEvent P Q a s)
  (G : Q.IncomingSlab s b)
  {X : Type u} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
  [IsManifold ThreeModel ∞ X] [T2Space X] [TopologicalSpace.MetrizableSpace X]
  (f : X → P.Carrier) (g : X → Q.Carrier)
  (hf : IsLocalDiffeomorph ThreeModel ThreeModel ∞ f)
  (hg : IsLocalDiffeomorph ThreeModel ThreeModel ∞ g)
  (hfi : Function.Injective f) (hgi : Function.Injective g)
  (hcross : ∀ z : X, E.RegularCrossing (f z) (g z))

include hfi hgi hcross in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_eventRegularizedC1Cost_minimizingVector_of_low_seed
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D)
    (hS : IsSolutionOn S) (T : ℝ) {d v : ℝ} (hd : 0 < d) (hdv : d < v)
    (hclock : T - d ^ 2 = s)
    (hreg : ∀ r ∈ Icc 0 v, T - r ^ 2 ∈ D.regular)
    (htimePlus : ∀ r ∈ Icc 0 d, T - r ^ 2 ∈ (RealTimeInterval.closedOpen s b G.lt).carrier)
    (htimeMinus : ∀ r ∈ Ioc d v, T - r ^ 2 ∈ (RealTimeInterval.closedOpen a s E.incoming.lt).carrier)
    (hbefore : ∀ r ∈ Ioo d v, S.base.metric (T - r ^ 2) =
      localPullMetric (E.incoming.flow.base.metric (T - r ^ 2)) f hf)
    (hafter : ∀ r ∈ Ioo 0 d, S.base.metric (T - r ^ 2) =
      localPullMetric (G.flow.base.metric (T - r ^ 2)) g hg)
    (x y : X) (gPlus : Q.Metric) (gMinus : P.Metric) :
    ∃ r μ : ℝ, 0 < r ∧ 0 < μ ∧ ∀ B : ℝ, 0 ≤ B →
      (∀ t ∈ Ioo 0 d, ∀ z : Q.Carrier, -B ≤ G.flow.scalar (T - t ^ 2) z) →
      (∀ t ∈ Ioo d v, ∀ z : P.Carrier, -B ≤ E.incoming.flow.scalar (T - t ^ 2) z) →
      ∀ α₀ : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 α₀ → α₀ 0 = x → α₀ v = y →
      lRegularizedAction S T α₀ 0 v < μ * r ^ 2 / (2 * v) - 2 * B * v ^ 3 →
      ∃ Z : TangentSpace ThreeModel x, (Z, v ^ 2) ∈ lMinDomain S T x ∧
        lExp S T x Z (v ^ 2) = y ∧
        E.eventRegularizedC1Cost G T d v (g x) (f y) =
          (lRegularizedAction S T (lRegularizedCurve S T x Z) 0 v : WithTop ℝ) ∧
        lRegularizedAction S T (lRegularizedCurve S T x Z) 0 v ≤ lRegularizedAction S T α₀ 0 v := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨r, μ, hr, hμ, hall⟩ := E.exists_eventRegularizedC1Cost_minimizer_of_low_seed
    G f g hf hg hfi hgi hcross S hS T hd hdv hclock hreg htimePlus htimeMinus hbefore hafter x y gPlus gMinus
  refine ⟨r, μ, hr, hμ, ?_⟩
  intro B hB hplus hminus α₀ hα₀ hzero hend hlow
  obtain ⟨η, hη, hηzero, hηend, hcost, hmin⟩ := hall B hB hplus hminus α₀ hα₀ hzero hend hlow
  have hm : ∀ δ : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 δ → δ 0 = η 0 → δ v = η v →
      lRegularizedAction S T η 0 v ≤ lRegularizedAction S T δ 0 v :=
    fun δ hδ hδzero hδend => hmin δ hδ (hδzero.trans hηzero) (hδend.trans hηend)
  cases hηzero
  obtain ⟨Z, hZ, hZend, _, hact⟩ := exists_lMinimizingVector_of_minimal S hS T (hd.trans hdv) hreg η hη hm
  rw [hηend] at hZend
  exact ⟨Z, hZ, hZend, hcost.trans (congrArg (fun r : ℝ => (r : WithTop ℝ)) hact.symm),
    hact.trans_le (hmin α₀ hα₀ hzero hend)⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

end

noncomputable section
open Set Manifold TopologicalSpace MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

universe u
variable {P Q : OrientedThreeStage.{u}} {a s b : ℝ} (E : MetricCutCapEvent P Q a s)
  (G : Q.IncomingSlab s b)
  {X : Type u} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
  [IsManifold ThreeModel ∞ X] [T2Space X]
  (f : X → P.Carrier) (g : X → Q.Carrier)
  (hf : IsLocalDiffeomorph ThreeModel ThreeModel ∞ f)
  (hg : IsLocalDiffeomorph ThreeModel ThreeModel ∞ g)
  (hfi : Function.Injective f) (hgi : Function.Injective g)
  (hcross : ∀ z : X, E.RegularCrossing (f z) (g z))

include hfi hgi hcross in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_open_eventRegularizedC1Cost_eq_of_low_survivor_minimum
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D)
    (hS : IsSolutionOn S) (T : ℝ) {d v : ℝ} (hd : 0 < d) (hdv : d < v)
    (hclock : T - d ^ 2 = s)
    (htime : ∀ r ∈ Icc 0 v, T - r ^ 2 ∈ D.carrier)
    (htimePlus : ∀ r ∈ Icc 0 d, T - r ^ 2 ∈ (RealTimeInterval.closedOpen s b G.lt).carrier)
    (htimeMinus : ∀ r ∈ Ioc d v, T - r ^ 2 ∈ (RealTimeInterval.closedOpen a s E.incoming.lt).carrier)
    (hbefore : ∀ r ∈ Ioo d v, S.base.metric (T - r ^ 2) =
      localPullMetric (E.incoming.flow.base.metric (T - r ^ 2)) f hf)
    (hafter : ∀ r ∈ Ioo 0 d, S.base.metric (T - r ^ 2) =
      localPullMetric (G.flow.base.metric (T - r ^ 2)) g hg)
    (x y₀ : X) (gPlus : Q.Metric) (gMinus : P.Metric) :
    ∃ U : Set X, IsOpen U ∧ y₀ ∈ U ∧ ∃ r μ : ℝ, 0 < r ∧ 0 < μ ∧
      ∀ B : ℝ, 0 ≤ B →
      (∀ t ∈ Ioo 0 d, ∀ z : Q.Carrier, -B ≤ G.flow.scalar (T - t ^ 2) z) →
      (∀ t ∈ Ioo d v, ∀ z : P.Carrier, -B ≤ E.incoming.flow.scalar (T - t ^ 2) z) →
      ∀ y ∈ U, ∀ η : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 η → η 0 = x → η v = y →
      (∀ γ : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 γ →
        γ 0 = x → γ v = y → lRegularizedAction S T η 0 v ≤ lRegularizedAction S T γ 0 v) →
      lRegularizedAction S T η 0 v < μ * r ^ 2 / (2 * v) - 2 * B * v ^ 3 →
      E.eventRegularizedC1Cost G T d v (g x) (f y) =
        (lRegularizedAction S T η 0 v : WithTop ℝ) := by
  obtain ⟨R, μ, hR, hμ, hKp, hKm, hKprange, hKmrange, hboundp, hboundm⟩ :=
    E.exists_compact_balls_metric_lower_across_event G f g hf hg hfi hgi S hS T hd.le hdv.le
      htime hbefore hafter x y₀ gPlus gMinus
  let U : Set X := f ⁻¹' riemannianBallOf gMinus (f y₀) (R / 2)
  have hU : IsOpen U :=
    (isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist gMinus (f y₀)) continuous_const).preimage
      hf.contMDiff.continuous
  have hy₀ : y₀ ∈ U := by
    change riemannianEDistOf gMinus (f y₀) (f y₀) < ENNReal.ofReal (R / 2)
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (half_pos hR)
  refine ⟨U, hU, hy₀, R / 2, μ, half_pos hR, hμ, ?_⟩
  intro B hB hscalarPlus hscalarMinus y hy η hη hηzero hηend hmin hηlow
  have hyInterior : f y ∈ interior (riemannianClosedBallOf gMinus (f y₀) R) := by
    apply riemannianBallOf_subset_interior_riemannianClosedBallOf gMinus (f y₀) R
    exact (riemannianBallOf_mono gMinus (f y₀) (by linarith : R / 2 ≤ R)) hy
  have hcost := E.eventRegularizedC1Cost_eq_of_survivor_minimum_and_frontier_separation
    G f g hf hg hfi hgi hcross S hS T hd hdv hclock htime htimePlus htimeMinus
    hbefore hafter η hη
    (fun γ hγ hzero hend => hmin γ hγ (hzero.trans hηzero) (hend.trans hηend))
    hμ.le hB (half_pos hR).le gPlus gMinus
    (isClosed_riemannianClosedBallOf gPlus (g x) R)
    (isClosed_riemannianClosedBallOf gMinus (f y₀) R) hKprange hKmrange
    (by simpa only [hηzero] using mem_interior_riemannianClosedBallOf gPlus (g x) hR)
    (by simpa only [hηend] using hyInterior)
    hboundp hboundm hscalarPlus hscalarMinus ?_ ?_ hηlow
  · simpa only [hηzero, hηend] using hcost
  · intro z hz
    rw [hηzero, riemannianEDistOf_eq_of_mem_frontier_riemannianClosedBallOf gPlus (g x) hz]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · intro z hz
    rw [hηend]
    exact ofReal_half_le_riemannianEDistOf_of_mem_ball_of_mem_frontier gMinus (f y₀) hR hy hz

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

end

noncomputable section
open Set Manifold TopologicalSpace MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

universe u
variable {P Q : OrientedThreeStage.{u}} {a s b : ℝ} (E : MetricCutCapEvent P Q a s)
  (G : Q.IncomingSlab s b)
  {X : Type u} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
  [IsManifold ThreeModel ∞ X] [T2Space X] [TopologicalSpace.MetrizableSpace X]
  (f : X → P.Carrier) (g : X → Q.Carrier)
  (hf : IsLocalDiffeomorph ThreeModel ThreeModel ∞ f)
  (hg : IsLocalDiffeomorph ThreeModel ThreeModel ∞ g)
  (hfi : Function.Injective f) (hgi : Function.Injective g)
  (hcross : ∀ z : X, E.RegularCrossing (f z) (g z))

include hfi hgi hcross in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_open_eventRegularizedC1Cost_minimizer_of_low_seed
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D)
    (hS : IsSolutionOn S) (T : ℝ) {d v : ℝ} (hd : 0 < d) (hdv : d < v)
    (hclock : T - d ^ 2 = s)
    (hreg : ∀ r ∈ Icc 0 v, T - r ^ 2 ∈ D.regular)
    (htimePlus : ∀ r ∈ Icc 0 d, T - r ^ 2 ∈ (RealTimeInterval.closedOpen s b G.lt).carrier)
    (htimeMinus : ∀ r ∈ Ioc d v, T - r ^ 2 ∈ (RealTimeInterval.closedOpen a s E.incoming.lt).carrier)
    (hbefore : ∀ r ∈ Ioo d v, S.base.metric (T - r ^ 2) =
      localPullMetric (E.incoming.flow.base.metric (T - r ^ 2)) f hf)
    (hafter : ∀ r ∈ Ioo 0 d, S.base.metric (T - r ^ 2) =
      localPullMetric (G.flow.base.metric (T - r ^ 2)) g hg)
    (x y₀ : X) (gPlus : Q.Metric) (gMinus : P.Metric) :
    ∃ U : Set X, IsOpen U ∧ y₀ ∈ U ∧ ∃ r μ : ℝ, 0 < r ∧ 0 < μ ∧
      ∀ B : ℝ, 0 ≤ B →
      (∀ t ∈ Ioo 0 d, ∀ z : Q.Carrier, -B ≤ G.flow.scalar (T - t ^ 2) z) →
      (∀ t ∈ Ioo d v, ∀ z : P.Carrier, -B ≤ E.incoming.flow.scalar (T - t ^ 2) z) →
      ∀ y ∈ U, ∀ α₀ : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 α₀ → α₀ 0 = x → α₀ v = y →
      lRegularizedAction S T α₀ 0 v < μ * r ^ 2 / (2 * v) - 2 * B * v ^ 3 →
      ∃ η : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 η ∧ η 0 = x ∧ η v = y ∧
        E.eventRegularizedC1Cost G T d v (g x) (f y) =
          (lRegularizedAction S T η 0 v : WithTop ℝ) ∧
        ∀ γ : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 γ → γ 0 = x → γ v = y →
          lRegularizedAction S T η 0 v ≤ lRegularizedAction S T γ 0 v := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have htime (r : ℝ) (hr : r ∈ Icc 0 v) := D.regular_subset (hreg r hr)
  have hv : 0 < v := hd.trans hdv
  obtain ⟨U, hU, hy₀, re, μe, hre, hμe, hevent⟩ := E.exists_open_eventRegularizedC1Cost_eq_of_low_survivor_minimum
    G f g hf hg hfi hgi hcross S hS T hd hdv hclock htime htimePlus htimeMinus
    hbefore hafter x y₀ gPlus gMinus
  obtain ⟨rl, μl, hrl, hμl, _, _, hlocal⟩ := exists_compact_ball_lRegularizedMinC1_of_action_lt
    S hS T (a := 0) (b := v) (v := v) le_rfl hv le_rfl hreg x (S.base.metric T)
    (show (univ : Set X) ∈ 𝓝 x from Filter.univ_mem)
  let r := min re rl
  let μ := min μe μl
  refine ⟨U, hU, hy₀, r, μ, lt_min hre hrl, lt_min hμe hμl, ?_⟩
  intro B hB hplus hminus y hy α₀ hα₀ hzero hend hseed
  have hbound (r' μ' : ℝ) (hr' : r ≤ r') (hμ' : μ ≤ μ') :
      μ * r ^ 2 / (2 * v) - 2 * B * v ^ 3 ≤ μ' * r' ^ 2 / (2 * v) - 2 * B * v ^ 3 := by
    apply sub_le_sub_right
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul hμ' (pow_le_pow_left₀ (lt_min hre hrl).le hr' 2)
      (sq_nonneg r) (le_trans (lt_min hμe hμl).le hμ')
  have hsmallLocal := hseed.trans_le (hbound rl μl (min_le_right _ _) (min_le_right _ _))
  have hcommon := E.scalar_lower_across_event_of_localPullMetric G f g hf hg S hS T hd hdv
    htime hbefore hafter hplus hminus
  obtain ⟨η, hη, hηzero, hηend, _, hmin⟩ := hlocal B hB
    (fun t ht z => hcommon t (Ioo_subset_Icc_self ht) z) y α₀ hα₀ hzero hend
    (by simpa only [sub_zero, mul_assoc, pow_succ] using hsmallLocal)
  have hηlow : lRegularizedAction S T η 0 v < μe * re ^ 2 / (2 * v) - 2 * B * v ^ 3 :=
    (hmin α₀ hα₀ hzero hend).trans_lt
      (hseed.trans_le (hbound re μe (min_le_left _ _) (min_le_left _ _)))
  exact ⟨η, hη, hηzero, hηend,
    hevent B hB hplus hminus y hy η hη hηzero hηend hmin hηlow, hmin⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

end

noncomputable section
open Set Manifold TopologicalSpace MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

universe u
variable {P Q : OrientedThreeStage.{u}} {a s b : ℝ} (E : MetricCutCapEvent P Q a s)
  (G : Q.IncomingSlab s b)
  {X : Type u} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
  [IsManifold ThreeModel ∞ X] [T2Space X] [TopologicalSpace.MetrizableSpace X]
  (f : X → P.Carrier) (g : X → Q.Carrier)
  (hf : IsLocalDiffeomorph ThreeModel ThreeModel ∞ f)
  (hg : IsLocalDiffeomorph ThreeModel ThreeModel ∞ g)
  (hfi : Function.Injective f) (hgi : Function.Injective g)
  (hcross : ∀ z : X, E.RegularCrossing (f z) (g z))

include hfi hgi hcross in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_open_eventRegularizedC1Cost_minimizing_vectors_of_low_seed
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D)
    (hS : IsSolutionOn S) (T : ℝ) {d v : ℝ} (hd : 0 < d) (hdv : d < v)
    (hclock : T - d ^ 2 = s)
    (hreg : ∀ r ∈ Icc 0 v, T - r ^ 2 ∈ D.regular)
    (htimePlus : ∀ r ∈ Icc 0 d, T - r ^ 2 ∈ (RealTimeInterval.closedOpen s b G.lt).carrier)
    (htimeMinus : ∀ r ∈ Ioc d v, T - r ^ 2 ∈ (RealTimeInterval.closedOpen a s E.incoming.lt).carrier)
    (hbefore : ∀ r ∈ Ioo d v, S.base.metric (T - r ^ 2) =
      localPullMetric (E.incoming.flow.base.metric (T - r ^ 2)) f hf)
    (hafter : ∀ r ∈ Ioo 0 d, S.base.metric (T - r ^ 2) =
      localPullMetric (G.flow.base.metric (T - r ^ 2)) g hg)
    (x y₀ : X) (gPlus : Q.Metric) (gMinus : P.Metric) :
    ∃ r μ : ℝ, 0 < r ∧ 0 < μ ∧ ∀ B : ℝ, 0 ≤ B →
      (∀ t ∈ Ioo 0 d, ∀ z : Q.Carrier, -B ≤ G.flow.scalar (T - t ^ 2) z) →
      (∀ t ∈ Ioo d v, ∀ z : P.Carrier, -B ≤ E.incoming.flow.scalar (T - t ^ 2) z) →
      ∀ α₀ : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 α₀ → α₀ 0 = x → α₀ v = y₀ →
      lRegularizedAction S T α₀ 0 v < μ * r ^ 2 / (2 * v) - 2 * B * v ^ 3 →
      ∃ V : Set X, IsOpen V ∧ y₀ ∈ V ∧ ∀ y ∈ V,
        ∃ Z : TangentSpace ThreeModel x, (Z, v ^ 2) ∈ lMinDomain S T x ∧
          lExp S T x Z (v ^ 2) = y ∧
          E.eventRegularizedC1Cost G T d v (g x) (f y) =
            (lRegularizedAction S T (lRegularizedCurve S T x Z) 0 v : WithTop ℝ) ∧
          lRegularizedAction S T (lRegularizedCurve S T x Z) 0 v <
            μ * r ^ 2 / (2 * v) - 2 * B * v ^ 3 := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨U, hU, hyU, r, μ, hr, hμ, hminima⟩ :=
    E.exists_open_eventRegularizedC1Cost_minimizer_of_low_seed G f g hf hg hfi hgi hcross
      S hS T hd hdv hclock hreg htimePlus htimeMinus hbefore hafter x y₀ gPlus gMinus
  refine ⟨r, μ, hr, hμ, ?_⟩
  intro B hB hplus hminus α₀ hα₀ hstart hend hseed
  obtain ⟨W, hW, hyW, α, hα, hαstart, hαend, _, hαact⟩ :=
    exists_open_endpoint_family_of_lRegularizedAction_lt S hS T (hd.trans hdv)
      (fun t ht => D.regular_subset (hreg t ht)) α₀ hα₀ hseed
  refine ⟨U ∩ W, hU.inter hW, ⟨hyU, hend ▸ hyW⟩, ?_⟩
  intro y hy
  obtain ⟨η, hη, hηzero, hηend, hcost, hmin⟩ :=
    hminima B hB hplus hminus y hy.1 (α y) (hα y hy.2)
      ((hαstart y hy.2).trans hstart) (hαend y hy.2) (hαact y hy.2)
  have hm : ∀ δ : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 δ → δ 0 = η 0 → δ v = η v →
      lRegularizedAction S T η 0 v ≤ lRegularizedAction S T δ 0 v :=
    fun δ hδ hδzero hδend => hmin δ hδ (hδzero.trans hηzero) (hδend.trans hηend)
  cases hηzero
  obtain ⟨Z, hZ, hZend, _, hact⟩ := exists_lMinimizingVector_of_minimal S hS T (hd.trans hdv) hreg η hη hm
  rw [hηend] at hZend
  refine ⟨Z, hZ, hZend, hcost.trans (congrArg (fun r : ℝ => (r : WithTop ℝ)) hact.symm), ?_⟩
  exact (hact.trans_le (hmin (α y) (hα y hy.2) ((hαstart y hy.2).trans hstart) (hαend y hy.2))).trans_lt
    (hαact y hy.2)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

end

noncomputable section

open Set Filter MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff Topology Interval

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

universe uSurvivorAC vSurvivorAC

theorem exists_survivor_curve_action_eq_of_confined_event_competitor
    {P Q : OrientedThreeStage.{uSurvivorAC}} {a s b : ℝ}
    (E : MetricCutCapEvent P Q a s) (G : Q.IncomingSlab s b)
    {X : Type vSurvivorAC} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
    [IsManifold ThreeModel ∞ X] [T2Space X]
    (f : X → P.Carrier) (g : X → Q.Carrier)
    (hf : IsLocalDiffeomorph ThreeModel ThreeModel ∞ f)
    (hg : IsLocalDiffeomorph ThreeModel ThreeModel ∞ g)
    (hfi : Function.Injective f)
    (hcross : ∀ x : X, E.RegularCrossing (f x) (g x))
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D)
    (T : ℝ) {u d v : ℝ} (hud : u ≤ d) (hdv : d ≤ v)
    (hbefore : ∀ r ∈ Ioo d v, S.base.metric (T - r ^ 2) =
      localPullMetric (E.incoming.flow.base.metric (T - r ^ 2)) f hf)
    (hafter : ∀ r ∈ Ioo u d, S.base.metric (T - r ^ 2) =
      localPullMetric (G.flow.base.metric (T - r ^ 2)) g hg)
    (alpha : ℝ → Q.Carrier) (beta : ℝ → P.Carrier)
    (halpha : Manifold.absolutelyContinuousOnInterval ThreeModel alpha u d)
    (hbeta : Manifold.absolutelyContinuousOnInterval ThreeModel beta d v)
    (halphaInt : IntervalIntegrable (lRegularizedLagrangian G.flow T alpha) volume u d)
    (hbetaInt : IntervalIntegrable (lRegularizedLagrangian E.incoming.flow T beta) volume d v)
    (halphaStay : MapsTo alpha (Icc u d) (range g))
    (hbetaStay : MapsTo beta (Icc d v) (range f))
    (hnode : ∃ z : E.old, z.val.val = beta d ∧ E.oldOutput z = alpha d) :
    ∃ gamma : ℝ → X,
      Manifold.absolutelyContinuousOnInterval ThreeModel gamma u v ∧
      EqOn (g ∘ gamma) alpha (Icc u d) ∧
      EqOn (f ∘ gamma) beta (Icc d v) ∧
      IntervalIntegrable (lRegularizedLagrangian S T gamma) volume u v ∧
      lRegularizedAction S T gamma u v = lRegularizedAction G.flow T alpha u d +
        lRegularizedAction E.incoming.flow T beta d v := by
  classical
  have hgi : Function.Injective g := by
    intro x y hxy
    apply hfi
    exact E.regularCrossing_left_unique
      (by simpa only [hxy] using hcross x) (hcross y)
  let : IsManifold ThreeModel 1 X := IsManifold.of_le (n := ∞) (by decide)
  obtain ⟨alpha', halpha', halphaEq⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_absolutelyContinuousOnInterval_lift_of_injective_localDiffeomorph
      g hg hgi alpha halpha (by simpa only [uIcc_of_le hud] using halphaStay)
  obtain ⟨beta', hbeta', hbetaEq⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_absolutelyContinuousOnInterval_lift_of_injective_localDiffeomorph
      f hf hfi beta hbeta (by simpa only [uIcc_of_le hdv] using hbetaStay)
  rw [uIcc_of_le hud] at halphaEq
  rw [uIcc_of_le hdv] at hbetaEq
  have hmatch : alpha' d = beta' d := by
    obtain ⟨z, hz, hzout⟩ := hnode
    obtain ⟨w, _, hw, hwout⟩ := hcross (alpha' d)
    have hzw : z = w := E.oldOutput_injective
      (hzout.trans ((halphaEq ⟨hud, le_rfl⟩).symm.trans hwout.symm))
    apply hfi
    exact hw.symm.trans ((congrArg (fun z : E.old => z.val.val) hzw).symm.trans
      (hz.trans (hbetaEq ⟨le_rfl, hdv⟩).symm))
  let gamma : ℝ → X := (Iic d).piecewise alpha' beta'
  have hgamma : Manifold.absolutelyContinuousOnInterval ThreeModel gamma u v :=
    Manifold.absolutelyContinuousOnInterval_piecewise_Iic halpha' hbeta' hud hdv hmatch
  have hleft : EqOn (g ∘ gamma) alpha (Icc u d) := by
    intro r hr
    change g (gamma r) = alpha r
    rw [show gamma r = alpha' r from ite_eq_left hr.2]
    exact halphaEq hr
  have hright : EqOn (f ∘ gamma) beta (Icc d v) := by
    intro r hr
    have hright : gamma r = beta' r := by
      rcases hr.1.eq_or_lt with hrd | hrd
      · subst r
        exact (show gamma d = alpha' d from
          piecewise_eq_of_mem (Iic d) alpha' beta' (show d ∈ Iic d from le_refl d)).trans hmatch
      · exact ite_eq_right (not_le.mpr hrd)
    change f (gamma r) = beta r
    rw [hright]
    exact hbetaEq hr
  have hgammaLeft : Manifold.absolutelyContinuousOnInterval ThreeModel gamma u d :=
    Manifold.absolutelyContinuousOnInterval_mono hgamma (by
      simpa only [uIcc_of_le hud, uIcc_of_le (hud.trans hdv)] using Icc_subset_Icc le_rfl hdv)
  have hgammaRight : Manifold.absolutelyContinuousOnInterval ThreeModel gamma d v :=
    Manifold.absolutelyContinuousOnInterval_mono hgamma (by
      simpa only [uIcc_of_le hdv, uIcc_of_le (hud.trans hdv)] using Icc_subset_Icc hud le_rfl)
  have hlagLeft := lRegularizedLagrangian_ae_eq_of_metric_eqOn_localPullback
    S G.flow g hg T hud gamma alpha hgammaLeft (hleft.mono Ioo_subset_Icc_self) hafter
  have hlagRight := lRegularizedLagrangian_ae_eq_of_metric_eqOn_localPullback
    S E.incoming.flow f hf T hdv gamma beta hgammaRight (hright.mono Ioo_subset_Icc_self) hbefore
  have hintLeft : IntervalIntegrable (lRegularizedLagrangian S T gamma) volume u d :=
    (intervalIntegrable_congr_ae hlagLeft).mpr halphaInt
  have hintRight : IntervalIntegrable (lRegularizedLagrangian S T gamma) volume d v :=
    (intervalIntegrable_congr_ae hlagRight).mpr hbetaInt
  refine ⟨gamma, hgamma, hleft, hright, hintLeft.trans hintRight, ?_⟩
  rw [← lRegularizedAction_add S T gamma u d v hintLeft hintRight]
  exact congrArg₂ (fun x y : ℝ => x + y)
    (intervalIntegral.integral_congr_ae_restrict hlagLeft)
    (intervalIntegral.integral_congr_ae_restrict hlagRight)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

universe uLocalMin vLocalMin

theorem lRegularizedAction_le_of_minimal_event_competitor
    {P Q : OrientedThreeStage.{uLocalMin}} {a s b : ℝ}
    (E : MetricCutCapEvent P Q a s) (G : Q.IncomingSlab s b)
    {X : Type vLocalMin} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
    [IsManifold ThreeModel ∞ X] [T2Space X]
    (f : X → P.Carrier) (g : X → Q.Carrier)
    (hf : IsLocalDiffeomorph ThreeModel ThreeModel ∞ f)
    (hg : IsLocalDiffeomorph ThreeModel ThreeModel ∞ g)
    (hcross : ∀ x : X, E.RegularCrossing (f x) (g x))
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D)
    (T : ℝ) {l c w d r : ℝ} (hlc : l ≤ c) (hcw : c ≤ w)
    (hwd : w ≤ d) (hdr : d ≤ r)
    (hbefore : ∀ t ∈ Ioo w d, S.base.metric (T - t ^ 2) =
      localPullMetric (E.incoming.flow.base.metric (T - t ^ 2)) f hf)
    (hafter : ∀ t ∈ Ioo c w, S.base.metric (T - t ^ 2) =
      localPullMetric (G.flow.base.metric (T - t ^ 2)) g hg)
    (alpha : ℝ → Q.Carrier) (beta : ℝ → P.Carrier)
    (halpha : Manifold.absolutelyContinuousOnInterval ThreeModel alpha l w)
    (hbeta : Manifold.absolutelyContinuousOnInterval ThreeModel beta w r)
    (halphaInt : IntervalIntegrable (lRegularizedLagrangian G.flow T alpha) volume l w)
    (hbetaInt : IntervalIntegrable (lRegularizedLagrangian E.incoming.flow T beta) volume w r)
    (hmin : ∀ (alpha' : ℝ → Q.Carrier) (beta' : ℝ → P.Carrier),
      Manifold.absolutelyContinuousOnInterval ThreeModel alpha' l w →
      Manifold.absolutelyContinuousOnInterval ThreeModel beta' w r →
      IntervalIntegrable (lRegularizedLagrangian G.flow T alpha') volume l w →
      IntervalIntegrable (lRegularizedLagrangian E.incoming.flow T beta') volume w r →
      alpha' l = alpha l → beta' r = beta r →
      (∃ z : E.old, z.val.val = beta' w ∧ E.oldOutput z = alpha' w) →
      lRegularizedAction G.flow T alpha l w + lRegularizedAction E.incoming.flow T beta w r ≤
        lRegularizedAction G.flow T alpha' l w + lRegularizedAction E.incoming.flow T beta' w r)
    (gamma : ℝ → X)
    (hgamma : Manifold.absolutelyContinuousOnInterval ThreeModel gamma c d)
    (hleft : EqOn (g ∘ gamma) alpha (Icc c w))
    (hright : EqOn (f ∘ gamma) beta (Icc w d)) :
    ∀ delta : ℝ → X, Manifold.absolutelyContinuousOnInterval ThreeModel delta c d →
      IntervalIntegrable (lRegularizedLagrangian S T delta) volume c d →
      delta c = gamma c → delta d = gamma d →
      lRegularizedAction S T gamma c d ≤ lRegularizedAction S T delta c d := by
  classical
  let : IsManifold ThreeModel 1 X := IsManifold.of_le (n := ∞) (by decide)
  intro delta hdelta hdeltaInt hdeltaC hdeltaD
  have hcd := hcw.trans hwd
  have hlw := hlc.trans hcw
  have hwr := hwd.trans hdr
  have hacLeft (eta : ℝ → X)
      (heta : Manifold.absolutelyContinuousOnInterval ThreeModel eta c d) :
      Manifold.absolutelyContinuousOnInterval ThreeModel eta c w :=
    Manifold.absolutelyContinuousOnInterval_mono heta (by
      simpa only [uIcc_of_le hcw, uIcc_of_le hcd] using Icc_subset_Icc le_rfl hwd)
  have hacRight (eta : ℝ → X)
      (heta : Manifold.absolutelyContinuousOnInterval ThreeModel eta c d) :
      Manifold.absolutelyContinuousOnInterval ThreeModel eta w d :=
    Manifold.absolutelyContinuousOnInterval_mono heta (by
      simpa only [uIcc_of_le hwd, uIcc_of_le hcd] using Icc_subset_Icc hcw le_rfl)
  have hintLeft (eta : ℝ → X)
      (heta : IntervalIntegrable (lRegularizedLagrangian S T eta) volume c d) :
      IntervalIntegrable (lRegularizedLagrangian S T eta) volume c w :=
    heta.mono_set (by
      simpa only [uIcc_of_le hcw, uIcc_of_le hcd] using Icc_subset_Icc le_rfl hwd)
  have hintRight (eta : ℝ → X)
      (heta : IntervalIntegrable (lRegularizedLagrangian S T eta) volume c d) :
      IntervalIntegrable (lRegularizedLagrangian S T eta) volume w d :=
    heta.mono_set (by
      simpa only [uIcc_of_le hwd, uIcc_of_le hcd] using Icc_subset_Icc hcw le_rfl)
  have hgammaLagLeft := lRegularizedLagrangian_ae_eq_of_metric_eqOn_localPullback
    S G.flow g hg T hcw gamma alpha (hacLeft gamma hgamma) (hleft.mono Ioo_subset_Icc_self) hafter
  have hgammaLagRight := lRegularizedLagrangian_ae_eq_of_metric_eqOn_localPullback
    S E.incoming.flow f hf T hwd gamma beta (hacRight gamma hgamma) (hright.mono Ioo_subset_Icc_self) hbefore
  have hdeltaLagLeft := lRegularizedLagrangian_ae_eq_of_metric_eqOn_localPullback
    S G.flow g hg T hcw delta (g ∘ delta) (hacLeft delta hdelta) (fun _ _ => rfl) hafter
  have hdeltaLagRight := lRegularizedLagrangian_ae_eq_of_metric_eqOn_localPullback
    S E.incoming.flow f hf T hwd delta (f ∘ delta) (hacRight delta hdelta) (fun _ _ => rfl) hbefore
  have hgdelta := Manifold.absolutelyContinuousOnInterval_comp_contMDiff
    (hacLeft delta hdelta) (hg.contMDiff.of_le (by norm_num))
  have hfdelta := Manifold.absolutelyContinuousOnInterval_comp_contMDiff
    (hacRight delta hdelta) (hf.contMDiff.of_le (by norm_num))
  have hgdeltaInt := (intervalIntegrable_congr_ae hdeltaLagLeft).mp (hintLeft delta hdeltaInt)
  have hfdeltaInt := (intervalIntegrable_congr_ae hdeltaLagRight).mp (hintRight delta hdeltaInt)
  have halphaLeft : Manifold.absolutelyContinuousOnInterval ThreeModel alpha l c :=
    Manifold.absolutelyContinuousOnInterval_mono halpha (by
      simpa only [uIcc_of_le hlc, uIcc_of_le hlw] using Icc_subset_Icc le_rfl hcw)
  have hbetaRight : Manifold.absolutelyContinuousOnInterval ThreeModel beta d r :=
    Manifold.absolutelyContinuousOnInterval_mono hbeta (by
      simpa only [uIcc_of_le hdr, uIcc_of_le hwr] using Icc_subset_Icc hwd le_rfl)
  have hmatchLeft : alpha c = (g ∘ delta) c :=
    (hleft ⟨le_rfl, hcw⟩).symm.trans (congrArg g hdeltaC.symm)
  have hmatchRight : (f ∘ delta) d = beta d :=
    (congrArg f hdeltaD).trans (hright ⟨hwd, le_rfl⟩)
  let alpha' : ℝ → Q.Carrier := (Iic c).piecewise alpha (g ∘ delta)
  let beta' : ℝ → P.Carrier := (Iic d).piecewise (f ∘ delta) beta
  have halpha' : Manifold.absolutelyContinuousOnInterval ThreeModel alpha' l w :=
    Manifold.absolutelyContinuousOnInterval_piecewise_Iic halphaLeft hgdelta hlc hcw hmatchLeft
  have hbeta' : Manifold.absolutelyContinuousOnInterval ThreeModel beta' w r :=
    Manifold.absolutelyContinuousOnInterval_piecewise_Iic hfdelta hbetaRight hwd hdr hmatchRight
  have halphaEqLeft : EqOn alpha' alpha (Icc l c) := fun _ ht => ite_eq_left ht.2
  have halphaEqRight : EqOn alpha' (g ∘ delta) (Icc c w) := by
    intro t ht
    rcases ht.1.eq_or_lt with ht | ht
    · subst t
      exact (show alpha' c = alpha c from piecewise_eq_of_mem (Iic c) alpha (g ∘ delta) (show c ∈ Iic c from le_refl c)).trans hmatchLeft
    · exact ite_eq_right (not_le.mpr ht)
  have hbetaEqLeft : EqOn beta' (f ∘ delta) (Icc w d) := fun _ ht => ite_eq_left ht.2
  have hbetaEqRight : EqOn beta' beta (Icc d r) := by
    intro t ht
    rcases ht.1.eq_or_lt with ht | ht
    · subst t
      exact (show beta' d = (f ∘ delta) d from piecewise_eq_of_mem (Iic d) (f ∘ delta) beta (show d ∈ Iic d from le_refl d)).trans hmatchRight
    · exact ite_eq_right (not_le.mpr ht)
  have hlag {Y : Type uLocalMin} [TopologicalSpace Y] [ChartedSpace ThreeSpace Y]
      [IsManifold ThreeModel ∞ Y] {D' : RealTimeInterval}
      (R : SolutionOn (I := ThreeModel) (M := Y) D')
      (eta zeta : ℝ → Y) (x y : ℝ) (hxy : x ≤ y) (heq : EqOn eta zeta (Icc x y)) :
      EqOn (lRegularizedLagrangian R T eta) (lRegularizedLagrangian R T zeta) (uIoo x y) := by
    intro t ht
    rw [uIoo_of_le hxy] at ht
    have hn : eta =ᶠ[𝓝 t] zeta := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with z hz
      exact heq (Ioo_subset_Icc_self hz)
    have hv := hn.self_of_nhds
    have hder := hn.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := ThreeModel)
    unfold lRegularizedLagrangian lVelocity
    rw [hder, hv]
    rfl
  have halphaIntLeft : IntervalIntegrable (lRegularizedLagrangian G.flow T alpha) volume l c := halphaInt.mono_set (by
    simpa only [uIcc_of_le hlc, uIcc_of_le hlw] using Icc_subset_Icc le_rfl hcw)
  have halphaIntRight : IntervalIntegrable (lRegularizedLagrangian G.flow T alpha) volume c w := halphaInt.mono_set (by
    simpa only [uIcc_of_le hcw, uIcc_of_le hlw] using Icc_subset_Icc hlc le_rfl)
  have hbetaIntLeft : IntervalIntegrable (lRegularizedLagrangian E.incoming.flow T beta) volume w d := hbetaInt.mono_set (by
    simpa only [uIcc_of_le hwd, uIcc_of_le hwr] using Icc_subset_Icc le_rfl hdr)
  have hbetaIntRight : IntervalIntegrable (lRegularizedLagrangian E.incoming.flow T beta) volume d r := hbetaInt.mono_set (by
    simpa only [uIcc_of_le hdr, uIcc_of_le hwr] using Icc_subset_Icc hwd le_rfl)
  have hgammaInt : IntervalIntegrable (lRegularizedLagrangian S T gamma) volume c d :=
    ((intervalIntegrable_congr_ae hgammaLagLeft).mpr halphaIntRight).trans
      ((intervalIntegrable_congr_ae hgammaLagRight).mpr hbetaIntLeft)
  have hlagAL := hlag G.flow alpha' alpha l c hlc halphaEqLeft
  have hlagAR := hlag G.flow alpha' (g ∘ delta) c w hcw halphaEqRight
  have hlagBL := hlag E.incoming.flow beta' (f ∘ delta) w d hwd hbetaEqLeft
  have hlagBR := hlag E.incoming.flow beta' beta d r hdr hbetaEqRight
  have hintAL := halphaIntLeft.congr_uIoo hlagAL.symm
  have hintAR := hgdeltaInt.congr_uIoo hlagAR.symm
  have hintBL := hfdeltaInt.congr_uIoo hlagBL.symm
  have hintBR := hbetaIntRight.congr_uIoo hlagBR.symm
  have hnode : ∃ z : E.old, z.val.val = beta' w ∧ E.oldOutput z = alpha' w := by
    obtain ⟨z, _, hz, hzout⟩ := hcross (delta w)
    exact ⟨z, hz.trans (hbetaEqLeft ⟨le_rfl, hwd⟩).symm,
      hzout.trans (halphaEqRight ⟨hcw, le_rfl⟩).symm⟩
  have hwhole := hmin alpha' beta' halpha' hbeta'
    (hintAL.trans hintAR) (hintBL.trans hintBR)
    (halphaEqLeft ⟨le_rfl, hlc⟩) (hbetaEqRight ⟨hdr, le_rfl⟩) hnode
  rw [← lRegularizedAction_add G.flow T alpha l c w halphaIntLeft halphaIntRight,
    ← lRegularizedAction_add E.incoming.flow T beta w d r hbetaIntLeft hbetaIntRight,
    ← lRegularizedAction_add G.flow T alpha' l c w hintAL hintAR,
    ← lRegularizedAction_add E.incoming.flow T beta' w d r hintBL hintBR,
    show lRegularizedAction G.flow T alpha' l c = lRegularizedAction G.flow T alpha l c from
      intervalIntegral.integral_congr_uIoo hlagAL,
    show lRegularizedAction G.flow T alpha' c w = lRegularizedAction G.flow T (g ∘ delta) c w from
      intervalIntegral.integral_congr_uIoo hlagAR,
    show lRegularizedAction E.incoming.flow T beta' w d =
        lRegularizedAction E.incoming.flow T (f ∘ delta) w d from
      intervalIntegral.integral_congr_uIoo hlagBL,
    show lRegularizedAction E.incoming.flow T beta' d r = lRegularizedAction E.incoming.flow T beta d r from
      intervalIntegral.integral_congr_uIoo hlagBR] at hwhole
  have hgact : lRegularizedAction S T gamma c d =
      lRegularizedAction G.flow T alpha c w + lRegularizedAction E.incoming.flow T beta w d := by
    rw [← lRegularizedAction_add S T gamma c w d (hintLeft gamma hgammaInt) (hintRight gamma hgammaInt)]
    exact congrArg₂ (fun x y : ℝ => x + y)
      (intervalIntegral.integral_congr_ae_restrict hgammaLagLeft)
      (intervalIntegral.integral_congr_ae_restrict hgammaLagRight)
  have hdact : lRegularizedAction S T delta c d =
      lRegularizedAction G.flow T (g ∘ delta) c w + lRegularizedAction E.incoming.flow T (f ∘ delta) w d := by
    rw [← lRegularizedAction_add S T delta c w d (hintLeft delta hdeltaInt) (hintRight delta hdeltaInt)]
    exact congrArg₂ (fun x y : ℝ => x + y)
      (intervalIntegral.integral_congr_ae_restrict hdeltaLagLeft)
      (intervalIntegral.integral_congr_ae_restrict hdeltaLagRight)
  rw [hgact, hdact]
  linarith

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/EventAction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/CurveEnergy/FiniteChain.lean ======
section


noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Geometry.Riemannian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem riemannianEDistOf_le_sum_curve_energy_sqrt
    (g : SmoothRiemannianMetric I M) (n : ℕ)
    (t : ℕ → ℝ) (β : ℕ → ℝ → M)
    (ht : ∀ k < n, t k ≤ t (k + 1))
    (hβ : ∀ k < n, ContMDiffOn 𝓘(ℝ, ℝ) I 1 (β k) (Icc (t k) (t (k + 1))))
    (hnode : ∀ k, k + 1 < n → β k (t (k + 1)) = β (k + 1) (t (k + 1))) :
    riemannianEDistOf g (β 0 (t 0)) (β (n - 1) (t n)) ≤
      ENNReal.ofReal (∑ k ∈ Finset.range n,
        Real.sqrt (t (k + 1) - t k) * Real.sqrt (curveEnergy g (β k) (t k) (t (k + 1)))) := by
  induction n with
  | zero => simp only [Finset.sum_range_zero, riemannianEDistOf_self, ENNReal.ofReal_zero, le_refl]
  | succ n ih =>
    have hlast := edistOf_le_energy g (ht n (Nat.lt_succ_self n)) (hβ n (Nat.lt_succ_self n))
      (integrableOn_inner_mfderiv_self_of_contMDiffOn g (hβ n (Nat.lt_succ_self n)))
    by_cases hn0 : n = 0
    · subst n
      simpa only [Nat.zero_add, Nat.add_sub_cancel_right, Finset.sum_range_one] using hlast
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hprefix := ih (fun k hk => ht k (Nat.lt_succ_of_lt hk))
      (fun k hk => hβ k (Nat.lt_succ_of_lt hk)) (fun k hk => hnode k (Nat.lt_succ_of_lt hk))
    have hmatch := hnode (n - 1) (by omega)
    rw [Nat.sub_add_cancel hnpos] at hmatch
    rw [hmatch] at hprefix
    rw [Nat.add_sub_cancel_right, Finset.sum_range_succ]
    have hnonneg : 0 ≤ ∑ k ∈ Finset.range n,
        Real.sqrt (t (k + 1) - t k) * Real.sqrt (curveEnergy g (β k) (t k) (t (k + 1))) :=
      Finset.sum_nonneg (fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [ENNReal.ofReal_add hnonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    exact (riemannianEDistOf_triangle g (β 0 (t 0)) (β n (t n)) (β n (t (n + 1)))).trans
      (add_le_add hprefix hlast)

theorem riemannianEDistOf_le_sqrt_sum_curveEnergy
    (g : SmoothRiemannianMetric I M) (n : ℕ)
    (t : ℕ → ℝ) (β : ℕ → ℝ → M)
    (ht : ∀ k < n, t k ≤ t (k + 1))
    (hβ : ∀ k < n, ContMDiffOn 𝓘(ℝ, ℝ) I 1 (β k) (Icc (t k) (t (k + 1))))
    (hnode : ∀ k, k + 1 < n → β k (t (k + 1)) = β (k + 1) (t (k + 1))) :
    riemannianEDistOf g (β 0 (t 0)) (β (n - 1) (t n)) ≤
      ENNReal.ofReal (Real.sqrt (t n - t 0) *
        Real.sqrt (∑ k ∈ Finset.range n, curveEnergy g (β k) (t k) (t (k + 1)))) := by
  have hcauchy := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range n)
    (fun k => Real.sqrt (t (k + 1) - t k))
    (fun k => Real.sqrt (curveEnergy g (β k) (t k) (t (k + 1))))
  have hlength : (∑ k ∈ Finset.range n, Real.sqrt (t (k + 1) - t k) ^ 2) = t n - t 0 := by
    calc
      _ = ∑ k ∈ Finset.range n, (t (k + 1) - t k) := by
        apply Finset.sum_congr rfl
        intro k hk
        exact Real.sq_sqrt (sub_nonneg.mpr (ht k (Finset.mem_range.mp hk)))
      _ = _ := Finset.sum_range_sub t n
  have henergy : (∑ k ∈ Finset.range n, Real.sqrt (curveEnergy g (β k) (t k) (t (k + 1))) ^ 2) =
      ∑ k ∈ Finset.range n, curveEnergy g (β k) (t k) (t (k + 1)) := by
    apply Finset.sum_congr rfl
    intro k hk
    exact Real.sq_sqrt (curveEnergy_nonneg g (ht k (Finset.mem_range.mp hk)))
  rw [hlength, henergy] at hcauchy
  exact (riemannianEDistOf_le_sum_curve_energy_sqrt g n t β ht hβ hnode).trans
    (ENNReal.ofReal_le_ofReal hcauchy)

theorem riemannianEDistOf_ne_top_of_curve_chain
    (g : SmoothRiemannianMetric I M) (n : ℕ)
    (t : ℕ → ℝ) (β : ℕ → ℝ → M)
    (ht : ∀ k < n, t k ≤ t (k + 1))
    (hβ : ∀ k < n, ContMDiffOn 𝓘(ℝ, ℝ) I 1 (β k) (Icc (t k) (t (k + 1))))
    (hnode : ∀ k, k + 1 < n → β k (t (k + 1)) = β (k + 1) (t (k + 1))) :
    riemannianEDistOf g (β 0 (t 0)) (β (n - 1) (t n)) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (riemannianEDistOf_le_sqrt_sum_curveEnergy g n t β ht hβ hnode)

theorem riemannianEDistOf_toReal_sq_le_sum_curveEnergy
    (g : SmoothRiemannianMetric I M) (n : ℕ)
    (t : ℕ → ℝ) (β : ℕ → ℝ → M)
    (ht : ∀ k < n, t k ≤ t (k + 1))
    (hβ : ∀ k < n, ContMDiffOn 𝓘(ℝ, ℝ) I 1 (β k) (Icc (t k) (t (k + 1))))
    (hnode : ∀ k, k + 1 < n → β k (t (k + 1)) = β (k + 1) (t (k + 1))) :
    (riemannianEDistOf g (β 0 (t 0)) (β (n - 1) (t n))).toReal ^ 2 ≤
      (t n - t 0) * ∑ k ∈ Finset.range n, curveEnergy g (β k) (t k) (t (k + 1)) := by
  have hdist := riemannianEDistOf_le_sqrt_sum_curveEnergy g n t β ht hβ hnode
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdist
  rw [ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hreal
  have hsum : 0 ≤ ∑ k ∈ Finset.range n, curveEnergy g (β k) (t k) (t (k + 1)) :=
    Finset.sum_nonneg (fun k hk => curveEnergy_nonneg g (ht k (Finset.mem_range.mp hk)))
  have htime : 0 ≤ t n - t 0 := by
    rw [← Finset.sum_range_sub t n]
    exact Finset.sum_nonneg (fun k hk => sub_nonneg.mpr (ht k (Finset.mem_range.mp hk)))
  have hsquare := (sq_le_sq₀ ENNReal.toReal_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr hreal
  simpa only [mul_pow, Real.sq_sqrt htime, Real.sq_sqrt hsum] using hsquare

end DifferentialGeometry.Geometry.Riemannian
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/CurveEnergy/FiniteChain.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Estimates/FiniteChain.lean ======
section


noncomputable section
open Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {D : RealTimeInterval}

theorem lRegularizedAction_ge_reference_energy_sub_scalar_bound
    (S : SolutionOn (I := I) (M := M) D) (T : ℝ) (g : SmoothRiemannianMetric I M)
    (α : ℝ → M) {a b μ B : ℝ} (hab : a ≤ b)
    (href : IntervalIntegrable
      (fun t => g.inner (α t) (lVelocity α t) (lVelocity α t)) volume a b)
    (hmetric : ∀ t ∈ Ioo a b, μ * g.inner (α t) (lVelocity α t) (lVelocity α t) ≤
      (S.base.metric (T - t ^ 2)).inner (α t) (lVelocity α t) (lVelocity α t))
    (hscalar : ∀ t ∈ Ioo a b, -B ≤ S.scalar (T - t ^ 2) (α t))
    (hint : IntervalIntegrable (lRegularizedLagrangian S T α) volume a b) :
    (μ / 2) * curveEnergy g α a b - (2 * B / 3) * (b ^ 3 - a ^ 3) ≤
      lRegularizedAction S T α a b := by
  have hq := href.const_mul (μ / 2)
  have hh := intervalIntegral.integral_ge_of_mul_sq_le hab (hint.sub hq)
    (C := -(2 * B)) (fun t ht => ?_)
  · rw [intervalIntegral.integral_sub hint hq, intervalIntegral.integral_const_mul] at hh
    change -(2 * B) / 3 * (b ^ 3 - a ^ 3) ≤
      lRegularizedAction S T α a b - (μ / 2) * curveEnergy g α a b at hh
    linarith
  have hmet := hmetric t ht
  have hsc := mul_le_mul_of_nonneg_left (hscalar t ht) (by positivity : 0 ≤ 2 * t ^ 2)
  dsimp only [Pi.sub_apply, lRegularizedLagrangian]
  nlinarith

theorem sum_lRegularizedAction_ge_of_curve_chain_separation
    (S : SolutionOn (I := I) (M := M) D) (T : ℝ) (g : SmoothRiemannianMetric I M)
    (n : ℕ) (t : ℕ → ℝ) (β : ℕ → ℝ → M)
    (ht : ∀ k < n, t k ≤ t (k + 1)) (hinterval : t 0 < t n)
    (hβ : ∀ k < n, ContMDiffOn 𝓘(ℝ, ℝ) I 1 (β k) (Icc (t k) (t (k + 1))))
    (hnode : ∀ k, k + 1 < n → β k (t (k + 1)) = β (k + 1) (t (k + 1)))
    {μ B r : ℝ} (hμ : 0 ≤ μ) (hr : 0 ≤ r)
    (hmetric : ∀ k < n, ∀ s ∈ Ioo (t k) (t (k + 1)),
      μ * g.inner (β k s) (lVelocity (β k) s) (lVelocity (β k) s) ≤
        (S.base.metric (T - s ^ 2)).inner (β k s) (lVelocity (β k) s) (lVelocity (β k) s))
    (hscalar : ∀ k < n, ∀ s ∈ Ioo (t k) (t (k + 1)), -B ≤ S.scalar (T - s ^ 2) (β k s))
    (hint : ∀ k < n, IntervalIntegrable (lRegularizedLagrangian S T (β k)) volume (t k) (t (k + 1)))
    (hsep : ENNReal.ofReal r ≤ riemannianEDistOf g (β 0 (t 0)) (β (n - 1) (t n))) :
    μ * r ^ 2 / (2 * (t n - t 0)) - (2 * B / 3) * (t n ^ 3 - t 0 ^ 3) ≤
      ∑ k ∈ Finset.range n, lRegularizedAction S T (β k) (t k) (t (k + 1)) := by
  have hfinite := riemannianEDistOf_ne_top_of_curve_chain g n t β ht hβ hnode
  have hreal : r ≤ (riemannianEDistOf g (β 0 (t 0)) (β (n - 1) (t n))).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfinite).mp hsep
  have hdistance := riemannianEDistOf_toReal_sq_le_sum_curveEnergy g n t β ht hβ hnode
  have henergy : r ^ 2 ≤ (t n - t 0) *
      ∑ k ∈ Finset.range n, curveEnergy g (β k) (t k) (t (k + 1)) :=
    (pow_le_pow_left₀ hr hreal 2).trans hdistance
  have hmul := mul_le_mul_of_nonneg_left henergy (div_nonneg hμ (by norm_num : (0 : ℝ) ≤ 2))
  have hkin : μ * r ^ 2 / (2 * (t n - t 0)) ≤
      (μ / 2) * ∑ k ∈ Finset.range n, curveEnergy g (β k) (t k) (t (k + 1)) := by
    apply (div_le_iff₀ (mul_pos (by norm_num) (sub_pos.mpr hinterval))).mpr
    nlinarith
  have hlower := Finset.sum_le_sum (fun k hk =>
    lRegularizedAction_ge_reference_energy_sub_scalar_bound S T g (β k)
      (ht k (Finset.mem_range.mp hk)) (by
        apply IntegrableOn.intervalIntegrable
        rw [uIcc_of_le (ht k (Finset.mem_range.mp hk))]
        exact integrableOn_inner_mfderiv_self_of_contMDiffOn g (hβ k (Finset.mem_range.mp hk)))
      (hmetric k (Finset.mem_range.mp hk)) (hscalar k (Finset.mem_range.mp hk))
      (hint k (Finset.mem_range.mp hk)))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_range_sub (fun k => t k ^ 3) n] at hlower
  exact (sub_le_sub_right hkin _).trans hlower

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Estimates/FiniteChain.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/Action/Basic.lean ======
section


set_option autoImplicit false
noncomputable section
open Set

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u
variable (H : ObservedHistory.{u})

def stageEndTime (j : Fin (H.eventCount + 1)) : ℝ :=
  Fin.lastCases H.horizon (fun i => H.time i.succ) j

def regularizedStageStart (T u : ℝ) (j : Fin (H.eventCount + 1)) : ℝ :=
  Real.sqrt (T - min (T - u ^ 2) (H.stageEndTime j))

def regularizedStageEnd (T v : ℝ) (j : Fin (H.eventCount + 1)) : ℝ :=
  Real.sqrt (T - max (T - v ^ 2) (H.time j))

abbrev StageInterval (first last : Fin (H.eventCount + 1)) :=
  {j : Fin (H.eventCount + 1) // first ≤ j ∧ j ≤ last}

@[simp] theorem stageEndTime_castSucc (i : Fin H.eventCount) :
    H.stageEndTime i.castSucc = H.time i.succ := by
  simp only [stageEndTime, Fin.lastCases_castSucc]

@[simp] theorem stageEndTime_last : H.stageEndTime (Fin.last H.eventCount) = H.horizon := by
  simp only [stageEndTime, Fin.lastCases_last]

theorem time_le_stageEndTime (j : Fin (H.eventCount + 1)) : H.time j ≤ H.stageEndTime j := by
  cases j using Fin.lastCases with
  | last => simpa only [H.stageEndTime_last] using H.time_le_horizon
  | cast i => simpa only [H.stageEndTime_castSucc] using (H.time_strictMono i.castSucc_lt_succ).le

theorem stageEndTime_le_horizon (j : Fin (H.eventCount + 1)) : H.stageEndTime j ≤ H.horizon := by
  cases j using Fin.lastCases with
  | last => simp only [H.stageEndTime_last, le_refl]
  | cast i => simpa only [H.stageEndTime_castSucc] using H.time_le_horizon_at i.succ

theorem stageEndTime_mono : Monotone H.stageEndTime := by
  intro i j hij
  cases j using Fin.lastCases with
  | last => simpa only [H.stageEndTime_last] using H.stageEndTime_le_horizon i
  | cast j =>
    have hi : i.val < H.eventCount := lt_of_le_of_lt hij j.isLt
    let k : Fin H.eventCount := ⟨i.val, hi⟩
    have hik : i = k.castSucc := Fin.ext rfl
    rw [hik, H.stageEndTime_castSucc, H.stageEndTime_castSucc]
    apply H.time_strictMono.monotone
    change k.val + 1 ≤ j.val + 1
    simpa only [hik, Fin.val_castSucc] using Nat.add_le_add_right (show i.val ≤ j.val from hij) 1

theorem time_le_of_mem_stageDomain {j : Fin (H.eventCount + 1)} {t : ℝ}
    (ht : t ∈ H.stageDomain j) : H.time j ≤ t := by
  cases j using Fin.lastCases with
  | last =>
    simp only [stageDomain, Fin.lastCases_last, mem_Icc] at ht
    exact ht.1
  | cast i =>
    simp only [stageDomain, Fin.lastCases_castSucc, mem_Ico] at ht
    exact ht.1

theorem le_stageEndTime_of_mem_stageDomain {j : Fin (H.eventCount + 1)} {t : ℝ}
    (ht : t ∈ H.stageDomain j) : t ≤ H.stageEndTime j := by
  cases j using Fin.lastCases with
  | last =>
    simp only [stageDomain, Fin.lastCases_last, mem_Icc] at ht
    simpa only [H.stageEndTime_last] using ht.2
  | cast i =>
    simp only [stageDomain, Fin.lastCases_castSucc, mem_Ico] at ht
    simpa only [H.stageEndTime_castSucc] using ht.2.le

theorem mem_stageDomain_of_mem_Ioo {j : Fin (H.eventCount + 1)} {t : ℝ}
    (ht : t ∈ Ioo (H.time j) (H.stageEndTime j)) : t ∈ H.stageDomain j := by
  cases j using Fin.lastCases with
  | last =>
    simp only [H.stageEndTime_last, mem_Ioo] at ht
    simpa only [stageDomain, Fin.lastCases_last, mem_Icc] using And.intro ht.1.le ht.2.le
  | cast i =>
    simp only [H.stageEndTime_castSucc, mem_Ioo] at ht
    simpa only [stageDomain, Fin.lastCases_castSucc, mem_Ico] using And.intro ht.1.le ht.2

theorem regularizedStageStart_eq_of_mem_Icc {last : Fin (H.eventCount + 1)} {T u : ℝ}
    (hu : 0 ≤ u) (hT : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last)) : H.regularizedStageStart T u last = u := by
  rw [regularizedStageStart, min_eq_left (hT.2),
    sub_sub_cancel, Real.sqrt_sq hu]

theorem regularizedStageEnd_eq_of_mem_stageDomain {first : Fin (H.eventCount + 1)} {T v : ℝ}
    (hv : 0 ≤ v) (hpast : T - v ^ 2 ∈ H.stageDomain first) : H.regularizedStageEnd T v first = v := by
  rw [regularizedStageEnd, max_eq_left (H.time_le_of_mem_stageDomain hpast), sub_sub_cancel, Real.sqrt_sq hv]

theorem regularizedStage_bounds
    {first last : Fin (H.eventCount + 1)} {T u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hT : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last)) (hpast : T - v ^ 2 ∈ H.stageDomain first)
    (j : H.StageInterval first last) :
    u ≤ H.regularizedStageStart T u j.val ∧
      H.regularizedStageStart T u j.val ≤ H.regularizedStageEnd T v j.val ∧
      H.regularizedStageEnd T v j.val ≤ v := by
  have huv2 : u ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hu huv 2
  have hjT : H.time j.val ≤ T - u ^ 2 :=
    (H.time_strictMono.monotone j.property.2).trans (hT.1)
  have hpj : T - v ^ 2 ≤ H.stageEndTime j.val :=
    (H.le_stageEndTime_of_mem_stageDomain hpast).trans (H.stageEndTime_mono j.property.1)
  have hmax : max (T - v ^ 2) (H.time j.val) ≤ min (T - u ^ 2) (H.stageEndTime j.val) := by
    apply max_le
    · exact le_min (sub_le_sub_left huv2 T) hpj
    · exact le_min hjT (H.time_le_stageEndTime j.val)
  refine ⟨?_, Real.sqrt_le_sqrt (sub_le_sub_left hmax T), ?_⟩
  · have hh : u ^ 2 ≤ T - min (T - u ^ 2) (H.stageEndTime j.val) := by
      have hm := min_le_left (T - u ^ 2) (H.stageEndTime j.val)
      linarith
    exact (Real.sqrt_sq hu).symm.trans_le (Real.sqrt_le_sqrt hh)
  · have hh : T - max (T - v ^ 2) (H.time j.val) ≤ v ^ 2 := by
      have hm := le_max_left (T - v ^ 2) (H.time j.val)
      linarith
    exact (Real.sqrt_le_sqrt hh).trans_eq (Real.sqrt_sq (hu.trans huv))

theorem regularizedStage_endpoint_clocks
    {first last : Fin (H.eventCount + 1)} {T u v : ℝ}
    (hupper : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last))
    (huv : u ≤ v) (hu : 0 ≤ u)
    (j : H.StageInterval first last) :
    T - (H.regularizedStageStart T u j.val) ^ 2 = min (T - u ^ 2) (H.stageEndTime j.val) ∧
    T - (H.regularizedStageEnd T v j.val) ^ 2 = max (T - v ^ 2) (H.time j.val) := by
  have htime : H.time j.val ≤ T - u ^ 2 :=
    (H.time_strictMono.monotone j.property.2).trans hupper.1
  have hstart : 0 ≤ T - min (T - u ^ 2) (H.stageEndTime j.val) := by
    have := min_le_left (T - u ^ 2) (H.stageEndTime j.val)
    linarith [sq_nonneg u]
  have hend : 0 ≤ T - max (T - v ^ 2) (H.time j.val) := by
    have : max (T - v ^ 2) (H.time j.val) ≤ T - u ^ 2 :=
      max_le (sub_le_sub_left (sq_le_sq₀ hu (hu.trans huv) |>.2 huv) T) htime
    linarith [sq_nonneg u]
  simp only [regularizedStageStart, regularizedStageEnd, Real.sq_sqrt hstart, Real.sq_sqrt hend,
    sub_sub_cancel, and_self]

theorem mapsTo_regularizedStage_Ioo (T u v : ℝ) (j : Fin (H.eventCount + 1)) :
    MapsTo (fun t : ℝ => T - t ^ 2)
      (Ioo (H.regularizedStageStart T u j) (H.regularizedStageEnd T v j))
      (H.stageDomain j) := by
  intro t ht
  have ht0 : 0 ≤ t := (Real.sqrt_nonneg _).trans ht.1.le
  have hlo : T - min (T - u ^ 2) (H.stageEndTime j) < t ^ 2 := by
    have hnn : 0 ≤ T - min (T - u ^ 2) (H.stageEndTime j) := by
      have hh := min_le_left (T - u ^ 2) (H.stageEndTime j)
      linarith [sq_nonneg u]
    exact (Real.sqrt_lt hnn ht0).mp ht.1
  have hhi : t ^ 2 < T - max (T - v ^ 2) (H.time j) := (Real.lt_sqrt ht0).mp ht.2
  apply H.mem_stageDomain_of_mem_Ioo
  constructor
  · have hjmax := le_max_right (T - v ^ 2) (H.time j)
    linarith
  · have hminend := min_le_right (T - u ^ 2) (H.stageEndTime j)
    linarith

theorem regularizedStageStart_castSucc_eq_event_clock
    {last : Fin (H.eventCount + 1)} {T u : ℝ}
    (hT : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last)) (i : Fin H.eventCount) (hl : i.succ ≤ last) :
    H.regularizedStageStart T u i.castSucc = Real.sqrt (T - H.time i.succ) := by
  have hiT := (H.time_strictMono.monotone hl).trans (hT.1)
  simp only [regularizedStageStart, H.stageEndTime_castSucc, min_eq_right hiT]

theorem regularizedStageEnd_succ_eq_event_clock
    {first : Fin (H.eventCount + 1)} {T v : ℝ}
    (hpast : T - v ^ 2 ∈ H.stageDomain first) (i : Fin H.eventCount) (hf : first ≤ i.castSucc) :
    H.regularizedStageEnd T v i.succ = Real.sqrt (T - H.time i.succ) := by
  have hpi : T - v ^ 2 ≤ H.time i.succ := by
    have hh := (H.le_stageEndTime_of_mem_stageDomain hpast).trans (H.stageEndTime_mono hf)
    simpa only [H.stageEndTime_castSucc] using hh
  simp only [regularizedStageEnd, max_eq_right hpi]

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

noncomputable section
open Set Manifold MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u
variable (H : ObservedHistory.{u})

def stageRegularizedLagrangian (j : Fin (H.eventCount + 1)) (T : ℝ)
    (α : ℝ → (H.stage j).Carrier) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (H.stageMetric j (T - t ^ 2)).inner (α t) (lVelocity α t) (lVelocity α t) +
    2 * t ^ 2 * metricScalarAt (H.stageMetric j (T - t ^ 2)) (α t)

def stageRegularizedAction (j : Fin (H.eventCount + 1)) (T : ℝ)
    (α : ℝ → (H.stage j).Carrier) (a b : ℝ) : ℝ :=
  ∫ t in a..b, H.stageRegularizedLagrangian j T α t

def regularizedC1ActionValues (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (T u v : ℝ) (p : (H.stage last).Carrier) (q : (H.stage first).Carrier) : Set ℝ :=
  {A | 0 ≤ u ∧ u ≤ v ∧ T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last) ∧ T - v ^ 2 ∈ H.stageDomain first ∧
    ∃ α : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier,
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 (α j)) ∧
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val T (α j)) volume
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) ∧
      α ⟨last, hle, le_rfl⟩ u = p ∧ α ⟨first, le_rfl, hle⟩ v = q ∧
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
        ∃ z : (H.event i).old,
          z.val.val = α ⟨i.castSucc, hf, i.castSucc_lt_succ.le.trans hl⟩
            (Real.sqrt (T - H.time i.succ)) ∧
          (H.event i).oldOutput z = α ⟨i.succ, hf.trans i.castSucc_lt_succ.le, hl⟩
            (Real.sqrt (T - H.time i.succ))) ∧
      (∑ j : H.StageInterval first last, H.stageRegularizedAction j.val T (α j)
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) = A}

def regularizedC1Cost (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (T u v : ℝ) (p : (H.stage last).Carrier) (q : (H.stage first).Carrier) : WithTop ℝ :=
  sInf ((fun A : ℝ => (A : WithTop ℝ)) '' H.regularizedC1ActionValues first last hle T u v p q)

theorem regularizedC1Cost_eq_top_of_no_competitor
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (T u v : ℝ) (p : (H.stage last).Carrier) (q : (H.stage first).Carrier)
    (h : H.regularizedC1ActionValues first last hle T u v p q = ∅) :
    H.regularizedC1Cost first last hle T u v p q = ⊤ := by
  rw [regularizedC1Cost, h, image_empty, WithTop.sInf_empty]

theorem stageRegularizedLagrangian_castSucc (i : Fin H.eventCount) (T : ℝ)
    (α : ℝ → (H.stage i.castSucc).Carrier) (t : ℝ) :
    H.stageRegularizedLagrangian i.castSucc T α t = lRegularizedLagrangian (H.event i).incoming.flow T α t := by
  simp only [stageRegularizedLagrangian, stageMetric, Fin.lastCases_castSucc]
  rfl

theorem stageRegularizedAction_castSucc (i : Fin H.eventCount) (T : ℝ)
    (α : ℝ → (H.stage i.castSucc).Carrier) (a b : ℝ) :
    H.stageRegularizedAction i.castSucc T α a b = lRegularizedAction (H.event i).incoming.flow T α a b := by
  unfold stageRegularizedAction lRegularizedAction
  apply intervalIntegral.integral_congr
  intro t _
  exact H.stageRegularizedLagrangian_castSucc i T α t

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u
variable (H : ObservedHistory.{u})

theorem stageRegularizedLagrangian_last (h : H.time (Fin.last H.eventCount) < H.horizon)
    (T : ℝ) (α : ℝ → (H.stage (Fin.last H.eventCount)).Carrier) (t : ℝ) :
    H.stageRegularizedLagrangian (Fin.last H.eventCount) T α t =
      lRegularizedLagrangian (H.finalSlab h).flow T α t := by
  simp only [stageRegularizedLagrangian, stageMetric, Fin.lastCases_last, dite_eq_left h]
  rfl

theorem stageRegularizedAction_last (h : H.time (Fin.last H.eventCount) < H.horizon)
    (T : ℝ) (α : ℝ → (H.stage (Fin.last H.eventCount)).Carrier) (a b : ℝ) :
    H.stageRegularizedAction (Fin.last H.eventCount) T α a b =
      lRegularizedAction (H.finalSlab h).flow T α a b := by
  unfold stageRegularizedAction lRegularizedAction
  apply intervalIntegral.integral_congr
  intro t _
  exact H.stageRegularizedLagrangian_last h T α t

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u v

variable (H : ObservedHistory.{u})

private theorem sum_stageInterval_split {A : Type v} [AddCommMonoid A]
    {first last : Fin (H.eventCount + 1)} (i : Fin H.eventCount)
    (hf : first ≤ i.succ) (hl : i.castSucc ≤ last)
    (F : H.StageInterval first last → A) :
    ∑ j : H.StageInterval first last, F j =
      (∑ j : H.StageInterval first i.castSucc,
        F ⟨j.val, j.property.1, j.property.2.trans hl⟩) +
      ∑ j : H.StageInterval i.succ last,
        F ⟨j.val, hf.trans j.property.1, j.property.2⟩ := by
  let e₁ : {j : H.StageInterval first last // j.val ≤ i.castSucc} ≃
      H.StageInterval first i.castSucc :=
    { toFun := fun j => ⟨j.val.val, j.val.property.1, j.property⟩
      invFun := fun j =>
        ⟨⟨j.val, j.property.1, j.property.2.trans hl⟩, j.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₂ : {j : H.StageInterval first last // ¬ j.val ≤ i.castSucc} ≃
      H.StageInterval i.succ last :=
    { toFun := fun j => ⟨j.val.val, by
          have hj := j.property
          change i.val + 1 ≤ j.val.val.val
          change ¬ j.val.val.val ≤ i.val at hj
          omega, j.val.property.2⟩
      invFun := fun j =>
        ⟨⟨j.val, hf.trans j.property.1, j.property.2⟩, by
          have hj := j.property.1
          change i.val + 1 ≤ j.val.val at hj
          change ¬ j.val.val ≤ i.val
          omega⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h₁ := Fintype.sum_equiv e₁ (fun j => F j.val)
    (fun j => F ⟨j.val, j.property.1, j.property.2.trans hl⟩)
    (fun _ => rfl)
  have h₂ := Fintype.sum_equiv e₂ (fun j => F j.val)
    (fun j => F ⟨j.val, hf.trans j.property.1, j.property.2⟩)
    (fun _ => rfl)
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j : H.StageInterval first last =>
    j.val ≤ i.castSucc) F, h₁, h₂]

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

noncomputable section
open Set Manifold MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u
variable (H : ObservedHistory.{u})

private instance stageInterval_self_subsingleton (j : Fin (H.eventCount + 1)) :
    Subsingleton (H.StageInterval j j) :=
  ⟨fun a b => Subtype.ext ((le_antisymm a.property.2 a.property.1).trans (le_antisymm b.property.2 b.property.1).symm)⟩

private theorem sum_stageInterval_self (j : Fin (H.eventCount + 1))
    (f : H.StageInterval j j → ℝ) : ∑ k, f k = f ⟨j, le_rfl, le_rfl⟩ := by
  classical
  exact Fintype.sum_eq_single (f := f) (⟨j, le_rfl, le_rfl⟩ : H.StageInterval j j) (by
    intro k hne
    exact False.elim (hne (Subsingleton.elim _ _)))


theorem mem_regularizedC1ActionValues_self
    (j : Fin (H.eventCount + 1)) {T u v A : ℝ} (p q : (H.stage j).Carrier) :
    A ∈ H.regularizedC1ActionValues j j le_rfl T u v p q ↔
      0 ≤ u ∧ u ≤ v ∧ T - u ^ 2 ∈ Icc (H.time j) (H.stageEndTime j) ∧ T - v ^ 2 ∈ H.stageDomain j ∧
      ∃ α : ℝ → (H.stage j).Carrier, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 α ∧
        IntervalIntegrable (H.stageRegularizedLagrangian j T α) volume u v ∧
        α u = p ∧ α v = q ∧ H.stageRegularizedAction j T α u v = A := by
  constructor
  · rintro ⟨hu, huv, hT, hpast, α, hα, hi, hzero, hend, _, hsum⟩
    let k : H.StageInterval j j := ⟨j, le_rfl, le_rfl⟩
    have hs := H.regularizedStageStart_eq_of_mem_Icc hu hT
    have he := H.regularizedStageEnd_eq_of_mem_stageDomain (hu.trans huv) hpast
    refine ⟨hu, huv, hT, hpast, α k, hα k, ?_, hzero, hend, ?_⟩
    · simpa only [k, hs, he] using hi k
    · rw [sum_stageInterval_self H j] at hsum
      simpa only [k, hs, he] using hsum
  · rintro ⟨hu, huv, hT, hpast, α, hα, hi, hzero, hend, hact⟩
    have hj (k : H.StageInterval j j) : k.val = j := le_antisymm k.property.2 k.property.1
    let β : (k : H.StageInterval j j) → ℝ → (H.stage k.val).Carrier :=
      fun k => (hj k).symm ▸ α
    have hβ : β ⟨j, le_rfl, le_rfl⟩ = α := rfl
    have hs := H.regularizedStageStart_eq_of_mem_Icc hu hT
    have he := H.regularizedStageEnd_eq_of_mem_stageDomain (hu.trans huv) hpast
    refine ⟨hu, huv, hT, hpast, β, ?_, ?_, hzero, hend, ?_, ?_⟩
    · intro k
      obtain rfl : k = ⟨j, le_rfl, le_rfl⟩ := Subsingleton.elim _ _
      exact hα
    · intro k
      obtain rfl : k = ⟨j, le_rfl, le_rfl⟩ := Subsingleton.elim _ _
      simpa only [hβ, hs, he] using hi
    · intro i hji hij
      exact False.elim ((not_lt_of_ge (hij.trans hji)) i.castSucc_lt_succ)
    · rw [sum_stageInterval_self H j]
      simpa only [hβ, hs, he] using hact

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

set_option autoImplicit false
noncomputable section
open Set

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u
variable (H : ObservedHistory.{u})

theorem time_mem_stageDomain (j : Fin (H.eventCount + 1)) : H.time j ∈ H.stageDomain j := by
  cases j using Fin.lastCases with
  | last =>
    simpa only [stageDomain, Fin.lastCases_last, mem_Icc] using And.intro le_rfl H.time_le_horizon
  | cast i =>
    simpa only [stageDomain, Fin.lastCases_castSucc, mem_Ico] using
      And.intro le_rfl (H.time_strictMono i.castSucc_lt_succ)

theorem event_clock_bounds
    {first last : Fin (H.eventCount + 1)} {T u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hupper : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last))
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last) :
    u ≤ Real.sqrt (T - H.time i.succ) ∧ Real.sqrt (T - H.time i.succ) ≤ v ∧
      T - (Real.sqrt (T - H.time i.succ)) ^ 2 = H.time i.succ := by
  have hevent : H.time i.succ ≤ T - u ^ 2 := (H.time_strictMono.monotone hl).trans hupper.1
  have hpast : T - v ^ 2 ≤ H.time i.succ := by
    have h := (H.le_stageEndTime_of_mem_stageDomain hlower).trans (H.stageEndTime_mono hf)
    simpa only [H.stageEndTime_castSucc] using h
  have hnonneg : 0 ≤ T - H.time i.succ := by linarith [sq_nonneg u]
  refine ⟨?_, ?_, ?_⟩
  · exact (Real.sqrt_sq hu).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  · exact (Real.sqrt_le_sqrt (by linarith : T - H.time i.succ ≤ v ^ 2)).trans_eq
      (Real.sqrt_sq (hu.trans huv))
  · rw [Real.sq_sqrt hnonneg]
    ring

theorem regularizedStageStart_eq_at_event_clock
    {last : Fin (H.eventCount + 1)} {T u : ℝ}
    (hupper : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last))
    (i : Fin H.eventCount) (hl : i.succ ≤ last) (j : Fin (H.eventCount + 1)) (hj : j ≤ i.castSucc) :
    H.regularizedStageStart T (Real.sqrt (T - H.time i.succ)) j = H.regularizedStageStart T u j := by
  have hevent : H.time i.succ ≤ T - u ^ 2 := (H.time_strictMono.monotone hl).trans hupper.1
  have hnonneg : 0 ≤ T - H.time i.succ := by linarith [sq_nonneg u]
  have hjend : H.stageEndTime j ≤ H.time i.succ := by
    simpa only [H.stageEndTime_castSucc] using H.stageEndTime_mono hj
  have hclock : T - (Real.sqrt (T - H.time i.succ)) ^ 2 = H.time i.succ := by
    rw [Real.sq_sqrt hnonneg]
    ring
  simp only [regularizedStageStart, hclock, min_eq_right hjend, min_eq_right (hjend.trans hevent)]

theorem regularizedStageEnd_eq_at_event_clock
    {first : Fin (H.eventCount + 1)} {T v : ℝ}
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    (i : Fin H.eventCount) (hf : first ≤ i.castSucc)
    (hiT : H.time i.succ ≤ T) (j : Fin (H.eventCount + 1)) (hj : i.succ ≤ j) :
    H.regularizedStageEnd T (Real.sqrt (T - H.time i.succ)) j = H.regularizedStageEnd T v j := by
  have hpast : T - v ^ 2 ≤ H.time i.succ := by
    have h := (H.le_stageEndTime_of_mem_stageDomain hlower).trans (H.stageEndTime_mono hf)
    simpa only [H.stageEndTime_castSucc] using h
  have hjtime : H.time i.succ ≤ H.time j := H.time_strictMono.monotone hj
  have hclock : T - (Real.sqrt (T - H.time i.succ)) ^ 2 = H.time i.succ := by
    rw [Real.sq_sqrt (sub_nonneg.mpr hiT)]
    ring
  simp only [regularizedStageEnd, hclock, max_eq_right hjtime, max_eq_right (hpast.trans hjtime)]

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

set_option autoImplicit false
noncomputable section
open Set Manifold MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u
variable (H : ObservedHistory.{u})

private theorem split_values_forward
    {first last : Fin (H.eventCount + 1)} (hle : first ≤ last)
    (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last)
    {T u v A : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hupper : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last))
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    (p : (H.stage last).Carrier) (q : (H.stage first).Carrier)
    (hA : A ∈ H.regularizedC1ActionValues first last hle T u v p q) :
    ∃ z : (H.event i).old, ∃ Aold Anew : ℝ,
      Aold ∈ H.regularizedC1ActionValues first i.castSucc hf T
        (Real.sqrt (T - H.time i.succ)) v z.val.val q ∧
      Anew ∈ H.regularizedC1ActionValues i.succ last hl T
        u (Real.sqrt (T - H.time i.succ)) p ((H.event i).oldOutput z) ∧
      Aold + Anew = A := by
  classical
  let w := Real.sqrt (T - H.time i.succ)
  have hw := H.event_clock_bounds hu huv hupper hlower i hf hl
  have hw0 : 0 ≤ w := hu.trans hw.1
  have hiT : H.time i.succ ≤ T := by
    have hh := (H.time_strictMono.monotone hl).trans hupper.1
    linarith [sq_nonneg u]
  have huOld : T - w ^ 2 ∈ Icc (H.time i.castSucc) (H.stageEndTime i.castSucc) := by
    rw [hw.2.2, H.stageEndTime_castSucc]
    exact ⟨(H.time_strictMono i.castSucc_lt_succ).le, le_rfl⟩
  have hvNew : T - w ^ 2 ∈ H.stageDomain i.succ := by
    rw [hw.2.2]
    exact H.time_mem_stageDomain i.succ
  let lo : H.StageInterval first i.castSucc → H.StageInterval first last :=
    fun j => ⟨j.val, j.property.1, j.property.2.trans (i.castSucc_le_succ.trans hl)⟩
  let hi : H.StageInterval i.succ last → H.StageInterval first last :=
    fun j => ⟨j.val, hf.trans (i.castSucc_le_succ.trans j.property.1), j.property.2⟩
  have hstart (j : H.StageInterval first i.castSucc) :
      H.regularizedStageStart T w j.val = H.regularizedStageStart T u j.val :=
    H.regularizedStageStart_eq_at_event_clock hupper i hl j.val j.property.2
  have hend (j : H.StageInterval i.succ last) :
      H.regularizedStageEnd T w j.val = H.regularizedStageEnd T v j.val :=
    H.regularizedStageEnd_eq_at_event_clock hlower i hf hiT j.val j.property.1
  rcases hA with ⟨_, _, _, _, α, hα, hint, hp, hq, hnodes, hsum⟩
  obtain ⟨z, hzold, hznew⟩ := hnodes i hf hl
  let αold : (j : H.StageInterval first i.castSucc) → ℝ → (H.stage j.val).Carrier := fun j => α (lo j)
  let αnew : (j : H.StageInterval i.succ last) → ℝ → (H.stage j.val).Carrier := fun j => α (hi j)
  let Aold := ∑ j : H.StageInterval first i.castSucc, H.stageRegularizedAction j.val T (αold j)
    (H.regularizedStageStart T w j.val) (H.regularizedStageEnd T v j.val)
  let Anew := ∑ j : H.StageInterval i.succ last, H.stageRegularizedAction j.val T (αnew j)
    (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T w j.val)
  refine ⟨z, Aold, Anew, ?_, ?_, ?_⟩
  · refine ⟨hw0, hw.2.1, huOld, hlower, αold, (fun j => hα (lo j)), ?_, hzold.symm, hq, ?_, rfl⟩
    · intro j
      change IntervalIntegrable (H.stageRegularizedLagrangian j.val T (αold j)) volume
        (H.regularizedStageStart T w j.val) (H.regularizedStageEnd T v j.val)
      rw [hstart j]
      exact hint (lo j)
    · intro k hfk hki
      exact hnodes k hfk (hki.trans (i.castSucc_le_succ.trans hl))
  · refine ⟨hu, hw.1, hupper, hvNew, αnew, (fun j => hα (hi j)), ?_, hp, hznew.symm, ?_, rfl⟩
    · intro j
      change IntervalIntegrable (H.stageRegularizedLagrangian j.val T (αnew j)) volume
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T w j.val)
      rw [hend j]
      exact hint (hi j)
    · intro k hik hkl
      exact hnodes k (hf.trans (i.castSucc_le_succ.trans hik)) hkl
  · have hsplit := H.sum_stageInterval_split i (hf.trans i.castSucc_le_succ)
      (i.castSucc_le_succ.trans hl) (fun j => H.stageRegularizedAction j.val T (α j)
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val))
    rw [hsum] at hsplit
    rw [hsplit]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro j _
      simp only [αold, lo, hstart j]
    · apply Finset.sum_congr rfl
      intro j _
      simp only [αnew, hi, hend j]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem split_values_backward
    {first last : Fin (H.eventCount + 1)} (hle : first ≤ last)
    (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last)
    {T u v A : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hupper : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last))
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    (p : (H.stage last).Carrier) (q : (H.stage first).Carrier)
    (hsplit : ∃ z : (H.event i).old, ∃ Aold Anew : ℝ,
      Aold ∈ H.regularizedC1ActionValues first i.castSucc hf T
        (Real.sqrt (T - H.time i.succ)) v z.val.val q ∧
      Anew ∈ H.regularizedC1ActionValues i.succ last hl T
        u (Real.sqrt (T - H.time i.succ)) p ((H.event i).oldOutput z) ∧
      Aold + Anew = A) :
    A ∈ H.regularizedC1ActionValues first last hle T u v p q := by
  classical
  let w := Real.sqrt (T - H.time i.succ)
  have hw := H.event_clock_bounds hu huv hupper hlower i hf hl
  have hw0 : 0 ≤ w := hu.trans hw.1
  have hiT : H.time i.succ ≤ T := by
    have hh := (H.time_strictMono.monotone hl).trans hupper.1
    linarith [sq_nonneg u]
  have huOld : T - w ^ 2 ∈ Icc (H.time i.castSucc) (H.stageEndTime i.castSucc) := by
    rw [hw.2.2, H.stageEndTime_castSucc]
    exact ⟨(H.time_strictMono i.castSucc_lt_succ).le, le_rfl⟩
  have hvNew : T - w ^ 2 ∈ H.stageDomain i.succ := by
    rw [hw.2.2]
    exact H.time_mem_stageDomain i.succ
  let lo : H.StageInterval first i.castSucc → H.StageInterval first last :=
    fun j => ⟨j.val, j.property.1, j.property.2.trans (i.castSucc_le_succ.trans hl)⟩
  let hi : H.StageInterval i.succ last → H.StageInterval first last :=
    fun j => ⟨j.val, hf.trans (i.castSucc_le_succ.trans j.property.1), j.property.2⟩
  have hstart (j : H.StageInterval first i.castSucc) :
      H.regularizedStageStart T w j.val = H.regularizedStageStart T u j.val :=
    H.regularizedStageStart_eq_at_event_clock hupper i hl j.val j.property.2
  have hend (j : H.StageInterval i.succ last) :
      H.regularizedStageEnd T w j.val = H.regularizedStageEnd T v j.val :=
    H.regularizedStageEnd_eq_at_event_clock hlower i hf hiT j.val j.property.1
  rcases hsplit with ⟨z, Aold, Anew, hOld, hNew, hsum⟩
  rcases hOld with ⟨_, _, _, _, αold, hold, hiold, hpold, hqold, hnold, hsumold⟩
  rcases hNew with ⟨_, _, _, _, αnew, hnew, hinew, hpnew, hqnew, hnnew, hsumnew⟩
  let α : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier :=
    fun j => if hji : j.val ≤ i.castSucc then αold ⟨j.val, j.property.1, hji⟩
      else αnew ⟨j.val, by
        change i.val + 1 ≤ j.val.val
        change ¬ j.val.val ≤ i.val at hji
        omega, j.property.2⟩
  have hlo (j : H.StageInterval first i.castSucc) : α (lo j) = αold j := by
    simp only [α, lo, dite_eq_left j.property.2]
  have hhi (j : H.StageInterval i.succ last) : α (hi j) = αnew j := by
    have hn : ¬ j.val ≤ i.castSucc := not_le_of_gt (i.castSucc_lt_succ.trans_le j.property.1)
    simp only [α, hi, dite_eq_right hn]
  have hold_eq (j : H.StageInterval first last) (hj : j.val ≤ i.castSucc) :
      α j = αold ⟨j.val, j.property.1, hj⟩ := by simp only [α, dite_eq_left hj]
  have hnew_eq (j : H.StageInterval first last) (hj : i.succ ≤ j.val) :
      α j = αnew ⟨j.val, hj, j.property.2⟩ := by
    simp only [α, dite_eq_right (not_le_of_gt (i.castSucc_lt_succ.trans_le hj))]
  refine ⟨hu, huv, hupper, hlower, α, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j.val ≤ i.castSucc
    · rw [hold_eq j hj]
      exact hold ⟨j.val, j.property.1, hj⟩
    · have hj' : i.succ ≤ j.val := by
        change i.val + 1 ≤ j.val.val
        change ¬ j.val.val ≤ i.val at hj
        omega
      rw [hnew_eq j hj']
      exact hnew ⟨j.val, hj', j.property.2⟩
  · intro j
    by_cases hj : j.val ≤ i.castSucc
    · rw [hold_eq j hj, ← hstart ⟨j.val, j.property.1, hj⟩]
      exact hiold ⟨j.val, j.property.1, hj⟩
    · have hj' : i.succ ≤ j.val := by
        change i.val + 1 ≤ j.val.val
        change ¬ j.val.val ≤ i.val at hj
        omega
      rw [hnew_eq j hj', ← hend ⟨j.val, hj', j.property.2⟩]
      exact hinew ⟨j.val, hj', j.property.2⟩
  · rw [hnew_eq ⟨last, hle, le_rfl⟩ hl]
    exact hpnew
  · rw [hold_eq ⟨first, le_rfl, hle⟩ hf]
    exact hqold
  · intro k hfk hkl
    rcases lt_trichotomy k i with hki | rfl | hik
    · have hks : k.succ ≤ i.castSucc := by
        change k.val + 1 ≤ i.val
        change k.val < i.val at hki
        omega
      obtain ⟨z', hz', hz''⟩ := hnold k hfk hks
      refine ⟨z', ?_, ?_⟩
      · rw [hold_eq ⟨k.castSucc, hfk, k.castSucc_le_succ.trans hkl⟩ (k.castSucc_le_succ.trans hks)]
        exact hz'
      · rw [hold_eq ⟨k.succ, hfk.trans k.castSucc_le_succ, hkl⟩ hks]
        exact hz''
    · refine ⟨z, ?_, ?_⟩
      · rw [hold_eq ⟨k.castSucc, hfk, k.castSucc_le_succ.trans hkl⟩ le_rfl]
        exact hpold.symm
      · rw [hnew_eq ⟨k.succ, hfk.trans k.castSucc_le_succ, hkl⟩ le_rfl]
        exact hqnew.symm
    · have his : i.succ ≤ k.castSucc := by
        change i.val + 1 ≤ k.val
        change i.val < k.val at hik
        omega
      obtain ⟨z', hz', hz''⟩ := hnnew k his hkl
      refine ⟨z', ?_, ?_⟩
      · rw [hnew_eq ⟨k.castSucc, hfk, k.castSucc_le_succ.trans hkl⟩ his]
        exact hz'
      · rw [hnew_eq ⟨k.succ, hfk.trans k.castSucc_le_succ, hkl⟩ (his.trans k.castSucc_le_succ)]
        exact hz''
  · rw [H.sum_stageInterval_split i (hf.trans i.castSucc_le_succ) (i.castSucc_le_succ.trans hl)]
    rw [← hsum]
    apply congrArg₂ (· + ·)
    · convert hsumold using 1
      apply Finset.sum_congr rfl
      intro j _
      change H.stageRegularizedAction j.val T (α (lo j)) _ _ = _
      rw [hlo j, hstart j]
    · convert hsumnew using 1
      apply Finset.sum_congr rfl
      intro j _
      change H.stageRegularizedAction j.val T (α (hi j)) _ _ = _
      rw [hhi j, hend j]

theorem mem_regularizedC1ActionValues_split_at_event
    {first last : Fin (H.eventCount + 1)} (hle : first ≤ last)
    (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last)
    {T u v A : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hupper : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last))
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    (p : (H.stage last).Carrier) (q : (H.stage first).Carrier) :
    A ∈ H.regularizedC1ActionValues first last hle T u v p q ↔
      ∃ z : (H.event i).old, ∃ Aold Anew : ℝ,
        Aold ∈ H.regularizedC1ActionValues first i.castSucc hf T
          (Real.sqrt (T - H.time i.succ)) v z.val.val q ∧
        Anew ∈ H.regularizedC1ActionValues i.succ last hl T
          u (Real.sqrt (T - H.time i.succ)) p ((H.event i).oldOutput z) ∧
        Aold + Anew = A := by
  exact ⟨split_values_forward H hle i hf hl hu huv hupper hlower p q,
    split_values_backward H hle i hf hl hu huv hupper hlower p q⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

noncomputable section
open Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u
variable (H : ObservedHistory.{u})

theorem stageRegularizedAction_ge_of_scalar_lower_bound
    (j : Fin (H.eventCount + 1)) (T : ℝ) (α : ℝ → (H.stage j).Carrier)
    {a b B : ℝ} (hab : a ≤ b)
    (hscalar : ∀ t ∈ Ioo a b, -B ≤ metricScalarAt (H.stageMetric j (T - t ^ 2)) (α t))
    (hint : IntervalIntegrable (H.stageRegularizedLagrangian j T α) volume a b) :
    -(2 * B / 3) * (b ^ 3 - a ^ 3) ≤ H.stageRegularizedAction j T α a b := by
  have hh := intervalIntegral.integral_ge_of_mul_sq_le hab hint (C := -(2 * B)) (fun t ht => ?_)
  · simpa only [neg_div, stageRegularizedAction] using hh
  have hs := mul_le_mul_of_nonneg_left (hscalar t ht) (by positivity : 0 ≤ 2 * t ^ 2)
  have hk := metric_inner_self_nonneg (H.stageMetric j (T - t ^ 2)) (α t) (lVelocity α t)
  dsimp only [stageRegularizedLagrangian]
  nlinarith


end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

noncomputable section
open Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u
variable (H : ObservedHistory.{u})

private theorem sum_stageInterval_singleton {R : Type*} [AddCommMonoid R]
    (j : Fin (H.eventCount + 1)) (F : Fin (H.eventCount + 1) → R) :
    (∑ k : H.StageInterval j j, F k.val) = F j := by
  classical
  have hsingle (k : H.StageInterval j j) : k = ⟨j, le_rfl, le_rfl⟩ :=
    Subtype.ext (le_antisymm k.property.2 k.property.1)
  exact Fintype.sum_eq_single (f := fun k : H.StageInterval j j => F k.val)
    (⟨j, le_rfl, le_rfl⟩ : H.StageInterval j j) (by intro k hne; exact False.elim (hne (hsingle k)))

private theorem sum_stageInterval_sub {R : Type*} [AddCommGroup R]
    (A B : Fin (H.eventCount + 1) → R) (last : Fin (H.eventCount + 1)) :
    ∀ first : Fin (H.eventCount + 1), first ≤ last →
      (∀ i : Fin H.eventCount, first ≤ i.castSucc → i.succ ≤ last → A i.castSucc = B i.succ) →
      (∑ j : H.StageInterval first last, (B j.val - A j.val)) = B first - A last := by
  induction last using Fin.induction with
  | zero =>
    intro first hfirst _
    have hf : first = 0 := le_antisymm hfirst (Fin.zero_le _)
    subst first
    exact sum_stageInterval_singleton H 0 (fun j => B j - A j)
  | succ i ih =>
    intro first hfirst hadj
    by_cases hf : first = i.succ
    · subst first
      exact sum_stageInterval_singleton H i.succ (fun j => B j - A j)
    have hfi : first ≤ i.castSucc := by
      change first.val ≤ i.val
      have hh : first.val ≤ i.val + 1 := hfirst
      have hn : first.val ≠ i.val + 1 := fun h => hf (Fin.ext h)
      omega
    rw [H.sum_stageInterval_split i hfirst i.castSucc_lt_succ.le]
    have hleft := ih first hfi (fun j hj hji => hadj j hj (hji.trans i.castSucc_lt_succ.le))
    have hright := sum_stageInterval_singleton H i.succ (fun j => B j - A j)
    change (∑ j : H.StageInterval first i.castSucc, (B j.val - A j.val)) +
      (∑ j : H.StageInterval i.succ i.succ, (B j.val - A j.val)) = _
    rw [hleft, hright, hadj i hfi le_rfl]
    abel

theorem sum_regularizedStage_sub {R : Type*} [AddCommGroup R]
    (F : ℝ → R) {first last : Fin (H.eventCount + 1)} (hle : first ≤ last) {T u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v)
    (hupper : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last))
    (hlower : T - v ^ 2 ∈ H.stageDomain first) :
    (∑ j : H.StageInterval first last,
      (F (H.regularizedStageEnd T v j.val) - F (H.regularizedStageStart T u j.val))) =
      F v - F u := by
  have hh := sum_stageInterval_sub H (fun j => F (H.regularizedStageStart T u j))
    (fun j => F (H.regularizedStageEnd T v j)) last first hle (fun i hf hl => ?_)
  · simpa only [H.regularizedStageStart_eq_of_mem_Icc hu hupper,
      H.regularizedStageEnd_eq_of_mem_stageDomain (hu.trans huv) hlower] using hh
  rw [H.regularizedStageStart_castSucc_eq_event_clock hupper i hl,
    H.regularizedStageEnd_succ_eq_event_clock hlower i hf]

theorem regularizedC1ActionValues_ge_of_scalar_lower
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last) (T u v B : ℝ)
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) x)
    (p : (H.stage last).Carrier) (q : (H.stage first).Carrier) {A : ℝ}
    (hA : A ∈ H.regularizedC1ActionValues first last hle T u v p q) :
    -(2 * B / 3) * (v ^ 3 - u ^ 3) ≤ A := by
  rcases hA with ⟨hu, huv, hupper, hlower, α, _, hint, _, _, _, rfl⟩
  have hh : (∑ j : H.StageInterval first last, -(2 * B / 3) *
      ((H.regularizedStageEnd T v j.val) ^ 3 - (H.regularizedStageStart T u j.val) ^ 3)) ≤
      ∑ j : H.StageInterval first last, H.stageRegularizedAction j.val T (α j)
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val) := by
    apply Finset.sum_le_sum
    intro j _
    exact H.stageRegularizedAction_ge_of_scalar_lower_bound j.val T (α j)
      (H.regularizedStage_bounds hu huv hupper hlower j).2.1
      (fun t ht => hscalar j t ht (α j t)) (hint j)
  simpa only [← Finset.mul_sum, H.sum_regularizedStage_sub (fun t : ℝ => t ^ 3) hle hu huv hupper hlower] using hh

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

noncomputable section
open Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u
variable (H : ObservedHistory.{u})

theorem regularizedC1ActionValues_bddBelow_of_scalar_lower
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last) (T u v B : ℝ)
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) x)
    (p : (H.stage last).Carrier) (q : (H.stage first).Carrier) :
    BddBelow (H.regularizedC1ActionValues first last hle T u v p q) := by
  exact ⟨-(2 * B / 3) * (v ^ 3 - u ^ 3),
    fun _ hA => H.regularizedC1ActionValues_ge_of_scalar_lower first last hle T u v B hscalar p q hA⟩


theorem regularizedC1Cost_le_of_competitor
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last) (T u v B : ℝ)
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) x)
    (p : (H.stage last).Carrier) (q : (H.stage first).Carrier) {A : ℝ}
    (hA : A ∈ H.regularizedC1ActionValues first last hle T u v p q) :
    H.regularizedC1Cost first last hle T u v p q ≤ (A : WithTop ℝ) := by
  obtain ⟨L, hL⟩ := H.regularizedC1ActionValues_bddBelow_of_scalar_lower first last hle T u v B hscalar p q
  apply csInf_le
  · refine ⟨(L : WithTop ℝ), ?_⟩
    rintro y ⟨r, hr, rfl⟩
    exact WithTop.coe_le_coe.mpr (hL hr)
  · exact ⟨A, hA, rfl⟩

theorem regularizedC1Cost_eq_of_minimum
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last) (T u v A : ℝ)
    (p : (H.stage last).Carrier) (q : (H.stage first).Carrier)
    (hA : A ∈ H.regularizedC1ActionValues first last hle T u v p q)
    (hmin : ∀ r ∈ H.regularizedC1ActionValues first last hle T u v p q, A ≤ r) :
    H.regularizedC1Cost first last hle T u v p q = (A : WithTop ℝ) := by
  unfold regularizedC1Cost
  let costs := (fun r : ℝ => (r : WithTop ℝ)) '' H.regularizedC1ActionValues first last hle T u v p q
  have hmem : (A : WithTop ℝ) ∈ costs := ⟨A, hA, rfl⟩
  have hlower : ∀ r ∈ costs, (A : WithTop ℝ) ≤ r := by
    rintro r ⟨t, ht, rfl⟩
    exact WithTop.coe_le_coe.mpr (hmin t ht)
  exact le_antisymm (csInf_le ⟨(A : WithTop ℝ), hlower⟩ hmem) (le_csInf ⟨_, hmem⟩ hlower)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

noncomputable section
open Set Manifold MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u
variable (H : ObservedHistory.{u})
  {X : Type*} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
  [IsManifold ThreeModel ∞ X] [T2Space X]

theorem stageRegularizedLagrangian_comp_eq_of_localPullMetric
    (j : Fin (H.eventCount + 1)) {D : RealTimeInterval}
    (S : SolutionOn (I := ThreeModel) (M := X) D)
    (f : X → (H.stage j).Carrier) (hf : IsLocalDiffeomorph ThreeModel ThreeModel ∞ f)
    (T : ℝ) {α : ℝ → X} {r : ℝ} (hα : MDifferentiableAt 𝓘(ℝ, ℝ) ThreeModel α r)
    (hmetric : S.base.metric (T - r ^ 2) = localPullMetric (H.stageMetric j (T - r ^ 2)) f hf) :
    H.stageRegularizedLagrangian j T (f ∘ α) r = lRegularizedLagrangian S T α r := by
  have hvel : lVelocity (f ∘ α) r = mfderiv ThreeModel ThreeModel f (α r) (lVelocity α r) := by
    unfold lVelocity
    rw [mfderiv_comp r ((hf (α r)).mdifferentiableAt (by simp)) hα]
    rfl
  have hscalar := metricScalarAt_localPull (H.stageMetric j (T - r ^ 2)) f hf (α r)
  simp only [stageRegularizedLagrangian, lRegularizedLagrangian, SolutionOn.scalar,
    SolutionFamily.scalar, hmetric, localPullMetric_inner, hvel, Function.comp_apply, hscalar]

theorem stageRegularizedAction_comp_eq_of_localPullMetric
    (j : Fin (H.eventCount + 1)) {D : RealTimeInterval}
    (S : SolutionOn (I := ThreeModel) (M := X) D)
    (f : X → (H.stage j).Carrier) (hf : IsLocalDiffeomorph ThreeModel ThreeModel ∞ f)
    (T a b : ℝ) (α : ℝ → X) (hα : ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 α)
    (hmetric : ∀ r ∈ uIoo a b,
      S.base.metric (T - r ^ 2) = localPullMetric (H.stageMetric j (T - r ^ 2)) f hf) :
    H.stageRegularizedAction j T (f ∘ α) a b = lRegularizedAction S T α a b := by
  apply intervalIntegral.integral_congr_uIoo
  intro r hr
  exact H.stageRegularizedLagrangian_comp_eq_of_localPullMetric j S f hf T
    (hα.mdifferentiable one_ne_zero r) (hmetric r hr)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

noncomputable section
open Set Manifold MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u
variable (H : ObservedHistory.{u})
  {X : Type*} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
  [IsManifold ThreeModel ∞ X] [T2Space X]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem intervalIntegrable_and_sum_stageRegularizedAction_of_common_curve
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (f : (j : H.StageInterval first last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j))
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D) (hS : IsSolutionOn S)
    (T : ℝ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hupper : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last))
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    (htime : ∀ t ∈ Icc u v, T - t ^ 2 ∈ D.carrier)
    (hmetric : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      S.base.metric (T - t ^ 2) = localPullMetric (H.stageMetric j.val (T - t ^ 2)) (f j) (hf j))
    (γ : ℝ → X) (hγ : ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 γ) :
    (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val T (f j ∘ γ)) volume
      (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) ∧
    (∑ j : H.StageInterval first last, H.stageRegularizedAction j.val T (f j ∘ γ)
      (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) = lRegularizedAction S T γ u v := by
  have hint (a b : ℝ) (hua : u ≤ a) (hab : a ≤ b) (hbv : b ≤ v) :
      IntervalIntegrable (lRegularizedLagrangian S T γ) volume a b := by
    have hc := lRegularizedLagrangian_continuousOn_carrier S hS γ hγ
    have hh := hc.comp (s := Icc a b) (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => htime t ⟨hua.trans ht.1, ht.2.trans hbv⟩)
    exact hh.intervalIntegrable_of_Icc hab
  have hbound (j : H.StageInterval first last) := H.regularizedStage_bounds hu huv hupper hlower j
  have hEq (j : H.StageInterval first last) :
      EqOn (lRegularizedLagrangian S T γ) (H.stageRegularizedLagrangian j.val T (f j ∘ γ))
        (uIoo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) := by
    intro t ht
    rw [uIoo_of_le (hbound j).2.1] at ht
    exact (H.stageRegularizedLagrangian_comp_eq_of_localPullMetric j.val S (f j) (hf j) T
      (hγ.mdifferentiable one_ne_zero t) (hmetric j t ht)).symm
  refine ⟨fun j => (hint _ _ (hbound j).1 (hbound j).2.1 (hbound j).2.2).congr_uIoo (hEq j), ?_⟩
  have hsum := H.sum_regularizedStage_sub (fun t => lRegularizedAction S T γ u t) hle hu huv hupper hlower
  have hzero : lRegularizedAction S T γ u u = 0 := intervalIntegral.integral_same
  rw [hzero, sub_zero] at hsum
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro j _
  have hsegment : lRegularizedAction S T γ (H.regularizedStageStart T u j.val)
      (H.regularizedStageEnd T v j.val) = H.stageRegularizedAction j.val T (f j ∘ γ)
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val) :=
    intervalIntegral.integral_congr_uIoo (hEq j)
  have hadd := lRegularizedAction_add S T γ u (H.regularizedStageStart T u j.val)
    (H.regularizedStageEnd T v j.val)
    (hint _ _ le_rfl (hbound j).1 ((hbound j).2.1.trans (hbound j).2.2))
    (hint _ _ (hbound j).1 (hbound j).2.1 (hbound j).2.2)
  change H.stageRegularizedAction j.val T (f j ∘ γ) _ _ =
    lRegularizedAction S T γ u _ - lRegularizedAction S T γ u _
  linarith

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem action_mem_regularizedC1ActionValues_of_common_curve
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (f : (j : H.StageInterval first last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j))
    (hcross : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last), ∀ z : X,
      (H.event i).RegularCrossing
        (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ z)
        (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ z))
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D) (hS : IsSolutionOn S)
    (T : ℝ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hupper : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last))
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    (htime : ∀ t ∈ Icc u v, T - t ^ 2 ∈ D.carrier)
    (hmetric : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      S.base.metric (T - t ^ 2) = localPullMetric (H.stageMetric j.val (T - t ^ 2)) (f j) (hf j))
    (γ : ℝ → X) (hγ : ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 γ) :
    lRegularizedAction S T γ u v ∈ H.regularizedC1ActionValues first last hle T u v
      (f ⟨last, hle, le_rfl⟩ (γ u)) (f ⟨first, le_rfl, hle⟩ (γ v)) := by
  obtain ⟨hint, hsum⟩ := intervalIntegrable_and_sum_stageRegularizedAction_of_common_curve H first last hle f hf S hS T
    hu huv hupper hlower htime hmetric γ hγ
  refine ⟨hu, huv, hupper, hlower, (fun j => f j ∘ γ), ?_, hint, rfl, rfl, ?_, hsum⟩
  · intro j
    exact ((hf j).contMDiff.of_le (by norm_num)).comp hγ
  · intro i hi hl
    obtain ⟨z, _, hz, hzg⟩ := hcross i hi hl (γ (Real.sqrt (T - H.time i.succ)))
    exact ⟨z, hz, hzg⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

noncomputable section
open Set
open DifferentialGeometry.Geometry.Curvature
open scoped BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u
variable (H : ObservedHistory.{u})

theorem regularizedC1Cost_dynamic_programming_at_event
    {first last : Fin (H.eventCount + 1)} (hle : first ≤ last)
    (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last)
    {T u v B : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hupper : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last))
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      ∀ x : (H.stage j.val).Carrier,
        -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) x)
    (p : (H.stage last).Carrier) (q : (H.stage first).Carrier) :
    H.regularizedC1Cost first last hle T u v p q =
      sInf (Set.range fun z : (H.event i).old =>
        H.regularizedC1Cost first i.castSucc hf T (Real.sqrt (T - H.time i.succ)) v z.val.val q +
        H.regularizedC1Cost i.succ last hl T u (Real.sqrt (T - H.time i.succ)) p ((H.event i).oldOutput z)) := by
  classical
  let w := Real.sqrt (T - H.time i.succ)
  let A := H.regularizedC1ActionValues first last hle T u v p q
  let Ao (z : (H.event i).old) := H.regularizedC1ActionValues first i.castSucc hf T w v z.val.val q
  let An (z : (H.event i).old) := H.regularizedC1ActionValues i.succ last hl T u w p ((H.event i).oldOutput z)
  let F (z : (H.event i).old) : Set (WithTop ℝ) :=
    (fun r : ℝ => (r : WithTop ℝ)) '' Set.image2 (fun a b : ℝ => a + b) (Ao z) (An z)
  let U : Set (WithTop ℝ) := ⋃ z, F z
  have hsplit : A = ⋃ z, Set.image2 (fun a b : ℝ => a + b) (Ao z) (An z) := by
    ext r
    rw [H.mem_regularizedC1ActionValues_split_at_event hle i hf hl hu huv hupper hlower p q]
    simp only [Set.mem_iUnion, Set.mem_image2]
    constructor
    · rintro ⟨z, ao, an, ho, hn, heq⟩
      exact ⟨z, ao, ho, an, hn, heq⟩
    · rintro ⟨z, ao, ho, an, hn, heq⟩
      exact ⟨z, ao, an, ho, hn, heq⟩
  have hUeq : U = (fun r : ℝ => (r : WithTop ℝ)) '' A := by
    dsimp only [U, F]
    rw [← Set.image_iUnion, ← hsplit]
  have hUbdd : BddBelow U := by
    rw [hUeq]
    exact Monotone.map_bddBelow (fun _ _ h => WithTop.coe_mono h)
      (H.regularizedC1ActionValues_bddBelow_of_scalar_lower first last hle T u v B hscalar p q)
  have hFbdd (z : (H.event i).old) : BddBelow (F z) :=
    hUbdd.mono (fun _ hx => Set.mem_iUnion_of_mem z hx)
  have hFglb (z : (H.event i).old) : IsGLB (F z) (sInf (F z)) := WithTop.isGLB_sInf' (hFbdd z)
  have hRangeBdd : BddBelow (Set.range fun z => sInf (F z)) := by
    obtain ⟨c, hc⟩ := hUbdd
    refine ⟨c, ?_⟩
    rintro y ⟨z, rfl⟩
    apply (hFglb z).2
    intro y hy
    exact hc (Set.mem_iUnion_of_mem z hy)
  have hOuter : sInf U = sInf (Set.range fun z => sInf (F z)) :=
    (WithTop.isGLB_sInf' hUbdd).unique
      ((isGLB_iUnion_iff_of_isGLB hFglb _).mp (WithTop.isGLB_sInf' hRangeBdd))
  have hiT : H.time i.succ ≤ T := by
    have hh := (H.time_strictMono.monotone hl).trans hupper.1
    linarith [sq_nonneg u]
  have hbo (z : (H.event i).old) : BddBelow (Ao z) := by
    apply H.regularizedC1ActionValues_bddBelow_of_scalar_lower first i.castSucc hf T w v B _ _ _
    intro j t ht x
    rw [H.regularizedStageStart_eq_at_event_clock hupper i hl j.val j.property.2] at ht
    exact hscalar ⟨j.val, j.property.1, j.property.2.trans (i.castSucc_lt_succ.le.trans hl)⟩ t ht x
  have hbn (z : (H.event i).old) : BddBelow (An z) := by
    apply H.regularizedC1ActionValues_bddBelow_of_scalar_lower i.succ last hl T u w B _ _ _
    intro j t ht x
    rw [H.regularizedStageEnd_eq_at_event_clock hlower i hf hiT j.val j.property.1] at ht
    exact hscalar ⟨j.val, hf.trans (i.castSucc_lt_succ.le.trans j.property.1), j.property.2⟩ t ht x
  have hadd (z : (H.event i).old) :
      H.regularizedC1Cost first i.castSucc hf T w v z.val.val q +
        H.regularizedC1Cost i.succ last hl T u w p ((H.event i).oldOutput z) = sInf (F z) :=
    WithTop.sInf_coe_image_add (hbo z) (hbn z)
  change sInf ((fun r : ℝ => (r : WithTop ℝ)) '' A) = _
  rw [← hUeq, hOuter]
  exact congrArg (fun F : (H.event i).old → WithTop ℝ => sInf (Set.range F))
    (funext (fun z => (hadd z).symm))

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end


set_option autoImplicit false
noncomputable section
open Set Manifold MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u
variable (H : ObservedHistory.{u})

theorem regularizedC1ActionValues_eq_eventRegularizedC1ActionValues
    (i : Fin H.eventCount) {b : ℝ} (G : (H.stage i.succ).IncomingSlab (H.time i.succ) b)
    {T d v : ℝ} (hd : 0 ≤ d) (hdv : d ≤ v) (hclock : T - d ^ 2 = H.time i.succ)
    (hT : T ∈ H.stageDomain i.succ) (hpast : T - v ^ 2 ∈ H.stageDomain i.castSucc)
    (htimePlus : ∀ t ∈ Icc 0 d, T - t ^ 2 ∈ (RealTimeInterval.closedOpen (H.time i.succ) b G.lt).carrier)
    (hmetric : ∀ t ∈ Ioo 0 d, H.stageMetric i.succ (T - t ^ 2) = G.flow.base.metric (T - t ^ 2))
    (p : (H.stage i.succ).Carrier) (q : (H.stage i.castSucc).Carrier) :
    H.regularizedC1ActionValues i.castSucc i.succ i.castSucc_le_succ T 0 v p q =
      (H.event i).eventRegularizedC1ActionValues G T d v p q := by
  have hv : 0 ≤ v := hd.trans hdv
  have hupper : T - (0 : ℝ) ^ 2 ∈ Icc (H.time i.succ) (H.stageEndTime i.succ) := by
    simp only [zero_pow two_ne_zero, sub_zero]
    exact ⟨H.time_le_of_mem_stageDomain hT, H.le_stageEndTime_of_mem_stageDomain hT⟩
  have hw : Real.sqrt (T - H.time i.succ) = d := by
    rw [show T - H.time i.succ = d ^ 2 by linarith, Real.sqrt_sq hd]
  have htimes : ∀ t ∈ Ioc d v,
      T - t ^ 2 ∈ (RealTimeInterval.closedOpen (H.time i.castSucc) (H.time i.succ) (H.event i).incoming.lt).carrier := by
    intro t ht
    have ht0 : 0 ≤ t := hd.trans ht.1.le
    have ht2v : t ^ 2 ≤ v ^ 2 := (sq_le_sq₀ ht0 hv).mpr ht.2
    have hd2t : d ^ 2 < t ^ 2 := (sq_lt_sq₀ hd ht0).mpr ht.1
    have hleft := H.time_le_of_mem_stageDomain hpast
    exact ⟨by linarith, by linarith⟩
  have hlag (α : ℝ → (H.stage i.succ).Carrier) :
      EqOn (H.stageRegularizedLagrangian i.succ T α) (lRegularizedLagrangian G.flow T α) (uIoo 0 d) := by
    intro t ht
    rw [uIoo_of_le hd] at ht
    simp only [stageRegularizedLagrangian, lRegularizedLagrangian, SolutionOn.scalar, SolutionFamily.scalar,
      hmetric t ht]
  have hact (α : ℝ → (H.stage i.succ).Carrier) :
      H.stageRegularizedAction i.succ T α 0 d = lRegularizedAction G.flow T α 0 d :=
    intervalIntegral.integral_congr_uIoo (hlag α)
  have huold : T - d ^ 2 ∈ Icc (H.time i.castSucc) (H.stageEndTime i.castSucc) := by
    rw [hclock, H.stageEndTime_castSucc]
    exact ⟨(H.time_strictMono i.castSucc_lt_succ).le, le_rfl⟩
  have hvnew : T - d ^ 2 ∈ H.stageDomain i.succ := hclock ▸ H.time_mem_stageDomain i.succ
  ext A
  rw [H.mem_regularizedC1ActionValues_split_at_event i.castSucc_le_succ i le_rfl le_rfl le_rfl hv hupper hpast p q, hw]
  constructor
  · rintro ⟨z, Ao, An, ho, hn, hsum⟩
    rcases (H.mem_regularizedC1ActionValues_self i.castSucc z.val.val q).mp ho with
      ⟨_, _, _, _, β, hβ, hiβ, hβ0, hβv, hβa⟩
    rcases (H.mem_regularizedC1ActionValues_self i.succ p ((H.event i).oldOutput z)).mp hn with
      ⟨_, _, _, _, α, hα, hiα, hα0, hαd, hαa⟩
    refine ⟨hd, hdv, hclock, htimePlus, htimes, α, β, hα, hβ, hiα.congr_uIoo (hlag α), ?_, hα0, hβv,
      ⟨z, hβ0.symm, hαd.symm⟩, ?_⟩
    · simpa only [show H.stageRegularizedLagrangian i.castSucc T β = lRegularizedLagrangian (H.event i).incoming.flow T β from funext (H.stageRegularizedLagrangian_castSucc i T β)] using hiβ
    · rw [← hact α, hαa, ← H.stageRegularizedAction_castSucc i T β d v, hβa]
      linarith
  · rintro ⟨_, _, _, _, _, α, β, hα, hβ, hiα, hiβ, hα0, hβv, hnode, hsum⟩
    obtain ⟨z, hzβ, hzα⟩ := hnode
    refine ⟨z, H.stageRegularizedAction i.castSucc T β d v, H.stageRegularizedAction i.succ T α 0 d, ?_, ?_, ?_⟩
    · apply (H.mem_regularizedC1ActionValues_self i.castSucc z.val.val q).mpr
      refine ⟨hd, hdv, huold, hpast, β, hβ, ?_, hzβ.symm, hβv, rfl⟩
      simpa only [show H.stageRegularizedLagrangian i.castSucc T β = lRegularizedLagrangian (H.event i).incoming.flow T β from funext (H.stageRegularizedLagrangian_castSucc i T β)] using hiβ
    · apply (H.mem_regularizedC1ActionValues_self i.succ p ((H.event i).oldOutput z)).mpr
      exact ⟨le_rfl, hd, hupper, hvnew, α, hα, hiα.congr_uIoo (hlag α).symm, hα0, hzα.symm, rfl⟩
    · rw [H.stageRegularizedAction_castSucc, hact]
      linarith

theorem regularizedC1Cost_eq_eventRegularizedC1Cost
    (i : Fin H.eventCount) {b : ℝ} (G : (H.stage i.succ).IncomingSlab (H.time i.succ) b)
    {T d v : ℝ} (hd : 0 ≤ d) (hdv : d ≤ v) (hclock : T - d ^ 2 = H.time i.succ)
    (hT : T ∈ H.stageDomain i.succ) (hpast : T - v ^ 2 ∈ H.stageDomain i.castSucc)
    (htimePlus : ∀ t ∈ Icc 0 d, T - t ^ 2 ∈ (RealTimeInterval.closedOpen (H.time i.succ) b G.lt).carrier)
    (hmetric : ∀ t ∈ Ioo 0 d, H.stageMetric i.succ (T - t ^ 2) = G.flow.base.metric (T - t ^ 2))
    (p : (H.stage i.succ).Carrier) (q : (H.stage i.castSucc).Carrier) :
    H.regularizedC1Cost i.castSucc i.succ i.castSucc_le_succ T 0 v p q =
      (H.event i).eventRegularizedC1Cost G T d v p q := by
  unfold regularizedC1Cost MetricCutCapEvent.eventRegularizedC1Cost
  rw [H.regularizedC1ActionValues_eq_eventRegularizedC1ActionValues i G hd hdv hclock hT hpast htimePlus hmetric p q]

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

noncomputable section
open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u v

variable (H : ObservedHistory.{u})
  {X : Type v} [TopologicalSpace X] [ChartedSpace ThreeSpace X]

theorem exists_contMDiff_stage_lifts_of_confined_curves
    (first last : Fin (H.eventCount + 1))
    (f : (j : H.StageInterval first last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j))
    (hinj : ∀ j, Function.Injective (f j))
    (hcross : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last), ∀ z : X,
      (H.event i).RegularCrossing
        (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ z)
        (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ z))
    {T u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hupper : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last))
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    (α : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier)
    (hα : ∀ j, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 (α j))
    (hstay : ∀ j, MapsTo (α j)
      (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) (range (f j)))
    (hnode : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last),
      ∃ z : (H.event i).old,
        z.val.val = α ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩
          (Real.sqrt (T - H.time i.succ)) ∧
        (H.event i).oldOutput z = α ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩
          (Real.sqrt (T - H.time i.succ))) :
    ∃ β : H.StageInterval first last → ℝ → X,
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 (β j)) ∧
      (∀ j, EqOn (f j ∘ β j) (α j)
        (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val))) ∧
      (∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last),
        β ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ (Real.sqrt (T - H.time i.succ)) =
          β ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ (Real.sqrt (T - H.time i.succ))) := by
  have hbound (j : H.StageInterval first last) := H.regularizedStage_bounds hu huv hupper hlower j
  have hex (j : H.StageInterval first last) :
      ∃ β : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 β ∧ EqOn (f j ∘ β) (α j)
        (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) := by
    rcases (hbound j).2.1.lt_or_eq with hlt | heq
    · exact DifferentialGeometry.Topology.Manifold.exists_contMDiff_interval_lift_of_injective_localDiffeomorph
        (f j) (hf j) (hinj j) (α j) (hα j) hlt (hstay j)
    · obtain ⟨x, hx⟩ := hstay j ⟨le_rfl, (hbound j).2.1⟩
      refine ⟨fun _ => x, contMDiff_const, ?_⟩
      intro t ht
      have ht' : t = H.regularizedStageStart T u j.val := le_antisymm (ht.2.trans_eq heq.symm) ht.1
      simpa only [Function.comp_apply, ht'] using hx
  choose β hβ hβeq using hex
  refine ⟨β, hβ, hβeq, ?_⟩
  intro i hi hl
  let jo : H.StageInterval first last := ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩
  let jn : H.StageInterval first last := ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩
  have hclocko : H.regularizedStageStart T u jo.val = Real.sqrt (T - H.time i.succ) :=
    H.regularizedStageStart_castSucc_eq_event_clock hupper i hl
  have hclockn : H.regularizedStageEnd T v jn.val = Real.sqrt (T - H.time i.succ) :=
    H.regularizedStageEnd_succ_eq_event_clock hlower i hi
  have heqo := hβeq jo (show Real.sqrt (T - H.time i.succ) ∈
      Icc (H.regularizedStageStart T u jo.val) (H.regularizedStageEnd T v jo.val) by
    rw [← hclocko]
    exact ⟨le_rfl, (hbound jo).2.1⟩)
  have heqn := hβeq jn (show Real.sqrt (T - H.time i.succ) ∈
      Icc (H.regularizedStageStart T u jn.val) (H.regularizedStageEnd T v jn.val) by
    rw [← hclockn]
    exact ⟨(hbound jn).2.1, le_rfl⟩)
  obtain ⟨p, hp, hpout⟩ := hnode i hi hl
  obtain ⟨q, _, hq, hqout⟩ := hcross i hi hl (β jn (Real.sqrt (T - H.time i.succ)))
  have hpq : p = q := (H.event i).oldOutput_injective (hpout.trans (heqn.symm.trans hqout.symm))
  apply hinj jo
  exact hq.symm.trans ((congrArg (fun z : (H.event i).old => z.val.val) hpq).symm.trans
    (hp.trans heqo.symm))

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

noncomputable section
open Set Filter Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff BigOperators Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u

variable (H : ObservedHistory.{u})

theorem stageRegularizedAction_congr
    (j : Fin (H.eventCount + 1)) (T a b : ℝ)
    (α β : ℝ → (H.stage j).Carrier) (heq : EqOn α β (uIoo a b)) :
    H.stageRegularizedAction j T α a b = H.stageRegularizedAction j T β a b := by
  apply intervalIntegral.integral_congr_uIoo
  intro t ht
  have hev : α =ᶠ[𝓝 t] β := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    exact heq hr
  have hval : α t = β t := hev.self_of_nhds
  have hmf := Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := ThreeModel) hev
  have hvel : lVelocity (I := ThreeModel) α t = lVelocity (I := ThreeModel) β t := by
    with_unfolding_all exact congrArg (fun L => L (1 : ℝ)) hmf
  unfold stageRegularizedLagrangian
  rw [hval, hvel]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
  [IsManifold ThreeModel ∞ X] [T2Space X]

theorem sum_stageRegularizedAction_eq_of_localPullMetric
    (first last : Fin (H.eventCount + 1))
    (f : (j : H.StageInterval first last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j))
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D)
    (T u v : ℝ)
    (α : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier)
    (β : H.StageInterval first last → ℝ → X)
    (hβ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 (β j))
    (heq : ∀ j, EqOn (f j ∘ β j) (α j)
      (uIoo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)))
    (hmetric : ∀ j : H.StageInterval first last,
      ∀ t ∈ uIoo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      S.base.metric (T - t ^ 2) = localPullMetric (H.stageMetric j.val (T - t ^ 2)) (f j) (hf j)) :
    (∑ j : H.StageInterval first last, H.stageRegularizedAction j.val T (α j)
      (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) =
      ∑ j : H.StageInterval first last, lRegularizedAction S T (β j)
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val) := by
  apply Finset.sum_congr rfl
  intro j _
  exact (H.stageRegularizedAction_congr j.val T _ _ (f j ∘ β j) (α j) (heq j)).symm.trans
    (H.stageRegularizedAction_comp_eq_of_localPullMetric j.val S (f j) (hf j) T _ _ (β j)
      (hβ j) (hmetric j))

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

noncomputable section
open Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u
variable (H : ObservedHistory.{u})
  {X : Type*} [UniformSpace X] [ChartedSpace ThreeSpace X] [IsManifold ThreeModel ∞ X]
  {D : RealTimeInterval}

theorem exists_lRegularizedAction_lt_sum_stage_on_carrier
    (S : SolutionOn (I := ThreeModel) (M := X) D)
    (hMet : MetricFamilySmoothOn (I := ThreeModel) (M := X) D S.family.metric)
    (hSc : ScalarSTContOn (I := ThreeModel) (M := X) S)
    (T : ℝ) (v : ℝ) (last : Fin (H.eventCount + 1)) :
    ∀ (first : Fin (H.eventCount + 1)) (hle : first ≤ last) (u : ℝ), 0 ≤ u → u ≤ v →
      T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last) → T - v ^ 2 ∈ H.stageDomain first →
      (∀ r ∈ Icc u v, T - r ^ 2 ∈ D.carrier) →
      ∀ β : H.StageInterval first last → ℝ → X,
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 (β j)) →
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
        β ⟨i.castSucc, hf, i.castSucc_lt_succ.le.trans hl⟩ (Real.sqrt (T - H.time i.succ)) =
        β ⟨i.succ, hf.trans i.castSucc_lt_succ.le, hl⟩ (Real.sqrt (T - H.time i.succ))) →
      ∀ ε : ℝ, 0 < ε →
      ∃ γ : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 γ ∧
        γ u = β ⟨last, hle, le_rfl⟩ u ∧ γ v = β ⟨first, le_rfl, hle⟩ v ∧
        lRegularizedAction S T γ u v <
          (∑ j : H.StageInterval first last, lRegularizedAction S T (β j)
            (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) + ε := by
  induction last using Fin.induction with
  | zero =>
    intro first hle u hu huv hupper hlower hback β hβ hnode ε hε
    have hf : first = 0 := le_antisymm hle (Fin.zero_le _)
    subst first
    let j : H.StageInterval 0 0 := ⟨0, le_rfl, le_rfl⟩
    refine ⟨β j, hβ j, rfl, rfl, ?_⟩
    rw [sum_stageInterval_self H 0,
      H.regularizedStageStart_eq_of_mem_Icc hu hupper,
      H.regularizedStageEnd_eq_of_mem_stageDomain (hu.trans huv) hlower]
    exact lt_add_of_pos_right _ hε
  | succ i ih =>
    intro first hle u hu huv hupper hlower hback β hβ hnode ε hε
    by_cases hf : first = i.succ
    · subst first
      let j : H.StageInterval i.succ i.succ := ⟨i.succ, le_rfl, le_rfl⟩
      refine ⟨β j, hβ j, rfl, rfl, ?_⟩
      rw [sum_stageInterval_self H i.succ,
        H.regularizedStageStart_eq_of_mem_Icc hu hupper,
        H.regularizedStageEnd_eq_of_mem_stageDomain (hu.trans huv) hlower]
      exact lt_add_of_pos_right _ hε
    have hfi : first ≤ i.castSucc := by
      have ha : first.val ≤ i.val + 1 := hle
      have hb : first.val ≠ i.val + 1 := fun h => hf (Fin.ext h)
      change first.val ≤ i.val
      omega
    let w := Real.sqrt (T - H.time i.succ)
    have hw := H.event_clock_bounds hu huv hupper hlower i hfi le_rfl
    have huOld : T - w ^ 2 ∈ Icc (H.time i.castSucc) (H.stageEndTime i.castSucc) := by
      rw [hw.2.2, H.stageEndTime_castSucc]
      exact ⟨(H.time_strictMono i.castSucc_lt_succ).le, le_rfl⟩
    let lo : H.StageInterval first i.castSucc → H.StageInterval first i.succ :=
      fun j => ⟨j.val, j.property.1, j.property.2.trans i.castSucc_lt_succ.le⟩
    let βold := fun j : H.StageInterval first i.castSucc => β (lo j)
    have hnodeOld (k : Fin H.eventCount) (hkf : first ≤ k.castSucc) (hki : k.succ ≤ i.castSucc) :
        βold ⟨k.castSucc, hkf, k.castSucc_lt_succ.le.trans hki⟩ (Real.sqrt (T - H.time k.succ)) =
        βold ⟨k.succ, hkf.trans k.castSucc_lt_succ.le, hki⟩ (Real.sqrt (T - H.time k.succ)) :=
      hnode k hkf (hki.trans i.castSucc_lt_succ.le)
    obtain ⟨η, hη, hηstart, hηend, hηact⟩ := ih first hfi w (hu.trans hw.1) hw.2.1 huOld hlower
      (fun r hr => hback r ⟨hw.1.trans hr.1, hr.2⟩) βold (fun j => hβ (lo j)) hnodeOld
      (ε / 2) (half_pos hε)
    let jlast : H.StageInterval first i.succ := ⟨i.succ, hle, le_rfl⟩
    have hmatch : β jlast w = η w := (hnode i hfi le_rfl).symm.trans hηstart.symm
    obtain ⟨γ, hγ, hγstart, hγend, hγact⟩ :=
      exists_lRegularizedAction_join_lt_on_carrier_of_contMDiff S hMet hSc T u w v hw.1 hw.2.1
        (β jlast) η (hβ jlast) hη hmatch hback (half_pos hε)
    refine ⟨γ, hγ, hγstart, hγend.trans hηend, ?_⟩
    have hstartOld (j : H.StageInterval first i.castSucc) :
        H.regularizedStageStart T w j.val = H.regularizedStageStart T u j.val :=
      H.regularizedStageStart_eq_at_event_clock hupper i le_rfl j.val j.property.2
    have hsum : (∑ j : H.StageInterval first i.succ, lRegularizedAction S T (β j)
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) =
        (∑ j : H.StageInterval first i.castSucc, lRegularizedAction S T (βold j)
          (H.regularizedStageStart T w j.val) (H.regularizedStageEnd T v j.val)) +
          lRegularizedAction S T (β jlast) u w := by
      rw [H.sum_stageInterval_split i hle i.castSucc_lt_succ.le]
      apply congrArg₂ (· + ·)
      · apply Finset.sum_congr rfl
        intro j _
        rw [hstartOld j]
      · rw [sum_stageInterval_self H i.succ,
          H.regularizedStageStart_eq_of_mem_Icc hu hupper,
          H.regularizedStageEnd_succ_eq_event_clock hlower i hfi]
    rw [hsum]
    linarith

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

noncomputable section
open Set Manifold MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u
variable (H : ObservedHistory.{u})
  {X : Type*} [TopologicalSpace X]
  [ChartedSpace ThreeSpace X] [IsManifold ThreeModel ∞ X] [T2Space X]

theorem exists_lRegularizedAction_lt_of_confined_history_curves
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (f : (j : H.StageInterval first last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j))
    (hinj : ∀ j, Function.Injective (f j))
    (hcross : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last), ∀ z : X,
      (H.event i).RegularCrossing
        (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ z)
        (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ z))
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D) (hS : IsSolutionOn S)
    (T : ℝ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hupper : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last))
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    (htime : ∀ t ∈ Icc u v, T - t ^ 2 ∈ D.carrier)
    (hmetric : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      S.base.metric (T - t ^ 2) = localPullMetric (H.stageMetric j.val (T - t ^ 2)) (f j) (hf j))
    (α : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier)
    (hα : ∀ j, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 (α j))
    (hstay : ∀ j, MapsTo (α j)
      (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) (range (f j)))
    (hnode : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last),
      ∃ z : (H.event i).old,
        z.val.val = α ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ (Real.sqrt (T - H.time i.succ)) ∧
        (H.event i).oldOutput z = α ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ (Real.sqrt (T - H.time i.succ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 γ ∧
      f ⟨last, hle, le_rfl⟩ (γ u) = α ⟨last, hle, le_rfl⟩ u ∧
      f ⟨first, le_rfl, hle⟩ (γ v) = α ⟨first, le_rfl, hle⟩ v ∧
      lRegularizedAction S T γ u v <
        (∑ j : H.StageInterval first last, H.stageRegularizedAction j.val T (α j)
          (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) + ε := by
  let j : H.StageInterval first last := ⟨first, le_rfl, hle⟩
  let : SecondCountableTopology (H.stage j.val).Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact ThreeSpace (H.stage j.val).Carrier
  have hemb : _root_.Topology.IsOpenEmbedding (f j) :=
    .of_continuous_injective_isOpenMap (hf j).contMDiff.continuous (hinj j) (hf j).isOpenMap
  let : SecondCountableTopology X := hemb.toIsEmbedding.secondCountableTopology
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ThreeSpace X
  let : SigmaCompactSpace X := inferInstance
  let : TopologicalSpace.MetrizableSpace X := Manifold.metrizableSpace ThreeModel X
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨β, hβ, heq, hmatch⟩ := H.exists_contMDiff_stage_lifts_of_confined_curves
    first last f hf hinj hcross hu huv hupper hlower α hα hstay hnode
  have hbound (j : H.StageInterval first last) := H.regularizedStage_bounds hu huv hupper hlower j
  have hsum := (H.sum_stageRegularizedAction_eq_of_localPullMetric first last f hf S T u v
    α β hβ (fun j t ht => heq j (by
      rw [uIoo_of_le (hbound j).2.1] at ht
      exact Ioo_subset_Icc_self ht))
    (fun j t ht => hmetric j t (by rwa [uIoo_of_le (hbound j).2.1] at ht))).symm
  obtain ⟨γ, hγ, hzero, hend, hact⟩ := H.exists_lRegularizedAction_lt_sum_stage_on_carrier
    S hS.smoothMetric ⟨hS.scalarCont⟩ T v last first hle u hu huv hupper hlower htime β hβ
    (fun i hi hl => (hmatch i hi hl).symm) ε hε
  refine ⟨γ, hγ, ?_, ?_, ?_⟩
  · rw [hzero]
    apply heq ⟨last, hle, le_rfl⟩
    rw [H.regularizedStageStart_eq_of_mem_Icc hu hupper]
    exact ⟨le_rfl, (hbound ⟨last, hle, le_rfl⟩).1.trans (hbound ⟨last, hle, le_rfl⟩).2.1⟩
  · rw [hend]
    apply heq ⟨first, le_rfl, hle⟩
    rw [H.regularizedStageEnd_eq_of_mem_stageDomain (hu.trans huv) hlower]
    exact ⟨(hbound ⟨first, le_rfl, hle⟩).2.1.trans (hbound ⟨first, le_rfl, hle⟩).2.2, le_rfl⟩
  · simpa only [hsum] using hact

open DifferentialGeometry.Tensor0SBundle in
theorem sum_stageRegularizedAction_ge_of_confined_curves_of_curvature_bound
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (f : (j : H.StageInterval first last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j))
    (hinj : ∀ j, Function.Injective (f j))
    (hcross : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last), ∀ x : X,
      (H.event i).RegularCrossing
        (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ x)
        (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ x))
    (T w C r : ℝ) (hw : 0 < w) (hr : 0 ≤ r)
    (S : SolutionOn (I := ThreeModel) (M := X)
      (RealTimeInterval.closed (T - w ^ 2) T (sub_le_self _ (sq_nonneg w))))
    (hS : IsSolutionOn S)
    (hupper : T ∈ Icc (H.time last) (H.stageEndTime last))
    (hlower : T - w ^ 2 ∈ H.stageDomain first)
    (hmetric : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T w j.val),
        S.base.metric (T - t ^ 2) = localPullMetric (H.stageMetric j.val (T - t ^ 2)) (f j) (hf j))
    (hRm : ∀ t ∈ Icc (T - w ^ 2) T, ∀ x : X,
      normSq0S (S.base.metric t) x 4 (S.base.rm04 t x) ≤ C)
    (alpha : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier)
    (halpha : ∀ j, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 (alpha j))
    (hstay : ∀ j, MapsTo (alpha j)
      (Icc (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T w j.val)) (range (f j)))
    (hnode : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last),
      ∃ z : (H.event i).old,
        z.val.val = alpha ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩
          (Real.sqrt (T - H.time i.succ)) ∧
        (H.event i).oldOutput z = alpha ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩
          (Real.sqrt (T - H.time i.succ)))
    (xRecent xPast : X)
    (hrecent : alpha ⟨last, hle, le_rfl⟩ 0 = f ⟨last, hle, le_rfl⟩ xRecent)
    (hpast : alpha ⟨first, le_rfl, hle⟩ w = f ⟨first, le_rfl, hle⟩ xPast)
    (hseparation : ENNReal.ofReal r ≤ riemannianEDistOf (S.base.metric T) xRecent xPast) :
    Real.exp (-(18 * Real.sqrt C * w ^ 2)) * r ^ 2 / (2 * w) -
      18 * Real.sqrt C * w ^ 3 ≤
        ∑ j : H.StageInterval first last, H.stageRegularizedAction j.val T (alpha j)
          (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T w j.val) := by
  have htime : ∀ s ∈ Icc 0 w, T - s ^ 2 ∈ Icc (T - w ^ 2) T := by
    intro s hs
    have hs2 := (sq_le_sq₀ hs.1 hw.le).mpr hs.2
    exact ⟨sub_le_sub_left hs2 T, sub_le_self _ (sq_nonneg s)⟩
  by_contra hnot
  have hepsilon := sub_pos.mpr (lt_of_not_ge hnot)
  obtain ⟨gamma, hgamma, hzero, hend, haction⟩ :=
    H.exists_lRegularizedAction_lt_of_confined_history_curves first last hle f hf hinj hcross
      S hS T le_rfl hw.le (by simpa only [zero_pow (by decide : 2 ≠ 0), sub_zero] using hupper)
      hlower htime hmetric alpha halpha hstay hnode hepsilon
  have hzero' : gamma 0 = xRecent := hinj ⟨last, hle, le_rfl⟩ (hzero.trans hrecent)
  have hend' : gamma w = xPast := hinj ⟨first, le_rfl, hle⟩ (hend.trans hpast)
  have hbound := lRegularizedAction_ge_of_endpoint_separation S hS T gamma
    (a := 0) (b := w) le_rfl hw (Real.exp_pos (-(18 * Real.sqrt C * w ^ 2))).le
    (show 0 ≤ 9 * Real.sqrt C by positivity) hr (S.base.metric T) hgamma htime ?_ ?_
    (by simpa only [hzero', hend'] using hseparation)
  · simp only [sub_zero] at hbound
    nlinarith
  · intro s hs
    have hh := (metric_inner_exp_bounds_of_curvature_bound S hS (a := T - w ^ 2) (b := T)
      Subset.rfl Subset.rfl (gamma s) (fun t ht => hRm t ht (gamma s))
      (htime s hs) (show T ∈ Icc (T - w ^ 2) T from ⟨sub_le_self _ (sq_nonneg w), le_rfl⟩)
      (lVelocity gamma s)).1
    have habs : |T - s ^ 2 - T| = s ^ 2 := by
      rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg s)]
    rw [habs] at hh
    have hh' : Real.exp (-(18 * Real.sqrt C * s ^ 2)) *
        (S.base.metric T).inner (gamma s) (lVelocity gamma s) (lVelocity gamma s) ≤
          (S.base.metric (T - s ^ 2)).inner (gamma s) (lVelocity gamma s) (lVelocity gamma s) := by
      simpa [ThreeSpace, show (2 : ℝ) * 3 ^ 2 = 18 by norm_num] using hh
    apply le_trans ?_ hh'
    apply mul_le_mul_of_nonneg_right ?_ (metric_inner_self_nonneg _ _ _)
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hs.1 hw.le).mpr hs.2)
      (by positivity : 0 ≤ 18 * Real.sqrt C))
  · intro s hs
    have hb := scalar_abs_le_rm (S.base.metric (T - s ^ 2)) (gamma s)
    have hd : Module.finrank ℝ (TangentSpace ThreeModel (gamma s)) = 3 := by
      change Module.finrank ℝ ThreeSpace = 3
      simp [ThreeSpace]
    have hb' : |S.scalar (T - s ^ 2) (gamma s)| ≤ 9 * Real.sqrt C := by
      rw [hd] at hb
      norm_num only [Nat.cast_ofNat, pow_succ, pow_zero, mul_one] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (hRm _ (htime s hs) (gamma s))) (by norm_num))
    exact neg_le_of_abs_le hb'

theorem action_le_of_minimal_and_confined_history_curves
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (f : (j : H.StageInterval first last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j))
    (hinj : ∀ j, Function.Injective (f j))
    (hcross : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last), ∀ z : X,
      (H.event i).RegularCrossing
        (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ z)
        (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ z))
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D) (hS : IsSolutionOn S)
    (T : ℝ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hupper : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last))
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    (htime : ∀ t ∈ Icc u v, T - t ^ 2 ∈ D.carrier)
    (hmetric : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      S.base.metric (T - t ^ 2) = localPullMetric (H.stageMetric j.val (T - t ^ 2)) (f j) (hf j))
    (α : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier)
    (hα : ∀ j, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 (α j))
    (hstay : ∀ j, MapsTo (α j)
      (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) (range (f j)))
    (hnode : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last),
      ∃ z : (H.event i).old,
        z.val.val = α ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ (Real.sqrt (T - H.time i.succ)) ∧
        (H.event i).oldOutput z = α ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ (Real.sqrt (T - H.time i.succ)))
    (η : ℝ → X)
    (hmin : ∀ γ : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 γ → γ u = η u → γ v = η v →
      lRegularizedAction S T η u v ≤ lRegularizedAction S T γ u v)
    (hstart : α ⟨last, hle, le_rfl⟩ u = f ⟨last, hle, le_rfl⟩ (η u))
    (hend : α ⟨first, le_rfl, hle⟩ v = f ⟨first, le_rfl, hle⟩ (η v)) :
    lRegularizedAction S T η u v ≤
      ∑ j : H.StageInterval first last, H.stageRegularizedAction j.val T (α j)
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨γ, hγ, hγzero, hγend, hact⟩ := H.exists_lRegularizedAction_lt_of_confined_history_curves
    first last hle f hf hinj hcross S hS T hu huv hupper hlower htime hmetric α hα hstay hnode hε
  have hzero := hinj ⟨last, hle, le_rfl⟩ (hγzero.trans hstart)
  have hlast := hinj ⟨first, le_rfl, hle⟩ (hγend.trans hend)
  exact (hmin γ hγ hzero hlast).trans hact.le

theorem regularizedC1Cost_eq_of_minimal_of_lower_action_confined
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (f : (j : H.StageInterval first last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j))
    (hinj : ∀ j, Function.Injective (f j))
    (hcross : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last), ∀ z : X,
      (H.event i).RegularCrossing
        (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ z)
        (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ z))
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D) (hS : IsSolutionOn S)
    (T : ℝ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hupper : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last))
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    (htime : ∀ t ∈ Icc u v, T - t ^ 2 ∈ D.carrier)
    (hmetric : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      S.base.metric (T - t ^ 2) = localPullMetric (H.stageMetric j.val (T - t ^ 2)) (f j) (hf j))
    (η : ℝ → X) (hη : ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 η)
    (hmin : ∀ γ : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 γ → γ u = η u → γ v = η v →
      lRegularizedAction S T η u v ≤ lRegularizedAction S T γ u v)
    (hconf : ∀ α : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier,
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 (α j)) →
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val T (α j)) volume
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) →
      α ⟨last, hle, le_rfl⟩ u = f ⟨last, hle, le_rfl⟩ (η u) →
      α ⟨first, le_rfl, hle⟩ v = f ⟨first, le_rfl, hle⟩ (η v) →
      (∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last),
        ∃ z : (H.event i).old,
          z.val.val = α ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ (Real.sqrt (T - H.time i.succ)) ∧
          (H.event i).oldOutput z = α ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ (Real.sqrt (T - H.time i.succ))) →
      (∑ j : H.StageInterval first last, H.stageRegularizedAction j.val T (α j)
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) < lRegularizedAction S T η u v →
      ∀ j, MapsTo (α j) (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) (range (f j))) :
    H.regularizedC1Cost first last hle T u v (f ⟨last, hle, le_rfl⟩ (η u))
        (f ⟨first, le_rfl, hle⟩ (η v)) = (lRegularizedAction S T η u v : WithTop ℝ) := by
  apply H.regularizedC1Cost_eq_of_minimum first last hle T u v _ _ _
  · exact H.action_mem_regularizedC1ActionValues_of_common_curve first last hle f hf hcross
      S hS T hu huv hupper hlower htime hmetric η hη
  · rintro A ⟨_, _, _, _, α, hα, hint, hstart, hend, hnode, rfl⟩
    by_contra hnot
    have hlow := lt_of_not_ge hnot
    exact (not_lt_of_ge (H.action_le_of_minimal_and_confined_history_curves first last hle
      f hf hinj hcross S hS T hu huv hupper hlower htime hmetric α hα
      (hconf α hα hint hstart hend hnode hlow) hnode η hmin hstart hend)) hlow

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

noncomputable section
open Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u
variable (H : ObservedHistory.{u})

private theorem stage_action_subinterval_le
    (H : ObservedHistory.{u}) (j : Fin (H.eventCount + 1)) (T : ℝ)
    (α : ℝ → (H.stage j).Carrier) {u a b v B : ℝ}
    (hua : u ≤ a) (hab : a ≤ b) (hbv : b ≤ v)
    (hint : IntervalIntegrable (H.stageRegularizedLagrangian j T α) volume u v)
    (hscalar : ∀ t ∈ Ioo u v, -B ≤ metricScalarAt (H.stageMetric j (T - t ^ 2)) (α t)) :
    H.stageRegularizedAction j T α a b + (2 * B / 3) * (b ^ 3 - a ^ 3) ≤
      H.stageRegularizedAction j T α u v + (2 * B / 3) * (v ^ 3 - u ^ 3) := by
  have huv : u ≤ v := hua.trans (hab.trans hbv)
  have hint' {c d : ℝ} (huc : u ≤ c) (hcd : c ≤ d) (hdv : d ≤ v) :
      IntervalIntegrable (H.stageRegularizedLagrangian j T α) volume c d :=
    hint.mono_set (by
      simpa only [uIcc_of_le hcd, uIcc_of_le huv] using Icc_subset_Icc huc hdv)
  have hhead := H.stageRegularizedAction_ge_of_scalar_lower_bound j T α hua
    (fun t ht => hscalar t ⟨ht.1, ht.2.trans_le (hab.trans hbv)⟩)
    (hint' le_rfl hua (hab.trans hbv))
  have htail := H.stageRegularizedAction_ge_of_scalar_lower_bound j T α hbv
    (fun t ht => hscalar t ⟨hua.trans_lt (hab.trans_lt ht.1), ht.2⟩)
    (hint' (hua.trans hab) hbv le_rfl)
  have hadd : H.stageRegularizedAction j T α u a + H.stageRegularizedAction j T α a b +
      H.stageRegularizedAction j T α b v = H.stageRegularizedAction j T α u v := by
    unfold stageRegularizedAction
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hint' le_rfl hua (hab.trans hbv)) (hint' hua hab hbv),
      intervalIntegral.integral_add_adjacent_intervals
      (hint' le_rfl (hua.trans hab) hbv) (hint' (hua.trans hab) hbv le_rfl)]
  linarith

theorem sum_stageRegularizedAction_subinterval_le_of_scalar_lower_bound
    (H : ObservedHistory.{u})
    {first first' last' last : Fin (H.eventCount + 1)}
    (hfirst : first ≤ first') (hmid : first' ≤ last') (hlast : last' ≤ last)
    {T u a b v B : ℝ} (hu : 0 ≤ u) (hua : u ≤ a) (hab : a ≤ b) (hbv : b ≤ v)
    (hupper : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last))
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    (hupper' : T - a ^ 2 ∈ Icc (H.time last') (H.stageEndTime last'))
    (hlower' : T - b ^ 2 ∈ H.stageDomain first')
    (α : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier)
    (hint : ∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val T (α j)) volume
      (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val))
    (hscalar : ∀ j, ∀ t ∈ Ioo
      (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) (α j t)) :
    (∑ j : H.StageInterval first' last', H.stageRegularizedAction j.val T
      (α ⟨j.val, hfirst.trans j.property.1, j.property.2.trans hlast⟩)
      (H.regularizedStageStart T a j.val) (H.regularizedStageEnd T b j.val)) ≤
      (∑ j : H.StageInterval first last, H.stageRegularizedAction j.val T (α j)
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) +
      (2 * B / 3) * ((v ^ 3 - u ^ 3) - (b ^ 3 - a ^ 3)) := by
  classical
  have hle : first ≤ last := hfirst.trans (hmid.trans hlast)
  have huv : u ≤ v := hua.trans (hab.trans hbv)
  let incl : H.StageInterval first' last' → H.StageInterval first last :=
    fun j => ⟨j.val, hfirst.trans j.property.1, j.property.2.trans hlast⟩
  have hinj : Function.Injective incl := by
    intro j k heq
    exact Subtype.ext (congrArg (fun p : H.StageInterval first last => p.val) heq)
  let outer (j : H.StageInterval first last) :=
    H.stageRegularizedAction j.val T (α j)
      (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val) +
    (2 * B / 3) * ((H.regularizedStageEnd T v j.val) ^ 3 -
      (H.regularizedStageStart T u j.val) ^ 3)
  let inner (j : H.StageInterval first' last') :=
    H.stageRegularizedAction j.val T (α (incl j))
      (H.regularizedStageStart T a j.val) (H.regularizedStageEnd T b j.val) +
    (2 * B / 3) * ((H.regularizedStageEnd T b j.val) ^ 3 -
      (H.regularizedStageStart T a j.val) ^ 3)
  have hnonneg (j : H.StageInterval first last) : 0 ≤ outer j := by
    have hh := H.stageRegularizedAction_ge_of_scalar_lower_bound j.val T (α j)
      (H.regularizedStage_bounds hu huv hupper hlower j).2.1 (hscalar j) (hint j)
    dsimp only [outer]
    linarith
  have hpoint (j : H.StageInterval first' last') : inner j ≤ outer (incl j) := by
    have hleft : H.regularizedStageStart T u j.val ≤ H.regularizedStageStart T a j.val := by
      exact Real.sqrt_le_sqrt (sub_le_sub_left
        (min_le_min_right _ (sub_le_sub_left (pow_le_pow_left₀ hu hua 2) _)) _)
    have hright : H.regularizedStageEnd T b j.val ≤ H.regularizedStageEnd T v j.val := by
      exact Real.sqrt_le_sqrt (sub_le_sub_left
        (max_le_max_right _ (sub_le_sub_left (pow_le_pow_left₀ (hu.trans (hua.trans hab)) hbv 2) _)) _)
    exact stage_action_subinterval_le H j.val T (α (incl j)) hleft
      (H.regularizedStage_bounds (hu.trans hua) hab hupper' hlower' j).2.1 hright
      (hint (incl j)) (hscalar (incl j))
  have hsum : (∑ j, inner j) ≤ ∑ j, outer j := by
    calc
      (∑ j, inner j) ≤ ∑ j, outer (incl j) := Finset.sum_le_sum (fun j _ => hpoint j)
      _ = ∑ j ∈ Finset.univ.image incl, outer j :=
        (Finset.sum_image (fun j _ k _ heq => hinj heq)).symm
      _ ≤ ∑ j, outer j := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun j _ _ => hnonneg j)
  dsimp only [inner, outer] at hsum
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    H.sum_regularizedStage_sub (fun t : ℝ => t ^ 3) hmid (hu.trans hua) hab hupper' hlower',
    Finset.sum_add_distrib, ← Finset.mul_sum,
    H.sum_regularizedStage_sub (fun t : ℝ => t ^ 3) hle hu huv hupper hlower] at hsum
  dsimp only [incl] at hsum
  linarith

theorem stageRegularizedAction_le_of_sum_le
    {first last : Fin (H.eventCount + 1)} {T u v B A : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v)
    (hupper : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last))
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    (α : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier)
    (hint : ∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val T (α j)) volume
      (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val))
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) (α j t))
    (hsum : (∑ j : H.StageInterval first last, H.stageRegularizedAction j.val T (α j)
      (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) ≤ A)
    (j : H.StageInterval first last) :
    H.stageRegularizedAction j.val T (α j)
      (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val) ≤
      A + (2 * B / 3) * ((v ^ 3 - u ^ 3) -
        ((H.regularizedStageEnd T v j.val) ^ 3 - (H.regularizedStageStart T u j.val) ^ 3)) := by
  classical
  have hle : first ≤ last := j.property.1.trans j.property.2
  let action (k : H.StageInterval first last) := H.stageRegularizedAction k.val T (α k)
    (H.regularizedStageStart T u k.val) (H.regularizedStageEnd T v k.val)
  let weight (k : H.StageInterval first last) :=
    (H.regularizedStageEnd T v k.val) ^ 3 - (H.regularizedStageStart T u k.val) ^ 3
  have hnonneg (k : H.StageInterval first last) : 0 ≤ action k + (2 * B / 3) * weight k := by
    have hh := H.stageRegularizedAction_ge_of_scalar_lower_bound k.val T (α k)
      (H.regularizedStage_bounds hu huv hupper hlower k).2.1 (hscalar k) (hint k)
    dsimp only [action, weight]
    linarith
  have hsingle : action j + (2 * B / 3) * weight j ≤
      ∑ k : H.StageInterval first last, (action k + (2 * B / 3) * weight k) :=
    Finset.single_le_sum (fun k _ => hnonneg k) (Finset.mem_univ j)
  have hweight : (∑ k : H.StageInterval first last, weight k) = v ^ 3 - u ^ 3 :=
    H.sum_regularizedStage_sub (fun r : ℝ => r ^ 3) hle hu huv hupper hlower
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hweight] at hsingle
  change (∑ k : H.StageInterval first last, action k) ≤ A at hsum
  change action j ≤ A + (2 * B / 3) * ((v ^ 3 - u ^ 3) - weight j)
  linarith

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

section

open Set

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u v

namespace ObservedHistory

variable (H : ObservedHistory.{u})

theorem exists_first_nonconfined_stage {X : Type v}
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (f : (j : H.StageInterval first last) → X → (H.stage j.val).Carrier) (K : Set X)
    (hcross : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last),
      ∀ x ∈ K, (H.event i).RegularCrossing
        (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ x)
        (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ x))
    {T u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hupper : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last))
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    (α : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier)
    (hstart : α ⟨first, le_rfl, hle⟩ v ∈ f ⟨first, le_rfl, hle⟩ '' K)
    (hnode : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last),
      ∃ z : (H.event i).old,
        z.val.val = α ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩
          (Real.sqrt (T - H.time i.succ)) ∧
        (H.event i).oldOutput z = α ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩
          (Real.sqrt (T - H.time i.succ)))
    (hexit : ∃ j, ¬ MapsTo (α j)
      (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) (f j '' K)) :
    ∃ j : H.StageInterval first last,
      α j (H.regularizedStageEnd T v j.val) ∈ f j '' K ∧
      (∃ t ∈ Ico (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
        α j t ∉ f j '' K) ∧
      ∀ k : H.StageInterval first last, k.val < j.val → MapsTo (α k)
        (Icc (H.regularizedStageStart T u k.val) (H.regularizedStageEnd T v k.val)) (f k '' K) := by
  classical
  let bad : Finset (H.StageInterval first last) := Finset.univ.filter fun j =>
    ¬ MapsTo (α j)
      (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) (f j '' K)
  have hbad : bad.Nonempty := by
    obtain ⟨j, hj⟩ := hexit
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  obtain ⟨j, hj, hmin⟩ := bad.exists_min_image (fun j => j.val) hbad
  have holder : ∀ k : H.StageInterval first last, k.val < j.val → MapsTo (α k)
      (Icc (H.regularizedStageStart T u k.val) (H.regularizedStageEnd T v k.val)) (f k '' K) := by
    intro k hkj
    by_contra hk
    exact (not_le_of_gt hkj) (hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩))
  have hend : α j (H.regularizedStageEnd T v j.val) ∈ f j '' K := by
    by_cases hjfirst : j.val = first
    · have hj' : j = ⟨first, le_rfl, hle⟩ := Subtype.ext hjfirst
      subst j
      simpa only [H.regularizedStageEnd_eq_of_mem_stageDomain (hu.trans huv) hlower] using hstart
    · have hfj : first < j.val := lt_of_le_of_ne j.property.1 (Ne.symm hjfirst)
      let i : Fin H.eventCount := ⟨j.val.val - 1, by have := j.val.isLt; omega⟩
      have hisucc : i.succ = j.val := by apply Fin.ext; change j.val.val - 1 + 1 = j.val.val; omega
      have hi : first ≤ i.castSucc := by change first.val ≤ j.val.val - 1; exact Nat.le_sub_one_of_lt hfj
      have hl : i.succ ≤ last := hisucc.symm ▸ j.property.2
      let jo : H.StageInterval first last := ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩
      let jn : H.StageInterval first last := ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩
      have hjn : jn = j := Subtype.ext hisucc
      have hjo : jo.val < j.val := by simpa only [jo, ← hisucc] using i.castSucc_lt_succ
      have hclocko : H.regularizedStageStart T u jo.val = Real.sqrt (T - H.time i.succ) :=
        H.regularizedStageStart_castSucc_eq_event_clock hupper i hl
      have hclockn : H.regularizedStageEnd T v jn.val = Real.sqrt (T - H.time i.succ) :=
        H.regularizedStageEnd_succ_eq_event_clock hlower i hi
      have hoend : α jo (Real.sqrt (T - H.time i.succ)) ∈ f jo '' K := by
        apply holder jo hjo
        rw [← hclocko]
        exact ⟨le_rfl, (H.regularizedStage_bounds hu huv hupper hlower jo).2.1⟩
      have hmem := ((H.event i).mem_image_iff_of_admissible_node (f jo) (f jn) K
        (hcross i hi hl) (hnode i hi hl)).mpr hoend
      change α jn (Real.sqrt (T - H.time i.succ)) ∈ f jn '' K at hmem
      rw [← hclockn] at hmem
      exact hjn ▸ hmem
  refine ⟨j, hend, ?_, holder⟩
  have hjbad := (Finset.mem_filter.mp hj).2
  simp only [MapsTo, not_forall] at hjbad
  obtain ⟨t, ht, hout⟩ := hjbad
  refine ⟨t, ⟨ht.1, ?_⟩, hout⟩
  exact lt_of_le_of_ne ht.2 (by intro heq; exact hout (heq.symm ▸ hend))

theorem exists_first_nonconfined_stage_frontier
    (H : ObservedHistory.{u}) {X : Type v} [TopologicalSpace X]
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (f : (j : H.StageInterval first last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, _root_.Topology.IsOpenEmbedding (f j)) (K : Set X) (hK : IsCompact K)
    (hcross : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last),
      ∀ x ∈ K, (H.event i).RegularCrossing
        (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ x)
        (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ x))
    {T u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hupper : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last))
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    (α : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier)
    (hα : ∀ j, ContinuousOn (α j)
      (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)))
    (hstart : α ⟨first, le_rfl, hle⟩ v ∈ interior (f ⟨first, le_rfl, hle⟩ '' K))
    (hnode : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last),
      ∃ z : (H.event i).old,
        z.val.val = α ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩
          (Real.sqrt (T - H.time i.succ)) ∧
        (H.event i).oldOutput z = α ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩
          (Real.sqrt (T - H.time i.succ)))
    (hexit : ∃ j, ¬ MapsTo (α j)
      (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) (f j '' K)) :
    ∃ (j : H.StageInterval first last) (t : ℝ),
      (∀ k : H.StageInterval first last, k.val < j.val → MapsTo (α k)
        (Icc (H.regularizedStageStart T u k.val) (H.regularizedStageEnd T v k.val)) (f k '' K)) ∧
      ¬ MapsTo (α j)
        (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) (f j '' K) ∧
      t ∈ Ioc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val) ∧
      MapsTo (α j) (Icc t (H.regularizedStageEnd T v j.val)) (f j '' K) ∧
      (∃ x ∈ frontier K, f j x = α j t) ∧
      T - t ^ 2 ∈ H.stageDomain j.val ∧
      (t = H.regularizedStageEnd T v j.val →
        ∃ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last),
          i.succ = j.val ∧ t = Real.sqrt (T - H.time i.succ) ∧
          T - t ^ 2 = H.time i.succ ∧
          ∃ z : (H.event i).old,
            z.val.val = α ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ t ∧
            (H.event i).oldOutput z =
              α ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ t) := by
  obtain ⟨j, hend, ⟨c, hc, hcOut⟩, hpast⟩ :=
    H.exists_first_nonconfined_stage first last hle f K hcross hu huv hupper hlower α
      (interior_subset hstart) hnode hexit
  have hbad : ¬ MapsTo (α j)
      (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) (f j '' K) := by
    intro hmaps
    exact hcOut (hmaps ⟨hc.1, hc.2.le⟩)
  have himage : IsClosed (f j '' K) := (hK.image (hf j).continuous).isClosed
  obtain ⟨t, ht, hstay, hfront⟩ :=
    DifferentialGeometry.exists_last_entry_frontier_Icc_of_mem_of_not_mapsTo himage (hα j) hend hbad
  have hlabel : ∃ x ∈ frontier K, f j x = α j t := by
    have heq := DifferentialGeometry.Topology.Embedding.image_frontier_of_isOpenEmbedding_of_isCompact
      (hf j) hK
    rw [← heq] at hfront
    exact hfront
  have hboundary (heq : t = H.regularizedStageEnd T v j.val) :
      ∃ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last),
        i.succ = j.val ∧ t = Real.sqrt (T - H.time i.succ) ∧
        T - t ^ 2 = H.time i.succ ∧
        ∃ z : (H.event i).old,
          z.val.val = α ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ t ∧
          (H.event i).oldOutput z =
              α ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ t := by
    have hjfirst : j.val ≠ first := by
      intro he
      have hj : j = ⟨first, le_rfl, hle⟩ := Subtype.ext he
      have htfirst : t = v := by
        rw [heq, he, H.regularizedStageEnd_eq_of_mem_stageDomain (hu.trans huv) hlower]
      have hmem : α j t ∈ interior (f j '' K) := by
        rw [htfirst]
        exact (congrArg (fun k : H.StageInterval first last =>
          α k v ∈ interior (f k '' K)) hj).mpr hstart
      exact hfront.2 hmem
    have hfj : first < j.val := lt_of_le_of_ne j.property.1 (Ne.symm hjfirst)
    let i : Fin H.eventCount := ⟨j.val.val - 1, by have := j.val.isLt; omega⟩
    have hisucc : i.succ = j.val := by
      apply Fin.ext
      change j.val.val - 1 + 1 = j.val.val
      omega
    have hi : first ≤ i.castSucc := by
      change first.val ≤ j.val.val - 1
      exact Nat.le_sub_one_of_lt hfj
    have hl : i.succ ≤ last := hisucc.symm ▸ j.property.2
    have hclock : t = Real.sqrt (T - H.time i.succ) := by
      rw [heq, ← hisucc]
      exact H.regularizedStageEnd_succ_eq_event_clock hlower i hi
    have hphysical : T - t ^ 2 = H.time i.succ := by
      rw [hclock]
      exact (H.event_clock_bounds hu huv hupper hlower i hi hl).2.2
    obtain ⟨z, hzold, hznew⟩ := hnode i hi hl
    rw [← hclock] at hzold hznew
    exact ⟨i, hi, hl, hisucc, hclock, hphysical, z, hzold, hznew⟩
  have hphysical : T - t ^ 2 ∈ H.stageDomain j.val := by
    by_cases heq : t = H.regularizedStageEnd T v j.val
    · obtain ⟨i, _, _, hisucc, _, htime, _⟩ := hboundary heq
      rw [htime, ← hisucc]
      exact H.time_mem_stageDomain i.succ
    · exact H.mapsTo_regularizedStage_Ioo T u v j.val ⟨ht.1, lt_of_le_of_ne ht.2 heq⟩
  exact ⟨j, t, hpast, hbad, ht, hstay, hlabel, hphysical, hboundary⟩

theorem exists_last_nonconfined_stage {X : Type v}
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (f : (j : H.StageInterval first last) → X → (H.stage j.val).Carrier) (K : Set X)
    (hcross : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last),
      ∀ x ∈ K, (H.event i).RegularCrossing
        (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ x)
        (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ x))
    {T u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hupper : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last))
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    (α : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier)
    (hpole : α ⟨last, hle, le_rfl⟩ u ∈ f ⟨last, hle, le_rfl⟩ '' K)
    (hnode : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last),
      ∃ z : (H.event i).old,
        z.val.val = α ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩
          (Real.sqrt (T - H.time i.succ)) ∧
        (H.event i).oldOutput z = α ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩
          (Real.sqrt (T - H.time i.succ)))
    (hexit : ∃ j, ¬ MapsTo (α j)
      (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) (f j '' K)) :
    ∃ j : H.StageInterval first last,
      α j (H.regularizedStageStart T u j.val) ∈ f j '' K ∧
      (∃ t ∈ Ioc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
        α j t ∉ f j '' K) ∧
      ∀ k : H.StageInterval first last, j.val < k.val → MapsTo (α k)
        (Icc (H.regularizedStageStart T u k.val) (H.regularizedStageEnd T v k.val)) (f k '' K) := by
  classical
  let bad : Finset (H.StageInterval first last) := Finset.univ.filter fun j =>
    ¬ MapsTo (α j)
      (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) (f j '' K)
  have hbad : bad.Nonempty := by
    obtain ⟨j, hj⟩ := hexit
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  obtain ⟨j, hj, hmax⟩ := bad.exists_max_image (fun j => j.val) hbad
  have hnewer : ∀ k : H.StageInterval first last, j.val < k.val → MapsTo (α k)
      (Icc (H.regularizedStageStart T u k.val) (H.regularizedStageEnd T v k.val)) (f k '' K) := by
    intro k hjk
    by_contra hk
    exact (not_le_of_gt hjk) (hmax k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩))
  have hstart : α j (H.regularizedStageStart T u j.val) ∈ f j '' K := by
    by_cases hjlast : j.val = last
    · have hj' : j = ⟨last, hle, le_rfl⟩ := Subtype.ext hjlast
      subst j
      simpa only [H.regularizedStageStart_eq_of_mem_Icc hu hupper] using hpole
    · have hjlt : j.val < last := lt_of_le_of_ne j.property.2 hjlast
      let i : Fin H.eventCount := ⟨j.val.val, by have := last.isLt; omega⟩
      have hicast : i.castSucc = j.val := Fin.ext rfl
      have hi : first ≤ i.castSucc := hicast.symm ▸ j.property.1
      have hl : i.succ ≤ last := by change j.val.val + 1 ≤ last.val; exact hjlt
      let jo : H.StageInterval first last := ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩
      let jn : H.StageInterval first last := ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩
      have hjo : jo = j := Subtype.ext hicast
      have hjn : j.val < jn.val := by simpa only [jn, ← hicast] using i.castSucc_lt_succ
      have hclocko : H.regularizedStageStart T u jo.val = Real.sqrt (T - H.time i.succ) :=
        H.regularizedStageStart_castSucc_eq_event_clock hupper i hl
      have hclockn : H.regularizedStageEnd T v jn.val = Real.sqrt (T - H.time i.succ) :=
        H.regularizedStageEnd_succ_eq_event_clock hlower i hi
      have hnend : α jn (Real.sqrt (T - H.time i.succ)) ∈ f jn '' K := by
        apply hnewer jn hjn
        rw [← hclockn]
        exact ⟨(H.regularizedStage_bounds hu huv hupper hlower jn).2.1, le_rfl⟩
      have hmem := ((H.event i).mem_image_iff_of_admissible_node (f jo) (f jn) K
        (hcross i hi hl) (hnode i hi hl)).mp hnend
      change α jo (Real.sqrt (T - H.time i.succ)) ∈ f jo '' K at hmem
      rw [← hclocko] at hmem
      exact hjo ▸ hmem
  refine ⟨j, hstart, ?_, hnewer⟩
  have hjbad := (Finset.mem_filter.mp hj).2
  simp only [MapsTo, not_forall] at hjbad
  obtain ⟨t, ht, hout⟩ := hjbad
  refine ⟨t, ⟨?_, ht.2⟩, hout⟩
  exact lt_of_le_of_ne ht.1 (by intro heq; exact hout (heq.symm ▸ hstart))

theorem exists_last_nonconfined_stage_frontier
    (H : ObservedHistory.{u}) {X : Type v} [TopologicalSpace X]
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (f : (j : H.StageInterval first last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, _root_.Topology.IsOpenEmbedding (f j)) (K : Set X) (hK : IsCompact K)
    (hcross : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last),
      ∀ x ∈ K, (H.event i).RegularCrossing
        (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ x)
        (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ x))
    {T u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hupper : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last))
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    (α : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier)
    (hα : ∀ j, ContinuousOn (α j)
      (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)))
    (hpole : α ⟨last, hle, le_rfl⟩ u ∈ interior (f ⟨last, hle, le_rfl⟩ '' K))
    (hnode : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last),
      ∃ z : (H.event i).old,
        z.val.val = α ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩
          (Real.sqrt (T - H.time i.succ)) ∧
        (H.event i).oldOutput z = α ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩
          (Real.sqrt (T - H.time i.succ)))
    (hexit : ∃ j, ¬ MapsTo (α j)
      (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) (f j '' K)) :
    ∃ (j : H.StageInterval first last) (τ : ℝ) (x : X), x ∈ frontier K ∧
      (∀ k : H.StageInterval first last, j.val < k.val → MapsTo (α k)
        (Icc (H.regularizedStageStart T u k.val) (H.regularizedStageEnd T v k.val)) (f k '' K)) ∧
      ¬ MapsTo (α j)
        (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) (f j '' K) ∧
      τ ∈ Ico (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val) ∧
      MapsTo (α j) (Icc (H.regularizedStageStart T u j.val) τ) (f j '' K) ∧
      f j x = α j τ ∧
      (H.regularizedStageStart T u j.val < τ → T - τ ^ 2 ∈ H.stageDomain j.val) ∧
      (τ = H.regularizedStageStart T u j.val →
        ∃ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last),
          i.castSucc = j.val ∧ τ = Real.sqrt (T - H.time i.succ) ∧
          T - τ ^ 2 = H.time i.succ ∧ T - τ ^ 2 ∈ H.stageDomain i.succ ∧
          f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ x =
            α ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ τ ∧
          ∃ z : (H.event i).old,
            z.val.val = α ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ τ ∧
            (H.event i).oldOutput z =
              α ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ τ) := by
  obtain ⟨j, hstart, ⟨c, hc, hcOut⟩, hnewer⟩ :=
    H.exists_last_nonconfined_stage first last hle f K hcross hu huv hupper hlower α
      (interior_subset hpole) hnode hexit
  have hbad : ¬ MapsTo (α j)
      (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) (f j '' K) := by
    intro hmaps
    exact hcOut (hmaps ⟨hc.1.le, hc.2⟩)
  have himage : IsClosed (f j '' K) := (hK.image (hf j).continuous).isClosed
  let start := H.regularizedStageStart T u j.val
  have hcont : ContinuousOn (fun r : ℝ => α j (start + r)) (Icc 0 (c - start)) :=
    (hα j).comp (continuous_const.add continuous_id).continuousOn (by
      intro r hr
      constructor <;> dsimp only [start] at * <;> linarith [hr.1, hr.2, hc.2])
  obtain ⟨r, hr, hstay, hfront⟩ := DifferentialGeometry.exists_first_exit_frontier_of_mem
    himage (sub_pos.mpr hc.1) hcont (by simpa only [add_zero] using hstart)
      (by simpa only [start, add_sub_cancel] using hcOut)
  let τ := start + r
  have hτ : τ ∈ Ico (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val) := by
    dsimp only [τ, start] at *
    constructor <;> linarith [hr.1, hr.2, hc.2]
  have hstay' : MapsTo (α j) (Icc (H.regularizedStageStart T u j.val) τ) (f j '' K) := by
    intro s hs
    have hs' : s - start ∈ Icc 0 r := by
      dsimp only [τ, start] at *
      constructor <;> linarith [hs.1, hs.2]
    simpa only [add_sub_cancel] using hstay (s - start) hs'
  have hlabel : ∃ x ∈ frontier K, f j x = α j τ := by
    have heq := DifferentialGeometry.Topology.Embedding.image_frontier_of_isOpenEmbedding_of_isCompact
      (hf j) hK
    rw [← heq] at hfront
    exact hfront
  obtain ⟨x, hx, hfx⟩ := hlabel
  have hxK : x ∈ K := by
    obtain ⟨y, hy, hfy⟩ := hstay' ⟨hτ.1, le_rfl⟩
    exact (hf j).injective (hfy.trans hfx.symm) ▸ hy
  have hboundary (heq : τ = H.regularizedStageStart T u j.val) :
      ∃ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last),
        i.castSucc = j.val ∧ τ = Real.sqrt (T - H.time i.succ) ∧
        T - τ ^ 2 = H.time i.succ ∧ T - τ ^ 2 ∈ H.stageDomain i.succ ∧
        f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ x =
          α ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ τ ∧
        ∃ z : (H.event i).old,
          z.val.val = α ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ τ ∧
          (H.event i).oldOutput z =
            α ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ τ := by
    have hjlast : j.val ≠ last := by
      intro he
      have hj : j = ⟨last, hle, le_rfl⟩ := Subtype.ext he
      have hτu : τ = u := by
        rw [heq, he, H.regularizedStageStart_eq_of_mem_Icc hu hupper]
      have hmem : α j τ ∈ interior (f j '' K) := by
        rw [hτu]
        exact (congrArg (fun k : H.StageInterval first last =>
          α k u ∈ interior (f k '' K)) hj).mpr hpole
      exact hfront.2 hmem
    have hjlt : j.val < last := lt_of_le_of_ne j.property.2 hjlast
    let i : Fin H.eventCount := ⟨j.val.val, by have := last.isLt; omega⟩
    have hicast : i.castSucc = j.val := Fin.ext rfl
    have hi : first ≤ i.castSucc := hicast.symm ▸ j.property.1
    have hl : i.succ ≤ last := by change j.val.val + 1 ≤ last.val; exact hjlt
    have hclock : τ = Real.sqrt (T - H.time i.succ) := by
      rw [heq, ← hicast]
      exact H.regularizedStageStart_castSucc_eq_event_clock hupper i hl
    have hphysical : T - τ ^ 2 = H.time i.succ := by
      rw [hclock]
      exact (H.event_clock_bounds hu huv hupper hlower i hi hl).2.2
    have hdomain : T - τ ^ 2 ∈ H.stageDomain i.succ := by
      rw [hphysical]
      exact H.time_mem_stageDomain i.succ
    obtain ⟨z, hzold, hznew⟩ := hnode i hi hl
    rw [← hclock] at hzold hznew
    have hjo : (⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ : H.StageInterval first last) = j :=
      Subtype.ext hicast
    have hfxo : f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ x =
        α ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ τ :=
      (congrArg (fun k : H.StageInterval first last => f k x = α k τ) hjo).mpr hfx
    have hsame := ((H.event i).oldOutput_eq_iff_of_regularCrossing z
      (hcross i hi hl x hxK)).mpr (hzold.trans hfxo.symm)
    exact ⟨i, hi, hl, hicast, hclock, hphysical, hdomain, hsame.symm.trans hznew, z, hzold, hznew⟩
  exact ⟨j, τ, x, hx, hnewer, hbad, hτ, hstay', hfx,
    (fun hstrict => H.mapsTo_regularizedStage_Ioo T u v j.val ⟨hstrict, hτ.2⟩), hboundary⟩

theorem exists_confined_terminal_prefix_of_nonconfinement
    (H : ObservedHistory.{u}) {X : Type v} [TopologicalSpace X]
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (f : (j : H.StageInterval first last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, _root_.Topology.IsOpenEmbedding (f j)) (K : Set X) (hK : IsCompact K)
    (hcross : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last),
      ∀ x ∈ K, (H.event i).RegularCrossing
        (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ x)
        (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ x))
    {T u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hupper : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last))
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    (α : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier)
    (hα : ∀ j, ContinuousOn (α j)
      (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)))
    (hpole : α ⟨last, hle, le_rfl⟩ u ∈ interior (f ⟨last, hle, le_rfl⟩ '' K))
    (hnode : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last),
      ∃ z : (H.event i).old,
        z.val.val = α ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩
          (Real.sqrt (T - H.time i.succ)) ∧
        (H.event i).oldOutput z = α ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩
          (Real.sqrt (T - H.time i.succ)))
    (hexit : ∃ j, ¬ MapsTo (α j)
      (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) (f j '' K)) :
    ∃ (first' : Fin (H.eventCount + 1)) (hfirst : first ≤ first') (hlast : first' ≤ last)
        (τ : ℝ) (xPast xRecent : X),
      τ ∈ Ioo u v ∧ xPast ∈ frontier K ∧ xRecent ∈ interior K ∧
      T - τ ^ 2 ∈ H.stageDomain first' ∧
      (∀ j : H.StageInterval first' last,
        MapsTo (α ⟨j.val, hfirst.trans j.property.1, j.property.2⟩)
          (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T τ j.val))
          (f ⟨j.val, hfirst.trans j.property.1, j.property.2⟩ '' K)) ∧
      f ⟨first', hfirst, hlast⟩ xPast = α ⟨first', hfirst, hlast⟩ τ ∧
      f ⟨last, hle, le_rfl⟩ xRecent = α ⟨last, hle, le_rfl⟩ u ∧
      (∀ (i : Fin H.eventCount) (hi : first' ≤ i.castSucc) (hl : i.succ ≤ last),
        ∃ z : (H.event i).old,
          z.val.val = α ⟨i.castSucc, hfirst.trans hi, i.castSucc_lt_succ.le.trans hl⟩
            (Real.sqrt (T - H.time i.succ)) ∧
          (H.event i).oldOutput z =
            α ⟨i.succ, hfirst.trans (hi.trans i.castSucc_lt_succ.le), hl⟩
              (Real.sqrt (T - H.time i.succ))) := by
  obtain ⟨j, τ, x, hx, hnewer, _, hτ, hstay, hfx, hinterior, hboundary⟩ :=
    H.exists_last_nonconfined_stage_frontier first last hle f hf K hK hcross hu huv
      hupper hlower α hα hpole hnode hexit
  have hτv : τ < v := hτ.2.trans_le (H.regularizedStage_bounds hu huv hupper hlower j).2.2
  have huτ : u ≤ τ := (H.regularizedStage_bounds hu huv hupper hlower j).1.trans hτ.1
  have hτ0 : 0 ≤ τ := hu.trans huτ
  have hend_mono (k : H.StageInterval first last) :
      H.regularizedStageEnd T τ k.val ≤ H.regularizedStageEnd T v k.val :=
    Real.sqrt_le_sqrt (sub_le_sub_left
      (max_le_max_right _ (sub_le_sub_left (pow_le_pow_left₀ hτ0 hτv.le 2) _)) _)
  have hsmall (k : H.StageInterval first last) (hk : j.val < k.val) :
      MapsTo (α k) (Icc (H.regularizedStageStart T u k.val) (H.regularizedStageEnd T τ k.val))
        (f k '' K) :=
    (hnewer k hk).mono_left (Icc_subset_Icc le_rfl (hend_mono k))
  have hselected : ∃ k : H.StageInterval first last,
      T - τ ^ 2 ∈ H.stageDomain k.val ∧ f k x = α k τ ∧
      ∀ l : H.StageInterval k.val last,
        MapsTo (α ⟨l.val, k.property.1.trans l.property.1, l.property.2⟩)
          (Icc (H.regularizedStageStart T u l.val) (H.regularizedStageEnd T τ l.val))
          (f ⟨l.val, k.property.1.trans l.property.1, l.property.2⟩ '' K) := by
    rcases lt_or_eq_of_le hτ.1 with hstrict | heq
    · have hphysical := hinterior hstrict
      refine ⟨j, hphysical, hfx, ?_⟩
      intro l
      let k : H.StageInterval first last := ⟨l.val, j.property.1.trans l.property.1, l.property.2⟩
      by_cases hlj : l.val = j.val
      · have hkj : k = j := Subtype.ext hlj
        have hstayj : MapsTo (α j)
            (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T τ j.val)) (f j '' K) := by
          rw [H.regularizedStageEnd_eq_of_mem_stageDomain hτ0 hphysical]
          exact hstay
        exact (congrArg (fun k : H.StageInterval first last => MapsTo (α k)
          (Icc (H.regularizedStageStart T u k.val) (H.regularizedStageEnd T τ k.val))
          (f k '' K)) hkj).mpr hstayj
      · exact hsmall k (lt_of_le_of_ne l.property.1 (Ne.symm hlj))
    · obtain ⟨i, hi, hl, hicast, _, _, hphysical, hsame, _⟩ := hboundary heq.symm
      let k : H.StageInterval first last := ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩
      refine ⟨k, hphysical, hsame, ?_⟩
      intro l
      apply hsmall ⟨l.val, k.property.1.trans l.property.1, l.property.2⟩
      rw [← hicast]
      exact i.castSucc_lt_succ.trans_le l.property.1
  obtain ⟨k, hphysical, hpoint, hconf⟩ := hselected
  have hrecent : ∃ y ∈ interior K, f ⟨last, hle, le_rfl⟩ y = α ⟨last, hle, le_rfl⟩ u := by
    have hpole' := hpole
    rw [← DifferentialGeometry.Topology.Embedding.image_interior_of_isOpenEmbedding
      (hf ⟨last, hle, le_rfl⟩) K] at hpole'
    exact hpole'
  obtain ⟨y, hy, hfy⟩ := hrecent
  have hstrict : u < τ := lt_of_le_of_ne huτ (by
    intro heq
    have hphysicalu : T - u ^ 2 ∈ H.stageDomain k.val := by
      simpa only [← heq] using hphysical
    let q : Icc (0 : ℝ) H.horizon := ⟨T - u ^ 2, H.stageDomain_subset k.val hphysicalu⟩
    have hactive : H.activeStage q = k.val := (H.mem_stageDomain_iff q k.val).mp hphysicalu
    have hklastval : k.val = last := le_antisymm k.property.2 (by
      have hh := H.le_activeStage q last hupper.1
      rwa [hactive] at hh)
    have hklast : k = ⟨last, hle, le_rfl⟩ := Subtype.ext hklastval
    have hpointu : f k x = α k u := by simpa only [← heq] using hpoint
    have hxlast : f ⟨last, hle, le_rfl⟩ x = α ⟨last, hle, le_rfl⟩ u :=
      (congrArg (fun k : H.StageInterval first last => f k x = α k u) hklast).mp hpointu
    have hxy : x = y := (hf ⟨last, hle, le_rfl⟩).injective (hxlast.trans hfy.symm)
    exact hx.2 (hxy.symm ▸ hy))
  refine ⟨k.val, k.property.1, k.property.2, τ, x, y, ⟨hstrict, hτv⟩, hx, hy,
    hphysical, hconf, hpoint, hfy, ?_⟩
  intro i hi hl
  exact hnode i (k.property.1.trans hi) hl

theorem exists_confined_birth_prefix_of_nonconfinement
    (H : ObservedHistory.{u}) {X : Type v} [TopologicalSpace X]
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (f : (j : H.StageInterval first last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, _root_.Topology.IsOpenEmbedding (f j)) (K : Set X) (hK : IsCompact K)
    (hcross : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last),
      ∀ x ∈ K, (H.event i).RegularCrossing
        (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ x)
        (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ x))
    {T u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hupper : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last))
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    (α : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier)
    (hα : ∀ j, ContinuousOn (α j)
      (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)))
    (hstart : α ⟨first, le_rfl, hle⟩ v ∈ interior (f ⟨first, le_rfl, hle⟩ '' K))
    (hnode : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last),
      ∃ z : (H.event i).old,
        z.val.val = α ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩
          (Real.sqrt (T - H.time i.succ)) ∧
        (H.event i).oldOutput z = α ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩
          (Real.sqrt (T - H.time i.succ)))
    (hexit : ∃ j, ¬ MapsTo (α j)
      (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) (f j '' K)) :
    ∃ (last' : Fin (H.eventCount + 1)) (hfirst : first ≤ last') (hlast : last' ≤ last)
        (τ : ℝ) (xPast xRecent : X),
      τ ∈ Ioo u v ∧ xPast ∈ interior K ∧ xRecent ∈ frontier K ∧
      T - τ ^ 2 ∈ H.stageDomain last' ∧
      (∀ j : H.StageInterval first last',
        MapsTo (α ⟨j.val, j.property.1, j.property.2.trans hlast⟩)
          (Icc (H.regularizedStageStart T τ j.val) (H.regularizedStageEnd T v j.val))
          (f ⟨j.val, j.property.1, j.property.2.trans hlast⟩ '' K)) ∧
      f ⟨first, le_rfl, hle⟩ xPast = α ⟨first, le_rfl, hle⟩ v ∧
      f ⟨last', hfirst, hlast⟩ xRecent = α ⟨last', hfirst, hlast⟩ τ ∧
      (∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last'),
        ∃ z : (H.event i).old,
          z.val.val = α ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans (hl.trans hlast)⟩
            (Real.sqrt (T - H.time i.succ)) ∧
          (H.event i).oldOutput z =
            α ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl.trans hlast⟩
              (Real.sqrt (T - H.time i.succ))) := by
  obtain ⟨j, τ, holder, _, hτ, hstay, ⟨x, hx, hfx⟩, hphysical, _⟩ :=
    H.exists_first_nonconfined_stage_frontier first last hle f hf K hK hcross hu huv
      hupper hlower α hα hstart hnode hexit
  have huτ : u < τ := (H.regularizedStage_bounds hu huv hupper hlower j).1.trans_lt hτ.1
  have hτv : τ ≤ v := hτ.2.trans (H.regularizedStage_bounds hu huv hupper hlower j).2.2
  have hτ0 : 0 ≤ τ := hu.trans huτ.le
  have hstart_mono (k : H.StageInterval first last) :
      H.regularizedStageStart T u k.val ≤ H.regularizedStageStart T τ k.val :=
    Real.sqrt_le_sqrt (sub_le_sub_left
      (min_le_min_right _ (sub_le_sub_left (pow_le_pow_left₀ hu huτ.le 2) _)) _)
  have hconf : ∀ l : H.StageInterval first j.val,
      MapsTo (α ⟨l.val, l.property.1, l.property.2.trans j.property.2⟩)
        (Icc (H.regularizedStageStart T τ l.val) (H.regularizedStageEnd T v l.val))
        (f ⟨l.val, l.property.1, l.property.2.trans j.property.2⟩ '' K) := by
    intro l
    let k : H.StageInterval first last := ⟨l.val, l.property.1, l.property.2.trans j.property.2⟩
    by_cases hlj : l.val = j.val
    · have hkj : k = j := Subtype.ext hlj
      have hstayj : MapsTo (α j)
          (Icc (H.regularizedStageStart T τ j.val) (H.regularizedStageEnd T v j.val)) (f j '' K) := by
        rw [H.regularizedStageStart_eq_of_mem_Icc hτ0
          ⟨H.time_le_of_mem_stageDomain hphysical, H.le_stageEndTime_of_mem_stageDomain hphysical⟩]
        exact hstay
      exact (congrArg (fun k : H.StageInterval first last => MapsTo (α k)
        (Icc (H.regularizedStageStart T τ k.val) (H.regularizedStageEnd T v k.val))
        (f k '' K)) hkj).mpr hstayj
    · exact (holder k (lt_of_le_of_ne l.property.2 hlj)).mono_left
        (Icc_subset_Icc (hstart_mono k) le_rfl)
  have hpast : ∃ y ∈ interior K, f ⟨first, le_rfl, hle⟩ y = α ⟨first, le_rfl, hle⟩ v := by
    have hstart' := hstart
    rw [← DifferentialGeometry.Topology.Embedding.image_interior_of_isOpenEmbedding
      (hf ⟨first, le_rfl, hle⟩) K] at hstart'
    exact hstart'
  obtain ⟨y, hy, hfy⟩ := hpast
  have hstrict : τ < v := lt_of_le_of_ne hτv (by
    intro heq
    have hphysicalv : T - v ^ 2 ∈ H.stageDomain j.val := by
      simpa only [heq] using hphysical
    let q : Icc (0 : ℝ) H.horizon := ⟨T - v ^ 2, H.stageDomain_subset first hlower⟩
    have hjfirstval : j.val = first :=
      ((H.mem_stageDomain_iff q j.val).mp hphysicalv).symm.trans
        ((H.mem_stageDomain_iff q first).mp hlower)
    have hjfirst : j = ⟨first, le_rfl, hle⟩ := Subtype.ext hjfirstval
    have hpointv : f j x = α j v := by simpa only [heq] using hfx
    have hxfirst : f ⟨first, le_rfl, hle⟩ x = α ⟨first, le_rfl, hle⟩ v :=
      (congrArg (fun k : H.StageInterval first last => f k x = α k v) hjfirst).mp hpointv
    have hxy : x = y := (hf ⟨first, le_rfl, hle⟩).injective (hxfirst.trans hfy.symm)
    exact hx.2 (hxy.symm ▸ hy))
  refine ⟨j.val, j.property.1, j.property.2, τ, y, x, ⟨huτ, hstrict⟩, hy, hx,
    hphysical, hconf, hfy, hfx, ?_⟩
  intro i hi hl
  exact hnode i hi (hl.trans j.property.2)

end ObservedHistory

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

end

section

open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u v

variable (H : ObservedHistory.{u})

theorem exists_contMDiff_stage_prefix_lift_to_frontier {X : Type v}
    [TopologicalSpace X] [ChartedSpace ThreeSpace X]
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (f : (j : H.StageInterval first last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j))
    (hinj : ∀ j, Function.Injective (f j)) (K : Set X) (hK : IsCompact K)
    (hcross : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last),
      ∀ x ∈ K, (H.event i).RegularCrossing
        (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ x)
        (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ x))
    {T u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hupper : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last))
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    (α : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier)
    (hα : ∀ j, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 (α j))
    (hpole : α ⟨last, hle, le_rfl⟩ u ∈ f ⟨last, hle, le_rfl⟩ '' K)
    (hnode : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last),
      ∃ z : (H.event i).old,
        z.val.val = α ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩
          (Real.sqrt (T - H.time i.succ)) ∧
        (H.event i).oldOutput z = α ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩
          (Real.sqrt (T - H.time i.succ)))
    (hexit : ∃ j, ¬ MapsTo (α j)
      (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) (f j '' K)) :
    ∃ (j : H.StageInterval first last) (t : ℝ) (β : ℝ → X),
      t ∈ Ico (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val) ∧
      ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 β ∧
      EqOn (f j ∘ β) (α j) (Icc (H.regularizedStageStart T u j.val) t) ∧
      MapsTo β (Icc (H.regularizedStageStart T u j.val) t) K ∧
      MapsTo β (Ico (H.regularizedStageStart T u j.val) t) (interior K) ∧
      β t ∈ frontier K ∧
      (α j (H.regularizedStageStart T u j.val) ∈ f j '' interior K →
        H.regularizedStageStart T u j.val < t) ∧
      ∀ k : H.StageInterval first last, j.val < k.val → MapsTo (α k)
        (Icc (H.regularizedStageStart T u k.val) (H.regularizedStageEnd T v k.val)) (f k '' K) := by
  obtain ⟨j, hstart, hexitj, hnewer⟩ :=
    H.exists_last_nonconfined_stage first last hle f K hcross hu huv hupper hlower α hpole hnode hexit
  have hbad : ¬ MapsTo (α j)
      (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) (f j '' K) := by
    intro hstay
    obtain ⟨t, ht, hout⟩ := hexitj
    exact hout (hstay ⟨ht.1.le, ht.2⟩)
  obtain ⟨t, β, ht, hβ, hproj, hstay, hbefore, hfront, hstrict⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_contMDiff_first_exit_lift_of_compact
      (f j) (hf j) (hinj j) K hK (α j) (hα j) hstart hbad
  exact ⟨j, t, β, ht, hβ, hproj, hstay, hbefore, hfront, hstrict, hnewer⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

section

open Set

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u v

variable (H : ObservedHistory.{u})

theorem regularizedStageEnd_monotoneOn (T : ℝ) (j : Fin (H.eventCount + 1)) :
    MonotoneOn (fun v => H.regularizedStageEnd T v j) (Ici 0) := by
  intro u hu v hv huv
  apply Real.sqrt_le_sqrt
  apply sub_le_sub_left
  apply max_le_max_right
  exact sub_le_sub_left ((sq_le_sq₀ hu hv).mpr huv) T

theorem exists_confined_history_prefix_ending_on_frontier {X : Type v}
    [TopologicalSpace X]
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (f : (j : H.StageInterval first last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, _root_.Topology.IsOpenEmbedding (f j)) (K : Set X)
    (hK : ∀ j, IsClosed (f j '' K))
    (hcross : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last),
      ∀ x ∈ K, (H.event i).RegularCrossing
        (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ x)
        (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ x))
    {T u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hupper : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last))
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    (α : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier)
    (hα : ∀ j, ContinuousOn (α j)
      (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)))
    (hpole : α ⟨last, hle, le_rfl⟩ u ∈ f ⟨last, hle, le_rfl⟩ '' interior K)
    (hnode : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last),
      ∃ z : (H.event i).old,
        z.val.val = α ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩
          (Real.sqrt (T - H.time i.succ)) ∧
        (H.event i).oldOutput z = α ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩
          (Real.sqrt (T - H.time i.succ)))
    (hexit : ∃ j, ¬ MapsTo (α j)
      (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) (f j '' K)) :
    ∃ (k : H.StageInterval first last) (w : ℝ), w ∈ Icc u v ∧
      T - w ^ 2 ∈ H.stageDomain k.val ∧ α k w ∈ f k '' frontier K ∧
      ∀ l : H.StageInterval first last, k.val ≤ l.val → MapsTo (α l)
        (Icc (H.regularizedStageStart T u l.val) (H.regularizedStageEnd T w l.val)) (f l '' K) := by
  have hpoleK : α ⟨last, hle, le_rfl⟩ u ∈ f ⟨last, hle, le_rfl⟩ '' K :=
    image_mono interior_subset hpole
  obtain ⟨j, hstart, hexitj, hnewer⟩ :=
    H.exists_last_nonconfined_stage first last hle f K hcross hu huv hupper hlower α hpoleK hnode hexit
  have hbad : ¬ MapsTo (α j)
      (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) (f j '' K) := by
    intro hstay
    obtain ⟨t, ht, hout⟩ := hexitj
    exact hout (hstay ⟨ht.1.le, ht.2⟩)
  obtain ⟨w, hw, hstay, _, hfront, hstrict⟩ :=
    DifferentialGeometry.exists_first_exit_frontier_Icc_of_mem_of_not_mapsTo
      (hK j) (hα j) hstart hbad
  obtain ⟨x, hxK, hx⟩ := hstay ⟨hw.1, le_rfl⟩
  have hxfront : x ∈ frontier K := by
    have hprefront : f j ⁻¹' frontier (f j '' K) = frontier K := by
      rw [(hf j).isOpenMap.preimage_frontier_eq_frontier_preimage (hf j).continuous,
        Set.preimage_image_eq K (hf j).injective]
    rw [← hprefront]
    change f j x ∈ frontier (f j '' K)
    exact hx.symm ▸ hfront
  have hbounds := H.regularizedStage_bounds hu huv hupper hlower j
  have huw : u ≤ w := hbounds.1.trans hw.1
  have hwv : w ≤ v := hw.2.le.trans hbounds.2.2
  have hw0 : 0 ≤ w := hu.trans huw
  have hend (l : H.StageInterval first last) :
      H.regularizedStageEnd T w l.val ≤ H.regularizedStageEnd T v l.val :=
    H.regularizedStageEnd_monotoneOn T l.val hw0 (hu.trans huv) hwv
  have hnewerPrefix (l : H.StageInterval first last) (hjl : j.val < l.val) :
      MapsTo (α l) (Icc (H.regularizedStageStart T u l.val) (H.regularizedStageEnd T w l.val))
        (f l '' K) := fun t ht => hnewer l hjl ⟨ht.1, ht.2.trans (hend l)⟩
  rcases hw.1.lt_or_eq with hstrictw | heq
  · have htail := H.mapsTo_regularizedStage_Ioo T u v j.val ⟨hstrictw, hw.2⟩
    refine ⟨j, w, ⟨huw, hwv⟩, htail, ⟨x, hxfront, hx⟩, ?_⟩
    intro l hjl
    rcases hjl.lt_or_eq with hlt | heql
    · exact hnewerPrefix l hlt
    · have hlj : l = j := Subtype.ext heql.symm
      subst l
      rw [H.regularizedStageEnd_eq_of_mem_stageDomain hw0 htail]
      exact hstay
  · have hjne : j.val ≠ last := by
      intro hjlast
      have hj' : j = ⟨last, hle, le_rfl⟩ := Subtype.ext hjlast
      have hpolej : α j (H.regularizedStageStart T u j.val) ∈ f j '' interior K := by
        subst j
        simpa only [H.regularizedStageStart_eq_of_mem_Icc hu hupper] using hpole
      exact (not_lt_of_ge heq.ge) (hstrict ((hf j).isOpenMap.image_interior_subset K hpolej))
    have hjlt : j.val < last := lt_of_le_of_ne j.property.2 hjne
    let i : Fin H.eventCount := ⟨j.val.val, by have := last.isLt; omega⟩
    have hicast : i.castSucc = j.val := Fin.ext rfl
    have hi : first ≤ i.castSucc := hicast.symm ▸ j.property.1
    have hl : i.succ ≤ last := by change j.val.val + 1 ≤ last.val; exact hjlt
    let jo : H.StageInterval first last := ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩
    let jn : H.StageInterval first last := ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩
    have hjo : jo = j := Subtype.ext hicast
    have hjn : j.val < jn.val := by simpa only [jn, ← hicast] using i.castSucc_lt_succ
    have hclocko : H.regularizedStageStart T u jo.val = Real.sqrt (T - H.time i.succ) :=
      H.regularizedStageStart_castSucc_eq_event_clock hupper i hl
    have hwclock : w = Real.sqrt (T - H.time i.succ) := heq.symm.trans (by
      simpa only [hjo] using hclocko)
    have htime : T - w ^ 2 = H.time i.succ := by
      rw [hwclock]
      exact (H.event_clock_bounds hu huv hupper hlower i hi hl).2.2
    have htail : T - w ^ 2 ∈ H.stageDomain jn.val := by
      rw [htime]
      exact H.time_mem_stageDomain i.succ
    have heqo : f jo x = α jo w := hjo.symm ▸ hx
    obtain ⟨z, hzold, hzout⟩ := hnode i hi hl
    have hzold' : z.val.val = f jo x := by
      rw [← hwclock] at hzold
      exact hzold.trans heqo.symm
    have hzout' : (H.event i).oldOutput z = f jn x :=
      ((H.event i).oldOutput_eq_iff_of_regularCrossing z (hcross i hi hl x hxK)).mpr hzold'
    have heqn : f jn x = α jn w := by
      rw [← hwclock] at hzout
      exact hzout'.symm.trans hzout
    exact ⟨jn, w, ⟨huw, hwv⟩, htail, ⟨x, hxfront, heqn⟩,
      fun l hnl => hnewerPrefix l (hjn.trans_le hnl)⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

noncomputable section
open Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u
variable (H : ObservedHistory.{u})

theorem sum_stageRegularizedAction_prefix_le_of_sum_le
    {first last : Fin (H.eventCount + 1)} {T u v B A : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v)
    (hupper : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last))
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    (α : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier)
    (hint : ∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val T (α j)) volume
      (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val))
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) (α j t))
    (hsum : (∑ j : H.StageInterval first last, H.stageRegularizedAction j.val T (α j)
      (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) ≤ A)
    (k : H.StageInterval first last) {w : ℝ} (hw : w ∈ Icc u v)
    (hkw : T - w ^ 2 ∈ H.stageDomain k.val) :
    (∑ j : H.StageInterval k.val last,
      H.stageRegularizedAction j.val T (α ⟨j.val, k.property.1.trans j.property.1, j.property.2⟩)
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T w j.val)) ≤
      A + (2 * B / 3) * (v ^ 3 - w ^ 3) := by
  classical
  have hle : first ≤ last := k.property.1.trans k.property.2
  let embed : H.StageInterval k.val last → H.StageInterval first last :=
    fun j => ⟨j.val, k.property.1.trans j.property.1, j.property.2⟩
  have hembed : Function.Injective embed := by
    intro a b h
    apply Subtype.ext
    exact congrArg (fun j : H.StageInterval first last => j.val) h
  let total (j : H.StageInterval first last) :=
    H.stageRegularizedAction j.val T (α j)
      (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val) +
      (2 * B / 3) * ((H.regularizedStageEnd T v j.val) ^ 3 - (H.regularizedStageStart T u j.val) ^ 3)
  let partialCost (j : H.StageInterval k.val last) :=
    H.stageRegularizedAction j.val T (α (embed j))
      (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T w j.val) +
      (2 * B / 3) * ((H.regularizedStageEnd T w j.val) ^ 3 - (H.regularizedStageStart T u j.val) ^ 3)
  have hnonneg (j : H.StageInterval first last) : 0 ≤ total j := by
    have h := H.stageRegularizedAction_ge_of_scalar_lower_bound j.val T (α j)
      (H.regularizedStage_bounds hu huv hupper hlower j).2.1 (hscalar j) (hint j)
    dsimp only [total]
    linarith
  have hprefix (j : H.StageInterval k.val last) : partialCost j ≤ total (embed j) := by
    have hbounds := H.regularizedStage_bounds hu hw.1 hupper hkw j
    have hwhole := H.regularizedStage_bounds hu huv hupper hlower (embed j)
    have hend : H.regularizedStageEnd T w j.val ≤ H.regularizedStageEnd T v j.val := by
      apply Real.sqrt_le_sqrt
      apply sub_le_sub_left
      apply max_le_max_right
      exact sub_le_sub_left (pow_le_pow_left₀ (hu.trans hw.1) hw.2 2) T
    have hpre : IntervalIntegrable (H.stageRegularizedLagrangian j.val T (α (embed j))) volume
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T w j.val) := by
      apply (hint (embed j)).mono_set
      rw [uIcc_of_le hbounds.2.1, uIcc_of_le hwhole.2.1]
      exact Icc_subset_Icc le_rfl hend
    have htail : IntervalIntegrable (H.stageRegularizedLagrangian j.val T (α (embed j))) volume
        (H.regularizedStageEnd T w j.val) (H.regularizedStageEnd T v j.val) := by
      apply (hint (embed j)).mono_set
      rw [uIcc_of_le hend, uIcc_of_le hwhole.2.1]
      exact Icc_subset_Icc hbounds.2.1 le_rfl
    have htailbound := H.stageRegularizedAction_ge_of_scalar_lower_bound j.val T (α (embed j)) hend
      (fun t ht => hscalar (embed j) t ⟨hbounds.2.1.trans_lt ht.1, ht.2⟩) htail
    have hadd := intervalIntegral.integral_add_adjacent_intervals hpre htail
    change H.stageRegularizedAction j.val T (α (embed j)) _ _ +
      H.stageRegularizedAction j.val T (α (embed j)) _ _ =
      H.stageRegularizedAction j.val T (α (embed j)) _ _ at hadd
    dsimp only [partialCost, total, embed] at *
    linarith
  have hsumle : (∑ j : H.StageInterval k.val last, partialCost j) ≤
      ∑ j : H.StageInterval first last, total j := by
    calc
      _ ≤ ∑ j : H.StageInterval k.val last, total (embed j) := Finset.sum_le_sum (fun j _ => hprefix j)
      _ = ∑ j ∈ Finset.univ.image embed, total j := by
        rw [Finset.sum_image]
        exact fun a _ b _ h => hembed h
      _ ≤ ∑ j : H.StageInterval first last, total j :=
        Finset.sum_le_univ_sum_of_nonneg hnonneg
  have hfullweights := H.sum_regularizedStage_sub (fun t : ℝ => t ^ 3) hle hu huv hupper hlower
  have hpreweights := H.sum_regularizedStage_sub (fun t : ℝ => t ^ 3) k.property.2 hu hw.1 hupper hkw
  dsimp only [partialCost, total] at hsumle
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hpreweights, hfullweights] at hsumle
  change (∑ j : H.StageInterval k.val last, H.stageRegularizedAction j.val T (α (embed j))
      (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T w j.val)) ≤ _
  linarith

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u
variable (H : ObservedHistory.{u})

variable {E H' X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'}
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I ∞ X]

private theorem riemannianEDistOf_le_sum_stage_energy_sqrt
    (g : SmoothRiemannianMetric I X) (T v : ℝ) (last : Fin (H.eventCount + 1)) :
    ∀ (first : Fin (H.eventCount + 1)) (hle : first ≤ last) (u : ℝ), 0 ≤ u → u ≤ v →
      T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last) → T - v ^ 2 ∈ H.stageDomain first →
      ∀ β : H.StageInterval first last → ℝ → X,
      (∀ j, ContMDiffOn 𝓘(ℝ, ℝ) I 1 (β j)
        (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val))) →
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
        β ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩ (Real.sqrt (T - H.time i.succ)) =
        β ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩ (Real.sqrt (T - H.time i.succ))) →
      riemannianEDistOf g (β ⟨last, hle, le_rfl⟩ u) (β ⟨first, le_rfl, hle⟩ v) ≤
        ENNReal.ofReal (∑ j : H.StageInterval first last,
          Real.sqrt (H.regularizedStageEnd T v j.val - H.regularizedStageStart T u j.val) *
          Real.sqrt (curveEnergy g (β j) (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val))) := by
  induction last using Fin.induction with
  | zero =>
    intro first hle u hu huv hupper hlower β hβ _
    have hf : first = 0 := le_antisymm hle (Fin.zero_le _)
    subst first
    let j : H.StageInterval 0 0 := ⟨0, le_rfl, le_rfl⟩
    have hs := H.regularizedStageStart_eq_of_mem_Icc hu hupper
    have he := H.regularizedStageEnd_eq_of_mem_stageDomain (hu.trans huv) hlower
    have hc : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (β j) (Icc u v) := by simpa only [j, hs, he] using hβ j
    have hb := edistOf_le_energy g huv hc (integrableOn_inner_mfderiv_self_of_contMDiffOn g hc)
    simpa only [sum_stageInterval_self H 0, hs, he, j] using hb
  | succ i ih =>
    intro first hle u hu huv hupper hlower β hβ hnode
    by_cases hf : first = i.succ
    · subst first
      let j : H.StageInterval i.succ i.succ := ⟨i.succ, le_rfl, le_rfl⟩
      have hs := H.regularizedStageStart_eq_of_mem_Icc hu hupper
      have he := H.regularizedStageEnd_eq_of_mem_stageDomain (hu.trans huv) hlower
      have hc : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (β j) (Icc u v) := by simpa only [j, hs, he] using hβ j
      have hb := edistOf_le_energy g huv hc (integrableOn_inner_mfderiv_self_of_contMDiffOn g hc)
      simpa only [sum_stageInterval_self H i.succ, hs, he, j] using hb
    have hfi : first ≤ i.castSucc := by
      change first.val ≤ i.val
      have hle' : first.val ≤ i.val + 1 := hle
      have hn : first.val ≠ i.val + 1 := fun h => hf (Fin.ext h)
      omega
    let w := Real.sqrt (T - H.time i.succ)
    have hw := H.event_clock_bounds hu huv hupper hlower i hfi le_rfl
    have huOld : T - w ^ 2 ∈ Icc (H.time i.castSucc) (H.stageEndTime i.castSucc) := by
      rw [hw.2.2, H.stageEndTime_castSucc]
      exact ⟨(H.time_strictMono i.castSucc_lt_succ).le, le_rfl⟩
    let lo : H.StageInterval first i.castSucc → H.StageInterval first i.succ :=
      fun j => ⟨j.val, j.property.1, j.property.2.trans i.castSucc_le_succ⟩
    let βold := fun j : H.StageInterval first i.castSucc => β (lo j)
    have hstartOld (j : H.StageInterval first i.castSucc) :
        H.regularizedStageStart T w j.val = H.regularizedStageStart T u j.val :=
      H.regularizedStageStart_eq_at_event_clock hupper i le_rfl j.val j.property.2
    have hβold (j : H.StageInterval first i.castSucc) :
        ContMDiffOn 𝓘(ℝ, ℝ) I 1 (βold j)
          (Icc (H.regularizedStageStart T w j.val) (H.regularizedStageEnd T v j.val)) := by
      rw [hstartOld j]
      exact hβ (lo j)
    have hnodeOld (k : Fin H.eventCount) (hkf : first ≤ k.castSucc) (hki : k.succ ≤ i.castSucc) :
        βold ⟨k.castSucc, hkf, k.castSucc_le_succ.trans hki⟩ (Real.sqrt (T - H.time k.succ)) =
        βold ⟨k.succ, hkf.trans k.castSucc_le_succ, hki⟩ (Real.sqrt (T - H.time k.succ)) :=
      hnode k hkf (hki.trans i.castSucc_le_succ)
    have hOld := ih first hfi w (hu.trans hw.1) hw.2.1 huOld hlower βold hβold hnodeOld
    let jlast : H.StageInterval first i.succ := ⟨i.succ, hle, le_rfl⟩
    have hlastStart : H.regularizedStageStart T u jlast.val = u :=
      H.regularizedStageStart_eq_of_mem_Icc hu hupper
    have hlastEnd : H.regularizedStageEnd T v jlast.val = w :=
      H.regularizedStageEnd_succ_eq_event_clock hlower i hfi
    have hc : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (β jlast) (Icc u w) := by
      simpa only [hlastStart, hlastEnd] using hβ jlast
    have hHead := edistOf_le_energy g hw.1 hc (integrableOn_inner_mfderiv_self_of_contMDiffOn g hc)
    have hmatch : β jlast w = βold ⟨i.castSucc, hfi, le_rfl⟩ w := (hnode i hfi le_rfl).symm
    rw [← hmatch] at hOld
    change riemannianEDistOf g (β jlast u) (β ⟨first, le_rfl, hle⟩ v) ≤ _
    have hsum : (∑ j : H.StageInterval first i.succ,
        Real.sqrt (H.regularizedStageEnd T v j.val - H.regularizedStageStart T u j.val) *
        Real.sqrt (curveEnergy g (β j) (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val))) =
      (∑ j : H.StageInterval first i.castSucc,
        Real.sqrt (H.regularizedStageEnd T v j.val - H.regularizedStageStart T w j.val) *
        Real.sqrt (curveEnergy g (βold j) (H.regularizedStageStart T w j.val) (H.regularizedStageEnd T v j.val))) +
      Real.sqrt (w - u) * Real.sqrt (curveEnergy g (β jlast) u w) := by
      rw [sum_stageInterval_split H i hle i.castSucc_le_succ]
      apply congrArg₂ (· + ·)
      · apply Finset.sum_congr rfl
        intro j _
        rw [hstartOld j]
      · rw [sum_stageInterval_self H i.succ, hlastStart, hlastEnd]
    rw [hsum, ENNReal.ofReal_add
      (Finset.sum_nonneg (fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    exact (riemannianEDistOf_triangle g (β jlast u) (β jlast w) (β ⟨first, le_rfl, hle⟩ v)).trans
      ((add_le_add hHead hOld).trans_eq (add_comm _ _))

theorem riemannianEDistOf_le_sqrt_sum_stage_curveEnergy
    (g : SmoothRiemannianMetric I X) {first last : Fin (H.eventCount + 1)} (hle : first ≤ last)
    {T u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hupper : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last))
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    (β : H.StageInterval first last → ℝ → X)
    (hβ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) I 1 (β j)
      (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)))
    (hnode : ∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
      β ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩ (Real.sqrt (T - H.time i.succ)) =
      β ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩ (Real.sqrt (T - H.time i.succ))) :
    riemannianEDistOf g (β ⟨last, hle, le_rfl⟩ u) (β ⟨first, le_rfl, hle⟩ v) ≤
      ENNReal.ofReal (Real.sqrt (v - u) *
        Real.sqrt (∑ j : H.StageInterval first last,
          curveEnergy g (β j) (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val))) := by
  have hcauchy := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (H.StageInterval first last))
    (fun j => Real.sqrt (H.regularizedStageEnd T v j.val - H.regularizedStageStart T u j.val))
    (fun j => Real.sqrt (curveEnergy g (β j) (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)))
  have hlength : (∑ j : H.StageInterval first last,
      Real.sqrt (H.regularizedStageEnd T v j.val - H.regularizedStageStart T u j.val) ^ 2) = v - u := by
    calc
      _ = ∑ j : H.StageInterval first last, (H.regularizedStageEnd T v j.val - H.regularizedStageStart T u j.val) := by
        apply Finset.sum_congr rfl
        intro j _
        exact Real.sq_sqrt (sub_nonneg.mpr (H.regularizedStage_bounds hu huv hupper hlower j).2.1)
      _ = _ := H.sum_regularizedStage_sub id hle hu huv hupper hlower
  have henergy : (∑ j : H.StageInterval first last,
      Real.sqrt (curveEnergy g (β j) (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) ^ 2) =
        ∑ j : H.StageInterval first last, curveEnergy g (β j) (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val) := by
    apply Finset.sum_congr rfl
    intro j _
    exact Real.sq_sqrt (curveEnergy_nonneg g (H.regularizedStage_bounds hu huv hupper hlower j).2.1)
  rw [hlength, henergy] at hcauchy
  exact (riemannianEDistOf_le_sum_stage_energy_sqrt H g T v last first hle u hu huv hupper hlower β hβ hnode).trans
    (ENNReal.ofReal_le_ofReal hcauchy)

theorem riemannianEDistOf_ne_top_of_stage_curve_chain
    (g : SmoothRiemannianMetric I X) {first last : Fin (H.eventCount + 1)} (hle : first ≤ last)
    {T u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hupper : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last))
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    (β : H.StageInterval first last → ℝ → X)
    (hβ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) I 1 (β j)
      (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)))
    (hnode : ∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
      β ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩ (Real.sqrt (T - H.time i.succ)) =
      β ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩ (Real.sqrt (T - H.time i.succ))) :
    riemannianEDistOf g (β ⟨last, hle, le_rfl⟩ u) (β ⟨first, le_rfl, hle⟩ v) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (H.riemannianEDistOf_le_sqrt_sum_stage_curveEnergy g hle hu huv hupper hlower β hβ hnode)

theorem riemannianEDistOf_toReal_sq_le_sum_stage_curveEnergy
    (g : SmoothRiemannianMetric I X) {first last : Fin (H.eventCount + 1)} (hle : first ≤ last)
    {T u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hupper : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last))
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    (β : H.StageInterval first last → ℝ → X)
    (hβ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) I 1 (β j)
      (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)))
    (hnode : ∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
      β ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩ (Real.sqrt (T - H.time i.succ)) =
      β ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩ (Real.sqrt (T - H.time i.succ))) :
    (riemannianEDistOf g (β ⟨last, hle, le_rfl⟩ u) (β ⟨first, le_rfl, hle⟩ v)).toReal ^ 2 ≤
      (v - u) * ∑ j : H.StageInterval first last,
        curveEnergy g (β j) (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val) := by
  have hdist := H.riemannianEDistOf_le_sqrt_sum_stage_curveEnergy g hle hu huv hupper hlower β hβ hnode
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdist
  rw [ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hreal
  have hsum : 0 ≤ ∑ j : H.StageInterval first last,
      curveEnergy g (β j) (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val) :=
    Finset.sum_nonneg (fun j _ => curveEnergy_nonneg g (H.regularizedStage_bounds hu huv hupper hlower j).2.1)
  have hsq := (sq_le_sq₀ ENNReal.toReal_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr hreal
  simpa only [mul_pow, Real.sq_sqrt (sub_nonneg.mpr huv), Real.sq_sqrt hsum] using hsq

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

noncomputable section
open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u v
variable (H : ObservedHistory.{u}) {X : Type v} [TopologicalSpace X] [ChartedSpace ThreeSpace X]

theorem exists_contMDiff_confined_prefix_lifts_to_frontier
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (f : (j : H.StageInterval first last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j))
    (hinj : ∀ j, Function.Injective (f j)) (K : Set X) (hK : IsCompact K)
    (hcross : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last), ∀ x : X,
      (H.event i).RegularCrossing
        (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ x)
        (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ x))
    {T u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hupper : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last))
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    (α : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier)
    (hα : ∀ j, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 (α j))
    (x : X) (hx : x ∈ interior K) (hpole : α ⟨last, hle, le_rfl⟩ u = f ⟨last, hle, le_rfl⟩ x)
    (hnode : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last),
      ∃ z : (H.event i).old,
        z.val.val = α ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ (Real.sqrt (T - H.time i.succ)) ∧
        (H.event i).oldOutput z = α ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ (Real.sqrt (T - H.time i.succ)))
    (hexit : ∃ j, ¬ MapsTo (α j)
      (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) (f j '' K)) :
    ∃ (k : H.StageInterval first last) (w : ℝ), w ∈ Icc u v ∧ T - w ^ 2 ∈ H.stageDomain k.val ∧
      ∃ β : H.StageInterval k.val last → ℝ → X,
        (∀ j, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 (β j)) ∧
        (∀ j, EqOn ((f ⟨j.val, k.property.1.trans j.property.1, j.property.2⟩) ∘ β j)
          (α ⟨j.val, k.property.1.trans j.property.1, j.property.2⟩)
          (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T w j.val))) ∧
        (∀ j, MapsTo (β j)
          (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T w j.val)) K) ∧
        β ⟨last, k.property.2, le_rfl⟩ u = x ∧ β ⟨k.val, le_rfl, k.property.2⟩ w ∈ frontier K ∧
        (∀ (i : Fin H.eventCount) (hi : k.val ≤ i.castSucc) (hl : i.succ ≤ last),
          β ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ (Real.sqrt (T - H.time i.succ)) =
            β ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ (Real.sqrt (T - H.time i.succ))) := by
  have hemb (j : H.StageInterval first last) : _root_.Topology.IsOpenEmbedding (f j) :=
    .of_continuous_injective_isOpenMap (hf j).contMDiff.continuous (hinj j) (hf j).isOpenMap
  obtain ⟨k, w, hw, htail, hfront, hstay⟩ :=
    H.exists_confined_history_prefix_ending_on_frontier first last hle f hemb K
      (fun j => (hK.image (hf j).contMDiff.continuous).isClosed)
      (fun i hi hl z _ => hcross i hi hl z) hu huv hupper hlower α
      (fun j => (hα j).continuous.continuousOn) ⟨x, hx, hpole.symm⟩ hnode hexit
  let inc : H.StageInterval k.val last → H.StageInterval first last :=
    fun j => ⟨j.val, k.property.1.trans j.property.1, j.property.2⟩
  let f' := fun j : H.StageInterval k.val last => f (inc j)
  let α' := fun j : H.StageInterval k.val last => α (inc j)
  obtain ⟨β, hβ, heq, hmatch⟩ := H.exists_contMDiff_stage_lifts_of_confined_curves k.val last f'
    (fun j => hf (inc j)) (fun j => hinj (inc j))
    (fun i hi hl z => hcross i (k.property.1.trans hi) hl z)
    hu hw.1 hupper htail α' (fun j => hα (inc j))
    (fun j t ht => image_subset_range _ _ (hstay (inc j) j.property.1 ht))
    (fun i hi hl => hnode i (k.property.1.trans hi) hl)
  have hb (j : H.StageInterval k.val last) := H.regularizedStage_bounds hu hw.1 hupper htail j
  refine ⟨k, w, hw, htail, β, hβ, heq, ?_, ?_, ?_, hmatch⟩
  · intro j t ht
    obtain ⟨y, hy, he⟩ := hstay (inc j) j.property.1 ht
    have hh := heq j ht
    exact (hinj (inc j) (hh.trans he.symm)) ▸ hy
  · apply hinj ⟨last, hle, le_rfl⟩
    have hh := heq ⟨last, k.property.2, le_rfl⟩ (show u ∈ Icc (H.regularizedStageStart T u last) (H.regularizedStageEnd T w last) by
      rw [H.regularizedStageStart_eq_of_mem_Icc hu hupper]
      exact ⟨le_rfl, (hb ⟨last, k.property.2, le_rfl⟩).1.trans (hb ⟨last, k.property.2, le_rfl⟩).2.1⟩)
    exact hh.trans hpole
  · obtain ⟨y, hy, he⟩ := hfront
    have hh := heq ⟨k.val, le_rfl, k.property.2⟩ (show w ∈ Icc (H.regularizedStageStart T u k.val) (H.regularizedStageEnd T w k.val) by
      rw [H.regularizedStageEnd_eq_of_mem_stageDomain (hu.trans hw.1) htail]
      exact ⟨(hb ⟨k.val, le_rfl, k.property.2⟩).2.1.trans (hb ⟨k.val, le_rfl, k.property.2⟩).2.2, le_rfl⟩)
    exact (hinj k (hh.trans he.symm)) ▸ hy

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

noncomputable section
open Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u
variable (H : ObservedHistory.{u}) {X : Type*}
  [TopologicalSpace X] [ChartedSpace ThreeSpace X] [IsManifold ThreeModel ∞ X]

theorem sum_lRegularizedAction_ge_of_stage_curve_separation
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D)
    (g : SmoothRiemannianMetric ThreeModel X) {first last : Fin (H.eventCount + 1)}
    (hle : first ≤ last) {T u v μ B r : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hμ : 0 ≤ μ) (hr : 0 ≤ r)
    (hupper : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last))
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    (β : H.StageInterval first last → ℝ → X)
    (hβ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) ThreeModel 1 (β j)
      (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)))
    (hnode : ∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
      β ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩ (Real.sqrt (T - H.time i.succ)) =
      β ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩ (Real.sqrt (T - H.time i.succ)))
    (hmetric : ∀ j, ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      μ * g.inner (β j t) (lVelocity (β j) t) (lVelocity (β j) t) ≤
        (S.base.metric (T - t ^ 2)).inner (β j t) (lVelocity (β j) t) (lVelocity (β j) t))
    (hscalar : ∀ j, ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      -B ≤ S.scalar (T - t ^ 2) (β j t))
    (hint : ∀ j, IntervalIntegrable (lRegularizedLagrangian S T (β j)) volume
      (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val))
    (hsep : ENNReal.ofReal r ≤ riemannianEDistOf g (β ⟨last, hle, le_rfl⟩ u) (β ⟨first, le_rfl, hle⟩ v)) :
    μ * r ^ 2 / (2 * (v - u)) - (2 * B / 3) * (v ^ 3 - u ^ 3) ≤
      ∑ j : H.StageInterval first last, lRegularizedAction S T (β j)
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val) := by
  have hfinite := H.riemannianEDistOf_ne_top_of_stage_curve_chain g hle hu huv.le hupper hlower β hβ hnode
  have hdist : r ≤ (riemannianEDistOf g (β ⟨last, hle, le_rfl⟩ u) (β ⟨first, le_rfl, hle⟩ v)).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfinite).mp hsep
  have henergy := (pow_le_pow_left₀ hr hdist 2).trans
    (H.riemannianEDistOf_toReal_sq_le_sum_stage_curveEnergy g hle hu huv.le hupper hlower β hβ hnode)
  have hkin : μ * r ^ 2 / (2 * (v - u)) ≤ μ / 2 *
      ∑ j : H.StageInterval first last, curveEnergy g (β j)
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val) := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (v - u))).mpr
    nlinarith [mul_le_mul_of_nonneg_left henergy (div_nonneg hμ (by norm_num : (0 : ℝ) ≤ 2))]
  have hlower := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) =>
    lRegularizedAction_ge_reference_energy_sub_scalar_bound S T g (β j)
      (H.regularizedStage_bounds hu huv.le hupper hlower j).2.1
      (show IntervalIntegrable (fun t => g.inner (β j t) (lVelocity (β j) t) (lVelocity (β j) t)) volume
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val) from by
          apply IntegrableOn.intervalIntegrable
          rw [uIcc_of_le (H.regularizedStage_bounds hu huv.le hupper hlower j).2.1]
          exact integrableOn_inner_mfderiv_self_of_contMDiffOn g (hβ j))
      (hmetric j) (hscalar j) (hint j))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    H.sum_regularizedStage_sub (fun t : ℝ => t ^ 3) hle hu huv.le hupper] at hlower
  · exact (sub_le_sub_right hkin _).trans hlower
  · assumption

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

noncomputable section
open Set Manifold MeasureTheory
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u
variable (H : ObservedHistory.{u}) {X : Type u} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
  [IsManifold ThreeModel ∞ X] [T2Space X]

theorem sum_stageRegularizedAction_ge_of_leaves_common_compact_set
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (f : (j : H.StageInterval first last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j))
    (hinj : ∀ j, Function.Injective (f j)) (K : Set X) (hK : IsCompact K)
    (hcross : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last), ∀ x : X,
      (H.event i).RegularCrossing
        (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ x)
        (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ x))
    {T u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hupper : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last))
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D)
    (g : SmoothRiemannianMetric ThreeModel X) {μ B r : ℝ} (hμ : 0 ≤ μ) (hr : 0 < r)
    (hmetric : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      S.base.metric (T - t ^ 2) = localPullMetric (H.stageMetric j.val (T - t ^ 2)) (f j) (hf j))
    (hcompare : ∀ t ∈ Ioo u v, ∀ z ∈ K, ∀ w : TangentSpace ThreeModel z,
      μ * g.inner z w w ≤ (S.base.metric (T - t ^ 2)).inner z w w)
    (α : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier)
    (hα : ∀ j, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 (α j))
    (hint : ∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val T (α j)) volume
      (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val))
    (hscalar : ∀ j, ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) (α j t))
    (x : X) (hx : x ∈ interior K)
    (hfront : ∀ z ∈ frontier K, ENNReal.ofReal r ≤ riemannianEDistOf g x z) (hpole : α ⟨last, hle, le_rfl⟩ u = f ⟨last, hle, le_rfl⟩ x)
    (hnode : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last),
      ∃ z : (H.event i).old,
        z.val.val = α ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ (Real.sqrt (T - H.time i.succ)) ∧
        (H.event i).oldOutput z = α ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ (Real.sqrt (T - H.time i.succ)))
    (hexit : ∃ j, ¬ MapsTo (α j)
      (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) (f j '' K)) :
    μ * r ^ 2 / (2 * (v - u)) - (2 * B / 3) * (v ^ 3 - u ^ 3) ≤
      ∑ j : H.StageInterval first last, H.stageRegularizedAction j.val T (α j)
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val) := by
  classical
  obtain ⟨k, w, hw, hkw, β, hβ, heq, hstay, hstart, hfrontEnd, hmatch⟩ :=
    H.exists_contMDiff_confined_prefix_lifts_to_frontier first last hle f hf hinj K hK hcross
      hu huv hupper hlower α hα x hx hpole hnode hexit
  let inc : H.StageInterval k.val last → H.StageInterval first last :=
    fun j => ⟨j.val, k.property.1.trans j.property.1, j.property.2⟩
  let α' := fun j : H.StageInterval k.val last => α (inc j)
  have hb (j : H.StageInterval k.val last) := H.regularizedStage_bounds hu hw.1 hupper hkw j
  have hwb (j : H.StageInterval k.val last) := H.regularizedStage_bounds hu huv hupper hlower (inc j)
  have hend (j : H.StageInterval k.val last) : H.regularizedStageEnd T w j.val ≤ H.regularizedStageEnd T v j.val := by
    apply Real.sqrt_le_sqrt
    apply sub_le_sub_left
    apply max_le_max_right
    exact sub_le_sub_left (pow_le_pow_left₀ (hu.trans hw.1) hw.2 2) T
  have hsub (j : H.StageInterval k.val last) :
      Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T w j.val) ⊆
        Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val) :=
    fun _ ht => ⟨ht.1, ht.2.trans_le (hend j)⟩
  have hmet (j : H.StageInterval k.val last) (t : ℝ)
      (ht : t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T w j.val)) :
      S.base.metric (T - t ^ 2) = localPullMetric (H.stageMetric j.val (T - t ^ 2)) (f (inc j)) (hf (inc j)) :=
    hmetric (inc j) t (hsub j ht)
  have hfinite := H.riemannianEDistOf_ne_top_of_stage_curve_chain g k.property.2 hu hw.1 hupper hkw β
    (fun j => (hβ j).contMDiffOn) (fun i hi hl => (hmatch i hi hl).symm)
  have hsep : ENNReal.ofReal r ≤ riemannianEDistOf g
      (β ⟨last, k.property.2, le_rfl⟩ u) (β ⟨k.val, le_rfl, k.property.2⟩ w) := by
    rw [hstart]
    exact hfront _ hfrontEnd
  have hreal : r ≤ (riemannianEDistOf g
      (β ⟨last, k.property.2, le_rfl⟩ u) (β ⟨k.val, le_rfl, k.property.2⟩ w)).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfinite).mp hsep
  have henergy := (pow_le_pow_left₀ hr.le hreal 2).trans
    (H.riemannianEDistOf_toReal_sq_le_sum_stage_curveEnergy g k.property.2 hu hw.1 hupper hkw β
      (fun j => (hβ j).contMDiffOn) (fun i hi hl => (hmatch i hi hl).symm))
  have huw : u < w := by
    apply lt_of_le_of_ne hw.1
    intro hequal
    rw [← hequal, sub_self, zero_mul] at henergy
    exact (not_le_of_gt (sq_pos_of_pos hr)) henergy
  have hlag (j : H.StageInterval k.val last) :
      EqOn (lRegularizedLagrangian S T (β j)) (H.stageRegularizedLagrangian j.val T (α' j))
        (uIoo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T w j.val)) := by
    intro t ht
    rw [uIoo_of_le (hb j).2.1] at ht
    have hnear : f (inc j) ∘ β j =ᶠ[nhds t] α' j := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
      exact heq j (Ioo_subset_Icc_self hr)
    have hv := hnear.self_of_nhds
    have hd := hnear.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := ThreeModel)
    have he : H.stageRegularizedLagrangian j.val T (f (inc j) ∘ β j) t = H.stageRegularizedLagrangian j.val T (α' j) t := by
      unfold stageRegularizedLagrangian lVelocity
      rw [hd, hv]
      rfl
    exact (H.stageRegularizedLagrangian_comp_eq_of_localPullMetric j.val S (f (inc j)) (hf (inc j)) T
      ((hβ j).mdifferentiable one_ne_zero t) (hmet j t ht)).symm.trans he
  have hi (j : H.StageInterval k.val last) :
      IntervalIntegrable (lRegularizedLagrangian S T (β j)) volume
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T w j.val) := by
    have hh := (hint (inc j)).mono_set (show uIcc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T w j.val) ⊆
        uIcc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val) by
      rw [uIcc_of_le (hb j).2.1, uIcc_of_le (hwb j).2.1]
      exact Icc_subset_Icc le_rfl (hend j))
    exact hh.congr_uIoo (hlag j).symm
  have hsc (j : H.StageInterval k.val last) (t : ℝ)
      (ht : t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T w j.val)) :
      -B ≤ S.scalar (T - t ^ 2) (β j t) := by
    have hh := hscalar (inc j) t (hsub j ht)
    have hpj : f (inc j) (β j t) = α (inc j) t := heq j (Ioo_subset_Icc_self ht)
    unfold SolutionOn.scalar SolutionFamily.scalar
    rw [hmet j t ht, metricScalarAt_localPull]
    rwa [hpj]
  have hbar := H.sum_lRegularizedAction_ge_of_stage_curve_separation S g k.property.2 hu huw hμ hr.le hupper hkw β
    (fun j => (hβ j).contMDiffOn) (fun i hi hl => (hmatch i hi hl).symm)
    (fun j t ht => hcompare t ⟨(hb j).1.trans_lt ht.1, ht.2.trans_le ((hb j).2.2.trans hw.2)⟩
      (β j t) (hstay j (Ioo_subset_Icc_self ht)) (lVelocity (β j) t)) hsc hi hsep
  have hsum : (∑ j : H.StageInterval k.val last, lRegularizedAction S T (β j)
      (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T w j.val)) =
      ∑ j : H.StageInterval k.val last, H.stageRegularizedAction j.val T (α' j)
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T w j.val) := by
    apply Finset.sum_congr rfl
    intro j _
    exact intervalIntegral.integral_congr_uIoo (hlag j)
  rw [hsum] at hbar
  have hbudget := H.sum_stageRegularizedAction_prefix_le_of_sum_le hu huv hupper hlower α hint hscalar le_rfl k hw hkw
  have hratio : μ * r ^ 2 / (2 * (v - u)) ≤ μ * r ^ 2 / (2 * (w - u)) :=
    div_le_div_of_nonneg_left (mul_nonneg hμ (sq_nonneg r)) (by positivity) (by linarith [hw.2])
  dsimp only [α', inc] at hbar
  linarith

theorem mapsTo_common_compact_set_of_sum_stageRegularizedAction_lt
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (f : (j : H.StageInterval first last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j))
    (hinj : ∀ j, Function.Injective (f j)) (K : Set X) (hK : IsCompact K)
    (hcross : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last), ∀ x : X,
      (H.event i).RegularCrossing
        (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ x)
        (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ x))
    {T u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hupper : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last))
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D)
    (g : SmoothRiemannianMetric ThreeModel X) {μ B r : ℝ} (hμ : 0 ≤ μ) (hr : 0 < r)
    (hmetric : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      S.base.metric (T - t ^ 2) = localPullMetric (H.stageMetric j.val (T - t ^ 2)) (f j) (hf j))
    (hcompare : ∀ t ∈ Ioo u v, ∀ z ∈ K, ∀ w : TangentSpace ThreeModel z,
      μ * g.inner z w w ≤ (S.base.metric (T - t ^ 2)).inner z w w)
    (α : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier)
    (hα : ∀ j, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 (α j))
    (hint : ∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val T (α j)) volume
      (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val))
    (hscalar : ∀ j, ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) (α j t))
    (x : X) (hx : x ∈ interior K)
    (hfront : ∀ z ∈ frontier K, ENNReal.ofReal r ≤ riemannianEDistOf g x z) (hpole : α ⟨last, hle, le_rfl⟩ u = f ⟨last, hle, le_rfl⟩ x)
    (hnode : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last),
      ∃ z : (H.event i).old,
        z.val.val = α ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ (Real.sqrt (T - H.time i.succ)) ∧
        (H.event i).oldOutput z = α ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ (Real.sqrt (T - H.time i.succ)))
    (hact : (∑ j : H.StageInterval first last, H.stageRegularizedAction j.val T (α j)
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) <
      μ * r ^ 2 / (2 * (v - u)) - (2 * B / 3) * (v ^ 3 - u ^ 3)) :
    ∀ j, MapsTo (α j)
      (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) (f j '' K) := by
  intro j
  by_contra hnot
  exact (not_lt_of_ge (H.sum_stageRegularizedAction_ge_of_leaves_common_compact_set first last hle
    f hf hinj K hK hcross hu huv hupper hlower S g hμ hr hmetric hcompare α hα hint hscalar
    x hx hfront hpole hnode ⟨j, hnot⟩)) hact

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

section
open Set

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u

variable (H : ObservedHistory.{u})

theorem exists_mem_regularizedStage_Icc
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {T u v t : ℝ} (hu : 0 ≤ u)
    (hlower : H.time first ≤ T - v ^ 2) (hupper : T - u ^ 2 ≤ H.stageEndTime last)
    (ht : t ∈ Icc u v) :
    ∃ j : H.StageInterval first last,
      t ∈ Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val) := by
  classical
  have ht0 : 0 ≤ t := hu.trans ht.1
  have hv0 : 0 ≤ v := ht0.trans ht.2
  have hlowert : H.time first ≤ T - t ^ 2 :=
    hlower.trans (sub_le_sub_left ((sq_le_sq₀ ht0 hv0).mpr ht.2) T)
  have huppert : T - t ^ 2 ≤ H.stageEndTime last :=
    (sub_le_sub_left ((sq_le_sq₀ hu ht0).mpr ht.1) T).trans hupper
  let s : Finset (H.StageInterval first last) := Finset.univ.filter fun j => H.time j.val ≤ T - t ^ 2
  have hs : s.Nonempty := ⟨⟨first, le_rfl, hle⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlowert⟩⟩
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun j => j.val) hs
  have hjlower : H.time j.val ≤ T - t ^ 2 := (Finset.mem_filter.mp hj).2
  have hjupper : T - t ^ 2 ≤ H.stageEndTime j.val := by
    by_cases hjlast : j.val = last
    · simpa only [hjlast] using huppert
    · have hjlt : j.val < last := lt_of_le_of_ne j.property.2 hjlast
      let i : Fin H.eventCount := ⟨j.val.val, by have := last.isLt; omega⟩
      have hicast : i.castSucc = j.val := Fin.ext rfl
      have hinext : i.succ ≤ last := by change j.val.val + 1 ≤ last.val; exact hjlt
      let k : H.StageInterval first last :=
        ⟨i.succ, j.property.1.trans (hicast ▸ i.castSucc_lt_succ.le), hinext⟩
      have htime : T - t ^ 2 < H.time i.succ := by
        by_contra h
        have hk : k ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt h⟩
        have hkj := hmax k hk
        have hjk : j.val < k.val := by simpa only [k, ← hicast] using i.castSucc_lt_succ
        exact (not_le_of_gt hjk) hkj
      simpa only [← hicast, H.stageEndTime_castSucc] using htime.le
  refine ⟨j, ?_, ?_⟩
  · apply (Real.sqrt_le_left ht0).mpr
    have hmin : T - t ^ 2 ≤ min (T - u ^ 2) (H.stageEndTime j.val) :=
      le_min (sub_le_sub_left ((sq_le_sq₀ hu ht0).mpr ht.1) T) hjupper
    linarith
  · have hmax' : max (T - v ^ 2) (H.time j.val) ≤ T - t ^ 2 :=
      max_le (sub_le_sub_left ((sq_le_sq₀ ht0 hv0).mpr ht.2) T) hjlower
    have hsq : t ^ 2 ≤ T - max (T - v ^ 2) (H.time j.val) := by linarith
    exact (Real.sqrt_sq ht0).symm.trans_le (Real.sqrt_le_sqrt hsq)

theorem mapsTo_of_stage_projections_mem
    {X : Type*} (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (f : (j : H.StageInterval first last) → X → (H.stage j.val).Carrier)
    (hinj : ∀ j, Function.Injective (f j)) (K : Set X)
    {T u v : ℝ} (hu : 0 ≤ u)
    (hlower : H.time first ≤ T - v ^ 2) (hupper : T - u ^ 2 ≤ H.stageEndTime last)
    (γ : ℝ → X)
    (hstay : ∀ j, MapsTo (f j ∘ γ)
      (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) (f j '' K)) :
    MapsTo γ (Icc u v) K := by
  intro t ht
  obtain ⟨j, hj⟩ := H.exists_mem_regularizedStage_Icc first last hle hu hlower hupper ht
  obtain ⟨z, hzK, hzeq⟩ := hstay j hj
  exact (hinj j hzeq) ▸ hzK

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

noncomputable section
open Set Manifold MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u
variable (H : ObservedHistory.{u}) {X : Type u} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
  [IsManifold ThreeModel ∞ X] [T2Space X]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem mapsTo_of_lRegularizedAction_lt_history_escape_barrier
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (f : (j : H.StageInterval first last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j))
    (hinj : ∀ j, Function.Injective (f j)) (K : Set X) (hK : IsCompact K)
    (hcross : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last), ∀ z : X,
      (H.event i).RegularCrossing (f ⟨i.castSucc, hi, i.castSucc_le_succ.trans hl⟩ z)
        (f ⟨i.succ, hi.trans i.castSucc_le_succ, hl⟩ z))
    {T u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hupper : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last))
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D) (hS : IsSolutionOn S)
    (htime : ∀ t ∈ Icc u v, T - t ^ 2 ∈ D.carrier)
    (g : SmoothRiemannianMetric ThreeModel X) {μ B r : ℝ} (hμ : 0 ≤ μ) (hr : 0 < r)
    (hmetric : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      S.base.metric (T - t ^ 2) = localPullMetric (H.stageMetric j.val (T - t ^ 2)) (f j) (hf j))
    (hcompare : ∀ t ∈ Ioo u v, ∀ z ∈ K, ∀ w : TangentSpace ThreeModel z,
      μ * g.inner z w w ≤ (S.base.metric (T - t ^ 2)).inner z w w)
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      ∀ z : X, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) (f j z))
    (x : X) (hx : x ∈ interior K)
    (hfront : ∀ z ∈ frontier K, ENNReal.ofReal r ≤ riemannianEDistOf g x z)
    (γ : ℝ → X) (hγ : ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 γ) (hstart : γ u = x)
    (hact : lRegularizedAction S T γ u v <
      μ * r ^ 2 / (2 * (v - u)) - (2 * B / 3) * (v ^ 3 - u ^ 3)) : MapsTo γ (Icc u v) K := by
  obtain ⟨hint, hsum⟩ := intervalIntegrable_and_sum_stageRegularizedAction_of_common_curve H first last hle f hf S hS T
    hu huv hupper hlower htime hmetric γ hγ
  have hstay := H.mapsTo_common_compact_set_of_sum_stageRegularizedAction_lt first last hle f hf hinj K hK
    hcross hu huv hupper hlower S g hμ hr hmetric hcompare (fun j => f j ∘ γ)
    (fun j => ((hf j).contMDiff.of_le (by norm_num)).comp hγ) hint
    (fun j t ht => hscalar j t ht (γ t)) x hx hfront
    (by change f ⟨last, hle, le_rfl⟩ (γ u) = _; rw [hstart])
    (by
      intro i hi hl
      obtain ⟨z, _, hz, hzg⟩ := hcross i hi hl (γ (Real.sqrt (T - H.time i.succ)))
      exact ⟨z, hz, hzg⟩) (hsum.trans_lt hact)
  exact H.mapsTo_of_stage_projections_mem first last hle f hinj K hu
    (H.time_le_of_mem_stageDomain hlower) hupper.2 γ hstay

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_lRegularizedMinC1_of_action_lt_history_escape_barrier
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (f : (j : H.StageInterval first last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j))
    (hinj : ∀ j, Function.Injective (f j)) (K : Set X) (hK : IsCompact K)
    (hcross : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last), ∀ z : X,
      (H.event i).RegularCrossing (f ⟨i.castSucc, hi, i.castSucc_le_succ.trans hl⟩ z)
        (f ⟨i.succ, hi.trans i.castSucc_le_succ, hl⟩ z))
    {T u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hupper : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last))
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D) (hS : IsSolutionOn S)
    (hreg : ∀ t ∈ Icc u v, T - t ^ 2 ∈ D.regular)
    (g : SmoothRiemannianMetric ThreeModel X) {μ B r : ℝ} (hμ : 0 ≤ μ) (hr : 0 < r)
    (hmetric : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      S.base.metric (T - t ^ 2) = localPullMetric (H.stageMetric j.val (T - t ^ 2)) (f j) (hf j))
    (hcompare : ∀ t ∈ Ioo u v, ∀ z ∈ K, ∀ w : TangentSpace ThreeModel z,
      μ * g.inner z w w ≤ (S.base.metric (T - t ^ 2)).inner z w w)
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      ∀ z : X, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) (f j z))
    (x : X) (hx : x ∈ interior K)
    (hfront : ∀ z ∈ frontier K, ENNReal.ofReal r ≤ riemannianEDistOf g x z)
    (y : X) (γ : ℝ → X) (hγ : ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 γ)
    (hstart : γ u = x) (hend : γ v = y)
    (hact : lRegularizedAction S T γ u v <
      μ * r ^ 2 / (2 * (v - u)) - (2 * B / 3) * (v ^ 3 - u ^ 3)) :
    ∃ η : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 η ∧ η u = x ∧ η v = y ∧
      MapsTo η (Icc u v) K ∧ lRegularizedAction S T η u v ≤ lRegularizedAction S T γ u v ∧
      ∀ δ : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 δ → δ u = x → δ v = y →
        lRegularizedAction S T η u v ≤ lRegularizedAction S T δ u v := by
  let jlast : H.StageInterval first last := ⟨last, hle, le_rfl⟩
  have hemb : _root_.Topology.IsOpenEmbedding (f jlast) :=
    .of_continuous_injective_isOpenMap (hf jlast).contMDiff.continuous (hinj jlast) (hf jlast).isOpenMap
  let : SecondCountableTopology (H.stage last).Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact ThreeSpace (H.stage last).Carrier
  let : SecondCountableTopology X := hemb.toIsEmbedding.secondCountableTopology
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ThreeSpace X
  let : SigmaCompactSpace X := inferInstance
  let : _root_.TopologicalSpace.MetrizableSpace X := Manifold.metrizableSpace ThreeModel X
  let : MetricSpace X := _root_.TopologicalSpace.metrizableSpaceMetric X
  have hconf : ∀ α : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 α → α u = x → α v = y →
      lRegularizedAction S T α u v ≤ lRegularizedAction S T γ u v → MapsTo α (Icc u v) K := by
    intro α hα hαstart _ hαact
    exact H.mapsTo_of_lRegularizedAction_lt_history_escape_barrier first last hle f hf hinj K hK hcross
      hu huv.le hupper hlower S hS (fun t ht => D.regular_subset (hreg t ht)) g hμ hr hmetric hcompare
      hscalar x hx hfront α hα hαstart (hαact.trans_lt hact)
  obtain ⟨η, hη, hηu, hηv, hηK, hmin⟩ := exists_lRegularizedMinC1_of_compact_action_sublevel
    S hS T huv hreg x y γ hγ hstart hend K hK hconf
  exact ⟨η, hη, hηu, hηv, hηK, hmin γ hγ hstart hend, hmin⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end


noncomputable section
open Set Manifold MeasureTheory
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u v

section

variable {X : Type v} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
  [IsManifold ThreeModel ∞ X] [T2Space X]

theorem sum_stageRegularizedAction_ge_of_leaves_closed_set_on_terminal_prefix_of_curvature_bound
    (H : ObservedHistory.{u}) (first control last : Fin (H.eventCount + 1))
    (hfirst : first ≤ control) (hcontrol : control ≤ last)
    (f : (j : H.StageInterval control last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j))
    (hinj : ∀ j, Function.Injective (f j))
    (hcross : ∀ (i : Fin H.eventCount) (hi : control ≤ i.castSucc) (hl : i.succ ≤ last), ∀ x : X,
      (H.event i).RegularCrossing
        (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ x)
        (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ x))
    (T v w C r B : ℝ) (hw : 0 < w) (hwv : w ≤ v) (hr : 0 ≤ r) (hB : 0 ≤ B)
    (S : SolutionOn (I := ThreeModel) (M := X)
      (RealTimeInterval.closed (T - w ^ 2) T (sub_le_self _ (sq_nonneg w))))
    (hS : IsSolutionOn S)
    (hupper : T ∈ Icc (H.time last) (H.stageEndTime last))
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    (hcontrolled : T - w ^ 2 ∈ H.stageDomain control)
    (hmetric : ∀ j : H.StageInterval control last, ∀ t ∈ Ico (T - w ^ 2) T,
      t ∈ H.stageDomain j.val →
        S.base.metric t = localPullMetric (H.stageMetric j.val t) (f j) (hf j))
    (hRm : ∀ t ∈ Icc (T - w ^ 2) T, ∀ x : X,
      normSq0S (S.base.metric t) x 4 (S.base.rm04 t x) ≤ C)
    (K : Set X) (hK : IsCompact K) (xRecent : X) (hxRecent : xRecent ∈ interior K)
    (hseparation : ∀ x ∈ frontier K,
      ENNReal.ofReal r ≤ riemannianEDistOf (S.base.metric T) xRecent x)
    (α : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier)
    (hα : ∀ j, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 (α j))
    (hint : ∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val T (α j)) volume
      (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val))
    (hscalar : ∀ j, ∀ t ∈ Ioo
      (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val),
      -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) (α j t))
    (hrecent : α ⟨last, hfirst.trans hcontrol, le_rfl⟩ 0 =
      f ⟨last, hcontrol, le_rfl⟩ xRecent)
    (hnode : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last),
      ∃ z : (H.event i).old,
        z.val.val = α ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩
          (Real.sqrt (T - H.time i.succ)) ∧
        (H.event i).oldOutput z = α ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩
          (Real.sqrt (T - H.time i.succ)))
    (hexit : ∃ j : H.StageInterval control last,
      ¬ MapsTo (α ⟨j.val, hfirst.trans j.property.1, j.property.2⟩)
        (Icc (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T w j.val)) (f j '' K)) :
    Real.exp (-(18 * Real.sqrt C * w ^ 2)) * r ^ 2 / (2 * w) -
      18 * Real.sqrt C * w ^ 3 - (2 * B / 3) * v ^ 3 ≤
        ∑ j : H.StageInterval first last, H.stageRegularizedAction j.val T (α j)
          (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val) := by
  have hfopen (j : H.StageInterval control last) : _root_.Topology.IsOpenEmbedding (f j) :=
    .of_continuous_injective_isOpenMap (hf j).contMDiff.continuous (hinj j) (hf j).isOpenMap
  let αc (j : H.StageInterval control last) := α ⟨j.val, hfirst.trans j.property.1, j.property.2⟩
  have hupper0 : T - (0 : ℝ) ^ 2 ∈ Icc (H.time last) (H.stageEndTime last) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), sub_zero] using hupper
  have hpole : αc ⟨last, hcontrol, le_rfl⟩ 0 ∈ interior (f ⟨last, hcontrol, le_rfl⟩ '' K) := by
    rw [DifferentialGeometry.Topology.Embedding.image_interior_of_isOpenEmbedding
      (hfopen ⟨last, hcontrol, le_rfl⟩) K |>.symm]
    exact ⟨xRecent, hxRecent, hrecent.symm⟩
  obtain ⟨first', hcfirst, hlast, τ, xPast, yRecent, hτ, hxPast, _, hphysical,
      hstay, hpast, hrecent', hnode'⟩ :=
    H.exists_confined_terminal_prefix_of_nonconfinement control last hcontrol f hfopen K hK
      (fun i hi hl x _ => hcross i hi hl x) le_rfl hw.le hupper0 hcontrolled αc
      (fun j => (hα ⟨j.val, hfirst.trans j.property.1, j.property.2⟩).continuous.continuousOn)
      hpole (fun i hi hl => hnode i (hfirst.trans hi) hl) hexit
  have hτpos : 0 < τ := hτ.1
  have hyRecent : yRecent = xRecent :=
    hinj ⟨last, hcontrol, le_rfl⟩ (hrecent'.trans hrecent)
  subst yRecent
  let fc (j : H.StageInterval first' last) := f ⟨j.val, hcfirst.trans j.property.1, j.property.2⟩
  let α' (j : H.StageInterval first' last) :=
    α ⟨j.val, (hfirst.trans hcfirst).trans j.property.1, j.property.2⟩
  have hsq : τ ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ hτ.1.le hτ.2.le 2
  let S' := S.timeRestrict
    (RealTimeInterval.closed (T - τ ^ 2) T (sub_le_self _ (sq_nonneg τ)))
  have hS' : IsSolutionOn S' := isSolutionOn_timeRestrict hS
    (Icc_subset_Icc (sub_le_sub_left hsq T) le_rfl)
    (Ioo_subset_Ioo (sub_le_sub_left hsq T) le_rfl)
  have hbound := H.sum_stageRegularizedAction_ge_of_confined_curves_of_curvature_bound
    first' last hlast fc (fun j => hf ⟨j.val, hcfirst.trans j.property.1, j.property.2⟩)
    (fun j => hinj ⟨j.val, hcfirst.trans j.property.1, j.property.2⟩)
    (fun i hi hl => hcross i (hcfirst.trans hi) hl) T τ C r hτ.1 hr S' hS'
    hupper hphysical ?_ ?_ α'
    (fun j => hα ⟨j.val, (hfirst.trans hcfirst).trans j.property.1, j.property.2⟩)
    (fun j t ht => by obtain ⟨x, _, hx⟩ := hstay j ht; exact ⟨x, hx⟩)
    hnode' xRecent xPast hrecent'.symm hpast.symm (hseparation xPast hxPast)
  · have haccount := H.sum_stageRegularizedAction_subinterval_le_of_scalar_lower_bound
      (hfirst.trans hcfirst) hlast le_rfl (T := T) (u := 0) (a := 0) (b := τ) (v := v)
      le_rfl le_rfl hτ.1.le (hτ.2.le.trans hwv) hupper0 hlower hupper0 hphysical α hint hscalar
    have hcoef : 0 ≤ 18 * Real.sqrt C := by positivity
    have hcube : τ ^ 3 ≤ w ^ 3 := pow_le_pow_left₀ hτ.1.le hτ.2.le 3
    have hkinetic : Real.exp (-(18 * Real.sqrt C * w ^ 2)) * r ^ 2 / (2 * w) ≤
        Real.exp (-(18 * Real.sqrt C * τ ^ 2)) * r ^ 2 / (2 * τ) := by
      apply le_trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (neg_le_neg (mul_le_mul_of_nonneg_left hsq hcoef))) (sq_nonneg r))
        (by positivity : 0 ≤ 2 * w))
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [hτ.2])
    have hnegative := mul_le_mul_of_nonneg_left hcube hcoef
    have hcorrection : 0 ≤ (2 * B / 3) * τ ^ 3 := by positivity
    dsimp only [α', αc] at hbound
    simp only [zero_pow (by decide : 3 ≠ 0), sub_zero] at haccount
    linarith
  · intro j t ht
    have hb := H.regularizedStage_bounds (T := T) le_rfl hτ.1.le hupper0 hphysical j
    have ht0 : 0 < t := hb.1.trans_lt ht.1
    have htt : t ≤ τ := ht.2.le.trans hb.2.2
    have htsq : t ^ 2 ≤ w ^ 2 := (pow_le_pow_left₀ ht0.le htt 2).trans hsq
    exact hmetric ⟨j.val, hcfirst.trans j.property.1, j.property.2⟩ (T - t ^ 2)
      ⟨sub_le_sub_left htsq T, sub_lt_self T (sq_pos_of_pos ht0)⟩
      (H.mapsTo_regularizedStage_Ioo T 0 τ j.val ht)
  · intro t ht x
    exact hRm t ⟨(sub_le_sub_left hsq T).trans ht.1, ht.2⟩ x

end

theorem exists_uniform_time_sum_stageRegularizedAction_gt_of_leaves_closed_set_on_terminal_prefix_of_curvature_bound
    (Λ B E C r : ℝ) (hB : 0 ≤ B) (hE : 0 ≤ E) (hr : 0 < r) :
    ∃ w₀ : ℝ, 0 < w₀ ∧
    ∀ (X : Type v) [TopologicalSpace X] [ChartedSpace ThreeSpace X]
      [IsManifold ThreeModel ∞ X] [T2Space X]
      (H : ObservedHistory.{u}) (first control last : Fin (H.eventCount + 1))
      (hfirst : first ≤ control) (hcontrol : control ≤ last)
      (f : (j : H.StageInterval control last) → X → (H.stage j.val).Carrier)
      (hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j)),
      (∀ j, Function.Injective (f j)) →
      (∀ (i : Fin H.eventCount) (hi : control ≤ i.castSucc) (hl : i.succ ≤ last), ∀ x : X,
        (H.event i).RegularCrossing
          (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ x)
          (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ x)) →
      ∀ (T v w : ℝ), 0 < w → w ≤ w₀ → w ≤ v → v ≤ E →
      ∀ (S : SolutionOn (I := ThreeModel) (M := X)
        (RealTimeInterval.closed (T - w ^ 2) T (sub_le_self _ (sq_nonneg w)))),
      IsSolutionOn S →
      T ∈ Icc (H.time last) (H.stageEndTime last) →
      T - v ^ 2 ∈ H.stageDomain first →
      T - w ^ 2 ∈ H.stageDomain control →
      (∀ j : H.StageInterval control last, ∀ t ∈ Ico (T - w ^ 2) T,
        t ∈ H.stageDomain j.val →
          S.base.metric t = localPullMetric (H.stageMetric j.val t) (f j) (hf j)) →
      (∀ t ∈ Icc (T - w ^ 2) T, ∀ x : X,
        normSq0S (S.base.metric t) x 4 (S.base.rm04 t x) ≤ C) →
      ∀ (K : Set X), IsCompact K → ∀ (xRecent : X), xRecent ∈ interior K →
      (∀ x ∈ frontier K,
        ENNReal.ofReal r ≤ riemannianEDistOf (S.base.metric T) xRecent x) →
      ∀ (α : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier),
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 (α j)) →
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val T (α j)) volume
        (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val)) →
      (∀ j, ∀ t ∈ Ioo
        (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val),
        -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) (α j t)) →
      α ⟨last, hfirst.trans hcontrol, le_rfl⟩ 0 =
        f ⟨last, hcontrol, le_rfl⟩ xRecent →
      (∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last),
        ∃ z : (H.event i).old,
          z.val.val = α ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩
            (Real.sqrt (T - H.time i.succ)) ∧
          (H.event i).oldOutput z = α ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩
            (Real.sqrt (T - H.time i.succ))) →
      (∃ j : H.StageInterval control last,
        ¬ MapsTo (α ⟨j.val, hfirst.trans j.property.1, j.property.2⟩)
          (Icc (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T w j.val)) (f j '' K)) →
      Λ < ∑ j : H.StageInterval first last, H.stageRegularizedAction j.val T (α j)
        (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val) := by
  let k := 18 * Real.sqrt C
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  let P := max Λ 0 + k + (2 * B / 3) * E ^ 3 + 1
  have hP : 0 < P := by dsimp only [P]; positivity
  have hcut : 0 < Real.exp (-k) * r ^ 2 / (2 * P) := by positivity
  refine ⟨min 1 (Real.exp (-k) * r ^ 2 / (2 * P)), lt_min zero_lt_one hcut, ?_⟩
  intro X _ _ _ _ H first control last hfirst hcontrol f hf hinj hcross
    T v w hw hww hwv hvE S hS hupper hlower hcontrolled hmetric hRm K hK xRecent hxRecent
    hseparation α hα hint hscalar hrecent hnode hexit
  have hw1 : w ≤ 1 := hww.trans (min_le_left _ _)
  have hwcut : w ≤ Real.exp (-k) * r ^ 2 / (2 * P) := hww.trans (min_le_right _ _)
  have hw2 : w ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hw.le hw1 2
  have hw3 : w ^ 3 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hw.le hw1 3
  have hv0 : 0 ≤ v := hw.le.trans hwv
  have hv3 : v ^ 3 ≤ E ^ 3 := pow_le_pow_left₀ hv0 hvE 3
  have hratio : P ≤ Real.exp (-k) * r ^ 2 / (2 * w) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * w)).mpr
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * P)).mp hwcut
    nlinarith
  have hexp : Real.exp (-k) ≤ Real.exp (-(k * w ^ 2)) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left hw2 hk
    linarith
  have hkinetic : P ≤ Real.exp (-(k * w ^ 2)) * r ^ 2 / (2 * w) :=
    hratio.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hexp (sq_nonneg r)) (by positivity))
  have hlocal : k * w ^ 3 ≤ k := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hw3 hk
  have hglobal : (2 * B / 3) * v ^ 3 ≤ (2 * B / 3) * E ^ 3 :=
    mul_le_mul_of_nonneg_left hv3 (by positivity)
  have hlarge : Λ < Real.exp (-(k * w ^ 2)) * r ^ 2 / (2 * w) -
      k * w ^ 3 - (2 * B / 3) * v ^ 3 := by
    dsimp only [P] at hkinetic
    linarith [le_max_left Λ 0]
  exact hlarge.trans_le
    (H.sum_stageRegularizedAction_ge_of_leaves_closed_set_on_terminal_prefix_of_curvature_bound
      first control last hfirst hcontrol f hf hinj hcross T v w C r B hw hwv hr.le hB
      S hS hupper hlower hcontrolled hmetric hRm K hK xRecent hxRecent hseparation
      α hα hint hscalar hrecent hnode hexit)


theorem exists_uniform_time_sum_stageRegularizedAction_gt_of_point_outside_controlled_image
    (Lambda B E C r : ℝ) (hB : 0 ≤ B) (hE : 0 ≤ E) (hr : 0 < r) :
    ∃ w₀ : ℝ, 0 < w₀ ∧
      ∀ (X : Type v) [TopologicalSpace X] [ChartedSpace ThreeSpace X]
        [IsManifold ThreeModel ∞ X] [T2Space X]
        (H : ObservedHistory.{u}) (first control last : Fin (H.eventCount + 1))
        (hcontrol : control ≤ last)
        (f : (j : H.StageInterval control last) → X → (H.stage j.val).Carrier)
        (hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j)),
      (∀ j, Function.Injective (f j)) →
      (∀ (i : Fin H.eventCount) (hi : control ≤ i.castSucc) (hl : i.succ ≤ last), ∀ x : X,
        (H.event i).RegularCrossing
          (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ x)
          (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ x)) →
      ∀ (T R v τ : ℝ), 0 < τ → τ ≤ w₀ → τ ≤ R → τ ≤ v → v ≤ E →
      ∀ (j : H.StageInterval control last) (hfirst : first ≤ j.val)
        (S : SolutionOn (I := ThreeModel) (M := X)
          (RealTimeInterval.closed (T - R ^ 2) T (sub_le_self _ (sq_nonneg R)))),
      IsSolutionOn S → T ∈ Icc (H.time last) (H.stageEndTime last) →
      T - v ^ 2 ∈ H.stageDomain first → T - τ ^ 2 ∈ H.stageDomain j.val →
      (∀ k : H.StageInterval control last, ∀ t ∈ Ico (T - R ^ 2) T,
        t ∈ H.stageDomain k.val →
          S.base.metric t = localPullMetric (H.stageMetric k.val t) (f k) (hf k)) →
      (∀ t ∈ Icc (T - R ^ 2) T, ∀ x : X,
        normSq0S (S.base.metric t) x 4 (S.base.rm04 t x) ≤ C) →
      ∀ (K : Set X), IsCompact K → ∀ (xRecent : X), xRecent ∈ interior K →
      (∀ x ∈ frontier K,
        ENNReal.ofReal r ≤ riemannianEDistOf (S.base.metric T) xRecent x) →
      ∀ alpha : (k : H.StageInterval first last) → ℝ → (H.stage k.val).Carrier,
      (∀ k, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 (alpha k)) →
      (∀ k, IntervalIntegrable (H.stageRegularizedLagrangian k.val T (alpha k)) volume
        (H.regularizedStageStart T 0 k.val) (H.regularizedStageEnd T v k.val)) →
      (∀ k, ∀ t ∈ Ioo
        (H.regularizedStageStart T 0 k.val) (H.regularizedStageEnd T v k.val),
        -B ≤ metricScalarAt (H.stageMetric k.val (T - t ^ 2)) (alpha k t)) →
      alpha ⟨last, hfirst.trans j.property.2, le_rfl⟩ 0 =
        f ⟨last, hcontrol, le_rfl⟩ xRecent →
      (∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last),
        ∃ z : (H.event i).old,
          z.val.val = alpha ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩
            (Real.sqrt (T - H.time i.succ)) ∧
          (H.event i).oldOutput z = alpha ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩
            (Real.sqrt (T - H.time i.succ))) →
      alpha ⟨j.val, hfirst, j.property.2⟩ τ ∉ f j '' K →
      Lambda < ∑ k : H.StageInterval first last, H.stageRegularizedAction k.val T (alpha k)
        (H.regularizedStageStart T 0 k.val) (H.regularizedStageEnd T v k.val) := by
  obtain ⟨w₀, hw₀, hmodel⟩ :=
    exists_uniform_time_sum_stageRegularizedAction_gt_of_leaves_closed_set_on_terminal_prefix_of_curvature_bound
      Lambda B E C r hB hE hr
  refine ⟨w₀, hw₀, ?_⟩
  intro X _ _ _ _ H first control last hcontrol f hf hinj hcross T R v τ hτ hτw hτR hτv hvE
    j hfirst S hS hupper hlower hphysical hmetric hRm K hK xRecent hxRecent hseparation
    alpha halpha hint hscalar hrecent hnode hout
  have hsq : τ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hτ.le hτR 2
  let S' := S.timeRestrict
    (RealTimeInterval.closed (T - τ ^ 2) T (sub_le_self _ (sq_nonneg τ)))
  have hS' : IsSolutionOn S' := isSolutionOn_timeRestrict hS
    (Icc_subset_Icc (sub_le_sub_left hsq T) le_rfl)
    (Ioo_subset_Ioo (sub_le_sub_left hsq T) le_rfl)
  let f' (k : H.StageInterval j.val last) :=
    f ⟨k.val, j.property.1.trans k.property.1, k.property.2⟩
  apply hmodel X H first j.val last hfirst j.property.2 f'
    (fun k => hf ⟨k.val, j.property.1.trans k.property.1, k.property.2⟩)
    (fun k => hinj ⟨k.val, j.property.1.trans k.property.1, k.property.2⟩)
    (fun i hi hl => hcross i (j.property.1.trans hi) hl)
    T v τ hτ hτw hτv hvE S' hS' hupper hlower hphysical
    (fun k t ht hstage => hmetric
      ⟨k.val, j.property.1.trans k.property.1, k.property.2⟩ t
      ⟨(sub_le_sub_left hsq T).trans ht.1, ht.2⟩ hstage)
    (fun t ht x => hRm t ⟨(sub_le_sub_left hsq T).trans ht.1, ht.2⟩ x)
    K hK xRecent hxRecent hseparation alpha halpha hint hscalar hrecent hnode
  refine ⟨⟨j.val, le_rfl, j.property.2⟩, ?_⟩
  intro hstay
  apply hout
  apply hstay
  have hupper0 : T - (0 : ℝ) ^ 2 ∈ Icc (H.time last) (H.stageEndTime last) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), sub_zero] using hupper
  have hb := H.regularizedStage_bounds le_rfl hτ.le hupper0 hphysical
    (⟨j.val, le_rfl, j.property.2⟩ : H.StageInterval j.val last)
  rw [H.regularizedStageEnd_eq_of_mem_stageDomain hτ.le hphysical] at hb ⊢
  exact ⟨hb.2.1, le_rfl⟩
end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

noncomputable section
open Set
namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory
universe u
variable (H : ObservedHistory.{u})

theorem mapsTo_regularizedStage_Ioo_Ioo (T u v : ℝ) (j : Fin (H.eventCount + 1)) :
    MapsTo (fun t : ℝ => T - t ^ 2)
      (Ioo (H.regularizedStageStart T u j) (H.regularizedStageEnd T v j))
      (Ioo (H.time j) (H.stageEndTime j)) := by
  intro t ht
  have ht0 : 0 ≤ t := (Real.sqrt_nonneg _).trans ht.1.le
  have hlo : T - min (T - u ^ 2) (H.stageEndTime j) < t ^ 2 := by
    have hnn : 0 ≤ T - min (T - u ^ 2) (H.stageEndTime j) := by
      have hh := min_le_left (T - u ^ 2) (H.stageEndTime j)
      linarith [sq_nonneg u]
    exact (Real.sqrt_lt hnn ht0).mp ht.1
  have hhi : t ^ 2 < T - max (T - v ^ 2) (H.time j) := (Real.lt_sqrt ht0).mp ht.2
  constructor
  · have hjmax := le_max_right (T - v ^ 2) (H.time j)
    linarith
  · have hminend := min_le_right (T - u ^ 2) (H.stageEndTime j)
    linarith

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory
end

noncomputable section
open Set Filter
open scoped Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u
variable (H : ObservedHistory.{u})

theorem eventually_mem_stageDomain_of_backward_clock_mem_Ioo
    (j : Fin (H.eventCount + 1)) {T v : ℝ}
    (hv : T - v ^ 2 ∈ Ioo (H.time j) (H.stageEndTime j)) :
    ∀ᶠ w in 𝓝 v, T - w ^ 2 ∈ H.stageDomain j := by
  have hc : ContinuousAt (fun w : ℝ => T - w ^ 2) v :=
    continuousAt_const.sub (continuousAt_id.pow 2)
  filter_upwards [hc.eventually (Ioo_mem_nhds hv.1 hv.2)] with w hw
  exact H.mem_stageDomain_of_mem_Ioo hw

theorem eventually_activeStage_eq_of_backward_clock_mem_Ioo
    (j : Fin (H.eventCount + 1)) {T v : ℝ}
    (hv : T - v ^ 2 ∈ Ioo (H.time j) (H.stageEndTime j)) :
    ∀ᶠ w in 𝓝 v, ∀ hw : T - w ^ 2 ∈ Icc 0 H.horizon,
      H.activeStage ⟨T - w ^ 2, hw⟩ = j := by
  filter_upwards [H.eventually_mem_stageDomain_of_backward_clock_mem_Ioo j hv] with w hw
  intro hrange
  exact (H.mem_stageDomain_iff ⟨T - w ^ 2, hrange⟩ j).mp hw

theorem eventually_activeStage_eq_of_backward_clock_event
    (i : Fin H.eventCount) {T v : ℝ} (hv : 0 < v)
    (hevent : T - v ^ 2 = H.time i.succ) :
    ∀ᶠ w in 𝓝 v, ∀ hw : T - w ^ 2 ∈ Icc 0 H.horizon,
      H.activeStage ⟨T - w ^ 2, hw⟩ = if w ≤ v then i.succ else i.castSucc := by
  have hc : ContinuousAt (fun w : ℝ => T - w ^ 2) v :=
    continuousAt_const.sub (continuousAt_id.pow 2)
  have hlo : ∀ᶠ w in 𝓝 v, H.time i.castSucc < T - w ^ 2 :=
    hc.eventually_const_lt (by
      change H.time i.castSucc < T - v ^ 2
      rw [hevent]
      exact H.time_strictMono i.castSucc_lt_succ)
  have hnew : ∀ᶠ w in 𝓝 v, ∀ hw : T - w ^ 2 ∈ Icc 0 H.horizon,
      H.time i.succ ≤ T - w ^ 2 → T - w ^ 2 ∈ H.stageDomain i.succ := by
    rcases Fin.eq_castSucc_or_eq_last i.succ with ⟨j, hj⟩ | hj
    · have hbound : T - v ^ 2 < H.time j.succ := by
        rw [hevent, hj]
        exact H.time_strictMono j.castSucc_lt_succ
      filter_upwards [hc.eventually_lt_const hbound] with w hw
      intro hrange hle
      rw [hj, stageDomain, Fin.lastCases_castSucc]
      exact ⟨hj ▸ hle, hw⟩
    · filter_upwards [] with w
      intro hrange hle
      rw [hj, stageDomain, Fin.lastCases_last]
      exact ⟨hj ▸ hle, hrange.2⟩
  filter_upwards [eventually_gt_nhds hv, hlo, hnew] with w hwpos hwlo hwnew
  intro hrange
  split_ifs with hwv
  · apply (H.mem_stageDomain_iff ⟨T - w ^ 2, hrange⟩ i.succ).mp
    apply hwnew hrange
    have hsq := pow_le_pow_left₀ hwpos.le hwv 2
    linarith
  · apply (H.mem_stageDomain_iff ⟨T - w ^ 2, hrange⟩ i.castSucc).mp
    rw [stageDomain, Fin.lastCases_castSucc]
    refine ⟨hwlo.le, ?_⟩
    have hsq : v ^ 2 < w ^ 2 := by nlinarith [lt_of_not_ge hwv]
    linarith

theorem eventually_activeStage_eq_zero_of_backward_clock_eq_zero
    {T v : ℝ} (hv : T - v ^ 2 = 0) :
    ∀ᶠ w in 𝓝 v, ∀ hw : T - w ^ 2 ∈ Icc 0 H.horizon,
      H.activeStage ⟨T - w ^ 2, hw⟩ = 0 := by
  rcases Nat.eq_zero_or_pos H.eventCount with hzero | hpos
  · filter_upwards [] with w
    intro hrange
    apply Fin.ext
    have hbound := (H.activeStage ⟨T - w ^ 2, hrange⟩).isLt
    simp only [hzero] at hbound
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hbound)
  · let i : Fin H.eventCount := ⟨0, hpos⟩
    have hi : i.castSucc = 0 := Fin.ext rfl
    have hc : ContinuousAt (fun w : ℝ => T - w ^ 2) v :=
      continuousAt_const.sub (continuousAt_id.pow 2)
    have hbound : T - v ^ 2 < H.time i.succ := by
      rw [hv, ← H.time_zero, ← hi]
      exact H.time_strictMono i.castSucc_lt_succ
    filter_upwards [hc.eventually_lt_const hbound] with w hw
    intro hrange
    apply (H.mem_stageDomain_iff ⟨T - w ^ 2, hrange⟩ 0).mp
    rw [← hi, stageDomain, Fin.lastCases_castSucc]
    exact ⟨by simpa only [hi, H.time_zero] using hrange.1, hw⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/Action/Basic.lean ======
