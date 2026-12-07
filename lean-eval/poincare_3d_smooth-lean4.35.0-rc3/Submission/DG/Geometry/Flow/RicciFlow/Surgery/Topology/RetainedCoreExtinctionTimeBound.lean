-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ComponentFlow.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/FaceLimit.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/EssentialClass.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/ClassWidth.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/ActualWidth.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/TowerExtinctionHorizon.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/TowerWidthExtinction.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/ObservedWidthDini.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/ExtinctionTimeBound.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/RetainedCoreUniformRecords.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/RetainedCoreExtinctionTimeBound.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.History
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.ChildParent
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.OrderClosed
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.Width.ClassWidth
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.FreeLoopClass
import Mathlib.Analysis.Calculus.Deriv.Slope
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.Families.Deformation
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.Width.PlateauBridge
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.BackgroundBounds
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.Families.ObservedComparisonRecord
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Restriction
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreTower
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCorePresentation
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.Families.SlabScalarLowerBarrier

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ComponentFlow.lean ======
section


noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open Surgery.Topology
namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
universe u
variable {P : OrientedThreeStage.{u}} {a b : ℝ}

theorem incoming_component_native_solution (G : P.IncomingSlab a b)
    (c : ConnectedComponents P.Carrier) :
    ∃ F : SolutionOn (I := ThreeModel) (M := (P.component c).Carrier)
        (RealTimeInterval.closedOpen a b G.lt),
      DifferentialGeometry.PDE.RicciFlow.IsSolutionOn F ∧
      (∀ t ∈ Ico a b, F.base.metric t = P.componentMetric (G.flow.base.metric t) c) ∧
      (∀ t ∈ Ico a b, ∀ x : (P.component c).Carrier,
        F.base.scalar t x = G.flow.base.scalar t x.1) := by
  let : CompactSpace (P.componentOpen c) := P.component_compact c
  let : T2Space (P.componentOpen c) := (P.component c).hausdorff
  let : IsManifold ThreeModel ∞ (P.componentOpen c) := (P.component c).smooth
  let : SigmaCompactSpace (P.componentOpen c) := inferInstance
  let F : SolutionOn (I := ThreeModel) (M := (P.component c).Carrier)
      (RealTimeInterval.closedOpen a b G.lt) :=
    CheegerGromovCompactness.solutionOnRestrictOpen (I := ThreeModel) (M := P.Carrier)
      (D := RealTimeInterval.closedOpen a b G.lt) G.flow (P.componentOpen c)
  have hF : DifferentialGeometry.PDE.RicciFlow.IsSolutionOn F :=
    CheegerGromovCompactness.isSolutionOn_restrictOpen (I := ThreeModel) (M := P.Carrier)
      (D := RealTimeInterval.closedOpen a b G.lt) G.flow G.equation (P.componentOpen c)
  refine ⟨F, hF, ?_, ?_⟩
  · intro t _
    rfl
  · intro t _ x
    dsimp only [F, CheegerGromovCompactness.solutionOnRestrictOpen, SolutionFamily.scalar]
    exact CheegerGromovCompactness.metricScalarAt_restrictOpen
      (I := ThreeModel) (M := P.Carrier) (G.flow.base.metric t) (P.componentOpen c) x

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ComponentFlow.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/FaceLimit.lean ======
section


noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Families

theorem antitoneOn_Ioo_le_endpoints {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (ha : AntitoneOn f (Ioo a b)) :
    f b ≤ f a := by
  have hmid : ∀ y ∈ Ioo a b, f y ≤ f a := by
    intro y hy
    have hx : a ∈ closure (Ioo a y) := by
      rw [closure_Ioo hy.1.ne]
      exact ⟨le_rfl, hy.1.le⟩
    exact ContinuousWithinAt.closure_le hx continuousWithinAt_const
      ((hf a ⟨le_rfl, hab.le⟩).mono (fun x hx => ⟨hx.1.le, hx.2.le.trans hy.2.le⟩))
      (fun x hx => ha ⟨hx.1, hx.2.trans hy.2⟩ hy hx.2.le)
  have hb : b ∈ closure (Ioo a b) := by
    rw [closure_Ioo hab.ne]
    exact ⟨hab.le, le_rfl⟩
  exact ContinuousWithinAt.closure_le hb
    ((hf b ⟨hab.le, le_rfl⟩).mono Ioo_subset_Icc_self)
    continuousWithinAt_const hmid

private theorem primitive_cont {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun t => ∫ r in a..t, f r) (Icc a b) := by
  intro t ht
  let : Fact (t ∈ Icc a b) := ⟨ht⟩
  have hi : IntervalIntegrable f volume a t :=
    (hf.mono (uIcc_subset_Icc ⟨le_rfl, ht.1.trans ht.2⟩ ht)).intervalIntegrable
  have hm : StronglyMeasurableAtFilter f (𝓝[Icc a b] t) volume :=
    ⟨Icc a b, self_mem_nhdsWithin, hf.aestronglyMeasurable measurableSet_Icc⟩
  exact (intervalIntegral.integral_hasDerivWithinAt_right hi hm (hf t ht)).continuousWithinAt

theorem weighted_comparison_le_endpoints {rho w : ℝ → ℝ} {a b k : ℝ} (hab : a < b)
    (hrho : ContinuousOn rho (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hint : AntitoneOn
      (fun t => Real.exp (∫ r in a..t, rho r) * w t +
        k * ∫ v in a..t, Real.exp (∫ r in a..v, rho r)) (Ioo a b)) :
    Real.exp (∫ r in a..b, rho r) * w b ≤
      w a - k * ∫ v in a..b, Real.exp (∫ r in a..v, rho r) := by
  have hi : ContinuousOn (fun t => Real.exp (∫ r in a..t, rho r)) (Icc a b) :=
    Real.continuous_exp.comp_continuousOn (primitive_cont hrho)
  have hc := (hi.mul hw).add ((primitive_cont hi).const_mul k)
  have he := antitoneOn_Ioo_le_endpoints hab hc hint
  change Real.exp (∫ r in a..b, rho r) * w b +
      k * (∫ v in a..b, Real.exp (∫ r in a..v, rho r)) ≤
    Real.exp (∫ r in a..a, rho r) * w a +
      k * (∫ v in a..a, Real.exp (∫ r in a..v, rho r)) at he
  simp only [intervalIntegral.integral_same, Real.exp_zero, one_mul, mul_zero, add_zero] at he
  linarith

theorem integrated_comparison_le_endpoints {rho w : ℝ → ℝ} {a b k : ℝ} (hab : a < b)
    (hrho : ContinuousOn rho (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hint : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo s b,
      Real.exp (∫ r in s..t, rho r) * w t ≤
        w s - k * ∫ v in s..t, Real.exp (∫ r in s..v, rho r)) :
    Real.exp (∫ r in a..b, rho r) * w b ≤
      w a - k * ∫ v in a..b, Real.exp (∫ r in a..v, rho r) := by
  let F : ℝ → ℝ → ℝ := fun s t => Real.exp (∫ r in s..t, rho r)
  have hInt {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
      IntervalIntegrable rho volume s t :=
    (hrho.mono (uIcc_subset_Icc hs ht)).intervalIntegrable
  have hFcont : ContinuousOn (F a) (Icc a b) :=
    Real.continuous_exp.comp_continuousOn (primitive_cont hrho)
  have hFInt {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
      IntervalIntegrable (F a) volume s t :=
    (hFcont.mono (uIcc_subset_Icc hs ht)).intervalIntegrable
  apply weighted_comparison_le_endpoints hab hrho hw
  intro s hs t ht hst
  rcases eq_or_lt_of_le hst with rfl | hst
  · exact le_rfl
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hs' : s ∈ Icc a b := Ioo_subset_Icc_self hs
  have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hcoc (r : ℝ) (hr : r ∈ Icc s t) : F a r = F a s * F s r := by
    have hr' : r ∈ Icc a b := ⟨hs.1.le.trans hr.1, hr.2.trans ht.2.le⟩
    dsimp only [F]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hInt ha hs') (hInt hs' hr'), Real.exp_add]
  have hJ : (∫ r in a..t, F a r) = (∫ r in a..s, F a r) +
      F a s * ∫ r in s..t, F s r := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hFInt ha hs') (hFInt hs' ht')]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hst.le] at hr
    exact hcoc r hr
  have h := hint s hs t ⟨hst, ht.2⟩
  change F s t * w t ≤ w s - k * ∫ r in s..t, F s r at h
  have hm := mul_le_mul_of_nonneg_left h (Real.exp_pos (∫ r in a..s, rho r)).le
  change F a t * w t + k * (∫ r in a..t, F a r) ≤
    F a s * w s + k * (∫ r in a..s, F a r)
  rw [hcoc t ⟨hst.le, le_rfl⟩, hJ]
  change F a s * (F s t * w t) ≤
    F a s * (w s - k * ∫ r in s..t, F s r) at hm
  nlinarith [hm]

end DifferentialGeometry.PDE.RicciFlow.Extinction.Families
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/FaceLimit.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/EssentialClass.lean ======
section


noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Families

open Surgery.Topology Width

variable {Q : Type*} [TopologicalSpace Q]


def constantContractibleLoops : C(Q, ContractibleContinuousLoop Q) :=
  ⟨fun q => ⟨constantLoops q, isContractibleLoop_constant q⟩,
    constantLoops.continuous.subtype_mk _⟩

def IsEssentialFamilyClass (ξ : FreeContractibleSphereClass Q) : Prop :=
  ∀ f : C(Sphere 2, Q), FreeHomotopyClass.mk (constantContractibleLoops.comp f) ≠ ξ

theorem not_isEssentialFamilyClass_constant (f : C(Sphere 2, Q)) :
    ¬ IsEssentialFamilyClass (FreeHomotopyClass.mk (constantContractibleLoops.comp f)) := by
  intro h
  exact h f rfl

theorem isEssentialFamilyClass_of_pi2_zero
    (hpi2 : ∀ q : Q, Subsingleton (HomotopyGroup (Fin 2) Q q))
    (ξ : FreeContractibleSphereClass Q)
    (hnonnull : ∀ q : Q, ξ ≠ FreeHomotopyClass.mk
      (ContinuousMap.const (Sphere 2)
        (⟨constantLoops q, isContractibleLoop_constant q⟩ : ContractibleContinuousLoop Q))) :
    IsEssentialFamilyClass ξ := by
  intro f hf
  obtain ⟨q, hq⟩ := sphereFamily_homotopic_const_of_pi2_subsingleton hpi2 f
  have hconst : ContinuousMap.Homotopic (constantContractibleLoops.comp f)
      (ContinuousMap.const (Sphere 2)
        (⟨constantLoops q, isContractibleLoop_constant q⟩ : ContractibleContinuousLoop Q)) := by
    exact (ContinuousMap.Homotopic.refl constantContractibleLoops).comp hq
  exact hnonnull q (hf.symm.trans ((FreeHomotopyClass.mk_eq_mk_iff _ _).mpr hconst))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [ChartedSpace H Q] [IsManifold I ∞ Q]
    [hT2 : T2Space Q] [hCompact : CompactSpace Q]
    [hConnected : ConnectedSpace Q] [hBoundary : I.Boundaryless]

include hT2 hCompact hConnected hBoundary

theorem rfs_essential_short_family (g : SmoothRiemannianMetric I Q) :
    ∃ sigma K : ℝ, 0 < sigma ∧ 0 ≤ K ∧
      (∀ (ξ : FreeContractibleSphereClass Q), IsEssentialFamilyClass ξ →
        ∀ Γ : RegularRepresentative (I := I) ξ,
          ∀ ell : ℝ, 0 < ell → ell ≤ sigma →
            ∃ p : Sphere 2, ell ≤ loopLength g (Γ.1 p).1.toContinuousLoop) ∧
      (∀ (γ : ContractibleRegularLoop (I := I) (Q := Q)) (ell : ℝ),
        0 < ell → ell ≤ sigma → loopLength g γ.1.toContinuousLoop < ell →
          regularLeastArea g γ ≤ K * ell ^ 2) := by
  classical
  obtain ⟨sigma, K, hsigma, hK, hfill, hcontract, _⟩ := rfs_short_loop_fillings.{0} g
  refine ⟨sigma, K, hsigma, hK, ?_, ?_⟩
  · intro ξ hξ Γ ell _hell hellsigma
    by_contra hnone
    have hshort : ∀ k, loopLength g (Γ.1 k).1.toContinuousLoop < sigma := by
      intro k
      exact (lt_of_not_ge (fun hk => hnone ⟨k, hk⟩)).trans_le hellsigma
    obtain ⟨F, hzero, hone⟩ := hcontract (Sphere 2) Γ.1 hshort
    let i : C(ContractibleRegularLoop (I := I) (Q := Q), RegularLoop I Q) :=
      ⟨Subtype.val, continuous_subtype_val⟩
    let f : C(Sphere 2, Q) := loopEvaluation.comp (regularLoopInclusion.comp (i.comp Γ.1))
    have hhom : ContinuousMap.Homotopic (contractibleRegularLoopInclusion.comp Γ.1)
        (constantContractibleLoops.comp f) := by
      refine ⟨{
        toFun := fun p => contractibleRegularLoopInclusion (F p)
        continuous_toFun := contractibleRegularLoopInclusion.continuous.comp F.continuous
        map_zero_left := ?_
        map_one_left := ?_ }⟩
      · intro k
        exact congrArg contractibleRegularLoopInclusion (hzero k)
      · intro k
        have h := congrArg contractibleRegularLoopInclusion (hone k)
        convert! h using 1
    exact hξ f (((FreeHomotopyClass.mk_eq_mk_iff _ _).mpr hhom).symm.trans Γ.2)
  · intro γ ell hell hellsigma hshort
    obtain ⟨u, hu⟩ := hfill γ.1.toContinuousLoop (γ.1.isLipschitz g)
      (hshort.trans_le hellsigma)
    have hsq : loopLength g γ.1.toContinuousLoop ^ 2 ≤ ell ^ 2 := by
      nlinarith [loopLength_nonneg g γ.1.toContinuousLoop]
    exact (leastArea_le_competitor g γ.1.toContinuousLoop γ.2
      (γ.1.isLipschitz g) u).trans
      (hu.trans (mul_le_mul_of_nonneg_left hsq hK))

end DifferentialGeometry.PDE.RicciFlow.Extinction.Families
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/EssentialClass.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/ClassWidth.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Families

open Surgery.Topology CurveShortening

private theorem upper_slope_of_comparison {W f : ℝ → ℝ} {a b t L : ℝ}
    (ht : t ∈ Ico a b) (heq : W t = f t)
    (hcompare : ∀ h : ℝ, 0 < h → t + h ≤ b → W (t + h) ≤ f (t + h))
    (hd : HasDerivWithinAt f L (Icc a b) t) :
    ∀ epsilon > 0, ∃ delta > 0, ∀ h ∈ Ioo (0 : ℝ) delta, t + h ≤ b →
      (W (t + h) - W t) / h ≤ L + epsilon := by
  intro epsilon hepsilon
  have hevent := hd.limsup_slope_le (by linarith : L < L + epsilon)
  obtain ⟨delta, hdelta, hclose⟩ := Metric.mem_nhdsWithin_iff.mp hevent
  refine ⟨delta, hdelta, ?_⟩
  intro h hh htb
  have hball : t + h ∈ Metric.ball t delta := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hh.1]
    exact hh.2
  have hwindow : t + h ∈ Icc a b \ {t} := by
    refine ⟨⟨?_, htb⟩, ?_⟩
    · linarith [ht.1, hh.1]
    · simp only [mem_singleton_iff]
      linarith [hh.1]
  have hslope : (f (t + h) - f t) / h < L + epsilon := by
    have hc := hclose ⟨hball, hwindow⟩
    change slope f t (t + h) < L + epsilon at hc
    simpa only [slope, vsub_eq_sub, add_sub_cancel_left, smul_eq_mul,
      div_eq_mul_inv, mul_comm] using hc
  calc
    (W (t + h) - W t) / h ≤ (f (t + h) - f t) / h := by
      rw [heq]
      exact div_le_div_of_nonneg_right (sub_le_sub_right (hcompare h hh.1 htb) _) hh.1.le
    _ ≤ L + epsilon := hslope.le

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    [SigmaCompactSpace Q] [hT2 : T2Space Q] [hCompact : CompactSpace Q]
    [hConnected : ConnectedSpace Q] [hBoundary : I.Boundaryless]
    {D : RealTimeInterval} {a b : ℝ}

include hT2 hCompact hConnected hBoundary

private theorem classWidth_le_affine_familyMaximum_add
    (B : RicciBackground (I := I) (M := Q) D a b)
    (hdim : Module.finrank ℝ E = 3)
    (ξ : FreeContractibleSphereClass Q) (hessential : IsEssentialFamilyClass ξ)
    (Γ : Width.RegularRepresentative (I := I) ξ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Width.classWidth (B.family.metric b) ξ ≤
      affineComparison B.family a b (Width.familyMaximum (B.family.metric a) Γ.1) +
        2 * epsilon := by
  classical
  obtain ⟨sigma, K, hsigma, hK, hlong, hshort⟩ :=
    rfs_essential_short_family (B.family.metric b)
  let ell := min sigma (min 1 (epsilon / (K + 1)))
  have hell : 0 < ell := lt_min hsigma (lt_min (by norm_num) (div_pos hepsilon (by positivity)))
  have hellsigma : ell ≤ sigma := min_le_left _ _
  have hellone : ell ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have helldiv : ell ≤ epsilon / (K + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hsmall : K * ell ^ 2 ≤ epsilon := by
    have hprod : ell * (K + 1) ≤ epsilon := (le_div_iff₀ (by positivity)).mp helldiv
    have hsquare : ell ^ 2 ≤ ell := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hsquare hK
    nlinarith
  obtain ⟨_N, ⟨e⟩⟩ := Width.smoothLoopEmbedding_exists (I := I) (Q := Q)
  obtain ⟨_lambda, _, _, _solutions, deformed, _, _, _, hclass, _, halt⟩ :=
    rfs_family_deformation B hdim e Γ.1 epsilon ell hepsilon hell
  let tb : Icc a b := ⟨b, B.lt.le, le_rfl⟩
  let Γb : Width.RegularRepresentative (I := I) ξ :=
    ⟨deformed tb, (hclass tb).2.trans Γ.2⟩
  have hmono (p : Sphere 2) :
      affineComparison B.family a b (Width.regularLeastArea (B.family.metric a) (Γ.1 p)) ≤
        affineComparison B.family a b (Width.familyMaximum (B.family.metric a) Γ.1) :=
    (affineComparison_strictMono B.family a b).monotone
      (Width.regularLeastArea_le_familyMaximum (B.family.metric a) Γ.1 p)
  obtain ⟨p, hp⟩ := hlong ξ hessential Γb ell hell hellsigma
  have hnonneg : 0 ≤
      affineComparison B.family a b (Width.familyMaximum (B.family.metric a) Γ.1) + epsilon := by
    rcases halt p with hshortp | hlongp
    · exact False.elim ((not_lt_of_ge hp) hshortp)
    · have harea := Width.regularLeastArea_nonneg (B.family.metric b) (Γb.1 p)
      have hm := hmono p
      dsimp only [Γb, tb] at harea
      linarith
  have hmax : Width.familyMaximum (B.family.metric b) Γb.1 ≤
      affineComparison B.family a b (Width.familyMaximum (B.family.metric a) Γ.1) +
        2 * epsilon := by
    obtain ⟨q, hq⟩ := Width.familyMaximum_attained (B.family.metric b) Γb.1
    rw [hq]
    rcases halt q with hshortq | hlongq
    · have harea := (hshort (Γb.1 q) ell hell hellsigma hshortq).trans hsmall
      linarith
    · have hm := hmono q
      change Width.regularLeastArea (B.family.metric b)
        ((deformed ⟨b, B.lt.le, le_rfl⟩) q) ≤ _
      linarith
  exact (Width.classWidth_le_familyMaximum (B.family.metric b) ξ Γb).trans hmax

private theorem integrated_class_width_endpoints
    (B : RicciBackground (I := I) (M := Q) D a b)
    (hdim : Module.finrank ℝ E = 3)
    (ξ : FreeContractibleSphereClass Q) (hessential : IsEssentialFamilyClass ξ) :
    0 ≤ Width.classWidth (B.family.metric b) ξ ∧
      Width.classWidth (B.family.metric b) ξ ≤
        affineComparison B.family a b (Width.classWidth (B.family.metric a) ξ) ∧
      areaIntegratingFactor B.family a b * Width.classWidth (B.family.metric b) ξ ≤
        Width.classWidth (B.family.metric a) ξ -
          2 * Real.pi * ∫ v in a..b, areaIntegratingFactor B.family a v := by
  have hfamily (Γ : Width.RegularRepresentative (I := I) ξ) :
      Width.classWidth (B.family.metric b) ξ ≤
        affineComparison B.family a b (Width.familyMaximum (B.family.metric a) Γ.1) := by
    apply le_of_forall_pos_le_add
    intro epsilon hepsilon
    have h := classWidth_le_affine_familyMaximum_add B hdim ξ hessential Γ
      (div_pos hepsilon (by norm_num) : 0 < epsilon / 2)
    linarith
  have hlower : areaIntegratingFactor B.family a b * Width.classWidth (B.family.metric b) ξ +
      2 * Real.pi * (∫ v in a..b, areaIntegratingFactor B.family a v) ≤
        Width.classWidth (B.family.metric a) ξ := by
    apply le_csInf (Width.representativeMaxima_nonempty (B.family.metric a) ξ)
    rintro _ ⟨Γ, rfl⟩
    have h := (le_inv_mul_iff₀ (areaIntegratingFactor_pos B.family a b)).mp (hfamily Γ)
    linarith
  have hintegrated : areaIntegratingFactor B.family a b * Width.classWidth (B.family.metric b) ξ ≤
      Width.classWidth (B.family.metric a) ξ -
        2 * Real.pi * ∫ v in a..b, areaIntegratingFactor B.family a v := by linarith
  exact ⟨Width.classWidth_nonneg (B.family.metric b) ξ,
    (le_inv_mul_iff₀ (areaIntegratingFactor_pos B.family a b)).mpr hintegrated, hintegrated⟩

theorem rfs_integrated_class_width (B : RicciBackground (I := I) (M := Q) D a b)
    (hdim : Module.finrank ℝ E = 3)
    (ξ : FreeContractibleSphereClass Q) (hessential : IsEssentialFamilyClass ξ) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc s b,
      0 ≤ Width.classWidth (B.family.metric t) ξ ∧
      Width.classWidth (B.family.metric t) ξ ≤
        affineComparison B.family s t (Width.classWidth (B.family.metric s) ξ) ∧
      areaIntegratingFactor B.family s t * Width.classWidth (B.family.metric t) ξ ≤
        Width.classWidth (B.family.metric s) ξ -
          2 * Real.pi * ∫ v in s..t, areaIntegratingFactor B.family s v := by
  intro s hs t ht
  rcases eq_or_lt_of_le ht.1 with hst | hst
  · subst t
    simp only [affineComparison_self, areaIntegratingFactor, intervalIntegral.integral_same,
      mul_zero, Real.exp_zero, one_mul, sub_zero, le_refl, and_true]
    exact Width.classWidth_nonneg (B.family.metric s) ξ
  · let B' : RicciBackground (I := I) (M := Q) D s t :=
      { B with
        lt := hst
        regular := fun u hu => B.regular ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
        ricci_bound := fun u hu => B.ricci_bound u ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
        riemann_bound := fun u hu => B.riemann_bound u ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
        nablaRicci_bound := fun u hu =>
          B.nablaRicci_bound u ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩ }
    exact integrated_class_width_endpoints B' hdim ξ hessential

theorem rfs_smooth_class_width (B : RicciBackground (I := I) (M := Q) D a b)
    (hdim : Module.finrank ℝ E = 3)
    (ξ : FreeContractibleSphereClass Q) (hessential : IsEssentialFamilyClass ξ) :
    ContinuousOn (fun t => Width.classWidth (B.family.metric t) ξ) (Icc a b) ∧
      (∀ t ∈ Ico a b, ∀ epsilon > 0, ∃ delta > 0,
        ∀ h ∈ Ioo (0 : ℝ) delta, t + h ≤ b →
          (Width.classWidth (B.family.metric (t + h)) ξ -
            Width.classWidth (B.family.metric t) ξ) / h ≤
            -2 * Real.pi - halfScalarMinimum B.family t *
              Width.classWidth (B.family.metric t) ξ + epsilon) ∧
      ∀ t ∈ Icc a b, ∀ v ∈ Ioc t b,
        0 < 2 * Real.pi * (∫ u in t..v, areaIntegratingFactor B.family t u) ∧
        2 * Real.pi * (∫ u in t..v, areaIntegratingFactor B.family t u) ≤
          Width.classWidth (B.family.metric t) ξ := by
  have hcomparison := rfs_integrated_class_width B hdim ξ hessential
  refine ⟨?_, ?_, ?_⟩
  · exact (Width.continuousOn_classWidth_metricFamily D B.family.metric B.smooth ξ).mono
      (fun t ht => D.regular_subset (B.regular ht))
  · intro t ht
    have ht' : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
    have hd := (rfs_width_affine_comparison B).1 t ht'
      (Width.classWidth (B.family.metric t) ξ) t ht'
    simp only [affineComparison_self] at hd
    apply upper_slope_of_comparison
      (W := fun u => Width.classWidth (B.family.metric u) ξ)
      (f := fun v => affineComparison B.family t v (Width.classWidth (B.family.metric t) ξ))
      ht (by simp only [affineComparison_self]) ?_ hd
    intro h hh htb
    exact (hcomparison t ht' (t + h) ⟨by linarith, htb⟩).2.1
  · intro t ht v hv
    have hfactor : ContinuousOn (areaIntegratingFactor B.family t) (Icc t v) :=
      (areaIntegratingFactor_continuousOn B ht).mono
        (fun u hu => ⟨ht.1.trans hu.1, hu.2.trans hv.2⟩)
    have hpositive : 0 < ∫ u in t..v, areaIntegratingFactor B.family t u :=
      intervalIntegral.integral_pos hv.1 hfactor
        (fun u _ => (areaIntegratingFactor_pos B.family t u).le)
        ⟨t, ⟨le_rfl, hv.1.le⟩, areaIntegratingFactor_pos B.family t t⟩
    obtain ⟨hW, _, hbound⟩ := hcomparison t ht v ⟨hv.1.le, hv.2⟩
    have hproduct : 0 ≤ areaIntegratingFactor B.family t v *
        Width.classWidth (B.family.metric v) ξ :=
      mul_nonneg (areaIntegratingFactor_pos B.family t v).le hW
    exact ⟨mul_pos (mul_pos (by norm_num) Real.pi_pos) hpositive, by linarith⟩

end DifferentialGeometry.PDE.RicciFlow.Extinction.Families
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/ClassWidth.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/ActualWidth.lean ======
section


noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Families
open Surgery.Topology CurveShortening
section CanonicalSlab

universe v
variable {M : Type v} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [SimplyConnectedSpace M]
    {D : RealTimeInterval} {a b : ℝ}

theorem positiveFreeContractibleClass_isEssential (o : TangentOrientationSection M) :
    IsEssentialFamilyClass (positiveFreeContractibleClass o) := by
  exact isEssentialFamilyClass_of_pi2_zero
    (fun q => (rfs_homotopy_groups q).1) (positiveFreeContractibleClass o)
    (fun q => positiveFreeContractibleClass_nontrivial o q)

theorem canonicalWidth_smooth_on_regular_slab
    (B : RicciBackground (I := ThreeModel) (M := M) D a b)
    (o : TangentOrientationSection M) :
    ContinuousOn (fun t => Width.canonicalWidth (B.family.metric t) o) (Icc a b) ∧
      (∀ t ∈ Ico a b, ∀ epsilon > 0, ∃ delta > 0,
        ∀ h ∈ Ioo (0 : ℝ) delta, t + h ≤ b →
          (Width.canonicalWidth (B.family.metric (t + h)) o -
            Width.canonicalWidth (B.family.metric t) o) / h ≤
            -2 * Real.pi - halfScalarMinimum B.family t *
              Width.canonicalWidth (B.family.metric t) o + epsilon) ∧
      ∀ t ∈ Icc a b, ∀ v ∈ Ioc t b,
        0 < 2 * Real.pi * (∫ u in t..v, areaIntegratingFactor B.family t u) ∧
        2 * Real.pi * (∫ u in t..v, areaIntegratingFactor B.family t u) ≤
          Width.canonicalWidth (B.family.metric t) o := by
  simpa only [Width.canonicalWidth] using rfs_smooth_class_width B
    (by simp [ThreeSpace]) (positiveFreeContractibleClass o)
    (positiveFreeContractibleClass_isEssential o)

end CanonicalSlab

universe u

def componentHalfScalar (P : OrientedThreeStage.{u})
    (F : SolutionFamily (I := ThreeModel) (M := P.Carrier))
    (c : ConnectedComponents P.Carrier) (t : ℝ) : ℝ :=
  sInf (range (fun x : (P.component c).Carrier => F.scalar t x.1)) / 2

def componentFactor (P : OrientedThreeStage.{u})
    (F : SolutionFamily (I := ThreeModel) (M := P.Carrier))
    (c : ConnectedComponents P.Carrier) (s t : ℝ) : ℝ :=
  Real.exp (∫ r in s..t, componentHalfScalar P F c r)

def componentAffine (P : OrientedThreeStage.{u})
    (F : SolutionFamily (I := ThreeModel) (M := P.Carrier))
    (c : ConnectedComponents P.Carrier) (s t z : ℝ) : ℝ :=
  (componentFactor P F c s t)⁻¹ *
    (z - 2 * Real.pi * ∫ r in s..t, componentFactor P F c s r)

variable {P : OrientedThreeStage.{u}} {a b : ℝ}

theorem incoming_component_solution (G : P.IncomingSlab a b)
    (c : ConnectedComponents P.Carrier) :
    ∃ F : SolutionOn (I := ThreeModel) (M := (P.component c).Carrier)
        (RealTimeInterval.closedOpen a b G.lt),
      DifferentialGeometry.PDE.RicciFlow.IsSolutionOn F ∧
      (∀ t ∈ Ico a b, F.base.metric t = P.componentMetric (G.flow.base.metric t) c) ∧
      (∀ t ∈ Ico a b, ∀ x : (P.component c).Carrier,
        F.base.scalar t x = G.flow.base.scalar t x.1) ∧
      (∀ u ∈ Ioo a b, ∀ v ∈ Ioo u b,
        ∃ B : RicciBackground (I := ThreeModel) (M := (P.component c).Carrier)
            (RealTimeInterval.closedOpen a b G.lt) u v,
          B.family = F.base) := by
  let : ConnectedSpace (P.component c).Carrier := P.component_connected c
  obtain ⟨F, hF, hmetric, hscalar⟩ := incoming_component_native_solution G c
  refine ⟨F, hF, hmetric, hscalar, ?_⟩
  intro u hu v hv
  have hreg : Icc u v ⊆ (RealTimeInterval.closedOpen a b G.lt).regular := by
    intro t ht
    exact ⟨hu.1.trans_le ht.1, ht.2.trans_lt hv.2⟩
  obtain ⟨B, hB, _⟩ := rfs_csf_background F hF hv.1 hreg
  exact ⟨B, hB⟩

theorem component_covDerivAlong (g : P.Metric) (c : ConnectedComponents P.Carrier)
    (gamma : ℝ → (P.component c).Carrier)
    (hgamma : ContMDiff 𝓘(ℝ, ℝ) ThreeModel ∞ gamma)
    (V : (r : ℝ) → TangentSpace ThreeModel (gamma r))
    (hV : ContMDiff 𝓘(ℝ, ℝ) ThreeModel.tangent ∞
      (fun r => (⟨gamma r, V r⟩ : TangentBundle ThreeModel (P.component c).Carrier)))
    (r : ℝ) :
    (show TangentSpace ThreeModel (gamma r).1 from
      covDerivAlong (P.componentMetric g c) gamma V r) =
      covDerivAlong g (fun s => (gamma s).1)
        (fun s => (show TangentSpace ThreeModel (gamma s).1 from V s)) r := by
  let _ := hV
  exact covDerivAlong_restrictOpen g (P.componentOpen c) gamma V r hgamma.continuous.continuousAt

private theorem componentHalfScalar_continuousOn {D : RealTimeInterval}
    (F : SolutionOn (I := ThreeModel) (M := P.Carrier) D)
    (hF : DifferentialGeometry.PDE.RicciFlow.IsSolutionOn F)
    (c : ConnectedComponents P.Carrier) :
    ContinuousOn (componentHalfScalar P F.base c) D.carrier := by
  have hraw : ContinuousOn (fun p : ℝ × P.Carrier => F.base.scalar p.1 p.2)
      (D.carrier ×ˢ (univ : Set P.Carrier)) := by
    simpa only [SolutionOn.scalar] using hF.scalarCont
  have hmap : Continuous (fun p : D.carrier × (P.component c).Carrier =>
      ((p.1 : ℝ), p.2.1)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  have hscalar : Continuous (fun p : D.carrier × (P.component c).Carrier =>
      F.base.scalar p.1 p.2.1) :=
    hraw.comp_continuous
      (f := fun p : D.carrier × (P.component c).Carrier => ((p.1 : ℝ), p.2.1))
      hmap (fun p => ⟨p.1.property, mem_univ _⟩)
  have hmin : Continuous (fun t : D.carrier => componentHalfScalar P F.base c t) := by
    have hc : Continuous (fun t : D.carrier =>
        sInf ((fun x : (P.component c).Carrier => F.base.scalar t x.1) '' univ)) :=
      (isCompact_univ : IsCompact (univ : Set (P.component c).Carrier)).continuous_sInf
        (f := fun (t : D.carrier) (x : (P.component c).Carrier) => F.base.scalar t x.1) hscalar
    simpa only [image_univ, componentHalfScalar] using hc.div_const (2 : ℝ)
  exact continuousOn_iff_continuous_domRestrict.mpr hmin

theorem incoming_component_continuity (G : P.IncomingSlab a b)
    (c : ConnectedComponents P.Carrier)
    (hSC : SimplyConnectedSpace (P.component c).Carrier) :
    ContinuousOn (componentHalfScalar P G.flow.base c) (Ico a b) ∧
      ContinuousOn (fun t => Width.componentWidth P (G.flow.base.metric t) c hSC) (Ico a b) := by
  exact ⟨componentHalfScalar_continuousOn G.flow G.equation c,
    Width.continuousOn_componentWidth_metricFamily P
      (RealTimeInterval.closedOpen a b G.lt) G.flow.base.metric G.equation.smoothMetric c hSC⟩

theorem incoming_component_integrated_width (G : P.IncomingSlab a b)
    (c : ConnectedComponents P.Carrier)
    (hSC : SimplyConnectedSpace (P.component c).Carrier) :
    ∀ s ∈ Ico a b, ∀ t ∈ Ico s b,
      0 ≤ Width.componentWidth P (G.flow.base.metric t) c hSC ∧
      Width.componentWidth P (G.flow.base.metric t) c hSC ≤
        componentAffine P G.flow.base c s t
          (Width.componentWidth P (G.flow.base.metric s) c hSC) ∧
      componentFactor P G.flow.base c s t *
          Width.componentWidth P (G.flow.base.metric t) c hSC ≤
        Width.componentWidth P (G.flow.base.metric s) c hSC -
          2 * Real.pi * ∫ r in s..t, componentFactor P G.flow.base c s r := by
  let := P.component_connected c
  let := hSC
  obtain ⟨F, _hF, hmetric, hscalar, hbackground⟩ := incoming_component_solution G c
  have hrho (r : ℝ) (hr : r ∈ Ico a b) :
      halfScalarMinimum F.base r = componentHalfScalar P G.flow.base c r := by
    change sInf (range (F.base.scalar r)) / 2 =
      sInf (range (fun x : (P.component c).Carrier => G.flow.base.scalar r x.1)) / 2
    rw [show F.base.scalar r =
      (fun x : (P.component c).Carrier => G.flow.base.scalar r x.1) from
        funext (hscalar r hr)]
  have hwidth (r : ℝ) (hr : r ∈ Ico a b) :
      Width.classWidth (F.base.metric r) (positiveFreeContractibleClass (P.component c).orientation) =
        Width.componentWidth P (G.flow.base.metric r) c hSC := by
    rw [hmetric r hr]
    rfl
  have hfactor {s t : ℝ} (hs : s ∈ Ico a b) (ht : t ∈ Ico s b) :
      areaIntegratingFactor F.base s t = componentFactor P G.flow.base c s t := by
    have hexp : areaIntegratingFactor F.base s t =
        Real.exp (∫ r in s..t, halfScalarMinimum F.base r) := by
      unfold areaIntegratingFactor halfScalarMinimum
      rw [intervalIntegral.integral_div]
      congr 1
      ring
    rw [hexp]
    unfold componentFactor
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le ht.1] at hr
    exact hrho r ⟨hs.1.trans hr.1, hr.2.trans_lt ht.2⟩
  have hinterior {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo s b) :
      componentFactor P G.flow.base c s t *
          Width.componentWidth P (G.flow.base.metric t) c hSC ≤
        Width.componentWidth P (G.flow.base.metric s) c hSC -
          2 * Real.pi * ∫ r in s..t, componentFactor P G.flow.base c s r := by
    obtain ⟨B, hB⟩ := hbackground s hs t ht
    have hess : IsEssentialFamilyClass (positiveFreeContractibleClass (P.component c).orientation) :=
      isEssentialFamilyClass_of_pi2_zero
        (fun q => (rfs_homotopy_groups q).1)
        (positiveFreeContractibleClass (P.component c).orientation)
        (fun q => positiveFreeContractibleClass_nontrivial (P.component c).orientation q)
    have h := (rfs_integrated_class_width B (by simp [ThreeSpace])
      (positiveFreeContractibleClass (P.component c).orientation) hess
      s ⟨le_rfl, ht.1.le⟩ t ⟨ht.1.le, le_rfl⟩).2.2
    rw [hB] at h
    have hs' : s ∈ Ico a b := ⟨hs.1.le, hs.2⟩
    have ht' : t ∈ Ico a b := ⟨hs.1.le.trans ht.1.le, ht.2⟩
    rw [hwidth s hs', hwidth t ht', hfactor hs' ⟨ht.1.le, ht.2⟩] at h
    have hJ : (∫ r in s..t, areaIntegratingFactor F.base s r) =
        ∫ r in s..t, componentFactor P G.flow.base c s r := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le ht.1.le] at hr
      exact hfactor hs' ⟨hr.1, hr.2.trans_lt ht.2⟩
    rwa [hJ] at h
  obtain ⟨hrho_cont, hwidth_cont⟩ := incoming_component_continuity G c hSC
  intro s hs t ht
  have hnonneg := Width.componentWidth_nonneg P (G.flow.base.metric t) c hSC
  have hbound : componentFactor P G.flow.base c s t *
          Width.componentWidth P (G.flow.base.metric t) c hSC ≤
        Width.componentWidth P (G.flow.base.metric s) c hSC -
          2 * Real.pi * ∫ r in s..t, componentFactor P G.flow.base c s r := by
    rcases eq_or_lt_of_le ht.1 with rfl | hst
    · simp only [componentFactor, intervalIntegral.integral_same, Real.exp_zero,
        one_mul, mul_zero, sub_zero, le_refl]
    · apply integrated_comparison_le_endpoints hst
        (hrho_cont.mono (fun r hr => ⟨hs.1.trans hr.1, hr.2.trans_lt ht.2⟩))
        (hwidth_cont.mono (fun r hr => ⟨hs.1.trans hr.1, hr.2.trans_lt ht.2⟩))
      intro u hu v hv
      exact hinterior ⟨hs.1.trans_lt hu.1, hu.2.trans ht.2⟩
        ⟨hv.1, hv.2.trans ht.2⟩
  refine ⟨hnonneg, ?_, hbound⟩
  exact (le_inv_mul_iff₀ (Real.exp_pos _)).mpr hbound

private theorem component_primitive_deriv {f : ℝ → ℝ} {l r s t : ℝ}
    (hf : ContinuousOn f (Icc l r)) (hs : s ∈ Icc l r) (ht : t ∈ Icc l r) :
    HasDerivWithinAt (fun v => ∫ w in s..v, f w) (f t) (Icc l r) t := by
  let : Fact (t ∈ Icc l r) := ⟨ht⟩
  have hi : IntervalIntegrable f volume s t :=
    (hf.mono (uIcc_subset_Icc hs ht)).intervalIntegrable
  have hm : StronglyMeasurableAtFilter f (𝓝[Icc l r] t) volume :=
    ⟨Icc l r, self_mem_nhdsWithin, hf.aestronglyMeasurable measurableSet_Icc⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right hi hm (hf t ht)

private theorem componentFactor_continuousOn
    (F : SolutionFamily (I := ThreeModel) (M := P.Carrier))
    (c : ConnectedComponents P.Carrier) {l r s : ℝ}
    (hf : ContinuousOn (componentHalfScalar P F c) (Icc l r)) (hs : s ∈ Icc l r) :
    ContinuousOn (componentFactor P F c s) (Icc l r) := by
  intro t ht
  exact ((component_primitive_deriv hf hs ht).exp).continuousWithinAt

private theorem componentAffine_hasDerivWithinAt
    (F : SolutionFamily (I := ThreeModel) (M := P.Carrier))
    (c : ConnectedComponents P.Carrier) {l r s t : ℝ}
    (hf : ContinuousOn (componentHalfScalar P F c) (Icc l r))
    (hs : s ∈ Icc l r) (ht : t ∈ Icc l r) (z : ℝ) :
    HasDerivWithinAt (fun v => componentAffine P F c s v z)
      (-2 * Real.pi - componentHalfScalar P F c t * componentAffine P F c s t z)
      (Icc l r) t := by
  have hcont := componentFactor_continuousOn F c hf hs
  have hfac : HasDerivWithinAt (componentFactor P F c s)
      (componentHalfScalar P F c t * componentFactor P F c s t) (Icc l r) t := by
    change HasDerivWithinAt (fun v => Real.exp (∫ r in s..v, componentHalfScalar P F c r))
      (componentHalfScalar P F c t * Real.exp (∫ r in s..t, componentHalfScalar P F c r))
      (Icc l r) t
    simpa only [mul_comm] using (component_primitive_deriv hf hs ht).exp
  have hne : componentFactor P F c s t ≠ 0 := (Real.exp_pos _).ne'
  have hd := (hfac.inv hne).mul
    ((hasDerivWithinAt_const t (Icc l r) z).sub
      ((component_primitive_deriv hcont hs ht).const_mul (2 * Real.pi)))
  convert! hd using 1
  simp only [componentAffine, Pi.inv_apply, Pi.sub_apply]
  field_simp [hne]
  ring

theorem incoming_component_smooth_width (G : P.IncomingSlab a b)
    (c : ConnectedComponents P.Carrier)
    (hSC : SimplyConnectedSpace (P.component c).Carrier) :
    ContinuousOn (fun t => Width.componentWidth P (G.flow.base.metric t) c hSC) (Ico a b) ∧
      (∀ t ∈ Ico a b, ∀ epsilon > 0, ∃ delta > 0,
        ∀ h ∈ Ioo (0 : ℝ) delta, t + h < b →
          (Width.componentWidth P (G.flow.base.metric (t + h)) c hSC -
            Width.componentWidth P (G.flow.base.metric t) c hSC) / h ≤
            -2 * Real.pi - componentHalfScalar P G.flow.base c t *
              Width.componentWidth P (G.flow.base.metric t) c hSC + epsilon) ∧
      ∀ t ∈ Ico a b, ∀ v ∈ Ioo t b,
        0 < 2 * Real.pi * (∫ r in t..v, componentFactor P G.flow.base c t r) ∧
        2 * Real.pi * (∫ r in t..v, componentFactor P G.flow.base c t r) ≤
          Width.componentWidth P (G.flow.base.metric t) c hSC := by
  obtain ⟨hrho, hw⟩ := incoming_component_continuity G c hSC
  have hcmp := incoming_component_integrated_width G c hSC
  have hself (s z : ℝ) : componentAffine P G.flow.base c s s z = z := by
    simp only [componentAffine, componentFactor, intervalIntegral.integral_same,
      Real.exp_zero, inv_one, one_mul, mul_zero, sub_zero]
  refine ⟨hw, ?_, ?_⟩
  · intro t ht epsilon hepsilon
    let v := (t + b) / 2
    have htv : t < v := by dsimp [v]; linarith [ht.2]
    have hvb : v < b := by dsimp [v]; linarith [ht.2]
    have hsub : Icc t v ⊆ Ico a b :=
      fun r hr => ⟨ht.1.trans hr.1, hr.2.trans_lt hvb⟩
    let f : ℝ → ℝ := fun r => componentAffine P G.flow.base c t r
      (Width.componentWidth P (G.flow.base.metric t) c hSC)
    have hd : HasDerivWithinAt f
        (-2 * Real.pi - componentHalfScalar P G.flow.base c t *
          Width.componentWidth P (G.flow.base.metric t) c hSC) (Icc t v) t := by
      simpa only [hself] using componentAffine_hasDerivWithinAt G.flow.base c
        (hrho.mono hsub) ⟨le_rfl, htv.le⟩ ⟨le_rfl, htv.le⟩
        (Width.componentWidth P (G.flow.base.metric t) c hSC)
    have hevent := hd.limsup_slope_le (by linarith :
      -2 * Real.pi - componentHalfScalar P G.flow.base c t *
        Width.componentWidth P (G.flow.base.metric t) c hSC <
      -2 * Real.pi - componentHalfScalar P G.flow.base c t *
        Width.componentWidth P (G.flow.base.metric t) c hSC + epsilon)
    obtain ⟨delta, hdelta, hclose⟩ := Metric.mem_nhdsWithin_iff.mp hevent
    refine ⟨min delta (v - t), lt_min hdelta (sub_pos.mpr htv), ?_⟩
    intro h hh htb
    have hhd : h < delta := hh.2.trans_le (min_le_left _ _)
    have hhv : t + h ≤ v := by
      have h := hh.2.trans_le (min_le_right delta (v - t))
      linarith
    have hball : t + h ∈ Metric.ball t delta := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hh.1]
      exact hhd
    have hwindow : t + h ∈ Icc t v \ {t} := by
      refine ⟨⟨by linarith [hh.1], hhv⟩, ?_⟩
      simp only [mem_singleton_iff]
      linarith [hh.1]
    have hslope : (f (t + h) - f t) / h <
        -2 * Real.pi - componentHalfScalar P G.flow.base c t *
          Width.componentWidth P (G.flow.base.metric t) c hSC + epsilon := by
      have hc := hclose ⟨hball, hwindow⟩
      change slope f t (t + h) < _ at hc
      simpa only [slope, vsub_eq_sub, add_sub_cancel_left, smul_eq_mul,
        div_eq_mul_inv, mul_comm] using hc
    have hup := (hcmp t ht (t + h) ⟨by linarith [hh.1], htb⟩).2.1
    have heq : f t = Width.componentWidth P (G.flow.base.metric t) c hSC := hself _ _
    calc
      (Width.componentWidth P (G.flow.base.metric (t + h)) c hSC -
          Width.componentWidth P (G.flow.base.metric t) c hSC) / h ≤
          (f (t + h) - f t) / h := by
        rw [heq]
        exact div_le_div_of_nonneg_right (sub_le_sub_right hup _) hh.1.le
      _ ≤ _ := hslope.le
  · intro t ht v hv
    have hsub : Icc t v ⊆ Ico a b :=
      fun r hr => ⟨ht.1.trans hr.1, hr.2.trans_lt hv.2⟩
    have hfactor := componentFactor_continuousOn G.flow.base c
      (hrho.mono hsub) ⟨le_rfl, hv.1.le⟩
    have hpositive : 0 < ∫ r in t..v, componentFactor P G.flow.base c t r :=
      intervalIntegral.integral_pos hv.1 hfactor
        (fun _ _ => (Real.exp_pos _).le)
        ⟨t, ⟨le_rfl, hv.1.le⟩, Real.exp_pos _⟩
    obtain ⟨hW, _, hbound⟩ := hcmp t ht v ⟨hv.1.le, hv.2⟩
    have hprod : 0 ≤ componentFactor P G.flow.base c t v *
        Width.componentWidth P (G.flow.base.metric v) c hSC :=
      mul_nonneg (Real.exp_pos _).le hW
    exact ⟨mul_pos (mul_pos (by norm_num) Real.pi_pos) hpositive, by linarith⟩

private def closedSlabIncoming (G : P.ClosedSlab a b) : P.IncomingSlab a b where
  lt := G.lt
  flow := G.flow.timeRestrict (RealTimeInterval.closedOpen a b G.lt)
  equation := isSolutionOn_timeRestrict G.equation
    (fun _ ht => ⟨ht.1, ht.2.le⟩) (fun _ ht => ht)
  smoothUpTo := by
    intro p t ht
    obtain ⟨U, hU, hp, hsub, V, hV, htV, A, hA, heq⟩ :=
      G.smoothUpTo p t ⟨ht.1, ht.2.le⟩
    refine ⟨U, hU, hp, hsub, V, hV, htV, A, hA, ?_⟩
    intro s hs x hx i j
    exact heq s ⟨hs.1, ⟨hs.2.1, hs.2.2.le⟩⟩ x hx i j

theorem closed_component_smooth_width (G : P.ClosedSlab a b)
    (c : ConnectedComponents P.Carrier)
    (hSC : SimplyConnectedSpace (P.component c).Carrier) :
    ContinuousOn (fun t => Width.componentWidth P (G.flow.base.metric t) c hSC) (Icc a b) ∧
      (∀ t ∈ Ico a b, ∀ epsilon > 0, ∃ delta > 0,
        ∀ h ∈ Ioo (0 : ℝ) delta, t + h ≤ b →
          (Width.componentWidth P (G.flow.base.metric (t + h)) c hSC -
            Width.componentWidth P (G.flow.base.metric t) c hSC) / h ≤
            -2 * Real.pi - componentHalfScalar P G.flow.base c t *
              Width.componentWidth P (G.flow.base.metric t) c hSC + epsilon) ∧
      ∀ t ∈ Icc a b, ∀ v ∈ Ioc t b,
        0 < 2 * Real.pi * (∫ r in t..v, componentFactor P G.flow.base c t r) ∧
        2 * Real.pi * (∫ r in t..v, componentFactor P G.flow.base c t r) ≤
          Width.componentWidth P (G.flow.base.metric t) c hSC := by
  let GI := closedSlabIncoming G
  have hincoming := incoming_component_smooth_width GI c hSC
  have hintegrated := incoming_component_integrated_width GI c hSC
  have hrho : ContinuousOn (componentHalfScalar P G.flow.base c) (Icc a b) :=
    componentHalfScalar_continuousOn G.flow G.equation c
  have hw : ContinuousOn
      (fun t => Width.componentWidth P (G.flow.base.metric t) c hSC) (Icc a b) :=
    Width.continuousOn_componentWidth_metricFamily P
      (RealTimeInterval.closed a b G.lt.le) G.flow.base.metric G.equation.smoothMetric c hSC
  refine ⟨hw, ?_, ?_⟩
  · intro t ht epsilon hepsilon
    obtain ⟨delta, hdelta, hbound⟩ := hincoming.2.1 t ht epsilon hepsilon
    refine ⟨min delta (b - t), lt_min hdelta (sub_pos.mpr ht.2), ?_⟩
    intro h hh _htb
    have hsmall : h < b - t := hh.2.trans_le (min_le_right _ _)
    exact hbound h ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩ (by linarith)
  · intro t ht v hv
    have hsub : Icc t v ⊆ Icc a b :=
      fun r hr => ⟨ht.1.trans hr.1, hr.2.trans hv.2⟩
    have hbound : componentFactor P G.flow.base c t v *
          Width.componentWidth P (G.flow.base.metric v) c hSC ≤
        Width.componentWidth P (G.flow.base.metric t) c hSC -
          2 * Real.pi * ∫ r in t..v, componentFactor P G.flow.base c t r := by
      apply integrated_comparison_le_endpoints hv.1 (hrho.mono hsub) (hw.mono hsub)
      intro s hs r hr
      exact (hintegrated s ⟨ht.1.trans hs.1.le, hs.2.trans_le hv.2⟩
        r ⟨hr.1.le, hr.2.trans_le hv.2⟩).2.2
    have hfactor := componentFactor_continuousOn G.flow.base c
      (hrho.mono hsub) ⟨le_rfl, hv.1.le⟩
    have hpositive : 0 < ∫ r in t..v, componentFactor P G.flow.base c t r :=
      intervalIntegral.integral_pos hv.1 hfactor
        (fun _ _ => (Real.exp_pos _).le)
        ⟨t, ⟨le_rfl, hv.1.le⟩, Real.exp_pos _⟩
    have hprod : 0 ≤ componentFactor P G.flow.base c t v *
        Width.componentWidth P (G.flow.base.metric v) c hSC :=
      mul_nonneg (Real.exp_pos _).le
        (Width.componentWidth_nonneg P (G.flow.base.metric v) c hSC)
    exact ⟨mul_pos (mul_pos (by norm_num) Real.pi_pos) hpositive, by linarith⟩


theorem history_component_initial_width (H : ObservedHistory.{u}) (i : Fin H.eventCount)
    (c : ConnectedComponents (H.stage i.castSucc).Carrier)
    (hSC : SimplyConnectedSpace ((H.stage i.castSucc).component c).Carrier) :
    Width.componentWidth (H.stage i.castSucc)
        ((H.event i).incoming.flow.base.metric (H.time i.castSucc)) c hSC =
      Width.componentWidth (H.stage i.castSucc) (H.initialMetric i.castSucc) c hSC := by
  rw [H.event_initial]

theorem history_incoming_component_dini (H : ObservedHistory.{u}) (i : Fin H.eventCount)
    (c : ConnectedComponents (H.stage i.castSucc).Carrier)
    (hSC : SimplyConnectedSpace ((H.stage i.castSucc).component c).Carrier) :
    ∀ t ∈ Ico (H.time i.castSucc) (H.time i.succ), ∀ epsilon > 0,
      ∃ delta > 0, ∀ h ∈ Ioo (0 : ℝ) delta, t + h < H.time i.succ →
        (Width.componentWidth (H.stage i.castSucc)
            ((H.event i).incoming.flow.base.metric (t + h)) c hSC -
          Width.componentWidth (H.stage i.castSucc)
            ((H.event i).incoming.flow.base.metric t) c hSC) / h ≤
          -2 * Real.pi - componentHalfScalar (H.stage i.castSucc)
            (H.event i).incoming.flow.base c t *
            Width.componentWidth (H.stage i.castSucc)
              ((H.event i).incoming.flow.base.metric t) c hSC + epsilon :=
  (incoming_component_smooth_width (H.event i).incoming c hSC).2.1

theorem rfs_actual_smooth_width (H : ObservedHistory.{u}) :
    (∀ (i : Fin H.eventCount) (c : ConnectedComponents (H.stage i.castSucc).Carrier)
      (hSC : SimplyConnectedSpace ((H.stage i.castSucc).component c).Carrier),
      let P := H.stage i.castSucc
      let G := (H.event i).incoming
      ContinuousOn (fun t => Width.componentWidth P (G.flow.base.metric t) c hSC)
          (Ico (H.time i.castSucc) (H.time i.succ)) ∧
        (∀ t ∈ Ico (H.time i.castSucc) (H.time i.succ), ∀ epsilon > 0,
          ∃ delta > 0, ∀ h ∈ Ioo (0 : ℝ) delta, t + h < H.time i.succ →
            (Width.componentWidth P (G.flow.base.metric (t + h)) c hSC -
              Width.componentWidth P (G.flow.base.metric t) c hSC) / h ≤
              -2 * Real.pi - componentHalfScalar P G.flow.base c t *
                Width.componentWidth P (G.flow.base.metric t) c hSC + epsilon) ∧
        ∀ t ∈ Ico (H.time i.castSucc) (H.time i.succ), ∀ v ∈ Ioo t (H.time i.succ),
          0 < 2 * Real.pi * (∫ r in t..v, componentFactor P G.flow.base c t r) ∧
            2 * Real.pi * (∫ r in t..v, componentFactor P G.flow.base c t r) ≤
              Width.componentWidth P (G.flow.base.metric t) c hSC) ∧
    (∀ (hfinal : H.time (Fin.last H.eventCount) < H.horizon)
      (c : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
      (hSC : SimplyConnectedSpace ((H.stage (Fin.last H.eventCount)).component c).Carrier),
      let P := H.stage (Fin.last H.eventCount)
      let G := H.finalSlab hfinal
      ContinuousOn (fun t => Width.componentWidth P (G.flow.base.metric t) c hSC)
          (Icc (H.time (Fin.last H.eventCount)) H.horizon) ∧
        (∀ t ∈ Ico (H.time (Fin.last H.eventCount)) H.horizon, ∀ epsilon > 0,
          ∃ delta > 0, ∀ h ∈ Ioo (0 : ℝ) delta, t + h ≤ H.horizon →
            (Width.componentWidth P (G.flow.base.metric (t + h)) c hSC -
              Width.componentWidth P (G.flow.base.metric t) c hSC) / h ≤
              -2 * Real.pi - componentHalfScalar P G.flow.base c t *
                Width.componentWidth P (G.flow.base.metric t) c hSC + epsilon) ∧
        ∀ t ∈ Icc (H.time (Fin.last H.eventCount)) H.horizon, ∀ v ∈ Ioc t H.horizon,
          0 < 2 * Real.pi * (∫ r in t..v, componentFactor P G.flow.base c t r) ∧
            2 * Real.pi * (∫ r in t..v, componentFactor P G.flow.base c t r) ≤
              Width.componentWidth P (G.flow.base.metric t) c hSC) ∧
    (∀ (i : Fin H.eventCount) (c : ConnectedComponents (H.stage i.castSucc).Carrier)
      (hSC : SimplyConnectedSpace ((H.stage i.castSucc).component c).Carrier),
      Width.componentWidth (H.stage i.castSucc)
          ((H.event i).incoming.flow.base.metric (H.time i.castSucc)) c hSC =
        Width.componentWidth (H.stage i.castSucc) (H.initialMetric i.castSucc) c hSC) ∧
    ∀ (hfinal : H.time (Fin.last H.eventCount) < H.horizon)
      (c : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
      (hSC : SimplyConnectedSpace ((H.stage (Fin.last H.eventCount)).component c).Carrier),
      Width.componentWidth (H.stage (Fin.last H.eventCount))
          ((H.finalSlab hfinal).flow.base.metric (H.time (Fin.last H.eventCount))) c hSC =
        Width.componentWidth (H.stage (Fin.last H.eventCount))
          (H.initialMetric (Fin.last H.eventCount)) c hSC := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i c hSC
    exact incoming_component_smooth_width (H.event i).incoming c hSC
  · intro hfinal c hSC
    exact closed_component_smooth_width (H.finalSlab hfinal) c hSC
  · exact history_component_initial_width H
  · intro hfinal c hSC
    rw [H.final_initial]

end DifferentialGeometry.PDE.RicciFlow.Extinction.Families
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/ActualWidth.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/TowerExtinctionHorizon.lean ======
section


noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open DifferentialGeometry.PDE.RicciFlow.Extinction.Families

universe u

namespace ObservedHistory

def IsExtinctAtHorizon (H : ObservedHistory.{u}) : Prop :=
  IsEmpty (H.stage (Fin.last H.eventCount)).Carrier

theorem isExtinctAtHorizon_iff_of_samePresentation {H K : ObservedHistory.{u}}
    (R : H.SamePresentation K) : H.IsExtinctAtHorizon ↔ K.IsExtinctAtHorizon := by
  have hstage := R.stage_eq (Fin.last H.eventCount)
  rw [show Fin.cast (congrArg (· + 1) R.count_eq) (Fin.last H.eventCount) =
      Fin.last K.eventCount from
    Fin.ext (by rw [Fin.val_cast, Fin.val_last, Fin.val_last]; exact R.count_eq)] at hstage
  unfold IsExtinctAtHorizon
  rw [hstage]

end ObservedHistory

namespace ObservationTower

variable {P : OrientedThreeStage.{u}} {g : P.Metric}

theorem observe_eq_history (T : ObservationTower P g) (n : ℕ) :
    (T.observe (n : ℝ) (Nat.cast_nonneg n)).SamePresentation (T.history n) :=
  (T.observe_eq_atIndex n (n : ℝ) (Nat.cast_nonneg n) le_rfl).trans
    ((T.atIndex_independent n n (n : ℝ) (Nat.cast_nonneg n) le_rfl
        (by exact_mod_cast le_rfl)).trans (T.integer_restrict n n le_rfl))

theorem towerExtinct_iff_exists_extinct_level (T : ObservationTower P g) :
    towerExtinct T ↔ ∃ n : ℕ, 0 < n ∧
      (T.observe (n : ℝ) (Nat.cast_nonneg n)).IsExtinctAtHorizon := by
  constructor
  · rintro ⟨b, hb, hempty⟩
    refine ⟨Nat.ceil b + 1, Nat.succ_pos _, ?_⟩
    have hbn : b ≤ ((Nat.ceil b + 1 : ℕ) : ℝ) :=
      (Nat.le_ceil b).trans (by exact_mod_cast Nat.le_succ (Nat.ceil b))
    let : IsEmpty ((T.observe b hb).stage (Fin.last (T.observe b hb).eventCount)).Carrier := hempty
    exact ObservationTower.empty_absorbing T b ((Nat.ceil b + 1 : ℕ) : ℝ) hb
      (Nat.cast_nonneg (Nat.ceil b + 1)) hbn
  · rintro ⟨n, _hn, h⟩
    exact ⟨(n : ℝ), Nat.cast_nonneg n, h⟩

theorem towerExtinct_iff_exists_eventually_extinct (T : ObservationTower P g) :
    towerExtinct T ↔ ∃ b : ℝ, 0 < b ∧ ∀ (b' : ℝ) (hb' : 0 ≤ b'),
      b ≤ b' → (T.observe b' hb').IsExtinctAtHorizon := by
  constructor
  · rintro ⟨b, hb, hempty⟩
    rcases eq_or_lt_of_le hb with h0 | hpos
    · subst h0
      have h1 : (0 : ℝ) ≤ 1 := zero_le_one
      let : IsEmpty ((T.observe 0 hb).stage (Fin.last (T.observe 0 hb).eventCount)).Carrier := hempty
      have hfirst : IsEmpty ((T.observe 1 h1).stage
          (Fin.last (T.observe 1 h1).eventCount)).Carrier :=
        ObservationTower.empty_absorbing T 0 1 hb h1 zero_le_one
      refine ⟨1, one_pos, fun b' hb' h1b' => ?_⟩
      let : IsEmpty ((T.observe 1 h1).stage (Fin.last (T.observe 1 h1).eventCount)).Carrier := hfirst
      exact ObservationTower.empty_absorbing T 1 b' h1 hb' h1b'
    · refine ⟨b, hpos, fun b' hb' hbb' => ?_⟩
      let : IsEmpty ((T.observe b hb).stage (Fin.last (T.observe b hb).eventCount)).Carrier := hempty
      exact ObservationTower.empty_absorbing T b b' hb hb' hbb'
  · rintro ⟨b, hb, h⟩
    exact ⟨b, hb.le, h b hb.le le_rfl⟩

theorem towerExtinct_iff_exists_eventually_extinct_level (T : ObservationTower P g) :
    towerExtinct T ↔ ∃ n : ℕ, 0 < n ∧
      ∀ m : ℕ, n ≤ m → (T.history m).IsExtinctAtHorizon := by
  constructor
  · intro h
    obtain ⟨b, _hb, hbnd⟩ := (towerExtinct_iff_exists_eventually_extinct T).mp h
    refine ⟨Nat.ceil b + 1, Nat.succ_pos _, fun m hm => ?_⟩
    have hbm : b ≤ (m : ℝ) :=
      (Nat.le_ceil b).trans
        (by exact_mod_cast (le_trans (Nat.le_succ (Nat.ceil b)) hm))
    have hobs : (T.observe (m : ℝ) (Nat.cast_nonneg m)).IsExtinctAtHorizon :=
      hbnd (m : ℝ) (Nat.cast_nonneg m) hbm
    exact (ObservedHistory.isExtinctAtHorizon_iff_of_samePresentation (observe_eq_history T m)).mp hobs
  · rintro ⟨n, hn, h⟩
    exact (towerExtinct_iff_exists_extinct_level T).mpr
      ⟨n, hn, (ObservedHistory.isExtinctAtHorizon_iff_of_samePresentation (observe_eq_history T n)).mpr
        (h n le_rfl)⟩

theorem towerExtinct_of_history_extinct (T : ObservationTower P g) {n : ℕ} (hn : 0 < n)
    (h : (T.history n).IsExtinctAtHorizon) : towerExtinct T :=
  (towerExtinct_iff_exists_extinct_level T).mpr
    ⟨n, hn, (ObservedHistory.isExtinctAtHorizon_iff_of_samePresentation (observe_eq_history T n)).mpr h⟩

theorem towerExtinct_of_records_above_threshold (T : ObservationTower P g) {c A : ℝ}
    (h : ∀ (b : ℝ) (hb : 0 < b), extinctionThreshold c A < b →
      ∀ _terminal : ConnectedComponents ((T.observe b hb.le).stage
        (Fin.last (T.observe b hb.le).eventCount)).Carrier,
        Nonempty (ObservedComparisonRecord (T.observe b hb.le) c A)) :
    towerExtinct T := by
  have hpos : 0 < max 1 (extinctionThreshold c A + 1) :=
    lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨max 1 (extinctionThreshold c A + 1), hpos.le, ?_⟩
  have hlt : extinctionThreshold c A < max 1 (extinctionThreshold c A + 1) :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  exact (T.records_iff_final_empty_of_threshold_lt _ hpos.le hlt).mp (h _ hpos hlt)

theorem not_forall_isExtinctAtHorizon (T : ObservationTower P g) [Nonempty P.Carrier] :
    ¬ ∀ (b : ℝ) (hb : 0 ≤ b), (T.observe b hb).IsExtinctAtHorizon :=
  fun h => not_isEmpty_terminal_at_zero T (h 0 le_rfl)

theorem isExtinctAtHorizon_empty (P : OrientedThreeStage.{u}) [hP : IsEmpty P.Carrier]
    (g : P.Metric) (n : ℕ) :
    ((RetainedCoreObservationTower.empty P g).toObservationTower.history n).IsExtinctAtHorizon := by
  unfold ObservedHistory.IsExtinctAtHorizon
  change IsEmpty P.Carrier
  exact hP

end ObservationTower

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Families

theorem exists_pos_nat_gt_extinctionThreshold {c A : ℝ} :
    ∃ n : ℕ, 0 < n ∧ extinctionThreshold c A < (n : ℝ) := by
  refine ⟨Nat.ceil (extinctionThreshold c A) + 1, Nat.succ_pos _, ?_⟩
  have h1 : extinctionThreshold c A ≤ ((Nat.ceil (extinctionThreshold c A) : ℕ) : ℝ) :=
    Nat.le_ceil _
  have h2 : ((Nat.ceil (extinctionThreshold c A) : ℕ) : ℝ) <
      ((Nat.ceil (extinctionThreshold c A) + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  linarith

end DifferentialGeometry.PDE.RicciFlow.Extinction.Families
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/TowerExtinctionHorizon.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/TowerWidthExtinction.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open DifferentialGeometry.PDE.RicciFlow.Extinction.Families

universe u

def ObservationTower.UniformRecordsAbove {P : OrientedThreeStage.{u}} {g : P.Metric}
    (T : ObservationTower P g) (c A : ℝ) : Prop :=
  ∀ (b : ℝ) (hb : 0 < b),
    extinctionThreshold c A < b →
    ∀ _terminal : ConnectedComponents ((T.observe b hb.le).stage
      (Fin.last (T.observe b hb.le).eventCount)).Carrier,
      Nonempty (ObservedComparisonRecord (T.observe b hb.le) c A)

namespace ObservationTower

theorem uniformRecordsAbove_iff_records_above_threshold {P : OrientedThreeStage.{u}}
    {g : P.Metric} (T : ObservationTower P g) {c A : ℝ} :
    T.UniformRecordsAbove c A ↔
      ∀ (b : ℝ) (hb : 0 < b), extinctionThreshold c A < b →
        ∀ _terminal : ConnectedComponents ((T.observe b hb.le).stage
          (Fin.last (T.observe b hb.le).eventCount)).Carrier,
          Nonempty (ObservedComparisonRecord (T.observe b hb.le) c A) :=
  Iff.rfl

theorem towerExtinct_of_uniformRecordsAbove {P : OrientedThreeStage.{u}} {g : P.Metric}
    (T : ObservationTower P g) {c A : ℝ} (h : T.UniformRecordsAbove c A) :
    towerExtinct T :=
  towerExtinct_of_records_above_threshold T fun b hb hlt => h b hb hlt

theorem towerExtinct_of_final_stage_isEmpty_below {P : OrientedThreeStage.{u}} {g : P.Metric}
    (T : ObservationTower P g) {c A : ℝ}
    (h : IsEmpty ((T.observe (max 1 (extinctionThreshold c A + 1)) (le_trans zero_le_one
      (le_max_left 1 (extinctionThreshold c A + 1)))).stage
      (Fin.last (T.observe (max 1 (extinctionThreshold c A + 1)) (le_trans zero_le_one
        (le_max_left 1 (extinctionThreshold c A + 1)))).eventCount)).Carrier) :
    towerExtinct T :=
  ⟨max 1 (extinctionThreshold c A + 1),
    le_trans zero_le_one (le_max_left 1 (extinctionThreshold c A + 1)), h⟩

theorem uniformRecordsAbove_of_records_vacuous {P : OrientedThreeStage.{u}}
    {g : P.Metric} (T : ObservationTower P g) {c A : ℝ}
    (h : ∀ (b : ℝ) (hb : 0 < b), extinctionThreshold c A < b →
      IsEmpty ((T.observe b hb.le).stage
        (Fin.last (T.observe b hb.le).eventCount)).Carrier) :
    T.UniformRecordsAbove c A := by
  intro b hb hlt terminal
  exact False.elim ((ConnectedComponents.isEmpty_iff_isEmpty.mpr
    (show (T.observe b hb.le).IsExtinctAtHorizon from h b hb hlt)).false terminal)

end ObservationTower

theorem observedComparisonRecord_nonempty_of_hypotheses {H : ObservedHistory.{u}} {c A : ℝ}
    {W : ℝ → ℝ} (h : ScalarComparisonHypotheses c H.horizon H.eventTimes W)
    (hinit : W 0 ≤ A) :
    Nonempty (ObservedComparisonRecord H c A) :=
  ⟨{ value := W, hypotheses := h, initial_le := hinit }⟩

theorem upperRightDiniLE_linearWeight {H : ObservedHistory.{u}} {c : ℝ}
    (t : ℝ) (ht : t ∈ Ico (0 : ℝ) H.horizon) (hc : 0 < c) (hcpi : 2 * Real.pi ≤ c) :
    UpperRightDiniLE (fun s : ℝ => c * (H.horizon - s)) t
      (-2 * Real.pi + 3 * (c * (H.horizon - t)) / (4 * (t + c))) := by
  rw [upperRightDiniLE_iff_before (f := fun s : ℝ => c * (H.horizon - s)) (H := H.horizon) ht.2]
  intro eps heps
  filter_upwards [Ioc_mem_nhdsGT ht.2] with y hy _
  have hne : y - t ≠ 0 := by linarith [hy.1]
  have hslope : (c * (H.horizon - y) - c * (H.horizon - t)) / (y - t) = -c := by
    field_simp
    ring
  rw [hslope]
  have hden : 0 < 4 * (t + c) := by linarith [ht.1, hc]
  have hnum : 0 ≤ 3 * (c * (H.horizon - t)) :=
    mul_nonneg (by norm_num) (mul_nonneg hc.le (by linarith [ht.2]))
  have hfrac : 0 ≤ 3 * (c * (H.horizon - t)) / (4 * (t + c)) := div_nonneg hnum hden.le
  linarith [hcpi, heps, hfrac]

theorem observedComparisonRecordOfLinearWeight_nonempty {H : ObservedHistory.{u}} {c A : ℝ}
    (hc : 0 < c) (hcpi : 2 * Real.pi ≤ c) (hH : 0 < H.horizon) (hA : c * H.horizon ≤ A) :
    Nonempty (ObservedComparisonRecord H c A) :=
  observedComparisonRecord_nonempty_of_hypotheses
    { c_pos := hc
      horizon_pos := hH
      finite_events := ObservedHistory.eventTimes_finite H
      events_subset := ObservedHistory.eventTimes_subset_Ioc H
      nonneg := by
        intro s hs
        have hle : s ≤ H.horizon := hs.2
        have h1 : 0 ≤ H.horizon - s := by linarith
        exact mul_nonneg hc.le h1
      continuous := by
        intro s _ _
        exact (by fun_prop : ContinuousAt (fun x : ℝ => c * (H.horizon - x)) s).continuousWithinAt
      right_continuous := by
        intro s _
        exact (by fun_prop : ContinuousAt (fun x : ℝ => c * (H.horizon - x)) s).continuousWithinAt
      incoming_jump := by
        intro e he
        obtain ⟨i, rfl⟩ := he
        have hreal : ContinuousAt (fun x : ℝ => c * (H.horizon - x)) (H.time i.succ) := by
          fun_prop
        have hcont : Filter.Tendsto (fun x : ℝ => ((c * (H.horizon - x) : ℝ) : EReal))
            (𝓝[<] H.time i.succ) (𝓝 ((c * (H.horizon - H.time i.succ) : ℝ) : EReal)) :=
          EReal.tendsto_coe.mpr (hreal.tendsto.mono_left nhdsWithin_le_nhds)
        exact le_of_eq hcont.liminf_eq.symm
      dini := by
        intro s hs _
        exact upperRightDiniLE_linearWeight s hs hc hcpi }
    (by linarith)

theorem observedComparisonRecord_nonempty_linear {H : ObservedHistory.{u}} {c : ℝ} (hc : 0 < c)
    (hcpi : 2 * Real.pi ≤ c) (hH : 0 < H.horizon) :
    Nonempty (ObservedComparisonRecord H c (c * H.horizon)) :=
  observedComparisonRecordOfLinearWeight_nonempty hc hcpi hH le_rfl


theorem exists_poincare_controlled_extinction_of_retainedCoreTower_uniformRecordsAbove
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (T : RetainedCoreObservationTower
      (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (hbfr : T.hasBoundaryFrameReversing)
    (hctrl : T.hasPoincareStandardDiscarded)
    {c A : ℝ} (hrec : T.toObservationTower.UniformRecordsAbove c A) :
    Nonempty (PoincareControlledExtinction M.toClosedOrientedManifold g) :=
  exists_poincare_controlled_extinction_of_retainedCoreTower_cutCap M g T hbfr hctrl
    (T.toObservationTower.towerExtinct_of_uniformRecordsAbove hrec)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/TowerWidthExtinction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/ObservedWidthDini.lean ======
section


noncomputable section

open Set Filter
open Bundle Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Topology ENNReal Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width

universe u

theorem historyStageAt_eq_last (H : ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon)
    (ht : H.time (Fin.last H.eventCount) ≤ t.1) :
    historyStageAt H t = Fin.last H.eventCount := by
  apply le_antisymm (Fin.le_last _)
  apply Finset.le_max'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩

theorem historyWidth_final (H : ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    (hfin : H.time (Fin.last H.eventCount) < H.horizon)
    (t : Icc (0 : ℝ) H.horizon) (ht : H.time (Fin.last H.eventCount) ≤ t.1) :
    historyWidth H h0 terminal t =
      componentWidth (H.stage (Fin.last H.eventCount))
        ((H.finalSlab hfin).flow.base.metric t.1)
        ((finiteAncestorChain H terminal).component (Fin.last H.eventCount))
        (rfs_simply_connected_history H h0 (Fin.last H.eventCount) _) := by
  change componentWidth (H.stage (historyStageAt H t))
      (historyStageMetric H (historyStageAt H t) t.1)
      ((finiteAncestorChain H terminal).component (historyStageAt H t))
      (rfs_simply_connected_history H h0 (historyStageAt H t) _) = _
  rw [historyStageAt_eq_last H t ht]
  simp only [historyStageMetric, Fin.lastCases_last, dite_eq_left hfin]

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Families

open DifferentialGeometry.PDE.RicciFlow.Extinction.Width

universe u

theorem two_mul_le_componentHalfScalar (P : OrientedThreeStage.{u})
    (F : SolutionFamily (I := ThreeModel) (M := P.Carrier))
    (p : ConnectedComponents P.Carrier) (t a : ℝ)
    (h : ∀ x : (P.component p).Carrier, 2 * a ≤ F.scalar t x.1) :
    a ≤ componentHalfScalar P F p t := by
  let : ConnectedSpace (P.component p).Carrier := P.component_connected p
  have hle : 2 * a ≤ sInf (Set.range (fun x : (P.component p).Carrier => F.scalar t x.1)) :=
    le_csInf (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact h x)
  have h2 : a ≤ sInf (Set.range (fun x : (P.component p).Carrier => F.scalar t x.1)) / 2 := by
    linarith
  simpa only [componentHalfScalar] using h2

theorem componentHalfScalar_congr (P : OrientedThreeStage.{u})
    (p : ConnectedComponents P.Carrier) (t : ℝ)
    {F G : SolutionFamily (I := ThreeModel) (M := P.Carrier)}
    (h : ∀ s, F.metric s = G.metric s) :
    componentHalfScalar P F p t = componentHalfScalar P G p t := by
  simp only [componentHalfScalar, SolutionFamily.scalar, h t]

theorem componentHalfScalar_le_of_scalarLowerBound {H : ObservedHistory.{u}}
    {terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier} {c : ℝ}
    (hc : 0 < c) (hscalar : HistoryScalarLowerBound H c)
    (t : Icc (0 : ℝ) H.horizon) (htE : t.1 ∉ H.eventTimes) :
    -3 / (4 * (t.1 + c)) ≤
      componentHalfScalar (H.stage (historyStageAt H t))
        ⟨historyStageMetric H (historyStageAt H t)⟩
        ((finiteAncestorChain H terminal).component (historyStageAt H t)) t.1 := by
  refine two_mul_le_componentHalfScalar (H.stage (historyStageAt H t))
    ⟨historyStageMetric H (historyStageAt H t)⟩
    ((finiteAncestorChain H terminal).component (historyStageAt H t)) t.1
    (-3 / (4 * (t.1 + c))) ?_
  intro x
  have hx := hscalar t htE x.1
  have harith : (2 : ℝ) * (-3 / (4 * (t.1 + c))) = -3 / (2 * (t.1 + c)) := by
    have hx0 : t.1 + c ≠ 0 := ne_of_gt (by linarith [t.2.1, hc])
    field_simp
    ring
  rw [harith]
  exact hx

theorem componentHalfScalar_le_of_scalarLowerBound_incoming {H : ObservedHistory.{u}}
    {terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier} {c : ℝ}
    (hc : 0 < c) (hscalar : HistoryScalarLowerBound H c) (i : Fin H.eventCount)
    {t : ℝ} (ht : t ∈ Ico (H.time i.castSucc) (H.time i.succ)) (htE : t ∉ H.eventTimes) :
    -3 / (4 * (t + c)) ≤
      componentHalfScalar (H.stage i.castSucc) (H.event i).incoming.flow.base
        ((finiteAncestorChain H terminal).component i.castSucc) t := by
  have htIcc : t ∈ Icc (0 : ℝ) H.horizon :=
    ⟨le_trans (le_of_eq H.time_zero.symm)
        (le_trans (H.time_strictMono.monotone (Fin.zero_le _)) ht.1),
      le_trans ht.2.le (le_trans (H.time_strictMono.monotone (Fin.le_last _)) H.time_le_horizon)⟩
  have hstage : historyStageAt H (⟨t, htIcc⟩ : Icc (0 : ℝ) H.horizon) = i.castSucc :=
    historyStageAt_of_mem_incoming H i ⟨t, htIcc⟩ ht
  have h0 := componentHalfScalar_le_of_scalarLowerBound (H := H) (terminal := terminal) (c := c)
    hc hscalar (⟨t, htIcc⟩ : Icc (0 : ℝ) H.horizon) htE
  rw [hstage] at h0
  refine h0.trans (le_of_eq ?_)
  refine (componentHalfScalar_congr (H.stage i.castSucc)
    ((finiteAncestorChain H terminal).component i.castSucc)
    (↑(⟨t, htIcc⟩ : Icc (0 : ℝ) H.horizon)) ?_).symm
  intro s
  simp only [historyStageMetric, Fin.lastCases_castSucc]

theorem componentHalfScalar_le_of_scalarLowerBound_final {H : ObservedHistory.{u}}
    {terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier} {c : ℝ}
    (hc : 0 < c) (hscalar : HistoryScalarLowerBound H c)
    (hfin : H.time (Fin.last H.eventCount) < H.horizon)
    {t : ℝ} (ht : t ∈ Icc (H.time (Fin.last H.eventCount)) H.horizon)
    (htE : t ∉ H.eventTimes) :
    -3 / (4 * (t + c)) ≤
      componentHalfScalar (H.stage (Fin.last H.eventCount)) (H.finalSlab hfin).flow.base
        ((finiteAncestorChain H terminal).component (Fin.last H.eventCount)) t := by
  have htIcc : t ∈ Icc (0 : ℝ) H.horizon :=
    ⟨le_trans (le_of_eq H.time_zero.symm)
        (le_trans (H.time_strictMono.monotone (Fin.zero_le _)) ht.1),
      ht.2⟩
  have hstage : historyStageAt H (⟨t, htIcc⟩ : Icc (0 : ℝ) H.horizon) =
      Fin.last H.eventCount := historyStageAt_eq_last H ⟨t, htIcc⟩ ht.1
  have h0 := componentHalfScalar_le_of_scalarLowerBound (H := H) (terminal := terminal) (c := c)
    hc hscalar (⟨t, htIcc⟩ : Icc (0 : ℝ) H.horizon) htE
  rw [hstage] at h0
  refine h0.trans (le_of_eq ?_)
  refine (componentHalfScalar_congr (H.stage (Fin.last H.eventCount))
    ((finiteAncestorChain H terminal).component (Fin.last H.eventCount))
    (↑(⟨t, htIcc⟩ : Icc (0 : ℝ) H.horizon)) ?_).symm
  intro s
  simp only [historyStageMetric, Fin.lastCases_last, dite_eq_left hfin]

end DifferentialGeometry.PDE.RicciFlow.Extinction.Families

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open DifferentialGeometry.PDE.RicciFlow.Extinction.Families
open DifferentialGeometry.PDE.RicciFlow.Extinction.Width

universe u

theorem slopeBound_of_halfScalarBound {W : ℝ → ℝ} {t c ρ : ℝ} (hWt : 0 ≤ W t)
    (hρ : -3 / (4 * (t + c)) ≤ ρ)
    (h : ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ,
      (W (t + h) - W t) / h ≤ -2 * Real.pi - ρ * W t + ε) :
    ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ,
      (W (t + h) - W t) / h ≤ -2 * Real.pi - (-3 / (4 * (t + c))) * W t + ε := by
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := h ε hε
  refine ⟨δ, hδ, fun h hh => (hb h hh).trans ?_⟩
  have hmul : (-3 / (4 * (t + c))) * W t ≤ ρ * W t := mul_le_mul_of_nonneg_right hρ hWt
  linarith

theorem observedHistoryWidthValue_upperRightDiniLE_of_slabIncrementBounds
    (H : ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    {c : ℝ} (hc : 0 < c)
    (hscalar : HistoryScalarLowerBound H c)
    (hinc : ∀ (i : Fin H.eventCount)
        (p : ConnectedComponents (H.stage i.castSucc).Carrier)
        (hSC : SimplyConnectedSpace ((H.stage i.castSucc).component p).Carrier),
        ∀ t ∈ Ico (H.time i.castSucc) (H.time i.succ), ∀ ε > 0, ∃ δ > 0,
          ∀ h ∈ Ioo (0 : ℝ) δ, t + h < H.time i.succ →
            (componentWidth (H.stage i.castSucc)
                ((H.event i).incoming.flow.base.metric (t + h)) p hSC -
              componentWidth (H.stage i.castSucc)
                ((H.event i).incoming.flow.base.metric t) p hSC) / h ≤
              -2 * Real.pi - componentHalfScalar (H.stage i.castSucc)
                (H.event i).incoming.flow.base p t *
                componentWidth (H.stage i.castSucc)
                  ((H.event i).incoming.flow.base.metric t) p hSC + ε)
    (hclosed : ∀ (hfin : H.time (Fin.last H.eventCount) < H.horizon)
        (p : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
        (hSC : SimplyConnectedSpace
          ((H.stage (Fin.last H.eventCount)).component p).Carrier),
        ∀ t ∈ Ico (H.time (Fin.last H.eventCount)) H.horizon, ∀ ε > 0, ∃ δ > 0,
          ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ H.horizon →
            (componentWidth (H.stage (Fin.last H.eventCount))
                ((H.finalSlab hfin).flow.base.metric (t + h)) p hSC -
              componentWidth (H.stage (Fin.last H.eventCount))
                ((H.finalSlab hfin).flow.base.metric t) p hSC) / h ≤
              -2 * Real.pi - componentHalfScalar (H.stage (Fin.last H.eventCount))
                (H.finalSlab hfin).flow.base p t *
                componentWidth (H.stage (Fin.last H.eventCount))
                  ((H.finalSlab hfin).flow.base.metric t) p hSC + ε) :
    ∀ t ∈ Ico (0 : ℝ) H.horizon, t ∉ H.eventTimes →
      UpperRightDiniLE (observedHistoryWidthValue H h0 terminal) t
        (-2 * Real.pi + 3 * observedHistoryWidthValue H h0 terminal t / (4 * (t + c))) := by
  intro t htm htE
  have htIcc : t ∈ Icc (0 : ℝ) H.horizon := ⟨htm.1, htm.2.le⟩
  let T : Icc (0 : ℝ) H.horizon := ⟨t, htIcc⟩
  have hclamp_t : horizonClamp H.horizon t = t := horizonClamp_eq_self htIcc
  have hmem_ev : ∀ᶠ s in 𝓝[>] t, s ∈ Icc (0 : ℝ) H.horizon := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [eventually_lt_nhds htm.2] with s hs
    exact fun hs' => ⟨htm.1.trans hs'.le, hs.le⟩
  have htend : Tendsto (fun s : ℝ => (⟨horizonClamp H.horizon s,
      horizonClamp_mem H.horizon_nonneg s⟩ : Icc (0 : ℝ) H.horizon)) (𝓝[>] t) (𝓝 T) := by
    have h := (continuousAt_horizonClamp_subtype H.horizon_nonneg t).mono_left
      (show 𝓝[>] t ≤ 𝓝 t from nhdsWithin_le_nhds)
    rw [show (fun s : ℝ => (⟨horizonClamp H.horizon s,
        horizonClamp_mem H.horizon_nonneg s⟩ : Icc (0 : ℝ) H.horizon)) t = T from
      Subtype.ext hclamp_t] at h
    exact h
  have hmem_Ici : ∀ᶠ s in 𝓝[>] t, (⟨horizonClamp H.horizon s,
      horizonClamp_mem H.horizon_nonneg s⟩ : Icc (0 : ℝ) H.horizon) ∈ Ici T := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    change t ≤ horizonClamp H.horizon s
    calc t = horizonClamp H.horizon t := hclamp_t.symm
      _ ≤ horizonClamp H.horizon s := max_le_max le_rfl (min_le_min hs.le le_rfl)
  have htend' : Tendsto (fun s : ℝ => (⟨horizonClamp H.horizon s,
      horizonClamp_mem H.horizon_nonneg s⟩ : Icc (0 : ℝ) H.horizon)) (𝓝[>] t)
      (𝓝[Ici T] T) :=
    tendsto_nhdsWithin_iff.mpr ⟨htend, hmem_Ici⟩
  have hstage_ev : ∀ᶠ s in 𝓝[>] t, historyStageAt H (⟨horizonClamp H.horizon s,
      horizonClamp_mem H.horizon_nonneg s⟩ : Icc (0 : ℝ) H.horizon) =
      historyStageAt H T :=
    htend'.eventually (historyStageAt_eventually_eq_right H T)
  rcases Fin.eq_castSucc_or_eq_last (historyStageAt H T) with ⟨i, hi⟩ | hi
  · have hdomain : t ∈ Ico (H.time i.castSucc) (H.time i.succ) := by
      have hm := historyStageAt_mem H T
      rw [hi] at hm
      simpa only [historyStageDomain, Fin.lastCases_castSucc] using hm
    let W : ℝ → ℝ := fun s => componentWidth (H.stage i.castSucc)
      ((H.event i).incoming.flow.base.metric (horizonClamp H.horizon s))
      ((finiteAncestorChain H terminal).component i.castSucc)
      (rfs_simply_connected_history H h0 i.castSucc
        ((finiteAncestorChain H terminal).component i.castSucc))
    have hWt : 0 ≤ W t := by
      simp only [W]
      exact componentWidth_nonneg _ _ _ _
    have hVW : observedHistoryWidthValue H h0 terminal =ᶠ[𝓝[>] t] W := by
      filter_upwards [hmem_ev, hstage_ev] with s hmem hs
      have hΦ : (⟨horizonClamp H.horizon s, horizonClamp_mem H.horizon_nonneg s⟩ :
          Icc (0 : ℝ) H.horizon) = ⟨s, hmem⟩ := Subtype.ext (horizonClamp_eq_self hmem)
      have hs' : historyStageAt H (⟨s, hmem⟩ : Icc (0 : ℝ) H.horizon) = i.castSucc := by
        rw [← hΦ, hs, hi]
      have hIco : s ∈ Ico (H.time i.castSucc) (H.time i.succ) := by
        have hmem' := historyStageAt_mem H (⟨s, hmem⟩ : Icc (0 : ℝ) H.horizon)
        rw [hs'] at hmem'
        simpa only [historyStageDomain, Fin.lastCases_castSucc] using hmem'
      change historyWidth H h0 terminal (⟨horizonClamp H.horizon s,
        horizonClamp_mem H.horizon_nonneg s⟩ : Icc (0 : ℝ) H.horizon) = W s
      simp only [W]
      rw [hΦ, historyWidth_incoming H h0 terminal i ⟨s, hmem⟩ hIco, horizonClamp_eq_self hmem]
    have hVt : observedHistoryWidthValue H h0 terminal t = W t := by
      have hT : (⟨horizonClamp H.horizon t, horizonClamp_mem H.horizon_nonneg t⟩ :
          Icc (0 : ℝ) H.horizon) = T := Subtype.ext hclamp_t
      change historyWidth H h0 terminal (⟨horizonClamp H.horizon t,
        horizonClamp_mem H.horizon_nonneg t⟩ : Icc (0 : ℝ) H.horizon) = W t
      simp only [W]
      rw [hT, historyWidth_incoming H h0 terminal i T hdomain, hclamp_t]
    have hbound : ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ,
        (W (t + h) - W t) / h ≤ -2 * Real.pi - (-3 / (4 * (t + c))) * W t + ε := by
      intro ε hε
      obtain ⟨δ, hδ, hb⟩ := hinc i
        ((finiteAncestorChain H terminal).component i.castSucc)
        (rfs_simply_connected_history H h0 i.castSucc
          ((finiteAncestorChain H terminal).component i.castSucc)) t hdomain ε hε
      refine ⟨min δ (H.time i.succ - t), lt_min hδ (by linarith [hdomain.2]), ?_⟩
      intro h hh
      have hh1 : h < δ := hh.2.trans_le (min_le_left _ _)
      have hh2 : t + h < H.time i.succ := by
        have := hh.2.trans_le (min_le_right _ _)
        linarith
      have hstep := hb h ⟨hh.1, hh1⟩ hh2
      have hhmem : t + h ∈ Icc (0 : ℝ) H.horizon :=
        ⟨by linarith [htm.1, hh.1],
          hh2.le.trans (le_trans (H.time_strictMono.monotone (Fin.le_last _)) H.time_le_horizon)⟩
      have hstep' : (W (t + h) - W t) / h ≤
          -2 * Real.pi - componentHalfScalar (H.stage i.castSucc)
            (H.event i).incoming.flow.base
            ((finiteAncestorChain H terminal).component i.castSucc) t * W t + ε := by
        simp only [W, horizonClamp_eq_self hhmem, hclamp_t]
        exact hstep
      refine hstep'.trans ?_
      have hhalf : -3 / (4 * (t + c)) ≤ componentHalfScalar (H.stage i.castSucc)
          (H.event i).incoming.flow.base
          ((finiteAncestorChain H terminal).component i.castSucc) t :=
        componentHalfScalar_le_of_scalarLowerBound_incoming (terminal := terminal)
          hc hscalar i hdomain htE
      have hmul := mul_le_mul_of_nonneg_right hhalf hWt
      linarith
    exact upperRightDiniLE_of_incrementBound hc htm.1 hVW hVt hWt le_rfl hbound
  · have hdomain : t ∈ Icc (H.time (Fin.last H.eventCount)) H.horizon := by
      have hm := historyStageAt_mem H T
      rw [hi] at hm
      simpa only [historyStageDomain, Fin.lastCases_last] using hm
    have hfin : H.time (Fin.last H.eventCount) < H.horizon := lt_of_le_of_lt hdomain.1 htm.2
    let W : ℝ → ℝ := fun s => componentWidth (H.stage (Fin.last H.eventCount))
      ((H.finalSlab hfin).flow.base.metric (horizonClamp H.horizon s))
      ((finiteAncestorChain H terminal).component (Fin.last H.eventCount))
      (rfs_simply_connected_history H h0 (Fin.last H.eventCount)
        ((finiteAncestorChain H terminal).component (Fin.last H.eventCount)))
    have hWt : 0 ≤ W t := by
      simp only [W]
      exact componentWidth_nonneg _ _ _ _
    have hVW : observedHistoryWidthValue H h0 terminal =ᶠ[𝓝[>] t] W := by
      filter_upwards [hmem_ev, hstage_ev] with s hmem hs
      have hΦ : (⟨horizonClamp H.horizon s, horizonClamp_mem H.horizon_nonneg s⟩ :
          Icc (0 : ℝ) H.horizon) = ⟨s, hmem⟩ := Subtype.ext (horizonClamp_eq_self hmem)
      have hs' : historyStageAt H (⟨s, hmem⟩ : Icc (0 : ℝ) H.horizon) =
          Fin.last H.eventCount := by
        rw [← hΦ, hs, hi]
      have hle : H.time (Fin.last H.eventCount) ≤ s := by
        have hmem' := historyStageAt_mem H (⟨s, hmem⟩ : Icc (0 : ℝ) H.horizon)
        rw [hs'] at hmem'
        have hmem'' := hmem'
        simp only [historyStageDomain, Fin.lastCases_last, Set.mem_Icc] at hmem''
        exact hmem''.1
      change historyWidth H h0 terminal (⟨horizonClamp H.horizon s,
        horizonClamp_mem H.horizon_nonneg s⟩ : Icc (0 : ℝ) H.horizon) = W s
      simp only [W]
      rw [hΦ, historyWidth_final H h0 terminal hfin ⟨s, hmem⟩ hle, horizonClamp_eq_self hmem]
    have hVt : observedHistoryWidthValue H h0 terminal t = W t := by
      have hT : (⟨horizonClamp H.horizon t, horizonClamp_mem H.horizon_nonneg t⟩ :
          Icc (0 : ℝ) H.horizon) = T := Subtype.ext hclamp_t
      change historyWidth H h0 terminal (⟨horizonClamp H.horizon t,
        horizonClamp_mem H.horizon_nonneg t⟩ : Icc (0 : ℝ) H.horizon) = W t
      simp only [W]
      rw [hT, historyWidth_final H h0 terminal hfin T hdomain.1, hclamp_t]
    have hbound : ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ,
        (W (t + h) - W t) / h ≤ -2 * Real.pi - (-3 / (4 * (t + c))) * W t + ε := by
      intro ε hε
      obtain ⟨δ, hδ, hb⟩ := hclosed hfin
        ((finiteAncestorChain H terminal).component (Fin.last H.eventCount))
        (rfs_simply_connected_history H h0 (Fin.last H.eventCount)
          ((finiteAncestorChain H terminal).component (Fin.last H.eventCount)))
        t ⟨hdomain.1, htm.2⟩ ε hε
      refine ⟨min δ (H.horizon - t), lt_min hδ (by linarith [htm.2]), ?_⟩
      intro h hh
      have hh1 : h < δ := hh.2.trans_le (min_le_left _ _)
      have hh2 : t + h ≤ H.horizon := by
        have := hh.2.trans_le (min_le_right _ _)
        linarith
      have hstep := hb h ⟨hh.1, hh1⟩ hh2
      have hhmem : t + h ∈ Icc (0 : ℝ) H.horizon := ⟨by linarith [htm.1, hh.1], hh2⟩
      have hstep' : (W (t + h) - W t) / h ≤
          -2 * Real.pi - componentHalfScalar (H.stage (Fin.last H.eventCount))
            (H.finalSlab hfin).flow.base
            ((finiteAncestorChain H terminal).component (Fin.last H.eventCount)) t * W t +
            ε := by
        simp only [W, horizonClamp_eq_self hhmem, hclamp_t]
        exact hstep
      refine hstep'.trans ?_
      have hhalf : -3 / (4 * (t + c)) ≤ componentHalfScalar (H.stage (Fin.last H.eventCount))
          (H.finalSlab hfin).flow.base
          ((finiteAncestorChain H terminal).component (Fin.last H.eventCount)) t :=
        componentHalfScalar_le_of_scalarLowerBound_final (terminal := terminal)
          hc hscalar hfin hdomain htE
      have hmul := mul_le_mul_of_nonneg_right hhalf hWt
      linarith
    exact upperRightDiniLE_of_incrementBound hc htm.1 hVW hVt hWt le_rfl hbound

theorem observedHistoryWidthValue_upperRightDiniLE_of_historyIncoming
    (H : ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    {c : ℝ} (hc : 0 < c)
    (hscalar : HistoryScalarLowerBound H c) :
    ∀ t ∈ Ico (0 : ℝ) H.horizon, t ∉ H.eventTimes →
      UpperRightDiniLE (observedHistoryWidthValue H h0 terminal) t
        (-2 * Real.pi + 3 * observedHistoryWidthValue H h0 terminal t / (4 * (t + c))) :=
  observedHistoryWidthValue_upperRightDiniLE_of_slabIncrementBounds H h0 terminal hc hscalar
    (fun i p hSC => history_incoming_component_dini H i p hSC)
    (fun hfin p hSC => (closed_component_smooth_width (H.finalSlab hfin) p hSC).2.1)

theorem observedComparisonRecord_of_historyWidth_of_scalarLowerBound
    (H : ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    {c A : ℝ} (hc : 0 < c) (hHpos : 0 < H.horizon)
    (hscalar : HistoryScalarLowerBound H c)
    (hinitial : Extinction.Width.historyWidth H h0 terminal
      (Extinction.Width.historyStageTime H 0) ≤ A)
    (hcont : ∀ t : Icc (0 : ℝ) H.horizon, t.1 ∉ H.eventTimes →
      ContinuousAt (Extinction.Width.historyWidth H h0 terminal) t)
    (hrcont : ∀ i : Fin H.eventCount, H.time i.succ < H.horizon →
      ContinuousWithinAt (Extinction.Width.historyWidth H h0 terminal)
        (Ici (Extinction.Width.historyStageTime H i.succ))
        (Extinction.Width.historyStageTime H i.succ))
    (hjump : ∀ i : Fin H.eventCount,
      ENNReal.ofReal (Extinction.Width.historyWidth H h0 terminal
          (Extinction.Width.historyStageTime H i.succ)) ≤
        liminf (fun t : Icc (0 : ℝ) H.horizon =>
          ENNReal.ofReal (Extinction.Width.historyWidth H h0 terminal t))
          (𝓝[<] (Extinction.Width.historyStageTime H i.succ))) :
    Nonempty (ObservedComparisonRecord H c A) :=
  observedComparisonRecord_of_historyWidth H h0 terminal hc hHpos hinitial hcont hrcont hjump
    (observedHistoryWidthValue_upperRightDiniLE_of_historyIncoming H h0 terminal hc hscalar)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/ObservedWidthDini.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/ExtinctionTimeBound.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology ENNReal Manifold

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open DifferentialGeometry.PDE.RicciFlow.Extinction.Families
open DifferentialGeometry.PDE.RicciFlow.Extinction.Width

universe u

namespace ObservedHistory

theorem exists_observedComparisonRecord_of_historyWidth (H : ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (parameters : CutoffParameters)
    (cutoff : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i parameters)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A)
    (hscalar : HistoryScalarLowerBound H c)
    (hinitial : historyWidth H h0 terminal (historyStageTime H 0) ≤ A)
    (hthr : extinctionThreshold c A < H.horizon) :
    Nonempty (ObservedComparisonRecord H c A) :=
  observedComparisonRecord_of_historyWidth_of_scalarLowerBound H h0 terminal hc
    ((extinctionThreshold_nonneg hc hA).trans_lt hthr) hscalar hinitial
    (fun t ht => historyWidth_continuousAt_of_not_event H h0 terminal t fun i hi => ht ⟨i, hi.symm⟩)
    (fun i hi => historyWidth_rightContinuousAt_event H h0 terminal i hi)
    (fun i => historyWidth_event_jump H parameters cutoff h0 terminal i)

theorem isExtinctAtHorizon_of_historyWidth (H : ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (parameters : CutoffParameters)
    (cutoff : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i parameters)
    {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A)
    (hscalar : HistoryScalarLowerBound H c)
    (hinitial : ∀ terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier,
      historyWidth H h0 terminal (historyStageTime H 0) ≤ A)
    (hthr : extinctionThreshold c A < H.horizon) :
    H.IsExtinctAtHorizon :=
  H.final_empty_of_uniform_records hthr fun terminal =>
    exists_observedComparisonRecord_of_historyWidth H h0 parameters cutoff terminal hc hA hscalar
      (hinitial terminal) hthr

theorem not_nonempty_observedComparisonRecord_atZero (P : OrientedThreeStage.{u}) (g : P.Metric)
    {c A : ℝ} :
    ¬ Nonempty (ObservedComparisonRecord (atZero P g) c A) :=
  fun h => (lt_irrefl (0 : ℝ)) h.some.hypotheses.horizon_pos

end ObservedHistory

namespace ObservationTower

variable {P : OrientedThreeStage.{u}} {g : P.Metric}

theorem uniformRecordsAbove_of_historyWidth (T : ObservationTower P g)
    (h0 : ∀ (b : ℝ) (hb : 0 < b),
      ∀ c : ConnectedComponents ((T.observe b hb.le).stage 0).Carrier,
        SimplyConnectedSpace (((T.observe b hb.le).stage 0).component c).Carrier)
    (parameters : ℝ → CutoffParameters)
    (cutoff : ∀ (b : ℝ) (hb : 0 < b),
      ∀ i : Fin (T.observe b hb.le).eventCount,
        GeometricCutoffRecord (T.observe b hb.le) i (parameters b))
    {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A)
    (hscalar : ∀ (b : ℝ) (hb : 0 < b), HistoryScalarLowerBound (T.observe b hb.le) c)
    (hinitial : ∀ (b : ℝ) (hb : 0 < b),
      ∀ terminal : ConnectedComponents ((T.observe b hb.le).stage
        (Fin.last (T.observe b hb.le).eventCount)).Carrier,
      historyWidth (T.observe b hb.le) (h0 b hb) terminal
        (historyStageTime (T.observe b hb.le) 0) ≤ A) :
    T.UniformRecordsAbove c A :=
  fun b hb hlt terminal =>
    ObservedHistory.exists_observedComparisonRecord_of_historyWidth (T.observe b hb.le) (h0 b hb)
      (parameters b) (cutoff b hb) terminal hc hA (hscalar b hb) (hinitial b hb terminal) hlt

theorem towerExtinct_of_historyWidth (T : ObservationTower P g)
    (h0 : ∀ (b : ℝ) (hb : 0 < b),
      ∀ c : ConnectedComponents ((T.observe b hb.le).stage 0).Carrier,
        SimplyConnectedSpace (((T.observe b hb.le).stage 0).component c).Carrier)
    (parameters : ℝ → CutoffParameters)
    (cutoff : ∀ (b : ℝ) (hb : 0 < b),
      ∀ i : Fin (T.observe b hb.le).eventCount,
        GeometricCutoffRecord (T.observe b hb.le) i (parameters b))
    {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A)
    (hscalar : ∀ (b : ℝ) (hb : 0 < b), HistoryScalarLowerBound (T.observe b hb.le) c)
    (hinitial : ∀ (b : ℝ) (hb : 0 < b),
      ∀ terminal : ConnectedComponents ((T.observe b hb.le).stage
        (Fin.last (T.observe b hb.le).eventCount)).Carrier,
      historyWidth (T.observe b hb.le) (h0 b hb) terminal
        (historyStageTime (T.observe b hb.le) 0) ≤ A) :
    towerExtinct T :=
  T.towerExtinct_of_uniformRecordsAbove
    (T.uniformRecordsAbove_of_historyWidth h0 parameters cutoff hc hA hscalar hinitial)

theorem observe_le_extinctionThreshold_of_nonempty (T : ObservationTower P g) {c A : ℝ}
    (hrec : T.UniformRecordsAbove c A) {b : ℝ} (hb : 0 < b)
    (hne : Nonempty ((T.observe b hb.le).stage
      (Fin.last (T.observe b hb.le).eventCount)).Carrier) :
    b ≤ extinctionThreshold c A :=
  le_of_not_gt fun hlt =>
    ((T.records_iff_final_empty_of_threshold_lt b hb.le hlt).mp (hrec b hb hlt)).false
      hne.some

theorem uniformRecordsAbove_of_scalarLowerBound
    {P : OrientedThreeStage.{u}} [ConnectedSpace P.Carrier] [SimplyConnectedSpace P.Carrier]
    {g : P.Metric} (T : ObservationTower P g)
    (parameters : ℝ → CutoffParameters)
    (cutoff : ∀ (b : ℝ) (hb : 0 < b),
      ∀ i : Fin (T.observe b hb.le).eventCount,
        GeometricCutoffRecord (T.observe b hb.le) i (parameters b))
    {c : ℝ} (hc : 0 < c)
    (hscalar : ∀ (b : ℝ) (hb : 0 < b), HistoryScalarLowerBound (T.observe b hb.le) c) :
    ∃ Γ₀ : RegularRepresentative (I := ThreeModel) (positiveFreeContractibleClass P.orientation),
      T.UniformRecordsAbove c (familyMaximum g Γ₀.1) := by
  obtain ⟨Γ₀, hbound, _hscale, hhistory⟩ := rfs_initial_width_data P g
  refine ⟨Γ₀, ?_⟩
  refine T.uniformRecordsAbove_of_historyWidth
    (fun b hb => initialIdentification_components_simplyConnected P g (T.observe b hb.le)
      (T.observeInitial b hb.le))
    parameters cutoff hc (hbound.1.trans hbound.2.1) hscalar ?_
  intro b hb terminal
  exact (hhistory (T.observe b hb.le) (T.observeInitial b hb.le) (parameters b)
    (cutoff b hb) terminal).2.1

theorem uniformRecordsAbove_of_initialScalarLowerBound
    {P : OrientedThreeStage.{u}} [ConnectedSpace P.Carrier] [SimplyConnectedSpace P.Carrier]
    {g : P.Metric} (T : ObservationTower P g)
    (parameters : ℝ → CutoffParameters)
    (cutoff : ∀ (b : ℝ) (hb : 0 < b),
      ∀ i : Fin (T.observe b hb.le).eventCount,
        GeometricCutoffRecord (T.observe b hb.le) i (parameters b))
    {c : ℝ} (hc : 0 < c)
    (hscalar0 : ∀ (b : ℝ) (hb : 0 < b),
      ∀ y : ((T.observe b hb.le).stage 0).Carrier,
        -3 / (2 * ((T.observe b hb.le).time 0 + c)) ≤
          DifferentialGeometry.Geometry.Curvature.metricScalarAt
            ((T.observe b hb.le).initialMetric 0) y) :
    ∃ Γ₀ : RegularRepresentative (I := ThreeModel) (positiveFreeContractibleClass P.orientation),
      T.UniformRecordsAbove c (familyMaximum g Γ₀.1) :=
  T.uniformRecordsAbove_of_scalarLowerBound parameters cutoff hc fun b hb =>
    (DifferentialGeometry.PDE.RicciFlow.historyScalarLowerBound_of_history
      (cutoff b hb) hc (hscalar0 b hb)).1

theorem towerExtinct_of_initialScalarLowerBound
    {P : OrientedThreeStage.{u}} [ConnectedSpace P.Carrier] [SimplyConnectedSpace P.Carrier]
    {g : P.Metric} (T : ObservationTower P g)
    (parameters : ℝ → CutoffParameters)
    (cutoff : ∀ (b : ℝ) (hb : 0 < b),
      ∀ i : Fin (T.observe b hb.le).eventCount,
        GeometricCutoffRecord (T.observe b hb.le) i (parameters b))
    {c : ℝ} (hc : 0 < c)
    (hscalar0 : ∀ (b : ℝ) (hb : 0 < b),
      ∀ y : ((T.observe b hb.le).stage 0).Carrier,
        -3 / (2 * ((T.observe b hb.le).time 0 + c)) ≤
          DifferentialGeometry.Geometry.Curvature.metricScalarAt
            ((T.observe b hb.le).initialMetric 0) y) :
    towerExtinct T :=
  (T.uniformRecordsAbove_of_initialScalarLowerBound parameters cutoff hc hscalar0).elim
    fun _ h => T.towerExtinct_of_uniformRecordsAbove h

end ObservationTower

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/ExtinctionTimeBound.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/RetainedCoreUniformRecords.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Filter
open Bundle Manifold
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Families

def UpperRightDiniSlopeBound (W : ℝ → ℝ) (c t : ℝ) : Prop :=
  ∃ m : ℝ, -3 / (4 * (t + c)) ≤ m ∧
    ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ,
      (W (t + h) - W t) / h ≤ -2 * Real.pi - m * W t + ε

theorem upperRightDiniLE_of_slopeBound {W : ℝ → ℝ} {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (hWt : 0 ≤ W t) (h : UpperRightDiniSlopeBound W c t) :
    UpperRightDiniLE W t (-2 * Real.pi + 3 * W t / (4 * (t + c))) := by
  obtain ⟨m, hm, hbound⟩ := h
  exact DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.upperRightDiniLE_of_incrementBound
    hc ht (Filter.EventuallyEq.refl (𝓝[>] t) W) rfl hWt hm hbound

theorem upperRightDiniSlopeBound_linearWeight {H : ℝ} {c t : ℝ} (hc : 0 < c)
    (hcpi : 2 * Real.pi ≤ c) (ht : t ∈ Icc (0 : ℝ) H) :
    UpperRightDiniSlopeBound (fun s : ℝ => c * (H - s)) c t := by
  refine ⟨-3 / (4 * (t + c)), le_rfl, ?_⟩
  intro ε hε
  refine ⟨1, one_pos, ?_⟩
  intro h hh
  have hslope : (c * (H - (t + h)) - c * (H - t)) / h = -c := by
    field_simp [ne_of_gt hh.1]
    ring
  rw [hslope]
  have hden : 0 < 4 * (t + c) := by linarith [ht.1, hc]
  have hm : -3 / (4 * (t + c)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by norm_num) hden.le
  have hprod : 0 ≤ -(-3 / (4 * (t + c))) * (c * (H - t)) :=
    mul_nonneg (neg_nonneg.mpr hm) (mul_nonneg hc.le (by linarith [ht.2]))
  linarith [hε, hcpi, hprod]

theorem scalarComparisonHypotheses_of_slopeBound {c H : ℝ} {E : Set ℝ} {W : ℝ → ℝ}
    (hc : 0 < c) (hH : 0 < H) (hfinite : E.Finite) (hsub : E ⊆ Ioc 0 H)
    (hnonneg : ∀ t ∈ Icc 0 H, 0 ≤ W t)
    (hcont : ∀ t ∈ Icc 0 H, t ∉ E → ContinuousWithinAt W (Icc 0 H) t)
    (hrcont : ∀ t ∈ Ico 0 H, ContinuousWithinAt W (Ici t) t)
    (hjump : ∀ e ∈ E, (W e : EReal) ≤ liminf (fun s => (W s : EReal)) (𝓝[<] e))
    (hslope : ∀ t ∈ Ico 0 H, t ∉ E → UpperRightDiniSlopeBound W c t) :
    ScalarComparisonHypotheses c H E W where
  c_pos := hc
  horizon_pos := hH
  finite_events := hfinite
  events_subset := hsub
  nonneg := hnonneg
  continuous := hcont
  right_continuous := hrcont
  incoming_jump := hjump
  dini := fun t ht htE =>
    upperRightDiniLE_of_slopeBound hc ht.1 (hnonneg t ⟨ht.1, ht.2.le⟩) (hslope t ht htE)

end DifferentialGeometry.PDE.RicciFlow.Extinction.Families

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open DifferentialGeometry.PDE.RicciFlow.Extinction.Families

universe u

def ObservationTower.UniformScalarComparisonsAbove {P : OrientedThreeStage.{u}} {g : P.Metric}
    (T : ObservationTower P g) (c A : ℝ) : Prop :=
  ∀ (b : ℝ) (hb : 0 < b), extinctionThreshold c A < b →
    ∀ _terminal : ConnectedComponents ((T.observe b hb.le).stage
      (Fin.last (T.observe b hb.le).eventCount)).Carrier,
      ∃ W : ℝ → ℝ,
        ScalarComparisonHypotheses c (T.observe b hb.le).horizon
          (T.observe b hb.le).eventTimes W ∧ W 0 ≤ A

def ObservationTower.UniformSlopeBoundsAbove {P : OrientedThreeStage.{u}} {g : P.Metric}
    (T : ObservationTower P g) (c A : ℝ) : Prop :=
  ∀ (b : ℝ) (hb : 0 < b), extinctionThreshold c A < b →
    ∀ _terminal : ConnectedComponents ((T.observe b hb.le).stage
      (Fin.last (T.observe b hb.le).eventCount)).Carrier,
      ∃ W : ℝ → ℝ,
        (∀ t ∈ Icc 0 (T.observe b hb.le).horizon, 0 ≤ W t) ∧
        (∀ t ∈ Icc 0 (T.observe b hb.le).horizon, t ∉ (T.observe b hb.le).eventTimes →
          ContinuousWithinAt W (Icc 0 (T.observe b hb.le).horizon) t) ∧
        (∀ t ∈ Ico 0 (T.observe b hb.le).horizon, ContinuousWithinAt W (Ici t) t) ∧
        (∀ e ∈ (T.observe b hb.le).eventTimes,
          (W e : EReal) ≤ liminf (fun s => (W s : EReal)) (𝓝[<] e)) ∧
        (∀ t ∈ Ico 0 (T.observe b hb.le).horizon, t ∉ (T.observe b hb.le).eventTimes →
          UpperRightDiniSlopeBound W c t) ∧
        W 0 ≤ A

theorem ObservationTower.uniformRecordsAbove_iff_uniformScalarComparisonsAbove
    {P : OrientedThreeStage.{u}} {g : P.Metric} (T : ObservationTower P g) {c A : ℝ} :
    T.UniformRecordsAbove c A ↔ T.UniformScalarComparisonsAbove c A := by
  constructor
  · intro h b hb hlt terminal
    obtain ⟨R⟩ := h b hb hlt terminal
    exact ⟨R.value, R.hypotheses, R.initial_le⟩
  · intro h b hb hlt terminal
    obtain ⟨W, hW, hinit⟩ := h b hb hlt terminal
    exact ⟨{ value := W, hypotheses := hW, initial_le := hinit }⟩

theorem ObservationTower.uniformRecordsAbove_iff_isEmpty_above_threshold
    {P : OrientedThreeStage.{u}} {g : P.Metric} (T : ObservationTower P g) {c A : ℝ} :
    T.UniformRecordsAbove c A ↔
      ∀ (b : ℝ) (hb : 0 < b), extinctionThreshold c A < b →
        IsEmpty ((T.observe b hb.le).stage
          (Fin.last (T.observe b hb.le).eventCount)).Carrier :=
  ⟨fun h b hb hlt => (T.records_iff_final_empty_of_threshold_lt b hb.le hlt).mp (h b hb hlt),
    T.uniformRecordsAbove_of_records_vacuous⟩

theorem ObservationTower.not_uniformRecordsAbove_of_nonempty_above_threshold
    {P : OrientedThreeStage.{u}} {g : P.Metric} (T : ObservationTower P g) {c A : ℝ}
    (h : ∃ (b : ℝ) (hb : 0 < b), extinctionThreshold c A < b ∧
      Nonempty ((T.observe b hb.le).stage
        (Fin.last (T.observe b hb.le).eventCount)).Carrier) :
    ¬ T.UniformRecordsAbove c A := by
  rintro hrec
  obtain ⟨b, hb, hlt, hne⟩ := h
  exact hne.elim fun x =>
    (T.uniformRecordsAbove_iff_isEmpty_above_threshold.mp hrec b hb hlt).false x

theorem ObservationTower.uniformRecordsAbove_of_uniformSlopeBoundsAbove
    {P : OrientedThreeStage.{u}} {g : P.Metric} (T : ObservationTower P g) {c A : ℝ}
    (hc : 0 < c) (h : T.UniformSlopeBoundsAbove c A) : T.UniformRecordsAbove c A := by
  rw [T.uniformRecordsAbove_iff_uniformScalarComparisonsAbove]
  intro b hb hlt terminal
  obtain ⟨W, hnonneg, hcont, hrcont, hjump, hslope, hinit⟩ := h b hb hlt terminal
  refine ⟨W, scalarComparisonHypotheses_of_slopeBound hc (by simpa using hb)
    (ObservedHistory.eventTimes_finite (T.observe b hb.le))
    (ObservedHistory.eventTimes_subset_Ioc (T.observe b hb.le))
    hnonneg hcont hrcont hjump hslope, hinit⟩

theorem observedComparisonRecord_nonempty_of_slopeBound {H : ObservedHistory.{u}} {c A : ℝ}
    {W : ℝ → ℝ} (hc : 0 < c) (hH : 0 < H.horizon)
    (hnonneg : ∀ t ∈ Icc 0 H.horizon, 0 ≤ W t)
    (hcont : ∀ t ∈ Icc 0 H.horizon, t ∉ H.eventTimes →
      ContinuousWithinAt W (Icc 0 H.horizon) t)
    (hrcont : ∀ t ∈ Ico 0 H.horizon, ContinuousWithinAt W (Ici t) t)
    (hjump : ∀ e ∈ H.eventTimes, (W e : EReal) ≤ liminf (fun s => (W s : EReal)) (𝓝[<] e))
    (hslope : ∀ t ∈ Ico 0 H.horizon, t ∉ H.eventTimes → UpperRightDiniSlopeBound W c t)
    (hinit : W 0 ≤ A) :
    Nonempty (ObservedComparisonRecord H c A) :=
  ⟨{ value := W
     hypotheses := scalarComparisonHypotheses_of_slopeBound hc hH
       (ObservedHistory.eventTimes_finite H) (ObservedHistory.eventTimes_subset_Ioc H)
       hnonneg hcont hrcont hjump hslope
     initial_le := hinit }⟩

theorem ObservationTower.uniformRecordsAbove_empty (P : OrientedThreeStage.{u})
    [hP : IsEmpty P.Carrier] (g : P.Metric) (c A : ℝ) :
    (RetainedCoreObservationTower.empty P g).toObservationTower.UniformRecordsAbove c A :=
  ObservationTower.uniformRecordsAbove_of_records_vacuous _
    (fun b hb _ => by
      have h0 : IsEmpty (((RetainedCoreObservationTower.empty P g).toObservationTower.observe 0
          le_rfl).stage
          (Fin.last ((RetainedCoreObservationTower.empty P g).toObservationTower.observe 0
            le_rfl).eventCount)).Carrier :=
        ⟨fun x => hP.false x⟩
      exact @ObservationTower.empty_absorbing P g
        ((RetainedCoreObservationTower.empty P g).toObservationTower) 0 b le_rfl hb.le hb.le h0)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery

universe u

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Extinction.Families

theorem hasCoreCompatibleObservationTower_of_retainedCoreTower_uniformRecordsAbove
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (T : RetainedCoreObservationTower
      (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (hbfr : T.hasBoundaryFrameReversing) (hctrl : T.hasPoincareStandardDiscarded)
    {c A : ℝ} (hrec : T.toObservationTower.UniformRecordsAbove c A) :
    hasCoreCompatibleObservationTower M g :=
  hasCoreCompatibleObservationTower_of_retainedCoreTower_cutCap M g T hbfr hctrl
    (T.toObservationTower.towerExtinct_of_uniformRecordsAbove hrec)

theorem hasExtinctObservationTower_of_retainedCoreTower_uniformRecordsAbove
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (T : RetainedCoreObservationTower
      (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (hbfr : T.hasBoundaryFrameReversing) (hctrl : T.hasPoincareStandardDiscarded)
    {c A : ℝ} (hrec : T.toObservationTower.UniformRecordsAbove c A) :
    hasExtinctObservationTower M g :=
  hasExtinctObservationTower_of_retainedCoreTower_cutCap M g T hbfr hctrl
    (T.toObservationTower.towerExtinct_of_uniformRecordsAbove hrec)

theorem hasExtinctObservationTower_of_retainedCoreTower_uniformScalarComparisonsAbove
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (T : RetainedCoreObservationTower
      (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (hbfr : T.hasBoundaryFrameReversing) (hctrl : T.hasPoincareStandardDiscarded)
    {c A : ℝ} (h : T.toObservationTower.UniformScalarComparisonsAbove c A) :
    hasExtinctObservationTower M g :=
  hasExtinctObservationTower_of_retainedCoreTower_uniformRecordsAbove M g T hbfr hctrl
    (T.toObservationTower.uniformRecordsAbove_iff_uniformScalarComparisonsAbove.mpr h)

theorem hasExtinctObservationTower_of_retainedCoreTower_uniformSlopeBoundsAbove
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (T : RetainedCoreObservationTower
      (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (hbfr : T.hasBoundaryFrameReversing) (hctrl : T.hasPoincareStandardDiscarded)
    {c A : ℝ} (hc : 0 < c) (h : T.toObservationTower.UniformSlopeBoundsAbove c A) :
    hasExtinctObservationTower M g :=
  hasExtinctObservationTower_of_retainedCoreTower_uniformRecordsAbove M g T hbfr hctrl
    (T.toObservationTower.uniformRecordsAbove_of_uniformSlopeBoundsAbove hc h)

theorem hasExtinctObservationTower_of_retainedCoreTower_isEmpty_above_threshold
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (T : RetainedCoreObservationTower
      (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (hbfr : T.hasBoundaryFrameReversing) (hctrl : T.hasPoincareStandardDiscarded)
    {c A : ℝ} (h : ∀ (b : ℝ) (hb : 0 < b), extinctionThreshold c A < b →
      (T.toObservationTower.observe b hb.le).IsExtinctAtHorizon) :
    hasExtinctObservationTower M g :=
  hasExtinctObservationTower_of_retainedCoreTower_uniformRecordsAbove M g T hbfr hctrl
    (T.toObservationTower.uniformRecordsAbove_iff_isEmpty_above_threshold.mpr h)

end DifferentialGeometry.PDE.RicciFlow.Surgery
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/RetainedCoreUniformRecords.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/RetainedCoreExtinctionTimeBound.lean ======
section


set_option autoImplicit false

noncomputable section

open scoped Topology Manifold

namespace DifferentialGeometry.PDE.RicciFlow.Surgery

universe u

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Extinction.Families

theorem hasExtinctObservationTower_of_retainedCoreTower_scalarLowerBound
    {M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3}
    [SimplyConnectedSpace M.Carrier]
    {g : SmoothRiemannianMetric (𝓡 3) M.Carrier}
    (T : RetainedCoreObservationTower
      (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (hbfr : T.hasBoundaryFrameReversing) (hctrl : T.hasPoincareStandardDiscarded)
    (parameters : ℝ → CutoffParameters)
    (cutoff : ∀ (b : ℝ) (hb : 0 < b),
      ∀ i : Fin (T.toObservationTower.observe b hb.le).eventCount,
        GeometricCutoffRecord (T.toObservationTower.observe b hb.le) i (parameters b))
    {c : ℝ} (hc : 0 < c)
    (hscalar : ∀ (b : ℝ) (hb : 0 < b),
      HistoryScalarLowerBound (T.toObservationTower.observe b hb.le) c) :
    hasExtinctObservationTower M g :=
  letI : ConnectedSpace
      (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold).Carrier :=
    M.connected
  letI : SimplyConnectedSpace
      (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold).Carrier :=
    inferInstanceAs (SimplyConnectedSpace M.Carrier)
  (T.toObservationTower.uniformRecordsAbove_of_scalarLowerBound parameters cutoff hc hscalar).elim
    fun _ h =>
      hasExtinctObservationTower_of_retainedCoreTower_uniformRecordsAbove M g T hbfr hctrl h

theorem exists_poincare_controlled_extinction_of_retainedCoreTower_scalarLowerBound
    {M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3}
    [SimplyConnectedSpace M.Carrier]
    {g : SmoothRiemannianMetric (𝓡 3) M.Carrier}
    (T : RetainedCoreObservationTower
      (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (hbfr : T.hasBoundaryFrameReversing) (hctrl : T.hasPoincareStandardDiscarded)
    (parameters : ℝ → CutoffParameters)
    (cutoff : ∀ (b : ℝ) (hb : 0 < b),
      ∀ i : Fin (T.toObservationTower.observe b hb.le).eventCount,
        GeometricCutoffRecord (T.toObservationTower.observe b hb.le) i (parameters b))
    {c : ℝ} (hc : 0 < c)
    (hscalar : ∀ (b : ℝ) (hb : 0 < b),
      HistoryScalarLowerBound (T.toObservationTower.observe b hb.le) c) :
    Nonempty (PoincareControlledExtinction M.toClosedOrientedManifold g) :=
  exists_poincare_controlled_extinction_of_extinctObservationTower M g
    (hasExtinctObservationTower_of_retainedCoreTower_scalarLowerBound T hbfr hctrl parameters
      cutoff hc hscalar)

end DifferentialGeometry.PDE.RicciFlow.Surgery
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/RetainedCoreExtinctionTimeBound.lean ======
