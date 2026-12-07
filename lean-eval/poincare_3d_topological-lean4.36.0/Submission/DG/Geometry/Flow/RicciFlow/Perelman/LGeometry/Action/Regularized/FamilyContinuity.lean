-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/Integral/ParametricIntervalContinuity.lean, DifferentialGeometry/Topology/Manifold/CurveEndpointPerturbation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Regularized/FamilyContinuity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Defs
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Basic
import Submission.DG.Geometry.Metric.Family.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/Integral/ParametricIntervalContinuity.lean ======
section


open Filter MeasureTheory Set
open scoped Topology Interval

namespace intervalIntegral

variable {X F : Type*} [TopologicalSpace X] [FirstCountableTopology X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem continuousOn_integral_of_continuousOn_prod
    {f : X × ℝ → F} {V : Set X} {a b : ℝ}
    (hV : IsOpen V) (hf : ContinuousOn f (V ×ˢ [[a, b]])) :
    ContinuousOn (fun x => ∫ s in a..b, f (x, s)) V := by
  intro x hx
  have hcenter : ContinuousOn (fun s => f (x, s)) [[a, b]] :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun s hs => ⟨hx, hs⟩)
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hcenter
  obtain ⟨W, hW, hnear⟩ := isCompact_uIcc.mem_uniformity_of_prod
    (f := fun x s => f (x, s)) hf hx (Metric.dist_mem_uniformity (by norm_num : (0 : ℝ) < 1))
  have hWnhds : W ∈ 𝓝 x := by simpa only [hV.nhdsWithin_eq hx] using hW
  have hcont : ContinuousAt (fun x => ∫ s in a..b, f (x, s)) x := by
    refine continuousAt_of_dominated_interval (bound := fun _ => C + 1)
      ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hV.mem_nhds hx] with y hy
      have hs : ContinuousOn (fun s => f (y, s)) (Ι a b) :=
        hf.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun s hs => ⟨hy, uIoc_subset_uIcc hs⟩)
      exact hs.aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [hWnhds] with y hy
      apply ae_of_all
      intro t ht
      have hh := hnear y hy t (uIoc_subset_uIcc ht)
      have hc := hC t (uIoc_subset_uIcc ht)
      have hn : ‖f (y, t)‖ ≤ ‖f (y, t) - f (x, t)‖ + ‖f (x, t)‖ := norm_le_norm_sub_add _ _
      change dist (f (y, t)) (f (x, t)) < 1 at hh
      rw [dist_eq_norm] at hh
      linarith
    · refine ae_of_all _ (fun s hs => ?_)
      have hp : ContinuousOn (fun y => f (y, s)) V :=
        hf.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun y hy => ⟨hy, uIoc_subset_uIcc hs⟩)
      exact (hp x hx).continuousAt (hV.mem_nhds hx)
  exact hcont.continuousWithinAt

end intervalIntegral
end
-- ====== end DifferentialGeometry/Analysis/Integration/Integral/ParametricIntervalContinuity.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/CurveEndpointPerturbation.lean ======
section


set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Geometry

open Filter Set
open scoped ContDiff Manifold Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_contMDiff_endpoint_perturbation_eqOn
    (gamma : ℝ → M) (hgamma : ContMDiff 𝓘(ℝ, ℝ) I 1 gamma)
    {a b : ℝ} (hab : a < b) :
    ∃ V : Set E, IsOpen V ∧ extChartAt I (gamma b) (gamma b) ∈ V ∧
      ∃ alpha : E × ℝ → M,
        ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) I 1 alpha (V ×ˢ (univ : Set ℝ)) ∧
        (∀ A ∈ V, ContMDiff 𝓘(ℝ, ℝ) I 1 (fun s => alpha (A, s))) ∧
        (∀ A ∈ V, EqOn (fun s => alpha (A, s)) gamma (Iic a)) ∧
        (∀ A ∈ V, alpha (A, b) = (extChartAt I (gamma b)).symm A) ∧
        ∀ s, alpha (extChartAt I (gamma b) (gamma b), s) = gamma s := by
  classical
  let p := gamma b
  let q : E := extChartAt I p p
  obtain ⟨eps, heps, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_extChartAt_target (I := I) p) q (mem_extChartAt_target p)
  let r := eps / 4
  have hr : 0 < r := by dsimp only [r]; positivity
  have houter : Metric.ball q (2 * r) ⊆ (extChartAt I p).target := by
    intro z hz
    exact hball (lt_of_lt_of_le hz (by change 2 * r ≤ eps; dsimp only [r]; linarith))
  have hcoord : ContinuousAt (fun s => extChartAt I p (gamma s)) b :=
    (continuousAt_extChartAt (I := I) p).comp hgamma.continuous.continuousAt
  have hgood : {s : ℝ | gamma s ∈ (extChartAt I p).source ∧
      extChartAt I p (gamma s) ∈ Metric.ball q r} ∈ 𝓝 b := by
    filter_upwards [hgamma.continuous.continuousAt.eventually
      ((isOpen_extChartAt_source (I := I) p).mem_nhds (mem_extChartAt_source p)),
      hcoord.eventually (Metric.ball_mem_nhds q hr)] with s hs hc
    exact ⟨hs, hc⟩
  obtain ⟨delta, hdelta, hdeltaGood⟩ := Metric.mem_nhds_iff.mp hgood
  let d : ℝ := min delta (b - a)
  have hd : 0 < d := lt_min hdelta (sub_pos.mpr hab)
  let cut : ContDiffBump b :=
    { rIn := d / 4, rOut := d / 2, rIn_pos := by positivity,
      rIn_lt_rOut := by linarith }
  let W : Set ℝ := Metric.ball b delta
  let V : Set E := Metric.ball q r
  let coord : E × ℝ → E := fun z =>
    extChartAt I p (gamma z.2) + cut z.2 • (z.1 - q)
  let alpha : E × ℝ → M := fun z =>
    if z.2 ∈ W then (extChartAt I p).symm (coord z) else gamma z.2
  have hV : IsOpen V := Metric.isOpen_ball
  have hqV : q ∈ V := Metric.mem_ball_self hr
  have hW : IsOpen W := Metric.isOpen_ball
  have hbW : b ∈ W := Metric.mem_ball_self hdelta
  have htarget (A : E) (hA : A ∈ V) (s : ℝ) (hs : s ∈ W) :
      coord (A, s) ∈ (extChartAt I p).target := by
    apply houter
    rw [Metric.mem_ball, dist_eq_norm]
    have hu : ‖extChartAt I p (gamma s) - q‖ < r := by
      simpa only [Metric.mem_ball, dist_eq_norm] using (hdeltaGood hs).2
    have hv : ‖A - q‖ < r := by simpa only [V, Metric.mem_ball, dist_eq_norm] using hA
    have hpert : ‖cut s • (A - q)‖ ≤ ‖A - q‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg cut.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) cut.le_one
    calc
      ‖coord (A, s) - q‖ = ‖(extChartAt I p (gamma s) - q) + cut s • (A - q)‖ := by
        congr 1
        dsimp only [coord]
        abel
      _ ≤ ‖extChartAt I p (gamma s) - q‖ + ‖cut s • (A - q)‖ := norm_add_le _ _
      _ < 2 * r := by linarith
  have hzero (s : ℝ) (hs : cut s = 0) (A : E) : alpha (A, s) = gamma s := by
    dsimp only [alpha]
    split_ifs with hsW
    · dsimp only [coord]
      rw [hs, zero_smul, add_zero]
      exact (extChartAt I p).left_inv (hdeltaGood hsW).1
    · rfl
  have halphaAt (z : E × ℝ) (hz : z.1 ∈ V) :
      ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) I 1 alpha z := by
    by_cases hs : z.2 ∈ W
    · have hc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1
          (fun s => extChartAt I p (gamma s)) z.2 :=
        (contMDiffAt_extChartAt' (I := I) (n := 1) (x := p)
          (by simpa only [extChartAt_source] using (hdeltaGood hs).1)).comp
            z.2 (hgamma z.2)
      have hcoordMD : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) 1 coord z :=
        (hc.comp z contMDiffAt_snd).add
          (((cut.contDiff.contMDiff).contMDiffAt.comp z contMDiffAt_snd).smul
            (contMDiffAt_fst.sub contMDiffAt_const))
      have hi : ContMDiffAt 𝓘(ℝ, E) I 1 (extChartAt I p).symm (coord z) :=
        (contMDiffOn_extChartAt_symm (I := I) (n := 1) p _ (htarget z.1 hz z.2 hs)).contMDiffAt
          ((isOpen_extChartAt_target (I := I) p).mem_nhds (htarget z.1 hz z.2 hs))
      apply (hi.comp z hcoordMD).congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt.eventually (hW.mem_nhds hs)] with y hy
      exact ite_eq_left hy
    · have hout : d / 2 < dist z.2 b := by
        have hn : delta ≤ dist z.2 b := le_of_not_gt hs
        have hdDelta : d ≤ delta := min_le_left _ _
        linarith
      have hnzero : ∀ᶠ s in 𝓝 z.2, cut s = 0 := by
        filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
          (Ioi_mem_nhds hout)] with s hs
        exact cut.zero_of_le_dist hs.le
      apply (hgamma.contMDiffAt.comp z contMDiffAt_snd).congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt.tendsto.eventually hnzero] with y hy
      exact hzero y.2 hy y.1
  have halpha : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) I 1 alpha
      (V ×ˢ (univ : Set ℝ)) := fun z hz => (halphaAt z hz.1).contMDiffWithinAt
  refine ⟨V, hV, hqV, alpha, halpha, ?_, ?_, ?_, ?_⟩
  · intro A hA s
    exact (halphaAt (A, s) hA).comp s (contMDiffAt_const.prodMk contMDiffAt_id)
  · intro A hA s hs
    apply hzero s
    apply cut.zero_of_le_dist
    have hdba : d ≤ b - a := min_le_right _ _
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hs.trans hab.le))]
    dsimp only [cut]
    have hsle : s ≤ a := hs
    linarith
  · intro A hA
    have hone : cut b = 1 := cut.one_of_mem_closedBall (Metric.mem_closedBall_self cut.rIn_pos.le)
    dsimp only [alpha]
    rw [ite_eq_left hbW]
    dsimp only [coord, p, q]
    rw [hone, one_smul, add_sub_cancel]
  · intro s
    dsimp only [alpha]
    split_ifs with hs
    · dsimp only [coord]
      rw [sub_self, smul_zero, add_zero]
      exact (extChartAt I p).left_inv (hdeltaGood hs).1
    · rfl

theorem exists_contMDiff_endpoint_perturbation
    (gamma : ℝ → M) (hgamma : ContMDiff 𝓘(ℝ, ℝ) I 1 gamma)
    {a b : ℝ} (hab : a < b) :
    ∃ V : Set E, IsOpen V ∧ extChartAt I (gamma b) (gamma b) ∈ V ∧
      ∃ alpha : E × ℝ → M,
        ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) I 1 alpha (V ×ˢ (univ : Set ℝ)) ∧
        (∀ A ∈ V, ContMDiff 𝓘(ℝ, ℝ) I 1 (fun s => alpha (A, s))) ∧
        (∀ A ∈ V, alpha (A, a) = gamma a) ∧
        (∀ A ∈ V, alpha (A, b) = (extChartAt I (gamma b)).symm A) ∧
        ∀ s, alpha (extChartAt I (gamma b) (gamma b), s) = gamma s := by
  obtain ⟨V, hV, hqV, alpha, halpha, hslices, hfixed, hend, hcenter⟩ :=
    exists_contMDiff_endpoint_perturbation_eqOn gamma hgamma hab
  exact ⟨V, hV, hqV, alpha, halpha, hslices,
    fun A hA => hfixed A hA (mem_Iic.mpr le_rfl), hend, hcenter⟩

theorem exists_contMDiff_two_endpoint_perturbation
    (gamma : ℝ → M) (hgamma : ContMDiff 𝓘(ℝ, ℝ) I 1 gamma)
    {a b : ℝ} (hab : a < b) :
    ∃ V W : Set E, IsOpen V ∧ IsOpen W ∧
      extChartAt I (gamma a) (gamma a) ∈ V ∧
      extChartAt I (gamma b) (gamma b) ∈ W ∧
      ∃ alpha : (E × E) × ℝ → M,
        ContMDiffOn (𝓘(ℝ, E × E).prod 𝓘(ℝ, ℝ)) I 1 alpha ((V ×ˢ W) ×ˢ univ) ∧
        (∀ A ∈ V, ∀ B ∈ W, ContMDiff 𝓘(ℝ, ℝ) I 1 (fun s => alpha ((A, B), s))) ∧
        (∀ A ∈ V, ∀ B ∈ W, alpha ((A, B), a) = (extChartAt I (gamma a)).symm A) ∧
        (∀ A ∈ V, ∀ B ∈ W, alpha ((A, B), b) = (extChartAt I (gamma b)).symm B) ∧
        ∀ s, alpha ((extChartAt I (gamma a) (gamma a),
          extChartAt I (gamma b) (gamma b)), s) = gamma s := by
  classical
  let c : ℝ := (3 * a + b) / 4
  let d : ℝ := (a + 3 * b) / 4
  let m : ℝ := (a + b) / 2
  have hac : a < c := by dsimp only [c]; linarith
  have hcm : c < m := by dsimp only [c, m]; linarith
  have hmd : m < d := by dsimp only [m, d]; linarith
  have hdb : d < b := by dsimp only [d]; linarith
  let gammaRev : ℝ → M := fun s => gamma (-s)
  have hrev : ContMDiff 𝓘(ℝ, ℝ) I 1 gammaRev :=
    hgamma.comp contDiff_neg.contMDiff
  obtain ⟨V, hV, hqV, left, hleft, hleftSlices, hleftFixed, hleftEnd, hleftCenter⟩ :=
    exists_contMDiff_endpoint_perturbation_eqOn gammaRev hrev (neg_lt_neg hac)
  obtain ⟨W, hW, hqW, right, hright, hrightSlices, hrightFixed, hrightEnd, hrightCenter⟩ :=
    exists_contMDiff_endpoint_perturbation_eqOn gamma hgamma hdb
  have hqV' : extChartAt I (gamma a) (gamma a) ∈ V := by
    simpa only [gammaRev, neg_neg] using hqV
  let U : Set ((E × E) × ℝ) := (V ×ˢ W) ×ˢ univ
  let alpha : (E × E) × ℝ → M := fun z =>
    if z.2 ≤ m then left (z.1.1, -z.2) else right (z.1.2, z.2)
  have hU : IsOpen U := (hV.prod hW).prod isOpen_univ
  have hleftEq (A : E) (hA : A ∈ V) (s : ℝ) (hs : c ≤ s) :
      left (A, -s) = gamma s := by
    have hh := hleftFixed A hA (neg_le_neg hs)
    simpa only [gammaRev, neg_neg] using hh
  have hrightEq (B : E) (hB : B ∈ W) (s : ℝ) (hs : s ≤ d) :
      right (B, s) = gamma s := hrightFixed B hB hs
  have hleftAt (z : (E × E) × ℝ) (hz : z ∈ U) :
      ContMDiffAt (𝓘(ℝ, E × E).prod 𝓘(ℝ, ℝ)) I 1
        (fun z : (E × E) × ℝ => left (z.1.1, -z.2)) z := by
    have hbase := (hleft (z.1.1, -z.2) ⟨hz.1.1, mem_univ _⟩).contMDiffAt
      ((hV.prod isOpen_univ).mem_nhds ⟨hz.1.1, mem_univ _⟩)
    apply hbase.comp z
    exact ((contDiff_fst.contMDiff).contMDiffAt.comp z contMDiffAt_fst).prodMk
      (contMDiffAt_snd.neg)
  have hrightAt (z : (E × E) × ℝ) (hz : z ∈ U) :
      ContMDiffAt (𝓘(ℝ, E × E).prod 𝓘(ℝ, ℝ)) I 1
        (fun z : (E × E) × ℝ => right (z.1.2, z.2)) z := by
    have hbase := (hright (z.1.2, z.2) ⟨hz.1.2, mem_univ _⟩).contMDiffAt
      ((hW.prod isOpen_univ).mem_nhds ⟨hz.1.2, mem_univ _⟩)
    apply hbase.comp z
    exact ((contDiff_snd.contMDiff).contMDiffAt.comp z contMDiffAt_fst).prodMk contMDiffAt_snd
  have halphaAt (z : (E × E) × ℝ) (hz : z ∈ U) :
      ContMDiffAt (𝓘(ℝ, E × E).prod 𝓘(ℝ, ℝ)) I 1 alpha z := by
    rcases lt_trichotomy z.2 m with hs | hs | hs
    · apply (hleftAt z hz).congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt.eventually (Iio_mem_nhds hs)] with w hw
      exact ite_eq_left hw.le
    · have htime : z.2 ∈ Ioo c d := by rw [hs]; exact ⟨hcm, hmd⟩
      apply (hgamma.contMDiffAt.comp z contMDiffAt_snd).congr_of_eventuallyEq
      filter_upwards [hU.mem_nhds hz,
        continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds htime)] with w hw htw
      dsimp only [alpha]
      split_ifs
      · exact hleftEq w.1.1 hw.1.1 w.2 htw.1.le
      · exact hrightEq w.1.2 hw.1.2 w.2 htw.2.le
    · apply (hrightAt z hz).congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt.eventually (Ioi_mem_nhds hs)] with w hw
      exact ite_eq_right (not_le.mpr hw)
  refine ⟨V, W, hV, hW, hqV', hqW, alpha,
    fun z hz => (halphaAt z hz).contMDiffWithinAt, ?_, ?_, ?_, ?_⟩
  · intro A hA B hB s
    exact (halphaAt ((A, B), s) ⟨⟨hA, hB⟩, mem_univ _⟩).comp s
      (contMDiffAt_const.prodMk contMDiffAt_id)
  · intro A hA B hB
    have ham : a ≤ m := (hac.trans hcm).le
    dsimp only [alpha]
    rw [ite_eq_left ham]
    simpa only [gammaRev, neg_neg] using hleftEnd A hA
  · intro A hA B hB
    have hbm : ¬ b ≤ m := not_le.mpr (hmd.trans hdb)
    dsimp only [alpha]
    rw [ite_eq_right hbm]
    exact hrightEnd B hB
  · intro s
    dsimp only [alpha]
    split_ifs
    · simpa only [gammaRev, neg_neg] using hleftCenter (-s)
    · exact hrightCenter s


end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/CurveEndpointPerturbation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Regularized/FamilyContinuity.lean ======
section


set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open scoped ContDiff Manifold Topology Interval

variable {F E H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {D : RealTimeInterval}

theorem continuousOn_lVelocity_family
    {alpha : F × Real → M} {V : Set F} {K : Set Real}
    (hVopen : IsOpen V) (hKopen : IsOpen K)
    (halpha : ContMDiffOn
      (𝓘(Real, F).prod 𝓘(Real, Real)) I 1 alpha (V ×ˢ K)) :
    ContinuousOn
      (fun q : F × Real ↦
        (TotalSpace.mk' E (E := TangentSpace I)
          (alpha q)
          (lVelocity (I := I) (fun s ↦ alpha (q.1, s)) q.2) :
            TangentBundle I M)) (V ×ˢ K) := by
  let J := 𝓘(Real, F).prod 𝓘(Real, Real)
  let U := V ×ˢ K
  have hUopen : IsOpen U := hVopen.prod hKopen
  have htm :=
    halpha.continuousOn_tangentMapWithin le_rfl hUopen.uniqueMDiffOn
  have hunit : ContMDiff J J.tangent ∞
      (fun q : F × Real ↦
        (TotalSpace.mk' (F × Real) q ((0 : F), (1 : Real)) :
          TangentBundle J (F × Real))) := by
    have hF : ContMDiff 𝓘(Real, F) 𝓘(Real, F).tangent ∞
        (fun z : F ↦ (TotalSpace.mk' F z (0 : F) : TangentBundle 𝓘(Real, F) F)) :=
      (contMDiff_vectorSpace_iff_contDiff
        (V := fun _ : F ↦ (0 : F))).mpr contDiff_const
    have hR : ContMDiff 𝓘(Real, Real) 𝓘(Real, Real).tangent ∞
        (fun r : Real ↦
          (TotalSpace.mk' Real r (1 : Real) : TangentBundle 𝓘(Real, Real) Real)) :=
      (contMDiff_vectorSpace_iff_contDiff
        (V := fun _ : Real ↦ (1 : Real))).mpr contDiff_const
    have hpair := (hF.comp contMDiff_fst).prodMk (hR.comp contMDiff_snd)
    have hsymm : ContMDiff
        (𝓘(Real, F).tangent.prod 𝓘(Real, Real).tangent) J.tangent ∞
        ((equivTangentBundleProd 𝓘(Real, F) F
          𝓘(Real, Real) Real).symm) :=
      contMDiff_equivTangentBundleProd_symm
    change ContMDiff J J.tangent ∞
      ((equivTangentBundleProd 𝓘(Real, F) F
        𝓘(Real, Real) Real).symm ∘ fun q : F × Real ↦
          ((TotalSpace.mk' F q.1 (0 : F) : TangentBundle 𝓘(Real, F) F),
            (TotalSpace.mk' Real q.2 (1 : Real) :
              TangentBundle 𝓘(Real, Real) Real)))
    exact hsymm.comp hpair
  have hcomp : ContinuousOn
      (fun q : F × Real ↦ tangentMapWithin J I alpha U
        (TotalSpace.mk' (F × Real) q ((0 : F), (1 : Real)))) U :=
    htm.comp hunit.continuous.continuousOn (fun _ hq ↦ hq)
  refine hcomp.congr ?_
  intro q hq
  have hwithin : mfderivWithin J I alpha U q = mfderiv J I alpha q :=
    mfderivWithin_of_isOpen hUopen hq
  have hdiff : MDifferentiableAt J I alpha q :=
    ((halpha q hq).contMDiffAt (hUopen.mem_nhds hq)).mdifferentiableAt (by simp)
  have hsplit := mfderiv_prod_eq_add_apply
    (I := 𝓘(Real, F)) (I' := 𝓘(Real, Real)) (I'' := I)
    (f := alpha) (p := q) (v := ((0 : F), (1 : Real))) hdiff
  have hzero :
      mfderiv 𝓘(Real, F) I (fun z : F ↦ alpha (z, q.2)) q.1 (0 : F) = 0 :=
    (mfderiv 𝓘(Real, F) I (fun z : F ↦ alpha (z, q.2)) q.1).map_zero
  change TotalSpace.mk' E (E := TangentSpace I) (alpha q)
      (lVelocity (I := I) (fun s ↦ alpha (q.1, s)) q.2) =
    tangentMapWithin J I alpha U
      (TotalSpace.mk' (F × Real) q ((0 : F), (1 : Real)))
  simp only [tangentMapWithin, hwithin]
  refine TotalSpace.ext rfl ?_
  exact heq_of_eq (by
    simpa only [lVelocity, hzero, zero_add] using hsplit.symm)


variable [FiniteDimensional ℝ E] [T2Space M]

theorem continuousOn_lRegularizedLagrangian_family_of_contMDiffOn_one
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T : ℝ) {alpha : F × ℝ → M} {V : Set F} {K J : Set ℝ}
    (hVopen : IsOpen V) (hKopen : IsOpen K)
    (halpha : ContMDiffOn (𝓘(ℝ, F).prod 𝓘(ℝ, ℝ)) I 1 alpha (V ×ˢ K))
    (hJK : J ⊆ K) (hcarrier : ∀ s ∈ J, T - s ^ 2 ∈ D.carrier) :
    ContinuousOn
      (fun q : F × ℝ => lRegularizedLagrangian S T (fun s => alpha (q.1, s)) q.2)
      (V ×ˢ J) := by
  let P := {q : F × ℝ // q ∈ V ×ˢ J}
  let timeLift : P → {t : ℝ // t ∈ D.carrier} :=
    fun q => ⟨T - q.1.2 ^ 2, hcarrier q.1.2 q.2.2⟩
  let velocityLift : P → TangentBundle I M := fun q =>
    ⟨alpha q.1, lVelocity (I := I) (fun s => alpha (q.1.1, s)) q.1.2⟩
  have htime : Continuous timeLift :=
    (continuous_const.sub ((continuous_snd.comp continuous_subtype_val).pow 2)).subtype_mk _
  have hvel : Continuous velocityLift :=
    ((continuousOn_lVelocity_family hVopen hKopen halpha).mono
      (prod_mono subset_rfl hJK)).domRestrict
  have hbase : Continuous (fun q : P => alpha q.1) :=
    (halpha.continuousOn.mono (prod_mono subset_rfl hJK)).domRestrict
  have hquad := metricTimeBundleQuad_cont_of_metricFamilySmoothOn
    (I := I) (M := M) S.family.metric hS.smoothMetric
    (K := D.carrier) (fun _ ht => ht)
  have hkin0 := hquad.comp (htime.prodMk hvel)
  have hkin : Continuous (fun q : P =>
      (S.base.metric (T - q.1.2 ^ 2)).inner (alpha q.1)
        (lVelocity (I := I) (fun s => alpha (q.1.1, s)) q.1.2)
        (lVelocity (I := I) (fun s => alpha (q.1.1, s)) q.1.2)) := hkin0
  let hSc : ScalarSTContOn (I := I) (M := M) S := ⟨hS.scalarCont⟩
  have hscalar := hSc.continuous_subtype.comp (htime.prodMk hbase)
  have hlag : Continuous (fun q : P =>
      (1 / 2 : ℝ) *
          (S.base.metric (T - q.1.2 ^ 2)).inner (alpha q.1)
            (lVelocity (I := I) (fun s => alpha (q.1.1, s)) q.1.2)
            (lVelocity (I := I) (fun s => alpha (q.1.1, s)) q.1.2) +
        2 * q.1.2 ^ 2 * S.scalar (T - q.1.2 ^ 2) (alpha q.1)) :=
    (continuous_const.mul hkin).add
      ((continuous_const.mul
        ((continuous_snd.comp continuous_subtype_val).pow 2)).mul hscalar)
  rw [continuousOn_iff_continuous_domRestrict]
  exact hlag

theorem continuousOn_lRegularizedAction_family_of_contMDiffOn_one
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T a b : ℝ) {alpha : F × ℝ → M} {V : Set F} {K : Set ℝ}
    (hVopen : IsOpen V) (hKopen : IsOpen K)
    (halpha : ContMDiffOn (𝓘(ℝ, F).prod 𝓘(ℝ, ℝ)) I 1 alpha (V ×ˢ K))
    (hcarrier : ∀ s ∈ [[a, b]], T - s ^ 2 ∈ D.carrier) (hslab : [[a, b]] ⊆ K) :
    ContinuousOn (fun A => lRegularizedAction S T (fun s => alpha (A, s)) a b) V := by
  have hlag := continuousOn_lRegularizedLagrangian_family_of_contMDiffOn_one
    S hS T hVopen hKopen halpha hslab hcarrier
  exact intervalIntegral.continuousOn_integral_of_continuousOn_prod
    (f := fun q : F × ℝ => lRegularizedLagrangian S T (fun s => alpha (q.1, s)) q.2) hVopen hlag

end DifferentialGeometry.PDE.RicciFlow.Perelman

end

noncomputable section
open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology Interval

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

theorem exists_open_endpoint_family_of_lRegularizedAction_lt
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) (T : ℝ)
    {a b L : ℝ} (hab : a < b)
    (hcarrier : ∀ t ∈ Icc a b, T - t ^ 2 ∈ D.carrier)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ)
    (hact : lRegularizedAction S T γ a b < L) :
    ∃ U : Set M, IsOpen U ∧ γ b ∈ U ∧ ∃ α : M → ℝ → M,
      (∀ y ∈ U, ContMDiff 𝓘(ℝ, ℝ) I 1 (α y)) ∧
      (∀ y ∈ U, α y a = γ a) ∧ (∀ y ∈ U, α y b = y) ∧
      (∀ t, α (γ b) t = γ t) ∧
      ∀ y ∈ U, lRegularizedAction S T (α y) a b < L := by
  obtain ⟨V, hV, hqV, β, hβ, hslices, hstart, hend, hcenter⟩ :=
    Geometry.exists_contMDiff_endpoint_perturbation γ hγ hab
  let p := γ b
  let q : E := extChartAt I p p
  have hcont := continuousOn_lRegularizedAction_family_of_contMDiffOn_one S hS T a b
    hV isOpen_univ hβ (by simpa only [uIcc_of_le hab.le] using hcarrier) (subset_univ _)
  have hactq : lRegularizedAction S T (fun t => β (q, t)) a b < L := by
    have heq : (fun t => β (q, t)) = γ := funext hcenter
    rwa [heq]
  have hq : q ∈ V := hqV
  have hparam : ∀ᶠ A in 𝓝 q, lRegularizedAction S T (fun t => β (A, t)) a b < L :=
    ((hcont q hq).continuousAt (hV.mem_nhds hq)).eventually (Iio_mem_nhds hactq)
  have hcoord : ContinuousAt (fun y : M => extChartAt I p y) p := continuousAt_extChartAt p
  have hnear : {y : M | lRegularizedAction S T (fun t => β (extChartAt I p y, t)) a b < L ∧
      extChartAt I p y ∈ V ∧ y ∈ (extChartAt I p).source} ∈ 𝓝 p := by
    filter_upwards [hcoord.tendsto.eventually hparam,
      hcoord.tendsto.eventually (hV.mem_nhds hq),
      (isOpen_extChartAt_source (I := I) p).mem_nhds (mem_extChartAt_source p)] with y hyact hyV hys
    exact ⟨hyact, hyV, hys⟩
  obtain ⟨U, hUsub, hU, hpU⟩ := mem_nhds_iff.mp hnear
  let α : M → ℝ → M := fun y t => β (extChartAt I p y, t)
  refine ⟨U, hU, hpU, α, ?_, ?_, ?_, hcenter, ?_⟩
  · intro y hy
    exact hslices _ (hUsub hy).2.1
  · intro y hy
    exact hstart _ (hUsub hy).2.1
  · intro y hy
    exact (hend _ (hUsub hy).2.1).trans ((extChartAt I p).left_inv (hUsub hy).2.2)
  · intro y hy
    exact (hUsub hy).1

end DifferentialGeometry.PDE.RicciFlow.Perelman

end

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology Interval

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

theorem exists_open_two_endpoint_family_of_lRegularizedAction_lt
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) (T : ℝ)
    {a b L : ℝ} (hab : a < b)
    (hcarrier : ∀ t ∈ Icc a b, T - t ^ 2 ∈ D.carrier)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ)
    (hact : lRegularizedAction S T γ a b < L) :
    ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧ γ a ∈ U ∧ γ b ∈ V ∧
      ∃ α : M × M → ℝ → M,
        (∀ x ∈ U, ∀ y ∈ V, ContMDiff 𝓘(ℝ, ℝ) I 1 (α (x, y))) ∧
        (∀ x ∈ U, ∀ y ∈ V, α (x, y) a = x) ∧
        (∀ x ∈ U, ∀ y ∈ V, α (x, y) b = y) ∧
        (∀ t, α (γ a, γ b) t = γ t) ∧
        ∀ x ∈ U, ∀ y ∈ V, lRegularizedAction S T (α (x, y)) a b < L := by
  obtain ⟨A, B, hA, hB, hqa, hqb, β, hβ, hslices, hstart, hend, hcenter⟩ :=
    Geometry.exists_contMDiff_two_endpoint_perturbation γ hγ hab
  let p := γ a
  let q := γ b
  let z : E × E := (extChartAt I p p, extChartAt I q q)
  have hz : z ∈ A ×ˢ B := ⟨hqa, hqb⟩
  have hcont := continuousOn_lRegularizedAction_family_of_contMDiffOn_one S hS T a b
    (hA.prod hB) isOpen_univ hβ (by simpa only [uIcc_of_le hab.le] using hcarrier) (subset_univ _)
  have hcenterAct : lRegularizedAction S T (fun t => β (z, t)) a b < L := by
    have heq : (fun t => β (z, t)) = γ := funext hcenter
    rwa [heq]
  have hparam : ∀ᶠ C in 𝓝 z, lRegularizedAction S T (fun t => β (C, t)) a b < L :=
    ((hcont z hz).continuousAt ((hA.prod hB).mem_nhds hz)).eventually (Iio_mem_nhds hcenterAct)
  let coord : M × M → E × E := fun w => (extChartAt I p w.1, extChartAt I q w.2)
  have hp : ContinuousAt (fun x : M => extChartAt I p x) p := continuousAt_extChartAt p
  have hq : ContinuousAt (fun x : M => extChartAt I q x) q := continuousAt_extChartAt q
  have hfst : ContinuousAt (fun w : M × M => w.1) (p, q) := continuous_fst.continuousAt
  have hsnd : ContinuousAt (fun w : M × M => w.2) (p, q) := continuous_snd.continuousAt
  have hcoord : ContinuousAt coord (p, q) := (hp.comp_of_eq hfst rfl).prodMk (hq.comp_of_eq hsnd rfl)
  have hnear : {w : M × M |
      lRegularizedAction S T (fun t => β (coord w, t)) a b < L ∧
      coord w ∈ A ×ˢ B ∧ w.1 ∈ (extChartAt I p).source ∧ w.2 ∈ (extChartAt I q).source} ∈ 𝓝 (p, q) := by
    filter_upwards [hcoord.tendsto.eventually hparam,
      hcoord.tendsto.eventually ((hA.prod hB).mem_nhds hz),
      continuous_fst.continuousAt.eventually ((isOpen_extChartAt_source (I := I) p).mem_nhds (mem_extChartAt_source p)),
      continuous_snd.continuousAt.eventually ((isOpen_extChartAt_source (I := I) q).mem_nhds (mem_extChartAt_source q))]
      with w hwact hwAB hwA hwB
    exact ⟨hwact, hwAB, hwA, hwB⟩
  obtain ⟨U, hUp, V, hVq, hUV⟩ := mem_nhds_prod_iff.mp hnear
  obtain ⟨U', hU'sub, hU', hpU'⟩ := mem_nhds_iff.mp hUp
  obtain ⟨V', hV'sub, hV', hqV'⟩ := mem_nhds_iff.mp hVq
  let α : M × M → ℝ → M := fun w t => β (coord w, t)
  have hmem (x : M) (hx : x ∈ U') (y : M) (hy : y ∈ V') :
      lRegularizedAction S T (fun t => β (coord (x, y), t)) a b < L ∧
      coord (x, y) ∈ A ×ˢ B ∧ x ∈ (extChartAt I p).source ∧ y ∈ (extChartAt I q).source :=
    hUV (show (x, y) ∈ U ×ˢ V from ⟨hU'sub hx, hV'sub hy⟩)
  refine ⟨U', V', hU', hV', hpU', hqV', α, ?_, ?_, ?_, hcenter, ?_⟩
  · intro x hx y hy
    exact hslices _ (hmem x hx y hy).2.1.1 _ (hmem x hx y hy).2.1.2
  · intro x hx y hy
    exact (hstart _ (hmem x hx y hy).2.1.1 _ (hmem x hx y hy).2.1.2).trans
      ((extChartAt I p).left_inv (hmem x hx y hy).2.2.1)
  · intro x hx y hy
    exact (hend _ (hmem x hx y hy).2.1.1 _ (hmem x hx y hy).2.1.2).trans
      ((extChartAt I q).left_inv (hmem x hx y hy).2.2.2)
  · intro x hx y hy
    exact (hmem x hx y hy).1

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Regularized/FamilyContinuity.lean ======
