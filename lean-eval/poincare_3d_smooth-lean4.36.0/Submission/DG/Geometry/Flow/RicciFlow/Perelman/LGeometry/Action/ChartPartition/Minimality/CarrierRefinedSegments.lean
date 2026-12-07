-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Chart/CarrierLocalMinimality.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Compactness/CarrierPairApproximation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Minimality/CarrierAdjacentSegments.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Minimality/CarrierRefinedSegments.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Compactness.CarrierDensity
import Submission.DG.Geometry.Operator.Family.Gram.Carrier
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Minimizer.RegularizedC1Attainment
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Chart.Defs
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.ChartPartition.Construction.SegmentReplacement
import Submission.DG.Analysis.Parabolic.TimeSobolev.Nonlinear.Action
import Submission.DG.Topology.Manifold.CurveChart.Subdivision
import Submission.DG.Analysis.Parabolic.TimeSobolev.H1.Approximation.Slice

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Chart/CarrierLocalMinimality.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter Function MeasureTheory Set
open scoped ContDiff Manifold Topology Interval NNReal

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry.Curvature

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : RealTimeInterval}

omit [NeZero (Module.finrank Real E)] [T2Space M] [CompactSpace M] [I.Boundaryless] in
theorem lChartAction_eq_kinetic_add_potential_of_carrier
    (S : SolutionOn (I := I) (M := M) D)
    (hMet : MetricFamilySmoothOn (I := I) (M := M) D S.family.metric)
    (hSc : ScalarSTContOn (I := I) (M := M) S)
    (T a : Real) (p : M) {L : Real} (hL : 0 ≤ L) (u : timeH1 E L)
    (htar : ∀ r ∈ Icc (0 : Real) L, u.toFun r ∈ (extChartAt I p).target)
    (hreg : ∀ r ∈ Icc (0 : Real) L, T - (a + r) ^ 2 ∈ D.carrier) :
    lChartAction S T a p u =
      (∫ r in (0 : Real)..L, (1 / 2 : Real) * inner Real
        (chartGramOp (I := I) S.family p
          (T - (a + r) ^ 2, u.toFun r) (u.deriv r)) (u.deriv r)) +
      ∫ r in (0 : Real)..L, 2 * (a + r) ^ 2 *
        S.scalar (T - (a + r) ^ 2) ((extChartAt I p).symm (u.toFun r)) := by
  let τ : Real → Real := fun r ↦ T - (a + r) ^ 2
  let K : Set E := u.toFun '' Icc (0 : Real) L
  let J : Set Real := τ '' Icc (0 : Real) L
  have hτc : ContinuousOn τ (Icc (0 : Real) L) :=
    (continuous_const.sub ((continuous_const.add continuous_id).pow 2)).continuousOn
  have hKc : IsCompact K :=
    isCompact_Icc.image_of_continuousOn u.continuousOn_toFun
  have hJc : IsCompact J := isCompact_Icc.image_of_continuousOn hτc
  have hJreg : J ⊆ D.carrier := by
    rintro _ ⟨r, hr, rfl⟩
    exact hreg r hr
  have hKchart : K ⊆ (extChartAt I p).target := by
    rintro _ ⟨r, hr, rfl⟩
    exact htar r hr
  let A : Real → E →L[Real] E := fun r ↦
    (1 / 2 : Real) • chartGramOp (I := I) S.family p (τ r, u.toFun r)
  have hpair : ContinuousOn (fun r ↦ (τ r, u.toFun r)) (Icc (0 : Real) L) :=
    hτc.prodMk u.continuousOn_toFun
  have hAc : ContinuousOn A (Icc (0 : Real) L) := by
    have h := (chartGramOp_continuousOn_of_carrier (I := I) hMet hJreg p hKchart).comp hpair
      fun r hr ↦ ⟨⟨r, hr, rfl⟩, ⟨r, hr, rfl⟩⟩
    exact (h.const_smul (1 / 2 : Real)).congr fun _ _ ↦ rfl
  have hAmeas : AEStronglyMeasurable A (timeMeasure L) := by
    simpa only [timeMeasure] using
      hAc.aestronglyMeasurable measurableSet_Icc
  obtain ⟨C, hCraw⟩ := chartGramOp_bound_of_carrier (I := I) hMet hJreg hJc p
    hKchart hKc
  have hC : ∀ᵐ r ∂timeMeasure L, ‖A r‖ ≤ (C : Real) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    dsimp only [A]
    rw [norm_smul]
    have hb := hCraw (τ r, u.toFun r) ⟨⟨r, hr, rfl⟩, ⟨r, hr, rfl⟩⟩
    have hhalf : ‖(1 / 2 : Real)‖ = (1 / 2 : Real) := by norm_num
    rw [hhalf]
    exact (mul_le_mul_of_nonneg_left hb (by norm_num)).trans (by
      have hC0 := NNReal.coe_nonneg C
      linarith)
  have hkin : IntervalIntegrable
      (fun r ↦ inner Real (A r (u.deriv r)) (u.deriv r)) volume 0 L :=
    timeQuad_int A hAmeas C hC hL u.deriv
  have hinv : ContinuousOn (fun r ↦ (extChartAt I p).symm (u.toFun r))
      (Icc (0 : Real) L) :=
    (continuousOn_extChartAt_symm (I := I) p).comp
      u.continuousOn_toFun htar
  have hscal : ContinuousOn (fun r ↦
      S.scalar (τ r) ((extChartAt I p).symm (u.toFun r))) (Icc (0 : Real) L) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let τ' : Icc (0 : Real) L → {q : Real // q ∈ D.carrier} := fun r ↦
      ⟨τ r.1, hreg r.1 r.2⟩
    have hτ' : Continuous τ' := by
      exact continuous_induced_rng.mpr hτc.domRestrict
    have hinv' : Continuous (fun r : Icc (0 : Real) L ↦
        (extChartAt I p).symm (u.toFun r.1)) := hinv.domRestrict
    exact (hSc.continuous_subtype.comp (hτ'.prodMk hinv')).congr fun _ ↦ rfl
  have hpot : IntervalIntegrable (fun r ↦
      2 * (a + r) ^ 2 * S.scalar (τ r) ((extChartAt I p).symm (u.toFun r)))
      volume 0 L := by
    apply ContinuousOn.intervalIntegrable_of_Icc hL
    have hw : Continuous (fun r : Real ↦ 2 * (a + r) ^ 2) :=
      continuous_const.mul ((continuous_const.add continuous_id).pow 2)
    exact hw.continuousOn.mul hscal
  unfold lChartAction lChartLagrangian
  rw [intervalIntegral.integral_add]
  · congr 1
    simp only [smul_apply, real_inner_smul_left]
  · simpa only [A, τ, smul_apply,
      real_inner_smul_left] using hkin
  · simpa only [τ] using hpot

omit [NeZero (Module.finrank Real E)] [T2Space M] [CompactSpace M] [I.Boundaryless] in
theorem lRegularizedAction_eq_sum_lChartAction_of_carrier
    (S : SolutionOn (I := I) (M := M) D)
    (hMet : MetricFamilySmoothOn (I := I) (M := M) D S.family.metric)
    (hSc : ScalarSTContOn (I := I) (M := M) S)
    (T a b : Real) {m : Nat} (t : Fin (m + 1) → Real)
    (htmono : Monotone t) (ht0 : t 0 = a)
    (htlast : t (Fin.last m) = b)
    (p : Fin m → M) (gamma : Real → M)
    (u : (i : Fin m) → timeH1 E (partitionIntervalLength t i))
    (hsrc : ∀ i, MapsTo gamma
      (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source)
    (hrep : ∀ i, EqOn (u i).toFun
      (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)))
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.carrier) :
    lRegularizedAction S T gamma a b =
      ∑ i : Fin m, lChartAction S T (t i.castSucc) (p i) (u i) := by
  classical
  rw [lRegularizedAction_chart_of_carrier S hMet hSc T a b t htmono ht0 htlast p gamma u
    hsrc hrep hreg]
  apply Finset.sum_congr rfl
  intro i _hi
  have hseg : t i.castSucc ≤ t i.succ :=
    htmono Fin.castSucc_lt_succ.le
  have hleft : a ≤ t i.castSucc := by
    rw [← ht0]
    exact htmono (Fin.zero_le _)
  have hright : t i.succ ≤ b := by
    rw [← htlast]
    exact htmono (Fin.le_last _)
  have hshift : MapsTo (fun r : Real ↦ t i.castSucc + r)
      (Icc (0 : Real) (partitionIntervalLength t i))
      (Icc (t i.castSucc) (t i.succ)) := by
    intro r hr
    change r ∈ Icc (0 : Real) (t i.succ - t i.castSucc) at hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have htar (r : Real) (hr : r ∈ Icc (0 : Real) (partitionIntervalLength t i)) :
      (u i).toFun r ∈ (extChartAt I (p i)).target := by
    rw [hrep i hr]
    exact (extChartAt I (p i)).map_source (by
      simpa only [extChartAt_source] using hsrc i (hshift hr))
  have hregi (r : Real) (hr : r ∈ Icc (0 : Real) (partitionIntervalLength t i)) :
      T - (t i.castSucc + r) ^ 2 ∈ D.carrier := by
    apply hreg (t i.castSucc + r)
    exact ⟨hleft.trans (hshift hr).1, (hshift hr).2.trans hright⟩
  have hinv (r : Real) (hr : r ∈ Icc (0 : Real) (partitionIntervalLength t i)) :
      (extChartAt I (p i)).symm ((u i).toFun r) =
        gamma (t i.castSucc + r) := by
    rw [hrep i hr]
    exact (extChartAt I (p i)).left_inv (by
      simpa only [extChartAt_source] using hsrc i (hshift hr))
  have hpot :
      (∫ r in (0 : Real)..partitionIntervalLength t i, 2 * (t i.castSucc + r) ^ 2 *
        S.scalar (T - (t i.castSucc + r) ^ 2)
          ((extChartAt I (p i)).symm ((u i).toFun r))) =
      ∫ s in t i.castSucc..t i.succ,
        2 * s ^ 2 * S.scalar (T - s ^ 2) (gamma s) := by
    calc
      (∫ r in (0 : Real)..partitionIntervalLength t i, 2 * (t i.castSucc + r) ^ 2 *
        S.scalar (T - (t i.castSucc + r) ^ 2)
          ((extChartAt I (p i)).symm ((u i).toFun r))) =
          ∫ r in (0 : Real)..partitionIntervalLength t i, 2 * (t i.castSucc + r) ^ 2 *
            S.scalar (T - (t i.castSucc + r) ^ 2)
              (gamma (t i.castSucc + r)) := by
            apply intervalIntegral.integral_congr
            intro r hr
            change 2 * (t i.castSucc + r) ^ 2 *
                S.scalar (T - (t i.castSucc + r) ^ 2)
                  ((extChartAt I (p i)).symm ((u i).toFun r)) =
              2 * (t i.castSucc + r) ^ 2 *
                S.scalar (T - (t i.castSucc + r) ^ 2)
                  (gamma (t i.castSucc + r))
            rw [hinv r (by
              have hL : 0 ≤ partitionIntervalLength t i := by
                exact sub_nonneg.mpr hseg
              rw [uIcc_of_le hL] at hr
              exact hr)]
      _ = ∫ s in t i.castSucc..t i.succ,
          2 * s ^ 2 * S.scalar (T - s ^ 2) (gamma s) := by
        have hend : t i.castSucc + partitionIntervalLength t i = t i.succ := by
          simp only [partitionIntervalLength]
          ring
        simpa only [add_zero, hend] using
          (intervalIntegral.integral_comp_add_left
          (f := fun s ↦ 2 * s ^ 2 * S.scalar (T - s ^ 2) (gamma s))
          (a := (0 : Real)) (b := partitionIntervalLength t i) (t i.castSucc))
  rw [← hpot]
  symm
  exact lChartAction_eq_kinetic_add_potential_of_carrier S hMet hSc T (t i.castSucc) (p i)
    (sub_nonneg.mpr hseg) (u i) htar hregi

omit [NeZero (Module.finrank Real E)] [T2Space M] [CompactSpace M] in
theorem lChartAction_isLocalMinOn_of_lRegularizedAction_minimizer_of_carrier
    (S : SolutionOn (I := I) (M := M) D)
    (hMet : MetricFamilySmoothOn (I := I) (M := M) D S.family.metric)
    (hSc : ScalarSTContOn (I := I) (M := M) S)
    (T a b : Real) {m : Nat} (t : Fin (m + 1) → Real)
    (htmono : Monotone t) (ht0 : t 0 = a)
    (htlast : t (Fin.last m) = b)
    (p : Fin m → M) (gamma : Real → M) (hgamma : Continuous gamma)
    (u : (j : Fin m) → timeH1 E (partitionIntervalLength t j))
    (hsrc : ∀ j, MapsTo gamma
      (Icc (t j.castSucc) (t j.succ)) (chartAt H (p j)).source)
    (hrep : ∀ j, EqOn (u j).toFun
      (fun r ↦ extChartAt I (p j) (gamma (t j.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t j)))
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.carrier)
    (hmin : ∀ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b)
    (i : Fin m) (hpos : t i.castSucc < t i.succ) :
    IsLocalMinOn (lChartAction S T (t i.castSucc) (p i))
      (sameTimeEnds (u i)) (u i) := by
  classical
  let L : Real := partitionIntervalLength t i
  have hL : 0 ≤ L := by
    dsimp only [L, partitionIntervalLength]
    exact sub_nonneg.mpr hpos.le
  have hshift : MapsTo (fun r : Real ↦ t i.castSucc + r)
      (Icc (0 : Real) L) (Icc (t i.castSucc) (t i.succ)) := by
    intro r hr
    dsimp only [L, partitionIntervalLength] at hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hutar (r : Real) (hr : r ∈ Icc (0 : Real) L) :
      (u i).toFun r ∈ (extChartAt I (p i)).target := by
    rw [hrep i (by simpa only [L] using hr)]
    exact (extChartAt I (p i)).map_source (by
      simpa only [extChartAt_source] using hsrc i (hshift hr))
  let K : Set E := range fun r : Icc (0 : Real) L ↦ (u i).toFun r.1
  have hKc : IsCompact K :=
    isCompact_range (u i).continuousOn_toFun.domRestrict
  have hKtar : K ⊆ (extChartAt I (p i)).target := by
    rintro _ ⟨r, rfl⟩
    exact hutar r.1 r.2
  obtain ⟨d, hd, hdsub⟩ := hKc.exists_thickening_subset_open
    (isOpen_extChartAt_target (I := I) (p i)) hKtar
  let c : Real := 1 + Real.sqrt L
  have hc : 0 < c := by
    dsimp only [c]
    positivity
  let eps : Real := d / c
  have heps : 0 < eps := div_pos hd hc
  rw [IsLocalMinOn, IsMinFilter]
  filter_upwards
    [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (u i) heps),
      self_mem_nhdsWithin] with v hvball hvends
  have hvnorm : ‖v - u i‖ < eps := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hvball
  have hvtar : MapsTo v.toFun (Icc (0 : Real) L)
      (extChartAt I (p i)).target := by
    intro r hr
    apply hdsub
    rw [Metric.mem_thickening_iff]
    refine ⟨(u i).toFun r, ⟨⟨r, hr⟩, rfl⟩, ?_⟩
    have hfun : (v - u i).toFun r = v.toFun r - (u i).toFun r := by
      calc
        (v - u i).toFun r = (v + -u i).toFun r := by
          rw [sub_eq_add_neg]
        _ = v.toFun r + (-u i).toFun r :=
          timeH1.toFun_add v (-u i) hr
        _ = v.toFun r + (-1 : Real) • (u i).toFun r := by
          rw [show -u i = (-1 : Real) • u i by simp only [neg_one_smul],
            timeH1.toFun_smul (-1 : Real) (u i) hr]
        _ = v.toFun r - (u i).toFun r := by simp only [neg_one_smul, sub_eq_add_neg]
    calc
      dist (v.toFun r) ((u i).toFun r) = ‖(v - u i).toFun r‖ := by
        rw [dist_eq_norm, hfun]
      _ ≤ c * ‖v - u i‖ := by
        simpa only [c] using (v - u i).norm_toFun_le_norm hr
      _ < c * eps := mul_lt_mul_of_pos_left hvnorm hc
      _ = d := by
        dsimp only [eps]
        exact mul_div_cancel₀ d hc.ne'
  obtain ⟨gammaV, hgammaV, hVa0, hVab, hsrcV, hrepV⟩ :=
    exists_continuous_curve_of_chartH1_segment_replacement (I := I) t htmono p gamma hgamma u hsrc hrep i hpos v
      hvends (by simpa only [L] using hvtar)
  have hVa : gammaV a = gamma a := by
    rw [← ht0]
    exact hVa0
  have hVb : gammaV b = gamma b := by
    rw [← htlast]
    exact hVab
  obtain ⟨alpha, w, halpha, halphaa, halphab, _hsrcA, _hrepA, _hw,
      _huniform, hact⟩ :=
    lAction_c1_dense_of_carrier (I := I) S hMet hSc T a b t htmono ht0 htlast p
      gammaV (Function.update u i v) hsrcV hrepV hreg
  have hneg : Tendsto (fun n ↦ -lRegularizedAction S T (alpha n) a b) atTop
      (nhds (-lRegularizedAction S T gammaV a b)) :=
    continuousAt_neg.tendsto.comp hact
  have hglobal : lRegularizedAction S T gamma a b ≤ lRegularizedAction S T gammaV a b := by
    have hlim := le_of_tendsto' hneg fun n ↦ neg_le_neg
      (hmin (alpha n) (halpha n) ((halphaa n).trans hVa)
        ((halphab n).trans hVb))
    linarith
  let F : Fin m → Real := fun j ↦
    lChartAction S T (t j.castSucc) (p j) (u j)
  let G : Fin m → Real := fun j ↦
    lChartAction S T (t j.castSucc) (p j) ((Function.update u i v) j)
  have hsum : ∑ j, F j ≤ ∑ j, G j := by
    rw [show (∑ j, F j) = lRegularizedAction S T gamma a b from
      (lRegularizedAction_eq_sum_lChartAction_of_carrier S hMet hSc T a b t htmono ht0 htlast p gamma
        u hsrc hrep hreg).symm]
    rw [show (∑ j, G j) = lRegularizedAction S T gammaV a b from
      (lRegularizedAction_eq_sum_lChartAction_of_carrier S hMet hSc T a b t htmono ht0 htlast p gammaV
        (Function.update u i v) hsrcV hrepV hreg).symm]
    exact hglobal
  have hrest : ∑ j ∈ Finset.univ.erase i, G j =
      ∑ j ∈ Finset.univ.erase i, F j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp only [G, F, Function.update_of_ne hji]
  have hcancel : F i ≤ G i := by
    apply (add_le_add_iff_left (∑ j ∈ Finset.univ.erase i, F j)).mp
    calc
      (∑ j ∈ Finset.univ.erase i, F j) + F i = ∑ j, F j :=
        Finset.sum_erase_add _ _ (Finset.mem_univ i)
      _ ≤ ∑ j, G j := hsum
      _ = (∑ j ∈ Finset.univ.erase i, F j) + G i := by
        rw [← hrest]
        exact (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
  simpa only [F, G, Function.update_self] using hcancel

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Chart/CarrierLocalMinimality.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Compactness/CarrierPairApproximation.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter Function Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry.Curvature

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [UniformSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M]
variable {D : RealTimeInterval}

omit [CompactSpace M] in
theorem exists_contMDiff_one_lRegularizedAction_approximation_of_compatible_chartH1_pair_of_carrier
    (S : SolutionOn (I := I) (M := M) D)
    (hMet : MetricFamilySmoothOn (I := I) (M := M) D S.family.metric)
    (hSc : ScalarSTContOn (I := I) (M := M) S)
    (T : Real) (t : Fin 3 → Real) (htmono : Monotone t)
    (p : Fin 2 → M)
    (v : (i : Fin 2) → timeH1 E (partitionIntervalLength t i))
    (htar : ∀ i, MapsTo (v i).toFun
      (Icc (0 : Real) (partitionIntervalLength t i)) (extChartAt I (p i)).target)
    (hnode : (extChartAt I (p 0)).symm
        ((v 0).toFun (partitionIntervalLength t 0)) =
      (extChartAt I (p 1)).symm ((v 1).toFun 0))
    (hreg : ∀ s ∈ Icc (t 0) (t (Fin.last 2)), T - s ^ 2 ∈ D.carrier) :
    ∃ gamma : Real → M,
      Continuous gamma ∧
      (∀ i, MapsTo gamma
        (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source) ∧
      (∀ i, EqOn (v i).toFun
        (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
        (Icc (0 : Real) (partitionIntervalLength t i))) ∧
      gamma (t 0) = (extChartAt I (p 0)).symm ((v 0).toFun 0) ∧
      gamma (t (Fin.last 2)) = (extChartAt I (p 1)).symm
        ((v 1).toFun (partitionIntervalLength t 1)) ∧
      ∃ alpha : Nat → Real → M,
        ∃ w : (i : Fin 2) → Nat → timeH1 E (partitionIntervalLength t i),
          (∀ n, ContMDiff (modelWithCornersSelf Real Real) I 1 (alpha n)) ∧
          (∀ n, alpha n (t 0) = gamma (t 0)) ∧
          (∀ n, alpha n (t (Fin.last 2)) = gamma (t (Fin.last 2))) ∧
          (∀ i n, MapsTo (alpha n)
            (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source) ∧
          (∀ i n, EqOn (w i n).toFun
            (fun r ↦ extChartAt I (p i) (alpha n (t i.castSucc + r)))
            (Icc (0 : Real) (partitionIntervalLength t i))) ∧
          (∀ i, Tendsto (w i) atTop (nhds (v i))) ∧
          TendstoUniformly
            (fun n (s : Icc (t 0) (t (Fin.last 2))) ↦ alpha n s.1)
            (fun s ↦ gamma s.1) atTop ∧
          Tendsto (fun n ↦ lRegularizedAction S T (alpha n) (t 0) (t (Fin.last 2)))
            atTop (nhds (lRegularizedAction S T gamma (t 0) (t (Fin.last 2)))) := by
  classical
  have hseg (i : Fin 2) : t i.castSucc ≤ t i.succ :=
    htmono Fin.castSucc_lt_succ.le
  have hlen (i : Fin 2) : 0 ≤ partitionIntervalLength t i :=
    sub_nonneg.mpr (hseg i)
  let pr (i : Fin 2) (s : Real) : Real :=
    ((Set.projIcc (0 : Real) (partitionIntervalLength t i) (hlen i) s :
      Icc (0 : Real) (partitionIntervalLength t i)) : Real)
  have hpr_mem (i : Fin 2) (s : Real) :
      pr i s ∈ Icc (0 : Real) (partitionIntervalLength t i) :=
    (Set.projIcc (0 : Real) (partitionIntervalLength t i) (hlen i) s).2
  have hpr_cont (i : Fin 2) : Continuous (pr i) :=
    continuous_subtype_val.comp continuous_projIcc
  have hpr_shift (i : Fin 2) {s : Real}
      (hs : s ∈ Icc (t i.castSucc) (t i.succ)) :
      pr i (s - t i.castSucc) = s - t i.castSucc := by
    simp only [pr]
    exact congrArg Subtype.val (Set.projIcc_of_mem (hlen i) ⟨
      sub_nonneg.mpr hs.1, by
        simpa only [partitionIntervalLength] using sub_le_sub_right hs.2 (t i.castSucc)⟩)
  let lift (i : Fin 2) (s : Real) : M :=
    (extChartAt I (p i)).symm ((v i).toFun (pr i (s - t i.castSucc)))
  have hlift_cont (i : Fin 2) : Continuous (lift i) := by
    rw [← continuousOn_univ]
    exact (continuousOn_extChartAt_symm (I := I) (p i)).comp
      ((v i).continuousOn_toFun.comp_continuous
        ((hpr_cont i).comp (continuous_id.sub continuous_const))
        (fun s ↦ hpr_mem i (s - t i.castSucc))).continuousOn
      (fun s _ ↦ htar i (hpr_mem i (s - t i.castSucc)))
  have hlift_coord (i : Fin 2) {s : Real}
      (hs : s ∈ Icc (t i.castSucc) (t i.succ)) :
      extChartAt I (p i) (lift i s) = (v i).toFun (s - t i.castSucc) := by
    simp only [lift]
    rw [hpr_shift i hs]
    exact (extChartAt I (p i)).right_inv (htar i ⟨
      sub_nonneg.mpr hs.1, by
        simpa only [partitionIntervalLength] using sub_le_sub_right hs.2 (t i.castSucc)⟩)
  have hleft_node : lift 0 (t 1) =
      (extChartAt I (p 0)).symm ((v 0).toFun (partitionIntervalLength t 0)) := by
    simp only [lift]
    rw [hpr_shift 0 (by
      constructor
      · simpa using hseg 0
      · simp)]
    congr 2
  have hright_node : lift 1 (t 1) =
      (extChartAt I (p 1)).symm ((v 1).toFun 0) := by
    simp only [lift]
    rw [hpr_shift 1 (by
      constructor
      · simp
      · simpa using hseg 1)]
    congr 2
    rw [show (1 : Fin 2).castSucc = (1 : Fin 3) by rfl, sub_self]
  have hlifts_node : lift 0 (t 1) = lift 1 (t 1) :=
    hleft_node.trans (hnode.trans hright_node.symm)
  let gamma : Real → M := Set.piecewise (Iic (t 1)) (lift 0) (lift 1)
  have hgamma : Continuous gamma := by
    apply (hlift_cont 0).piecewise (s := Iic (t 1))
    · intro s hs
      have hst : s = t 1 := by
        simpa only [frontier_Iic, mem_singleton_iff] using hs
      simpa only [hst] using hlifts_node
    · exact hlift_cont 1
  have hgamma_piece (i : Fin 2) {s : Real}
      (hs : s ∈ Icc (t i.castSucc) (t i.succ)) : gamma s = lift i s := by
    fin_cases i
    · exact (Iic (t 1)).piecewise_eq_of_mem _ _ (by simpa using hs.2)
    · by_cases hst : s = t 1
      · subst s
        simp only [gamma]
        rw [(Iic (t 1)).piecewise_eq_of_mem _ _ (mem_Iic.mpr le_rfl)]
        exact hlifts_node
      · exact (Iic (t 1)).piecewise_eq_of_notMem _ _ (by
          rw [mem_Iic]
          intro hle
          have hge : t 1 ≤ s := by simpa using hs.1
          exact hst (le_antisymm hle hge))
  have hsrc (i : Fin 2) : MapsTo gamma
      (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source := by
    intro s hs
    rw [hgamma_piece i hs]
    simpa only [lift, extChartAt_source] using
      (extChartAt I (p i)).map_target
        (htar i (hpr_mem i (s - t i.castSucc)))
  have hrep (i : Fin 2) : EqOn (v i).toFun
      (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)) := by
    intro r hr
    have hs : t i.castSucc + r ∈ Icc (t i.castSucc) (t i.succ) := by
      constructor
      · linarith [hr.1]
      · have hr' := hr.2
        simp only [partitionIntervalLength] at hr'
        linarith
    change (v i).toFun r =
      extChartAt I (p i) (gamma (t i.castSucc + r))
    rw [hgamma_piece i hs, hlift_coord i hs]
    congr 2
    ring
  have hgamma_left : gamma (t 0) =
      (extChartAt I (p 0)).symm ((v 0).toFun 0) := by
    rw [hgamma_piece 0 (by
      constructor
      · simp
      · simpa using hseg 0)]
    simp only [lift]
    rw [hpr_shift 0 (by
      constructor
      · simp
      · simpa using hseg 0)]
    congr 2
    rw [show (0 : Fin 2).castSucc = (0 : Fin 3) by rfl, sub_self]
  have hgamma_right : gamma (t (Fin.last 2)) =
      (extChartAt I (p 1)).symm ((v 1).toFun (partitionIntervalLength t 1)) := by
    rw [hgamma_piece 1 (by
      constructor
      · simpa using hseg 1
      · simp)]
    simp only [lift]
    rw [hpr_shift 1 (by
      constructor
      · simpa using hseg 1
      · simp)]
    congr 2
  obtain ⟨alpha, w, halpha, halpha0, halphaL, hsrcA, hrepA, hw,
      huniform, hact⟩ :=
    lAction_c1_dense_of_carrier S hMet hSc T (t 0) (t (Fin.last 2)) t htmono rfl rfl
      p gamma v hsrc hrep hreg
  exact ⟨gamma, hgamma, hsrc, hrep, hgamma_left, hgamma_right, alpha, w,
    halpha, halpha0, halphaL, hsrcA, hrepA, hw, huniform, hact⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Compactness/CarrierPairApproximation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Minimality/CarrierAdjacentSegments.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter Function MeasureTheory Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry.Curvature

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : RealTimeInterval}

private theorem segment_before {m : Nat} {i j : Fin m} (hij : i < j) :
    i.succ ≤ j.castSucc := by
  exact Fin.succ_le_castSucc_iff.mpr hij

omit [NeZero (Module.finrank Real E)] [T2Space M] [CompactSpace M] in
theorem lChartAction_adjacent_pair_le_of_lRegularizedAction_minimizer_of_carrier
    (S : SolutionOn (I := I) (M := M) D)
    (hMet : MetricFamilySmoothOn (I := I) (M := M) D S.family.metric)
    (hSc : ScalarSTContOn (I := I) (M := M) S)
    (T a b : Real) {m : Nat} (t : Fin (m + 3) → Real)
    (htmono : Monotone t) (ht0 : t 0 = a)
    (htlast : t (Fin.last (m + 2)) = b)
    (p : Fin (m + 2) → M) (gamma : Real → M) (hgamma : Continuous gamma)
    (u : (k : Fin (m + 2)) → timeH1 E (partitionIntervalLength t k))
    (hsrc : ∀ k, MapsTo gamma
      (Icc (t k.castSucc) (t k.succ)) (chartAt H (p k)).source)
    (hrep : ∀ k, EqOn (u k).toFun
      (fun r ↦ extChartAt I (p k) (gamma (t k.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t k)))
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.carrier)
    (hmin : ∀ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b)
    (q : Fin (m + 1))
    (hpos0 : t q.castSucc.castSucc < t q.castSucc.succ)
    (hpos1 : t q.succ.castSucc < t q.succ.succ)
    (v0 : timeH1 E (partitionIntervalLength t q.castSucc))
    (v1 : timeH1 E (partitionIntervalLength t q.succ))
    (htar0 : MapsTo v0.toFun (Icc (0 : Real) (partitionIntervalLength t q.castSucc))
      (extChartAt I (p q.castSucc)).target)
    (htar1 : MapsTo v1.toFun (Icc (0 : Real) (partitionIntervalLength t q.succ))
      (extChartAt I (p q.succ)).target)
    (hv0 : (extChartAt I (p q.castSucc)).symm (v0.toFun 0) =
      gamma (t q.castSucc.castSucc))
    (hv2 : (extChartAt I (p q.succ)).symm
      (v1.toFun (partitionIntervalLength t q.succ)) = gamma (t q.succ.succ))
    (hvnode : (extChartAt I (p q.castSucc)).symm
        (v0.toFun (partitionIntervalLength t q.castSucc)) =
      (extChartAt I (p q.succ)).symm (v1.toFun 0)) :
    lChartAction S T (t q.castSucc.castSucc) (p q.castSucc) (u q.castSucc) +
        lChartAction S T (t q.succ.castSucc) (p q.succ) (u q.succ) ≤
      lChartAction S T (t q.castSucc.castSucc) (p q.castSucc) v0 +
        lChartAction S T (t q.succ.castSucc) (p q.succ) v1 := by
  classical
  let i : Fin (m + 2) := q.castSucc
  let j : Fin (m + 2) := q.succ
  change lChartAction S T (t i.castSucc) (p i) (u i) +
      lChartAction S T (t j.castSucc) (p j) (u j) ≤
    lChartAction S T (t i.castSucc) (p i) v0 +
      lChartAction S T (t j.castSucc) (p j) v1
  have hij : i.val + 1 = j.val := rfl
  change timeH1 E (partitionIntervalLength t i) at v0
  change timeH1 E (partitionIntervalLength t j) at v1
  change MapsTo v0.toFun (Icc (0 : Real) (partitionIntervalLength t i))
    (extChartAt I (p i)).target at htar0
  change MapsTo v1.toFun (Icc (0 : Real) (partitionIntervalLength t j))
    (extChartAt I (p j)).target at htar1
  change (extChartAt I (p i)).symm (v0.toFun 0) = gamma (t i.castSucc) at hv0
  change (extChartAt I (p j)).symm (v1.toFun (partitionIntervalLength t j)) =
    gamma (t j.succ) at hv2
  change (extChartAt I (p i)).symm (v0.toFun (partitionIntervalLength t i)) =
    (extChartAt I (p j)).symm (v1.toFun 0) at hvnode
  change t i.castSucc < t i.succ at hpos0
  change t j.castSucc < t j.succ at hpos1
  let hposi := hpos0
  let hposj := hpos1
  have hij' : i < j := by
    exact Fin.mk_lt_mk.mpr (by omega)
  have hijne : i ≠ j := ne_of_lt hij'
  have hmid : t i.succ = t j.castSucc := by rfl
  let tw : Fin 3 → Real :=
    Fin.cases (t i.castSucc)
      (Fin.cases (t j.castSucc) (Fin.cases (t j.succ) fun k ↦ Fin.elim0 k))
  let pw : Fin 2 → M := Fin.cases (p i) (Fin.cases (p j) fun k ↦ Fin.elim0 k)
  let vw : (k : Fin 2) → timeH1 E (partitionIntervalLength tw k) :=
    Fin.cases v0 (Fin.cases v1 fun k ↦ Fin.elim0 k)
  have htw0 : tw 0 = t i.castSucc := rfl
  have htw1 : tw 1 = t j.castSucc := by
    rw [show (1 : Fin 3) = Fin.succ 0 by rfl]
    rfl
  have htw2 : tw 2 = t j.succ := by
    rw [show (2 : Fin 3) = Fin.succ (Fin.succ 0) by rfl]
    rfl
  have hpw0 : pw 0 = p i := rfl
  have hpw1 : pw 1 = p j := by
    rw [show (1 : Fin 2) = Fin.succ 0 by rfl]
    rfl
  have htw0c : tw (0 : Fin 2).castSucc = t i.castSucc := rfl
  have htw0s : tw (0 : Fin 2).succ = t j.castSucc := rfl
  have htw1c : tw (1 : Fin 2).castSucc = t j.castSucc := by
    change tw (Fin.succ 0) = t j.castSucc
    rfl
  have htw1s : tw (1 : Fin 2).succ = t j.succ := by
    change tw (Fin.succ (Fin.succ 0)) = t j.succ
    rfl
  have htw1cStep : tw (Fin.succ (0 : Fin 1)).castSucc = t j.castSucc := rfl
  have htw1sStep : tw (Fin.succ (0 : Fin 1)).succ = t j.succ := rfl
  have htwLast : tw (Fin.last 2) = t j.succ := rfl
  have hvw0 : (vw 0).toFun = v0.toFun := rfl
  have hvw1 : (vw 1).toFun = v1.toFun := by
    change (vw (Fin.succ 0)).toFun = v1.toFun
    rfl
  have hvw1Step : (vw (Fin.succ (0 : Fin 1))).toFun = v1.toFun := rfl
  have hpw1Step : pw (Fin.succ (0 : Fin 1)) = p j := rfl
  have htw : Monotone tw := by
    apply Fin.monotone_iff_le_succ.mpr
    intro k
    exact Fin.cases
      (by rw [htw0c, htw0s]; exact hposi.le)
      (Fin.cases (by rw [htw1cStep, htw1sStep]; exact hposj.le)
        fun z ↦ Fin.elim0 z) k
  have hvwtar : ∀ k, MapsTo (vw k).toFun
      (Icc (0 : Real) (partitionIntervalLength tw k)) (extChartAt I (pw k)).target := by
    intro k
    exact Fin.cases
      (by
        rw [hvw0, hpw0]
        simp only [partitionIntervalLength]
        rw [htw0c, htw0s]
        exact htar0)
      (Fin.cases (by
          rw [hvw1Step, hpw1Step]
          simp only [partitionIntervalLength]
          rw [htw1cStep, htw1sStep]
          exact htar1)
        fun z ↦ Fin.elim0 z) k
  have hvwnode : (extChartAt I (pw 0)).symm
        ((vw 0).toFun (partitionIntervalLength tw 0)) =
      (extChartAt I (pw 1)).symm ((vw 1).toFun 0) := by
    rw [hvw0, hvw1, hpw0, hpw1]
    simp only [partitionIntervalLength]
    rw [htw0c, htw0s]
    exact hvnode
  have hregw : ∀ s ∈ Icc (tw 0) (tw (Fin.last 2)),
      T - s ^ 2 ∈ D.carrier := by
    intro s hs
    apply hreg s
    constructor
    · rw [← ht0]
      exact (htmono (Fin.zero_le i.castSucc)).trans hs.1
    · rw [← htlast]
      exact hs.2.trans (htmono (Fin.le_last j.succ))
  obtain ⟨gammaW, hgammaW, hsrcW, hrepW, hW0, hW2, _alphaW, _wW,
      _halphaW, _halphaW0, _halphaW2, _hsrcAW, _hrepAW, _hwW, _huniformW,
      _hactW⟩ :=
    exists_contMDiff_one_lRegularizedAction_approximation_of_compatible_chartH1_pair_of_carrier (I := I) S hMet hSc T tw htw pw vw hvwtar hvwnode hregw
  have hWleft : gammaW (t i.castSucc) = gamma (t i.castSucc) := by
    have hW0' := hW0
    rw [htw0, hpw0, hvw0] at hW0'
    exact hW0'.trans hv0
  have hWright : gammaW (t j.succ) = gamma (t j.succ) := by
    have hW2' := hW2
    rw [htwLast, hpw1, hvw1] at hW2'
    simp only [partitionIntervalLength] at hW2'
    rw [htw1c, htw1s] at hW2'
    exact hW2'.trans hv2
  let win : Set Real := Icc (t i.castSucc) (t j.succ)
  let gammaV : Real → M := Set.piecewise win gammaW gamma
  have hwinle : t i.castSucc ≤ t j.succ :=
    hposi.le.trans (hmid.le.trans hposj.le)
  have hgammaV : Continuous gammaV := by
    apply hgammaW.piecewise (s := win)
    · intro s hs
      have hs' : s ∈ ({t i.castSucc, t j.succ} : Set Real) := by
        simpa only [win, frontier_Icc hwinle] using hs
      rcases hs' with hs | hs
      · simpa only [hs] using hWleft
      · have hse : s = t j.succ := by simpa only [mem_singleton_iff] using hs
        simpa only [hse] using hWright
    · exact hgamma
  have hgammaV_win {s : Real} (hs : s ∈ win) : gammaV s = gammaW s :=
    win.piecewise_eq_of_mem gammaW gamma hs
  have hgammaV_out {s : Real} (hs : s ∉ win) : gammaV s = gamma s :=
    win.piecewise_eq_of_notMem gammaW gamma hs
  have hgammaV_left : gammaV (t i.castSucc) = gamma (t i.castSucc) := by
    rw [hgammaV_win ⟨le_rfl, hwinle⟩, hWleft]
  have hgammaV_right : gammaV (t j.succ) = gamma (t j.succ) := by
    rw [hgammaV_win ⟨hwinle, le_rfl⟩, hWright]
  have hother (k : Fin (m + 2)) (hki : k ≠ i) (hkj : k ≠ j) {s : Real}
      (hs : s ∈ Icc (t k.castSucc) (t k.succ)) : gammaV s = gamma s := by
    by_cases hsw : s ∈ win
    · have hcases : k < i ∨ j < k := by
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · exact Or.inl hlt
        · have hik : i.val < k.val := hgt
          have hkjv : k.val ≠ j.val := by
            intro heq
            apply hkj
            exact Fin.ext heq
          have hjk : j.val < k.val := by
            change q.val < k.val at hik
            change k.val ≠ q.val + 1 at hkjv
            change q.val + 1 < k.val
            omega
          exact Or.inr (Fin.mk_lt_mk.mpr hjk)
      rcases hcases with hleft | hright
      · have hle : t k.succ ≤ t i.castSucc := htmono (segment_before hleft)
        have heq : s = t i.castSucc := le_antisymm (hs.2.trans hle) hsw.1
        simpa only [heq] using hgammaV_left
      · have hle : t j.succ ≤ t k.castSucc := htmono (segment_before hright)
        have heq : s = t j.succ := le_antisymm hsw.2 (hle.trans hs.1)
        simpa only [heq] using hgammaV_right
    · exact hgammaV_out hsw
  let uv : (k : Fin (m + 2)) → timeH1 E (partitionIntervalLength t k) :=
    Function.update (Function.update u i v0) j v1
  have huv_i : uv i = v0 := by
    dsimp only [uv]
    rw [Function.update_of_ne hijne, Function.update_self]
  have huv_j : uv j = v1 := by
    dsimp only [uv]
    rw [Function.update_self]
  have huv_other (k : Fin (m + 2)) (hki : k ≠ i) (hkj : k ≠ j) :
      uv k = u k := by
    dsimp only [uv]
    rw [Function.update_of_ne hkj, Function.update_of_ne hki]
  have hsrcV : ∀ k, MapsTo gammaV
      (Icc (t k.castSucc) (t k.succ)) (chartAt H (p k)).source := by
    intro k s hs
    by_cases hki : k = i
    · subst k
      rw [hgammaV_win ⟨hs.1, hs.2.trans (hmid.le.trans hposj.le)⟩]
      exact hsrcW 0 (by rw [htw0c, htw0s]; exact hs)
    · by_cases hkj : k = j
      · subst k
        have hleft : t i.castSucc ≤ s :=
          hposi.le.trans (hmid.le.trans hs.1)
        rw [hgammaV_win ⟨hleft, hs.2⟩]
        exact hsrcW 1 (by rw [htw1c, htw1s]; exact hs)
      · rw [hother k hki hkj hs]
        exact hsrc k hs
  have hrepV : ∀ k, EqOn (uv k).toFun
      (fun r ↦ extChartAt I (p k) (gammaV (t k.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t k)) := by
    intro k r hr
    have hs : t k.castSucc + r ∈ Icc (t k.castSucc) (t k.succ) := by
      change r ∈ Icc (0 : Real) (t k.succ - t k.castSucc) at hr
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    by_cases hki : k = i
    · subst k
      rw [huv_i]
      change v0.toFun r =
        extChartAt I (p i) (gammaV (t i.castSucc + r))
      rw [hgammaV_win ⟨hs.1, hs.2.trans (hmid.le.trans hposj.le)⟩]
      rw [← hvw0, ← hpw0, ← htw0c]
      exact hrepW 0 hr
    · by_cases hkj : k = j
      · subst k
        have hleft : t i.castSucc ≤ t j.castSucc + r :=
          hposi.le.trans (hmid.le.trans hs.1)
        rw [huv_j]
        change v1.toFun r =
          extChartAt I (p j) (gammaV (t j.castSucc + r))
        rw [hgammaV_win ⟨hleft, hs.2⟩]
        rw [← hvw1, ← hpw1, ← htw1c]
        exact hrepW 1 hr
      · rw [huv_other k hki hkj]
        change (u k).toFun r =
          extChartAt I (p k) (gammaV (t k.castSucc + r))
        rw [hother k hki hkj hs]
        exact hrep k hr
  have hstart : gammaV a = gamma a := by
    by_cases hs : a ∈ win
    · have haleft : a ≤ t i.castSucc := by
        rw [← ht0]
        exact htmono (Fin.zero_le i.castSucc)
      have heq : a = t i.castSucc := le_antisymm haleft hs.1
      simpa only [heq] using hgammaV_left
    · exact hgammaV_out hs
  have hend : gammaV b = gamma b := by
    by_cases hs : b ∈ win
    · have hrightb : t j.succ ≤ b := by
        rw [← htlast]
        exact htmono (Fin.le_last j.succ)
      have heq : b = t j.succ := le_antisymm hs.2 hrightb
      simpa only [heq] using hgammaV_right
    · exact hgammaV_out hs
  obtain ⟨alpha, _w, halpha, halphaa, halphab, _hsrcA, _hrepA, _hw,
      _huniform, hact⟩ :=
    lAction_c1_dense_of_carrier (I := I) S hMet hSc T a b t htmono ht0 htlast p
      gammaV uv hsrcV hrepV hreg
  have hneg : Tendsto (fun n ↦ -lRegularizedAction S T (alpha n) a b) atTop
      (nhds (-lRegularizedAction S T gammaV a b)) :=
    continuousAt_neg.tendsto.comp hact
  have hglobal : lRegularizedAction S T gamma a b ≤ lRegularizedAction S T gammaV a b := by
    have hlim := le_of_tendsto' hneg fun n ↦ neg_le_neg
      (hmin (alpha n) (halpha n) ((halphaa n).trans hstart)
        ((halphab n).trans hend))
    linarith
  let F : Fin (m + 2) → Real := fun k ↦
    lChartAction S T (t k.castSucc) (p k) (u k)
  let G : Fin (m + 2) → Real := fun k ↦
    lChartAction S T (t k.castSucc) (p k) (uv k)
  have hsum : ∑ k, F k ≤ ∑ k, G k := by
    rw [show (∑ k, F k) = lRegularizedAction S T gamma a b from
      (lRegularizedAction_eq_sum_lChartAction_of_carrier S hMet hSc T a b t htmono ht0 htlast p gamma
        u hsrc hrep hreg).symm]
    rw [show (∑ k, G k) = lRegularizedAction S T gammaV a b from
      (lRegularizedAction_eq_sum_lChartAction_of_carrier S hMet hSc T a b t htmono ht0 htlast p gammaV
        uv hsrcV hrepV hreg).symm]
    exact hglobal
  let R : Finset (Fin (m + 2)) := (Finset.univ.erase i).erase j
  have hjmem : j ∈ Finset.univ.erase i :=
    Finset.mem_erase.mpr ⟨hijne.symm, Finset.mem_univ j⟩
  have hFsum : ∑ k, F k = (∑ k ∈ R, F k) + F i + F j := by
    rw [show (∑ k, F k) = (∑ k ∈ Finset.univ.erase i, F k) + F i from
      (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm]
    rw [show (∑ k ∈ Finset.univ.erase i, F k) =
        (∑ k ∈ R, F k) + F j from (Finset.sum_erase_add _ _ hjmem).symm]
    ring
  have hGsum : ∑ k, G k = (∑ k ∈ R, G k) + G i + G j := by
    rw [show (∑ k, G k) = (∑ k ∈ Finset.univ.erase i, G k) + G i from
      (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm]
    rw [show (∑ k ∈ Finset.univ.erase i, G k) =
        (∑ k ∈ R, G k) + G j from (Finset.sum_erase_add _ _ hjmem).symm]
    ring
  have hrest : (∑ k ∈ R, G k) = ∑ k ∈ R, F k := by
    apply Finset.sum_congr rfl
    intro k hk
    have hki : k ≠ i := by
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    simp only [G, F, huv_other k hki hkj]
  rw [hFsum, hGsum, hrest] at hsum
  have hGi : G i = lChartAction S T (t i.castSucc) (p i) v0 := by
    simp only [G, huv_i]
  have hGj : G j = lChartAction S T (t j.castSucc) (p j) v1 := by
    simp only [G, huv_j]
  rw [hGi, hGj] at hsum
  dsimp only [F] at hsum
  linarith

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Minimality/CarrierAdjacentSegments.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Minimality/CarrierRefinedSegments.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Function MeasureTheory Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry.Curvature

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : RealTimeInterval}

omit [NeZero (Module.finrank Real E)] in
omit [FiniteDimensional ℝ E] in
private theorem toFun_cast {a b : Real} (h : a = b) (v : timeH1 E b) :
    ((h.symm ▸ v : timeH1 E a).toFun) = v.toFun := by
  subst b
  rfl

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
private theorem act_cast {a b : Real} (h : a = b)
    (S : SolutionOn (I := I) (M := M) D) (T s : Real) (p : M)
    (v : timeH1 E b) :
    lChartAction S T s p (h.symm ▸ v : timeH1 E a) = lChartAction S T s p v := by
  subst b
  rfl

private theorem ins_cast_of_ne {m : Nat} (j k : Fin (m + 2)) (hkj : k ≠ j) :
    ((j.castSucc).succAbove k).castSucc =
      (j.castSucc.succ).succAbove k.castSucc := by
  apply Fin.ext
  simp only [Fin.val_castSucc, Fin.succAbove]
  split_ifs <;> simp_all <;> omega

private theorem ins_succ {m : Nat} (j k : Fin (m + 2)) :
    ((j.castSucc).succAbove k).succ =
      (j.castSucc.succ).succAbove k.succ := by
  apply Fin.ext
  simp only [Fin.val_succ, Fin.succAbove]
  split_ifs
  all_goals simp_all
  omega

omit [NeZero (Module.finrank Real E)] [T2Space M] [CompactSpace M] in
theorem lChartAction_refined_adjacent_pair_le_of_lRegularizedAction_minimizer_of_carrier
    (S : SolutionOn (I := I) (M := M) D)
    (hMet : MetricFamilySmoothOn (I := I) (M := M) D S.family.metric)
    (hSc : ScalarSTContOn (I := I) (M := M) S)
    (T a b : Real) {m : Nat} (t : Fin (m + 3) → Real)
    (htmono : Monotone t) (ht0 : t 0 = a)
    (htlast : t (Fin.last (m + 2)) = b)
    (p : Fin (m + 2) → M) (gamma : Real → M) (hgamma : Continuous gamma)
    (u : (k : Fin (m + 2)) → timeH1 E (partitionIntervalLength t k))
    (hsrc : ∀ k, MapsTo gamma
      (Icc (t k.castSucc) (t k.succ)) (chartAt H (p k)).source)
    (hrep : ∀ k, EqOn (u k).toFun
      (fun r ↦ extChartAt I (p k) (gamma (t k.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t k)))
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.carrier)
    (hmin : ∀ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b)
    (q : Fin (m + 1)) (c : Real)
    (hpos0 : t q.castSucc.castSucc < t q.castSucc.succ)
    (hc0 : t q.succ.castSucc < c) (hc1 : c < t q.succ.succ)
    (uHead : timeH1 E (c - t q.succ.castSucc))
    (hsrcHead : MapsTo gamma (Icc (t q.succ.castSucc) c)
      (chartAt H (p q.castSucc)).source)
    (hrepHead : EqOn uHead.toFun
      (fun r ↦ extChartAt I (p q.castSucc)
        (gamma (t q.succ.castSucc + r)))
      (Icc (0 : Real) (c - t q.succ.castSucc)))
    (v0 : timeH1 E (partitionIntervalLength t q.castSucc))
    (v1 : timeH1 E (c - t q.succ.castSucc))
    (htar0 : MapsTo v0.toFun (Icc (0 : Real) (partitionIntervalLength t q.castSucc))
      (extChartAt I (p q.castSucc)).target)
    (htar1 : MapsTo v1.toFun
      (Icc (0 : Real) (c - t q.succ.castSucc))
      (extChartAt I (p q.castSucc)).target)
    (hv0 : (extChartAt I (p q.castSucc)).symm (v0.toFun 0) =
      gamma (t q.castSucc.castSucc))
    (hv2 : (extChartAt I (p q.castSucc)).symm
      (v1.toFun (c - t q.succ.castSucc)) = gamma c)
    (hvnode : (extChartAt I (p q.castSucc)).symm
        (v0.toFun (partitionIntervalLength t q.castSucc)) =
      (extChartAt I (p q.castSucc)).symm (v1.toFun 0)) :
    lChartAction S T (t q.castSucc.castSucc) (p q.castSucc) (u q.castSucc) +
        lChartAction S T (t q.succ.castSucc) (p q.castSucc) uHead ≤
      lChartAction S T (t q.castSucc.castSucc) (p q.castSucc) v0 +
        lChartAction S T (t q.succ.castSucc) (p q.castSucc) v1 := by
  classical
  let i : Fin (m + 2) := q.castSucc
  let j : Fin (m + 2) := q.succ
  have hij : i < j := by
    change q.val < q.val + 1
    omega
  let head : Fin (m + 3) := j.castSucc
  let node : Fin (m + 4) := head.succ
  let tr : Fin (m + 4) → Real := Fin.insertNth node c t
  let pr : Fin (m + 3) → M := Fin.insertNth head (p i) p
  have hheadNode : head.castSucc = node.succAbove j.castSucc := by
    change j.castSucc.castSucc = j.castSucc.succ.succAbove j.castSucc
    exact (Fin.succAbove_succ_self j.castSucc).symm
  have htailIdx : head.succAbove j = j.succ := by
    exact Fin.succAbove_castSucc_self j
  have htailNode : (head.succAbove j).castSucc = node := by
    rw [htailIdx]
    apply Fin.ext
    rfl
  have htrHead0 : tr head.castSucc = t j.castSucc := by
    rw [hheadNode]
    simp only [tr, Fin.insertNth_apply_succAbove]
  have htrHead1 : tr head.succ = c := by
    simp only [tr, node, Fin.insertNth_apply_same]
  have htrTail0 : tr (head.succAbove j).castSucc = c := by
    rw [htailNode]
    simp only [tr, Fin.insertNth_apply_same]
  have htrTail1 : tr (head.succAbove j).succ = t j.succ := by
    rw [show (head.succAbove j).succ = node.succAbove j.succ by
      simpa only [head, node] using ins_succ j j]
    simp only [tr, Fin.insertNth_apply_succAbove]
  have htrOld0 (k : Fin (m + 2)) (hkj : k ≠ j) :
      tr (head.succAbove k).castSucc = t k.castSucc := by
    rw [show (head.succAbove k).castSucc = node.succAbove k.castSucc by
      simpa only [head, node] using ins_cast_of_ne j k hkj]
    simp only [tr, Fin.insertNth_apply_succAbove]
  have htrOld1 (k : Fin (m + 2)) :
      tr (head.succAbove k).succ = t k.succ := by
    rw [show (head.succAbove k).succ = node.succAbove k.succ by
      simpa only [head, node] using ins_succ j k]
    simp only [tr, Fin.insertNth_apply_succAbove]
  have haTail : 0 ≤ c - t j.castSucc := sub_nonneg.mpr hc0.le
  let uTail0 : timeH1 E (partitionIntervalLength t j - (c - t j.castSucc)) :=
    timeH1.slice (u j) (c - t j.castSucc) (partitionIntervalLength t j) haTail le_rfl
  have hHeadLen : partitionIntervalLength tr head = c - t j.castSucc := by
    simp only [partitionIntervalLength, htrHead0, htrHead1]
  have hTailLen : partitionIntervalLength tr (head.succAbove j) =
      partitionIntervalLength t j - (c - t j.castSucc) := by
    simp only [partitionIntervalLength, htrTail0, htrTail1]
    ring
  have hOldLen (k : Fin (m + 2)) (hkj : k ≠ j) :
      partitionIntervalLength tr (head.succAbove k) = partitionIntervalLength t k := by
    simp only [partitionIntervalLength, htrOld0 k hkj, htrOld1 k]
  let ur : (k : Fin (m + 3)) → timeH1 E (partitionIntervalLength tr k) :=
    Fin.insertNth head (hHeadLen.symm ▸ uHead) fun k ↦
      if hkj : k = j then by
        subst k
        exact hTailLen.symm ▸ uTail0
      else (hOldLen k hkj).symm ▸ u k
  have hprHead : pr head = p i := by
    simp only [pr, Fin.insertNth_apply_same]
  have hprOld (k : Fin (m + 2)) : pr (head.succAbove k) = p k := by
    simp only [pr, Fin.insertNth_apply_succAbove]
  have hurHead : ur head = hHeadLen.symm ▸ uHead := by
    simp only [ur, Fin.insertNth_apply_same]
  have hurTail : ur (head.succAbove j) = hTailLen.symm ▸ uTail0 := by
    simp only [ur, Fin.insertNth_apply_succAbove]
    split
    · rfl
    · contradiction
  have hurOld (k : Fin (m + 2)) (hkj : k ≠ j) :
      ur (head.succAbove k) = (hOldLen k hkj).symm ▸ u k := by
    simp only [ur, Fin.insertNth_apply_succAbove, dite_eq_right hkj]
  have htrMono : Monotone tr := by
    apply Fin.monotone_iff_le_succ.mpr
    intro k
    induction k using head.succAboveCases with
    | x =>
        apply sub_nonneg.mp
        change 0 ≤ partitionIntervalLength tr head
        rw [hHeadLen]
        exact sub_nonneg.mpr hc0.le
    | p k =>
        by_cases hkj : k = j
        · subst k
          apply sub_nonneg.mp
          change 0 ≤ partitionIntervalLength tr (head.succAbove j)
          rw [hTailLen]
          simp only [partitionIntervalLength]
          linarith
        · apply sub_nonneg.mp
          change 0 ≤ partitionIntervalLength tr (head.succAbove k)
          rw [hOldLen k hkj]
          exact sub_nonneg.mpr (htmono Fin.castSucc_lt_succ.le)
  have hsrcR : ∀ k, MapsTo gamma
      (Icc (tr k.castSucc) (tr k.succ)) (chartAt H (pr k)).source := by
    intro k
    induction k using head.succAboveCases with
    | x =>
        rw [htrHead0, htrHead1, hprHead]
        exact hsrcHead
    | p k =>
        by_cases hkj : k = j
        · subst k
          rw [htrTail0, htrTail1, hprOld]
          intro s hs
          exact hsrc j ⟨hc0.le.trans hs.1, hs.2⟩
        · rw [htrOld0 k hkj, htrOld1 k, hprOld]
          exact hsrc k
  have hrepR : ∀ k, EqOn (ur k).toFun
      (fun r ↦ extChartAt I (pr k) (gamma (tr k.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength tr k)) := by
    intro k r hr
    induction k using head.succAboveCases with
    | x =>
        have hr' : r ∈ Icc (0 : Real) (c - t j.castSucc) := by
          simpa only [hHeadLen] using hr
        have hh := hrepHead hr'
        rw [hurHead, htrHead0, hprHead]
        rw [toFun_cast hHeadLen uHead]
        simpa only [i, j] using hh
    | p k =>
        by_cases hkj : k = j
        · subst k
          have hr' : r ∈ Icc (0 : Real)
              (partitionIntervalLength t j - (c - t j.castSucc)) := by
            simpa only [hTailLen] using hr
          have hs := timeH1.slice_toFun (u j) (c - t j.castSucc)
            (partitionIntervalLength t j) haTail le_rfl hr'
          have harg : c - t j.castSucc + r ∈ Icc (0 : Real) (partitionIntervalLength t j) := by
            constructor
            · linarith [hc0.le, hr'.1]
            · linarith [hr'.2]
          have hu := hrep j harg
          rw [hurTail, htrTail0, hprOld]
          rw [toFun_cast hTailLen uTail0]
          rw [hs, hu]
          change extChartAt I (p j) (gamma
              (t j.castSucc + (c - t j.castSucc + r))) =
            extChartAt I (p j) (gamma (c + r))
          rw [show t j.castSucc + (c - t j.castSucc + r) = c + r by ring]
        · have hr' : r ∈ Icc (0 : Real) (partitionIntervalLength t k) := by
            simpa only [hOldLen k hkj] using hr
          have hu := hrep k hr'
          rw [hurOld k hkj, htrOld0 k hkj, hprOld]
          rw [toFun_cast (hOldLen k hkj) (u k)]
          exact hu
  have hjne0 : (0 : Fin (m + 2)) ≠ j := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero, j, Fin.val_succ] at hv
    omega
  have hheadZero : head.succAbove (0 : Fin (m + 2)) = 0 := by
    apply Fin.ext
    simp only [head, j, Fin.val_zero, Fin.succAbove]
    split_ifs <;> simp_all
  have htr0 : tr 0 = t 0 := by
    have hz := htrOld0 (0 : Fin (m + 2)) hjne0
    simpa only [hheadZero, Fin.castSucc_zero] using hz
  have hnodeNeLast : node ≠ Fin.last (m + 3) := by
    apply Fin.ne_of_lt
    change q.val + 2 < m + 3
    omega
  have hlastMap : node.succAbove (Fin.last (m + 2)) = Fin.last (m + 3) :=
    Fin.succAbove_ne_last_last hnodeNeLast
  have htrLast : tr (Fin.last (m + 3)) = t (Fin.last (m + 2)) := by
    rw [← hlastMap]
    simp only [tr, Fin.insertNth_apply_succAbove]
  have hine : i ≠ j := ne_of_lt hij
  have hleftIdx : head.succAbove i = i.castSucc := by
    simpa only [head] using Fin.succAbove_castSucc_of_lt j i hij
  have hheadIdx : i.succ = head := by
    apply Fin.ext
    rfl
  have htrLeft0 : tr i.castSucc.castSucc = t i.castSucc := by
    calc
      tr i.castSucc.castSucc = tr (head.succAbove i).castSucc := by
        rw [hleftIdx]
      _ = t i.castSucc := htrOld0 i hine
  have htrLeft1 : tr i.castSucc.succ = t i.succ := by
    rw [← hleftIdx]
    exact htrOld1 i
  have hprLeft : pr i.castSucc = p i := by
    rw [← hleftIdx]
    exact hprOld i
  have hLeftLen : partitionIntervalLength tr i.castSucc = partitionIntervalLength t i := by
    rw [← hleftIdx]
    exact hOldLen i hine
  have hHeadLen' : partitionIntervalLength tr i.succ = c - t j.castSucc := by
    rw [hheadIdx]
    exact hHeadLen
  have htrHead0' : tr i.succ.castSucc = t j.castSucc := by
    rw [hheadIdx]
    exact htrHead0
  have hprHead' : pr i.succ = p i := by
    rw [hheadIdx]
    exact hprHead
  have hurLeft : ur i.castSucc = hLeftLen.symm ▸ u i := by
    have hsigma := congrArg (fun k ↦ Sigma.mk k (ur k)) hleftIdx
    have hindex : HEq (ur (head.succAbove i)) (ur i.castSucc) :=
      (Sigma.mk.inj_iff.mp hsigma).2
    have hcastOld : HEq ((hOldLen i hine).symm ▸ u i) (u i) :=
      eqRec_heq (hOldLen i hine).symm (u i)
    have hcastLeft : HEq (hLeftLen.symm ▸ u i) (u i) :=
      eqRec_heq hLeftLen.symm (u i)
    apply eq_of_heq
    exact hindex.symm.trans (heq_of_eq (hurOld i hine)) |>.trans
      hcastOld |>.trans hcastLeft.symm
  let v0r : timeH1 E (partitionIntervalLength tr i.castSucc) := hLeftLen.symm ▸ v0
  let v1r : timeH1 E (partitionIntervalLength tr i.succ) := hHeadLen'.symm ▸ v1
  have hv0rFun : v0r.toFun = v0.toFun := by
    exact toFun_cast hLeftLen v0
  have hv1rFun : v1r.toFun = v1.toFun := by
    exact toFun_cast hHeadLen' v1
  have htar0r : MapsTo v0r.toFun (Icc (0 : Real) (partitionIntervalLength tr i.castSucc))
      (extChartAt I (pr i.castSucc)).target := by
    rw [hv0rFun, hLeftLen, hprLeft]
    simpa only [i] using htar0
  have htar1r : MapsTo v1r.toFun (Icc (0 : Real) (partitionIntervalLength tr i.succ))
      (extChartAt I (pr i.succ)).target := by
    rw [hv1rFun, hHeadLen', hheadIdx, hprHead]
    simpa only [i, j] using htar1
  have hv0r : (extChartAt I (pr i.castSucc)).symm (v0r.toFun 0) =
      gamma (tr i.castSucc.castSucc) := by
    rw [hv0rFun, hprLeft, htrLeft0]
    simpa only [i] using hv0
  have hv2r : (extChartAt I (pr i.succ)).symm
      (v1r.toFun (partitionIntervalLength tr i.succ)) = gamma (tr i.succ.succ) := by
    rw [hv1rFun, hHeadLen', hheadIdx, hprHead, htrHead1]
    simpa only [i, j] using hv2
  have hvnoder : (extChartAt I (pr i.castSucc)).symm
        (v0r.toFun (partitionIntervalLength tr i.castSucc)) =
      (extChartAt I (pr i.succ)).symm (v1r.toFun 0) := by
    rw [hv0rFun, hv1rFun, hLeftLen, hprLeft, hheadIdx, hprHead]
    simpa only [i] using hvnode
  have hposLeft : tr i.castSucc.castSucc < tr i.castSucc.succ := by
    rw [htrLeft0, htrLeft1]
    simpa only [i] using hpos0
  have hposHead : tr i.succ.castSucc < tr i.succ.succ := by
    rw [hheadIdx, htrHead0, htrHead1]
    simpa only [j] using hc0
  have hcmpR := lChartAction_adjacent_pair_le_of_lRegularizedAction_minimizer_of_carrier (I := I) S hMet hSc T a b
    (m := m + 1) tr htrMono (htr0.trans ht0) (htrLast.trans htlast)
    pr gamma hgamma ur hsrcR hrepR hreg hmin i hposLeft hposHead
    v0r v1r htar0r htar1r hv0r hv2r hvnoder
  have hActLeft :
      lChartAction S T (tr i.castSucc.castSucc) (pr i.castSucc) (ur i.castSucc) =
        lChartAction S T (t i.castSucc) (p i) (u i) := by
    rw [htrLeft0, hprLeft, hurLeft]
    exact act_cast hLeftLen S T (t i.castSucc) (p i) (u i)
  have hActHead :
      lChartAction S T (tr i.succ.castSucc) (pr i.succ) (ur i.succ) =
        lChartAction S T (t j.castSucc) (p i) uHead := by
    rw [hheadIdx, htrHead0, hprHead, hurHead]
    exact act_cast hHeadLen S T (t j.castSucc) (p i) uHead
  have hActV0 :
      lChartAction S T (tr i.castSucc.castSucc) (pr i.castSucc) v0r =
        lChartAction S T (t i.castSucc) (p i) v0 := by
    rw [htrLeft0, hprLeft]
    exact act_cast hLeftLen S T (t i.castSucc) (p i) v0
  have hActV1 :
      lChartAction S T (tr i.succ.castSucc) (pr i.succ) v1r =
        lChartAction S T (t j.castSucc) (p i) v1 := by
    rw [htrHead0', hprHead']
    exact act_cast hHeadLen' S T (t j.castSucc) (p i) v1
  rw [hActLeft, hActHead, hActV0, hActV1] at hcmpR
  simpa only [i, j] using hcmpR

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Minimality/CarrierRefinedSegments.lean ======
