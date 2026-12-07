-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/ReducedLength/Minimum/Attainment.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/ReducedLength/Minimum/TimeRegularity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/ReducedLength/Minimum/DimensionBound.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Minimizer.CompleteManifoldExistence
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedLength.Basic
import Submission.DG.Geometry.Metric.Path.Length
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Estimates.Curvature
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.LowerBound
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.ChartLipschitz
import Submission.DG.Analysis.Calculus.Derivative.Right
import Submission.DG.Geometry.Operator.Laplacian.Minimum
import Submission.DG.Geometry.Operator.Hessian.Trace.Realization
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.ShortTime.ReducedLengthLimit
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedLength.WeakBarrier

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/ReducedLength/Minimum/Attainment.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter Function Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Tensor0SBundle

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M]
variable {D : RealTimeInterval}

private def rmFactor (K : Real) : Real :=
  (Module.finrank Real E : Real) ^ 2 * Real.sqrt K

private theorem lRmFree_subseq
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (K T : Real)
    (hg : RiemannianMetricComplete (I := I) (S.base.metric T))
    (a b A : Real) (ha : 0 <= a) (hab : a <= b)
    (hreg : Icc (T - b ^ 2) T ⊆ D.regular)
    (hRm : ∀ t ∈ Icc (T - b ^ 2) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric t) z 4 (S.base.rm04 t z) <= K)
    (alpha : Nat -> Real -> M)
    (halpha : ∀ n, ContMDiffOn (modelWithCornersSelf Real Real) I 1
      (alpha n) (Icc a b))
    (hE : ∀ n, IntegrableOn (fun s =>
      (S.base.metric T).inner (alpha n s)
        (lVelocity (I := I) (alpha n) s) (lVelocity (I := I) (alpha n) s)) (Icc a b))
    (hkin : ∀ n, IntervalIntegrable (lRegularizedSpeedSq S T (alpha n)) volume a b)
    (hLag : ∀ n, IntervalIntegrable (lRegularizedLagrangian S T (alpha n)) volume a b)
    (hact : ∀ n, lRegularizedAction S T (alpha n) a b <= A)
    (x : M) (hfixa : ∀ n, alpha n a = x) :
    ∃ (Cpt : Set M) (phi : Nat -> Nat) (g : C(Icc a b, M)),
      IsCompact Cpt ∧ StrictMono phi ∧
        (∀ n (s : Icc a b), alpha (phi n) s.1 ∈ Cpt) ∧
        TendstoUniformly
          (fun n (s : Icc a b) => alpha (phi n) s.1) g atTop ∧
        g ⟨a, le_rfl, hab⟩ = x := by
  classical
  let C : Real := -2 * b ^ 2 * rmFactor (E := E) K
  let Q : Real := Real.exp (2 * rmFactor (E := E) K * b ^ 2)
  let B : Real := Q * (2 * (A - C * (b - a)))
  let R : Real := Real.sqrt (b - a) * Real.sqrt B
  let Cpt : Set M :=
    {z : M | riemannianEDistOf (I := I) (S.base.metric T) x z <= ENNReal.ofReal R}
  have hb : 0 <= b := ha.trans hab
  have hQ : 0 <= Q := (Real.exp_pos _).le
  have henergy (n : Nat) :
      curveEnergy (I := I) (S.base.metric T) (alpha n) a b <= B := by
    apply lRegularizedEnergy_le (I := I) S (S.base.metric T) T (alpha n) a b A C Q
      hab hQ
    · intro s hs v
      exact lRegularizedMetric_le_rm (I := I) S hS K T b hb hreg hRm s
        ⟨ha.trans hs.1, hs.2⟩ (alpha n s) v
    · intro s hs
      exact lRegularizedPot_lower_rm (I := I) S K T b hb hRm s
        ⟨ha.trans hs.1, hs.2⟩ (alpha n s)
    · exact hE n
    · exact hkin n
    · exact hLag n
    · exact hact n
  have hriedist (n : Nat) {s t : Real}
      (has : a <= s) (hst : s <= t) (htb : t <= b) :
      riemannianEDistOf (I := I) (S.base.metric T) (alpha n s) (alpha n t) <=
        ENNReal.ofReal (Real.sqrt (t - s) * Real.sqrt B) := by
    have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc has htb
    have hsubE : curveEnergy (I := I) (S.base.metric T) (alpha n) s t <=
        curveEnergy (I := I) (S.base.metric T) (alpha n) a b :=
      curveEnergy_mono (I := I) (S.base.metric T) has hst htb (hE n)
    exact edistOf_le_budget (I := I) (S.base.metric T) hst
      ((halpha n).mono hsub) ((hE n).mono_set hsub)
      (hsubE.trans (henergy n))
  have hCpt : IsCompact Cpt :=
    RiemannianMetricComplete.closedEBall_isCompact (I := I) hg x R
  have hval (n : Nat) (s : Icc a b) : alpha n s.1 ∈ Cpt := by
    have hdist := hriedist n (s := a) (t := s.1) le_rfl s.2.1 s.2.2
    have htime : Real.sqrt (s.1 - a) <= Real.sqrt (b - a) :=
      Real.sqrt_le_sqrt (by linarith [s.2.2])
    have hradius : Real.sqrt (s.1 - a) * Real.sqrt B <= R :=
      mul_le_mul_of_nonneg_right htime (Real.sqrt_nonneg B)
    rw [hfixa n] at hdist
    exact hdist.trans (ENNReal.ofReal_le_ofReal hradius)
  let f : Nat -> C(Icc a b, M) := fun n =>
    ⟨fun s => alpha n s.1, (halpha n).continuousOn.domRestrict⟩
  have hmod : Tendsto (fun r : Real => Real.sqrt r * Real.sqrt B)
      (nhds 0) (nhds 0) := by
    have hcont : Continuous (fun r : Real => Real.sqrt r * Real.sqrt B) :=
      Real.continuous_sqrt.mul continuous_const
    simpa only [Real.sqrt_zero, zero_mul] using hcont.tendsto (0 : Real)
  have hequi : Equicontinuous (fun n => (f n : Icc a b -> M)) := by
    have huniform : UniformEquicontinuous (fun n => (f n : Icc a b -> M)) := by
      rw [Metric.uniformEquicontinuous_iff]
      intro epsilon hepsilon
      obtain ⟨rho, hrho, htoDist⟩ :=
        dist_lt_riedist_compact (I := I) (S.base.metric T) Cpt hCpt hepsilon
      obtain ⟨delta, hdelta, hmoddelta⟩ :=
        Metric.tendsto_nhds_nhds.1 hmod rho hrho
      refine ⟨delta, hdelta, ?_⟩
      intro s t hst n
      have hsmall : Real.sqrt (dist s t) * Real.sqrt B < rho := by
        have h := hmoddelta (x := dist s t) (by simpa using hst)
        simpa only [Real.dist_eq, sub_zero,
          abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] using h
      have hofReal : ENNReal.ofReal (Real.sqrt (dist s t) * Real.sqrt B) <
          ENNReal.ofReal rho := (ENNReal.ofReal_lt_ofReal_iff hrho).2 hsmall
      rcases le_total s.1 t.1 with hst' | hts
      · have hriem := hriedist n s.2.1 hst' t.2.2
        have hriem' := hriem.trans_lt (by
          simpa only [Subtype.dist_eq, Real.dist_eq,
            abs_of_nonpos (sub_nonpos.mpr hst'), neg_sub] using hofReal)
        exact htoDist (alpha n s.1) (hval n s) (alpha n t.1) (hval n t) hriem'
      · have hriem := hriedist n t.2.1 hts s.2.2
        have hriem' := hriem.trans_lt (by
          simpa only [Subtype.dist_eq, Real.dist_eq,
            abs_of_nonneg (sub_nonneg.mpr hts)] using hofReal)
        have hout :=
          htoDist (alpha n t.1) (hval n t) (alpha n s.1) (hval n s) hriem'
        change dist (alpha n s.1) (alpha n t.1) < epsilon
        simpa only [dist_comm] using hout
    exact huniform.equicontinuous
  obtain ⟨phi, g, hphi, hconv⟩ :=
    DifferentialGeometry.Analysis.arzela_subseq_compact Cpt hCpt f hval hequi
  refine ⟨Cpt, phi, g, hCpt, hphi, (fun n s => hval (phi n) s), ?_, ?_⟩
  · have heq : (fun n ↦ ⇑(f (phi n))) =
        fun n s ↦ alpha (phi n) s.1 := by
      funext n s
      rfl
    rw [heq] at hconv
    exact hconv
  · have hlim := hconv.tendsto_at (⟨a, le_rfl, hab⟩ : Icc a b)
    change Tendsto (fun n => alpha (phi n) a) atTop
      (nhds (g ⟨a, le_rfl, hab⟩)) at hlim
    have hlim' : Tendsto (fun _ : Nat => x) atTop
        (nhds (g ⟨a, le_rfl, hab⟩)) := by
      simpa only [hfixa] using hlim
    exact tendsto_nhds_unique hlim' tendsto_const_nhds

private theorem lRmFree_lsc
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (K T : Real)
    (hg : RiemannianMetricComplete (I := I) (S.base.metric T))
    (a b A : Real) (ha : 0 ≤ a) (hab : a ≤ b)
    (hreg : Icc (T - b ^ 2) T ⊆ D.regular)
    (hRm : ∀ q ∈ Icc (T - b ^ 2) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric q) z 4 (S.base.rm04 q z) ≤ K)
    (alpha : Nat → Real → M)
    (halpha : ∀ n, ContMDiffOn (modelWithCornersSelf Real Real) I 1
      (alpha n) (Icc a b))
    (hE : ∀ n, IntegrableOn (fun s ↦
      (S.base.metric T).inner (alpha n s)
        (lVelocity (I := I) (alpha n) s) (lVelocity (I := I) (alpha n) s)) (Icc a b))
    (hkin : ∀ n, IntervalIntegrable (lRegularizedSpeedSq S T (alpha n)) volume a b)
    (hLag : ∀ n, IntervalIntegrable (lRegularizedLagrangian S T (alpha n)) volume a b)
    (hact : ∀ n, lRegularizedAction S T (alpha n) a b ≤ A)
    (x : M) (hfixa : ∀ n, alpha n a = x) :
    ∃ (m : Nat) (t : Fin (m + 1) → Real) (p : Fin m → M)
      (chi : Nat → Nat) (gamma : Real → M)
      (uLim : (i : Fin m) → timeH1 E (partitionIntervalLength t i)),
      StrictMono chi ∧ Continuous gamma ∧ gamma a = x ∧
      TendstoUniformly
        (fun n (s : Icc a b) ↦ alpha (chi n) s.1)
        (fun s ↦ gamma s.1) atTop ∧
      Monotone t ∧ t 0 = a ∧ t (Fin.last m) = b ∧
      (∀ i, MapsTo gamma (Icc (t i.castSucc) (t i.succ))
        (chartAt H (p i)).source) ∧
      (∀ i, EqOn (uLim i).toFun
        (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
        (Icc (0 : Real) (partitionIntervalLength t i))) ∧
      (∑ i : Fin m, (
        (∫ r in (0 : Real)..partitionIntervalLength t i, (1 / 2 : Real) * inner Real
          (chartGramOp (I := I) S.family (p i)
            (T - (t i.castSucc + r) ^ 2, (uLim i).toFun r)
            ((uLim i).deriv r)) ((uLim i).deriv r)) +
        (∫ s in t i.castSucc..t i.succ,
          2 * s ^ 2 * S.scalar (T - s ^ 2) (gamma s)))) ≤
        liminf (fun n ↦ lRegularizedAction S T (alpha (chi n)) a b) atTop := by
  have hMet : MetricFamilySmoothOn (I := I) (M := M) D S.family.metric :=
    hS.smoothMetric
  have hSc : ScalarSTContOn (I := I) (M := M) S := ⟨hS.scalarCont⟩
  have hregBack : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.regular := by
    intro s hs
    apply hreg
    have hb : 0 ≤ b := ha.trans hab
    have hs2 : s ^ 2 ≤ b ^ 2 := (sq_le_sq₀ (ha.trans hs.1) hb).2 hs.2
    constructor <;> linarith [sq_nonneg s]
  obtain ⟨Cpt, phi0, g, hCpt, hphi0, hval0, hconv0, hga⟩ :=
    lRmFree_subseq (I := I) S hS K T hg a b A ha hab hreg hRm
      alpha halpha hE hkin hLag hact x hfixa
  let gamma : Real → M := IccExtend hab g
  have hgamma : Continuous gamma := by
    dsimp only [gamma, IccExtend, Function.comp_apply]
    exact g.continuous.comp continuous_projIcc
  have hgamma_eq (s : Icc a b) : gamma s.1 = g s :=
    IccExtend_of_mem hab g s.2
  have hga' : gamma a = x := by
    rw [hgamma_eq ⟨a, le_rfl, hab⟩]
    exact hga
  have hconvG : TendstoUniformly
      (fun n (s : Icc a b) ↦ alpha (phi0 n) s.1)
      (fun s ↦ gamma s.1) atTop := by
    convert hconv0 using 1
    funext s
    exact hgamma_eq s
  let : LocallyCompactSpace M :=
    Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨q, hq0, hqmono, ⟨m, hqm⟩, hpieces⟩ :=
    DifferentialGeometry.Geometry.exists_compact_chart_subdivision (H := H) hab
      hgamma.continuousOn
  let t : Fin (m + 1) → Real := fun i ↦ (q i).1
  have htmono : Monotone t := fun i j hij ↦ hqmono hij
  have ht0 : t 0 = a := congrArg Subtype.val hq0
  have htlast : t (Fin.last m) = b := congrArg Subtype.val (hqm m le_rfl)
  choose p Kman hKman hKsrc hgammaK using fun i : Fin m ↦ hpieces i
  obtain ⟨N, Kcoord, u, hKc, hKchart, hsrc, hrep, huK⟩ :=
    exists_chartH1_coordinates_with_compact_range_of_tendstoUniformly (I := I) a b t htmono ht0 htlast p Kman hKman hKsrc
      gamma hgamma.continuousOn (fun i ↦ hgammaK i)
      (fun n ↦ alpha (phi0 n)) (fun n ↦ halpha (phi0 n)) hconvG
  let beta : Nat → Real → M := fun n ↦ alpha (phi0 (n + N))
  have hkinBeta : ∀ n, IntervalIntegrable (lRegularizedSpeedSq S T (beta n)) volume a b :=
    fun n ↦ hkin _
  have hLagBeta : ∀ n, IntervalIntegrable (lRegularizedLagrangian S T (beta n)) volume a b :=
    fun n ↦ hLag _
  have hactBeta : ∀ n, lRegularizedAction S T (beta n) a b ≤ A := fun n ↦ hact _
  obtain ⟨psi, uLim, hpsi, hdu, hu⟩ :=
    lRmChartH1_fin (I := I) S hMet K T a b ha t htmono ht0 htlast p beta
      hkinBeta hLagBeta u
      (fun i n ↦ by simpa only [beta, Nat.add_comm] using hsrc i n)
      (fun i n ↦ by simpa only [beta, Nat.add_comm] using hrep i n)
      Kcoord hKc hKchart (fun i n r ↦ by
        simpa only [beta, Nat.add_comm] using huK i n r)
      hactBeta hRm hregBack
  let chi : Nat → Nat := fun n ↦ phi0 (psi n + N)
  have hpsiN : StrictMono (fun n ↦ psi n + N) := fun i j hij ↦
    by simpa only [Nat.add_comm] using add_lt_add_right (hpsi hij) N
  have hchi : StrictMono chi := hphi0.comp hpsiN
  have hconv : TendstoUniformly
      (fun n (s : Icc a b) ↦ alpha (chi n) s.1)
      (fun s ↦ gamma s.1) atTop := by
    intro V hV
    obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp (hconvG V hV)
    filter_upwards [hpsi.tendsto_atTop.eventually (eventually_ge_atTop k)]
      with n hn
    exact hk (psi n + N) (hn.trans (Nat.le_add_right _ _))
  have hsrc' (i : Fin m) (n : Nat) : MapsTo (alpha (chi n))
      (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source := by
    simpa only [chi, beta, Nat.add_comm] using hsrc i (psi n)
  have hrep' (i : Fin m) (n : Nat) : EqOn (u i (psi n)).toFun
      (fun r ↦ extChartAt I (p i) (alpha (chi n) (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)) := by
    simpa only [chi, beta, Nat.add_comm] using hrep i (psi n)
  have huK' (i : Fin m) (n : Nat) (r : Icc (0 : Real) (partitionIntervalLength t i)) :
      (u i (psi n)).toFun r.1 ∈ Kcoord i := by
    simpa only [beta, Nat.add_comm] using huK i (psi n) r
  have hgammaSource (i : Fin m) : MapsTo gamma
      (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source :=
    (hgammaK i).mono_right (interior_subset.trans (hKsrc i))
  have hlimRep (i : Fin m) : EqOn (uLim i).toFun
      (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)) := by
    intro r hr
    have hpoint : Tendsto (fun n ↦ alpha (chi n) (t i.castSucc + r)) atTop
        (nhds (gamma (t i.castSucc + r))) := by
      have hsub : t i.castSucc + r ∈ Icc a b := by
        have hleft : a ≤ t i.castSucc := by rw [← ht0]; exact htmono (Fin.zero_le _)
        have hright : t i.succ ≤ b := by rw [← htlast]; exact htmono (Fin.le_last _)
        change r ∈ Icc (0 : Real) (t i.succ - t i.castSucc) at hr
        exact ⟨by linarith [hleft, hr.1], by linarith [hr.2, hright]⟩
      exact hconv.tendsto_at ⟨t i.castSucc + r, hsub⟩
    have hrpiece : t i.castSucc + r ∈ Icc (t i.castSucc) (t i.succ) := by
      change r ∈ Icc (0 : Real) (t i.succ - t i.castSucc) at hr
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    let rsub : Icc (0 : Real) (partitionIntervalLength t i) := ⟨r, hr⟩
    have hExtSource : gamma (t i.castSucc + r) ∈ (extChartAt I (p i)).source := by
      rw [extChartAt_source]
      exact hgammaSource i hrpiece
    have hchart : Tendsto (fun n ↦
        extChartAt I (p i) (alpha (chi n) (t i.castSucc + r))) atTop
        (nhds (extChartAt I (p i) (gamma (t i.castSucc + r)))) :=
      (continuousAt_extChartAt' (I := I) hExtSource).tendsto.comp hpoint
    have huPoint := (hu i).tendsto_at rsub
    have huChart : Tendsto (fun n ↦
        extChartAt I (p i) (alpha (chi n) (t i.castSucc + r))) atTop
        (nhds ((uLim i).toFun r)) := by
      apply huPoint.congr'
      filter_upwards with n
      exact hrep' i n rsub.2
    exact tendsto_nhds_unique huChart hchart
  have hactBound : IsBoundedUnder (· ≤ ·) atTop
      (fun n ↦ lRegularizedAction S T (alpha (chi n)) a b) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun n ↦ hact (chi n))
  have hlsc := lRegularizedAction_fin_compact S hMet hSc T a b t htmono ht0 htlast p
    (fun n ↦ alpha (chi n)) gamma Cpt hCpt
    (fun n s hs ↦ hval0 (psi n + N) ⟨s, hs⟩)
    (fun i n ↦ u i (psi n))
    hsrc' hrep' Kcoord hKc hKchart huK' uLim
    (fun i ↦ by intro V hV; exact hu i V hV)
    (fun i z ↦ by simpa only using hdu i z)
    hconv hactBound hregBack
  exact ⟨m, t, p, chi, gamma, uLim, hchi, hgamma, hga', hconv,
    htmono, ht0, htlast, hgammaSource, hlimRep, hlsc⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_redMin_rm [ConnectedSpace M]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (K T : Real)
    (hg : RiemannianMetricComplete (I := I) (S.base.metric T))
    (tau : Real) (htau : 0 < tau)
    (hreg : Icc (T - tau) T ⊆ D.regular)
    (hRm : ∀ q ∈ Icc (T - tau) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric q) z 4 (S.base.rm04 q z) ≤ K)
    (x : M) :
    ∃ y : M, ∀ z : M,
      redLength S T x y tau ≤ redLength S T x z tau := by
  classical
  let b : Real := Real.sqrt tau
  have hb : 0 < b := Real.sqrt_pos.2 htau
  have hbSq : b ^ 2 = tau := Real.sq_sqrt htau.le
  have hregSq : Icc (T - b ^ 2) T ⊆ D.regular := by
    simpa only [hbSq] using hreg
  have hRmSq : ∀ q ∈ Icc (T - b ^ 2) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric q) z 4 (S.base.rm04 q z) ≤ K := by
    simpa only [hbSq] using hRm
  let costs : Set Real := {r : Real | ∃ alpha : Real → M,
    ContMDiff (modelWithCornersSelf Real Real) I 1 alpha ∧
      alpha 0 = x ∧ lRegularizedAction S T alpha 0 b = r}
  have hcosts : costs.Nonempty := by
    refine ⟨lRegularizedAction S T (fun _ : Real ↦ x) 0 b, fun _ ↦ x,
      contMDiff_const, rfl, rfl⟩
  have hMet : MetricFamilySmoothOn (I := I) (M := M) D S.family.metric :=
    hS.smoothMetric
  have hSc : ScalarSTContOn (I := I) (M := M) S := ⟨hS.scalarCont⟩
  have hregBack : ∀ s ∈ Icc (0 : Real) b, T - s ^ 2 ∈ D.regular := by
    intro s hs
    apply hregSq
    have hs2 : s ^ 2 ≤ b ^ 2 := (sq_le_sq₀ hs.1 hb.le).2 hs.2
    constructor <;> linarith [sq_nonneg s]
  let C : Real := -2 * b ^ 2 * rmFactor (E := E) K
  have hcosts_bdd : BddBelow costs := by
    refine ⟨C * b, ?_⟩
    intro r hr
    obtain ⟨alpha, halpha, _h0, rfl⟩ := hr
    have hkin := intervalIntegrable_lRegularizedSpeedSq_of_contMDiffOn_one (I := I) S hMet hSc T 0 b hb.le alpha
      halpha.contMDiffOn hregBack
    have hLag := intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one (I := I) S hMet hSc T 0 b hb.le alpha
      halpha.contMDiffOn hregBack
    have hbound := lRegularizedKinetic_le (I := I) S T alpha 0 b
      (lRegularizedAction S T alpha 0 b) C hb.le
      (fun s hs ↦ lRegularizedPot_lower_rm (I := I) S K T b hb.le hRmSq s
        ⟨hs.1, hs.2⟩ (alpha s))
      hkin hLag le_rfl
    have hnonneg : 0 ≤ ∫ s in 0..b, lRegularizedSpeedSq S T alpha s := by
      apply intervalIntegral.integral_nonneg hb.le
      intro s _hs
      exact lRegularizedSpeedSq_nonneg (I := I) S T alpha s
    have hbound' := hbound
    simp only [sub_zero] at hbound'
    linarith
  obtain ⟨v, hvanti, hvlim, hv⟩ :=
    exists_seq_tendsto_sInf hcosts hcosts_bdd
  choose alpha halpha hstart hval using fun n ↦ hv n
  have hE (n : Nat) : IntegrableOn (fun s ↦
      (S.base.metric T).inner (alpha n s)
        (lVelocity (I := I) (alpha n) s) (lVelocity (I := I) (alpha n) s))
      (Icc (0 : Real) b) :=
    integrableOn_riemannianMetric_inner_lVelocity_self_of_contMDiff_one (I := I) (S.base.metric T) (alpha n) (halpha n) 0 b
  have hkin (n : Nat) : IntervalIntegrable
      (lRegularizedSpeedSq S T (alpha n)) volume 0 b :=
    intervalIntegrable_lRegularizedSpeedSq_of_contMDiffOn_one (I := I) S hMet hSc T 0 b hb.le (alpha n)
      (halpha n).contMDiffOn hregBack
  have hLag (n : Nat) : IntervalIntegrable
      (lRegularizedLagrangian S T (alpha n)) volume 0 b :=
    intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one (I := I) S hMet hSc T 0 b hb.le (alpha n)
      (halpha n).contMDiffOn hregBack
  have hact (n : Nat) : lRegularizedAction S T (alpha n) 0 b ≤ v 0 := by
    rw [hval n]
    exact hvanti (Nat.zero_le n)
  obtain ⟨m, t, p, chi, gamma, uLim, hchi, _hgamma, hga, _hconv,
      htmono, ht0, htlast, hsrc, hrep, hlsc⟩ :=
    lRmFree_lsc (I := I) S hS K T hg 0 b (v 0) le_rfl hb.le
      hregSq hRmSq alpha (fun n ↦ (halpha n).contMDiffOn)
      hE hkin hLag hact x hstart
  have hsubseq : Tendsto
      (fun n ↦ lRegularizedAction S T (alpha (chi n)) 0 b) atTop
      (nhds (sInf costs)) := by
    have hlim := hvlim.comp hchi.tendsto_atTop
    have heq : v ∘ chi = fun n ↦ v (chi n) := by
      funext n
      rfl
    rw [heq] at hlim
    simpa only [hval] using hlim
  have hL : lRegularizedAction S T gamma 0 b ≤ sInf costs := by
    have hraw : lRegularizedAction S T gamma 0 b ≤
        liminf (fun n ↦ lRegularizedAction S T (alpha (chi n)) 0 b) atTop := by
      rw [lRegularizedAction_chart S hMet hSc T 0 b t htmono ht0 htlast p gamma
        uLim hsrc hrep hregBack]
      exact hlsc
    simpa only [hsubseq.liminf_eq] using hraw
  obtain ⟨beta, _u, hbeta, hbetaa, hbetab, _hsrcBeta, _hrepBeta,
      _hu, _huniformBeta, hbetaAct⟩ :=
    lAction_c1_dense (I := I) S hMet hSc T 0 b t htmono ht0 htlast p gamma
      uLim hsrc hrep hregBack
  let y : M := gamma b
  let fixed (z : M) : Set Real := {r : Real | ∃ delta : Real → M,
    ContMDiff (modelWithCornersSelf Real Real) I 1 delta ∧
      delta 0 = x ∧ delta b = z ∧ lRegularizedAction S T delta 0 b = r}
  have hfixed_bdd (z : M) : BddBelow (fixed z) := by
    apply hcosts_bdd.mono
    intro r hr
    obtain ⟨delta, hdelta, hd0, _hdb, rfl⟩ := hr
    exact ⟨delta, hdelta, hd0, rfl⟩
  have hyL : lRegularizedCostC1 S T 0 b x y ≤ lRegularizedAction S T gamma 0 b := by
    change sInf (fixed y) ≤ lRegularizedAction S T gamma 0 b
    apply ge_of_tendsto' hbetaAct
    intro n
    apply csInf_le (hfixed_bdd y)
    exact ⟨beta n, hbeta n, (hbetaa n).trans hga,
      by simpa only [y] using hbetab n, rfl⟩
  have hfixed (z : M) : (fixed z).Nonempty := by
    let g := S.base.metric T
    let : RiemannianBundle (TangentSpace I : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E
        (TangentSpace I : M → Type _) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    have hxz : Manifold.riemannianEDist I x z < (⊤ : ENNReal) :=
      lt_of_le_of_ne le_top
        (DifferentialGeometry.Geometry.Riemannian.Exponential.riemannianEDist_ne_top
          (I := I) x z)
    obtain ⟨path, hpath, _hlen⟩ :=
      Manifold.exists_path_isContMDiffWithSittingInstants_of_riemannianEDist_lt
        (I := I) hxz
    let delta : Real → M := fun s ↦ path.extend (s / b)
    have hdelta : ContMDiff (modelWithCornersSelf Real Real) I 1 delta := by
      apply hpath.contMDiff.comp
      rw [contMDiff_iff_contDiff]
      fun_prop
    refine ⟨lRegularizedAction S T delta 0 b, delta, hdelta, ?_, ?_, rfl⟩
    · simp only [delta, zero_div, Path.extend_zero]
    · simp only [delta, div_self hb.ne', Path.extend_one]
  have hfree_le (z : M) : sInf costs ≤ lRegularizedCostC1 S T 0 b x z := by
    change sInf costs ≤ sInf (fixed z)
    apply le_csInf (hfixed z)
    intro r hr
    obtain ⟨delta, hdelta, hd0, _hdb, rfl⟩ := hr
    apply csInf_le hcosts_bdd
    exact ⟨delta, hdelta, hd0, rfl⟩
  refine ⟨y, fun z ↦ ?_⟩
  rw [redLength, redLength, lCost_eq_regularity (I := I) S T x y tau htau.le,
    lCost_eq_regularity (I := I) S T x z tau htau.le]
  have hcost : lRegularizedCostC1 S T 0 b x y ≤ lRegularizedCostC1 S T 0 b x z :=
    hyL.trans (hL.trans (hfree_le z))
  exact (div_le_div_iff_of_pos_right (by positivity)).2 hcost

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/ReducedLength/Minimum/Attainment.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/ReducedLength/Minimum/TimeRegularity.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter Function Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold NNReal Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Tensor0SBundle

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M]
variable {D : RealTimeInterval}

def redMinVal (S : SolutionOn (I := I) (M := M) D)
    (T : Real) (x : M) (tau : Real) : Real :=
  sInf (range fun y : M ↦ redLength S T x y tau)

def redMinAct (S : SolutionOn (I := I) (M := M) D)
    (T : Real) (x : M) (b : Real) : Real :=
  2 * b * redMinVal S T x (b ^ 2)

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
theorem redMinVal_eq
    (S : SolutionOn (I := I) (M := M) D) (T : Real) (x y : M)
    (tau : Real)
    (hmin : ∀ z : M, redLength S T x y tau ≤ redLength S T x z tau) :
    redMinVal S T x tau = redLength S T x y tau := by
  apply le_antisymm
  · apply csInf_le
    · refine ⟨redLength S T x y tau, ?_⟩
      rintro _ ⟨z, rfl⟩
      exact hmin z
    · exact mem_range_self y
  · apply le_csInf
    · exact ⟨redLength S T x y tau, mem_range_self y⟩
    · rintro _ ⟨z, rfl⟩
      exact hmin z

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_redMin_vec [ConnectedSpace M]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (K T : Real)
    (hg : RiemannianMetricComplete (I := I) (S.base.metric T))
    (tau : Real) (htau : 0 < tau)
    (hreg : Icc (T - tau) T ⊆ D.regular)
    (hRm : ∀ q ∈ Icc (T - tau) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric q) z 4 (S.base.rm04 q z) ≤ K)
    (x : M) :
    ∃ (y : M) (Z : TangentSpace I x),
      (Z, tau) ∈ lMinDomain S T x ∧ lExp S T x Z tau = y ∧
      redMinVal S T x tau = redLength S T x y tau ∧
      ∀ z : M, redLength S T x y tau ≤ redLength S T x z tau := by
  obtain ⟨y, hy⟩ := exists_redMin_rm (I := I) S hS K T hg tau htau hreg hRm x
  let b : Real := Real.sqrt tau
  have hb : 0 < b := by simpa only [b] using Real.sqrt_pos.2 htau
  obtain ⟨alpha0, halpha0, halpha00, halpha0b⟩ :
      ∃ alpha0 : Real → M, ContMDiff 𝓘(Real, Real) I 1 alpha0 ∧
        alpha0 0 = x ∧ alpha0 (Real.sqrt tau) = y := by
    let g := S.base.metric T
    let : RiemannianBundle (TangentSpace I : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E
        (TangentSpace I : M → Type _) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    have hxy : Manifold.riemannianEDist I x y < (⊤ : ENNReal) :=
      lt_of_le_of_ne le_top
        (DifferentialGeometry.Geometry.Riemannian.Exponential.riemannianEDist_ne_top
          (I := I) x y)
    obtain ⟨path, hpath, _hlen⟩ :=
      Manifold.exists_path_isContMDiffWithSittingInstants_of_riemannianEDist_lt
        (I := I) hxy
    let alpha0 : Real → M := fun s ↦ path.extend (s / b)
    have halpha0 : ContMDiff 𝓘(Real, Real) I 1 alpha0 := by
      apply hpath.contMDiff.comp
      rw [contMDiff_iff_contDiff]
      fun_prop
    refine ⟨alpha0, halpha0, ?_, ?_⟩
    · simp only [alpha0, zero_div, Path.extend_zero]
    · simp only [alpha0, b, div_self hb.ne', Path.extend_one]
  obtain ⟨Z, hZmin, hZend⟩ :=
    exists_lMinimizingVector_rm (I := I) S hS K T hg tau htau hreg hRm
      x y alpha0 halpha0 halpha00 halpha0b
  exact ⟨y, Z, hZmin, hZend, redMinVal_eq S T x y tau hy, hy⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank Real E)] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M] in
theorem redMinAct_eq
    (S : SolutionOn (I := I) (M := M) D) (T : Real) (x y : M)
    (b : Real) (hb : 0 < b) (Z : TangentSpace I x)
    (hZmin : (Z, b ^ 2) ∈ lMinDomain S T x)
    (hZend : lExp S T x Z (b ^ 2) = y)
    (hmin : ∀ z : M,
      redLength S T x y (b ^ 2) ≤ redLength S T x z (b ^ 2)) :
    lRegularizedAction S T (lRegularizedCurve S T x Z) 0 b = redMinAct S T x b := by
  have hlen : lRegularizedAction S T (lRegularizedCurve S T x Z) 0 b =
      lLength S T (fun r : Real ↦ lExp S T x Z r) 0 (b ^ 2) := by
    change lRegularizedAction S T (lRegularizedCurve S T x Z) 0 b =
      lLength S T (squareRootReparametrization (lRegularizedCurve S T x Z)) 0 (b ^ 2)
    simpa only [Real.sqrt_sq hb.le] using
      (lLength_squareRootReparametrization_eq_lRegularizedAction (I := I) S T (lRegularizedCurve S T x Z)
        (b ^ 2) (sq_nonneg b)).symm
  have hcost := ((mem_lMinDomain S T x Z (b ^ 2)).1 hZmin).2
  have hact : lRegularizedAction S T (lRegularizedCurve S T x Z) 0 b =
      lCost S T x y (b ^ 2) := by
    rw [hlen, hcost, hZend]
  rw [redMinAct, redMinVal_eq S T x y (b ^ 2) hmin, redLength,
    Real.sqrt_sq hb.le, ← hact]
  field_simp [hb.ne']

private def redPotBound (E : Type uE) [NormedAddCommGroup E]
    [NormedSpace Real E]
    (K sigma : Real) : Real :=
  2 * sigma * ((Module.finrank Real E : Real) ^ 2 * Real.sqrt K)

omit [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] in
private theorem redPotBound_nonneg
    (K sigma : Real) (hsigma : 0 ≤ sigma) :
    0 ≤ redPotBound E K sigma := by
  exact mul_nonneg (mul_nonneg (by norm_num) hsigma)
    (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg K))

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [T2Space (TangentBundle I M)] in
omit [SigmaCompactSpace M] in
private theorem scalar_abs_rm
    (S : SolutionOn (I := I) (M := M) D) (K T sigma : Real)
    (hsigma : 0 ≤ sigma)
    (hRm : ∀ q ∈ Icc (T - sigma) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric q) z 4 (S.base.rm04 q z) ≤ K)
    (y : M) (s : Real)
    (hs : s ∈ Icc (0 : Real) (Real.sqrt sigma)) :
    |S.scalar (T - s ^ 2) y| ≤
      (Module.finrank Real E : Real) ^ 2 * Real.sqrt K := by
  have hs2 : s ^ 2 ≤ sigma := by
    rw [← Real.sq_sqrt hsigma]
    exact (sq_le_sq₀ hs.1 (Real.sqrt_nonneg sigma)).2 hs.2
  have ht : T - s ^ 2 ∈ Icc (T - sigma) T := by
    constructor <;> linarith [sq_nonneg s]
  have hscalar := scalar_abs_le_rm (I := I) (S.base.metric (T - s ^ 2)) y
  have hout := hscalar.trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hRm _ ht y)) (sq_nonneg _))
  rw [show Module.finrank Real (TangentSpace I y) =
    Module.finrank Real E from rfl] at hout
  simpa only [SolutionOn.scalar, SolutionFamily.scalar, SolutionFamily.rm04,
    metricRm04_apply] using hout

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [T2Space (TangentBundle I M)] in
omit [SigmaCompactSpace M] in
private theorem lRegularizedLag_ge_rm
    (S : SolutionOn (I := I) (M := M) D) (K T sigma : Real)
    (hsigma : 0 ≤ sigma)
    (hRm : ∀ q ∈ Icc (T - sigma) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric q) z 4 (S.base.rm04 q z) ≤ K)
    (alpha : Real → M) (s : Real)
    (hs : s ∈ Icc (0 : Real) (Real.sqrt sigma)) :
    -redPotBound E K sigma ≤ lRegularizedLagrangian S T alpha s := by
  let F : Real := (Module.finrank Real E : Real) ^ 2 * Real.sqrt K
  have hF : 0 ≤ F := mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg K)
  have hs2 : s ^ 2 ≤ sigma := by
    rw [← Real.sq_sqrt hsigma]
    exact (sq_le_sq₀ hs.1 (Real.sqrt_nonneg sigma)).2 hs.2
  have hscalar := scalar_abs_rm (I := I) S K T sigma hsigma hRm (alpha s) s hs
  have hlow : -F ≤ S.scalar (T - s ^ 2) (alpha s) := by
    simpa only [F] using neg_le_of_abs_le hscalar
  have hpot : -redPotBound E K sigma ≤
      2 * s ^ 2 * S.scalar (T - s ^ 2) (alpha s) := by
    have hmul : 2 * s ^ 2 * (-F) ≤
        2 * s ^ 2 * S.scalar (T - s ^ 2) (alpha s) :=
      mul_le_mul_of_nonneg_left hlow (mul_nonneg (by norm_num) (sq_nonneg s))
    have hsq : 2 * s ^ 2 * F ≤ 2 * sigma * F :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs2 (by norm_num)) hF
    dsimp only [redPotBound, F]
    linarith
  have hspeed := lRegularizedSpeedSq_nonneg (I := I) S T alpha s
  dsimp only [lRegularizedLagrangian]
  change 0 ≤ (S.base.metric (T - s ^ 2)).inner (alpha s)
    (lVelocity (I := I) alpha s) (lVelocity (I := I) alpha s) at hspeed
  linarith

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [T2Space (TangentBundle I M)] in
omit [SigmaCompactSpace M] in
private theorem lRegularizedLag_const_le
    (S : SolutionOn (I := I) (M := M) D) (K T sigma : Real)
    (hsigma : 0 ≤ sigma)
    (hRm : ∀ q ∈ Icc (T - sigma) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric q) z 4 (S.base.rm04 q z) ≤ K)
    (y : M) (s : Real)
    (hs : s ∈ Icc (0 : Real) (Real.sqrt sigma)) :
    lRegularizedLagrangian S T (fun _ : Real ↦ y) s ≤ redPotBound E K sigma := by
  let F : Real := (Module.finrank Real E : Real) ^ 2 * Real.sqrt K
  have hF : 0 ≤ F := mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg K)
  have hs2 : s ^ 2 ≤ sigma := by
    rw [← Real.sq_sqrt hsigma]
    exact (sq_le_sq₀ hs.1 (Real.sqrt_nonneg sigma)).2 hs.2
  have hscalar := scalar_abs_rm (I := I) S K T sigma hsigma hRm y s hs
  have hupp : S.scalar (T - s ^ 2) y ≤ F := by
    simpa only [F] using le_of_abs_le hscalar
  have hpot : 2 * s ^ 2 * S.scalar (T - s ^ 2) y ≤
      redPotBound E K sigma := by
    have hmul : 2 * s ^ 2 * S.scalar (T - s ^ 2) y ≤ 2 * s ^ 2 * F :=
      mul_le_mul_of_nonneg_left hupp (mul_nonneg (by norm_num) (sq_nonneg s))
    have hsq : 2 * s ^ 2 * F ≤ 2 * sigma * F :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs2 (by norm_num)) hF
    exact hmul.trans (by simpa only [redPotBound, F] using hsq)
  dsimp only [lRegularizedLagrangian, redPotBound]
  have hvel : lVelocity (I := I) (fun _ : Real ↦ y) s = 0 := by
    simp only [lVelocity, mfderiv_const]
    rfl
  rw [hvel]
  simp only [map_zero, mul_zero, zero_add]
  simpa only [redPotBound] using hpot

omit [NeZero (Module.finrank Real E)]
  [T2Space (TangentBundle I M)] in
omit [SigmaCompactSpace M] in
private theorem lRegularizedAct_const_le
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (K T sigma b c : Real) (hsigma : 0 ≤ sigma)
    (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ Real.sqrt sigma)
    (hreg : Icc (T - sigma) T ⊆ D.regular)
    (hRm : ∀ q ∈ Icc (T - sigma) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric q) z 4 (S.base.rm04 q z) ≤ K)
    (y : M) :
    lRegularizedAction S T (fun _ : Real ↦ y) b c ≤
      redPotBound E K sigma * (c - b) := by
  have hseg : Icc b c ⊆ Icc (0 : Real) (Real.sqrt sigma) := by
    intro s hs
    exact ⟨hb.trans hs.1, hs.2.trans hc⟩
  have hregBack : ∀ s ∈ Icc b c, T - s ^ 2 ∈ D.regular := by
    intro s hs
    apply hreg
    have hs' := hseg hs
    have hs2 : s ^ 2 ≤ sigma := by
      rw [← Real.sq_sqrt hsigma]
      exact (sq_le_sq₀ hs'.1 (Real.sqrt_nonneg sigma)).2 hs'.2
    constructor <;> linarith [sq_nonneg s]
  have hint := intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one (I := I) S hS.smoothMetric
    ⟨hS.scalarCont⟩ T b c hbc (fun _ : Real ↦ y)
      contMDiff_const.contMDiffOn hregBack
  have hmono : lRegularizedAction S T (fun _ : Real ↦ y) b c ≤
      ∫ _s in b..c, redPotBound E K sigma := by
    exact intervalIntegral.integral_mono_on hbc hint intervalIntegrable_const
      (fun s hs ↦ lRegularizedLag_const_le (I := I) S K T sigma hsigma hRm y s (hseg hs))
  simpa only [intervalIntegral.integral_const, smul_eq_mul, lRegularizedAction,
    mul_comm] using hmono

omit [NeZero (Module.finrank Real E)]
  [T2Space (TangentBundle I M)] in
omit [SigmaCompactSpace M] in
private theorem lRegularizedAct_tail_ge
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (K T sigma b c : Real) (hsigma : 0 ≤ sigma)
    (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ Real.sqrt sigma)
    (hreg : Icc (T - sigma) T ⊆ D.regular)
    (hRm : ∀ q ∈ Icc (T - sigma) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric q) z 4 (S.base.rm04 q z) ≤ K)
    (alpha : Real → M)
    (halpha : ContMDiffOn (modelWithCornersSelf Real Real) I 1 alpha (Icc b c)) :
    -redPotBound E K sigma * (c - b) ≤ lRegularizedAction S T alpha b c := by
  have hseg : Icc b c ⊆ Icc (0 : Real) (Real.sqrt sigma) := by
    intro s hs
    exact ⟨hb.trans hs.1, hs.2.trans hc⟩
  have hregBack : ∀ s ∈ Icc b c, T - s ^ 2 ∈ D.regular := by
    intro s hs
    apply hreg
    have hs' := hseg hs
    have hs2 : s ^ 2 ≤ sigma := by
      rw [← Real.sq_sqrt hsigma]
      exact (sq_le_sq₀ hs'.1 (Real.sqrt_nonneg sigma)).2 hs'.2
    constructor <;> linarith [sq_nonneg s]
  have hint := intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one (I := I) S hS.smoothMetric
    ⟨hS.scalarCont⟩ T b c hbc alpha halpha hregBack
  have hmono : (∫ _s in b..c, -redPotBound E K sigma) ≤
      lRegularizedAction S T alpha b c := by
    exact intervalIntegral.integral_mono_on hbc intervalIntegrable_const hint
      (fun s hs ↦ lRegularizedLag_ge_rm (I := I) S K T sigma hsigma hRm alpha s (hseg hs))
  simpa only [intervalIntegral.integral_const, smul_eq_mul, lRegularizedAction,
    mul_comm] using hmono

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem redMinAct_ord [ConnectedSpace M]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (K T sigma : Real)
    (hg : RiemannianMetricComplete (I := I) (S.base.metric T))
    (hsigma : 0 < sigma)
    (hreg : Icc (T - sigma) T ⊆ D.regular)
    (hRm : ∀ q ∈ Icc (T - sigma) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric q) z 4 (S.base.rm04 q z) ≤ K)
    (x : M) {a b : Real} (ha : 0 < a) (hab : a < b)
    (hb : b < Real.sqrt sigma) :
    |redMinAct S T x b - redMinAct S T x a| ≤
      redPotBound E K sigma * (b - a) := by
  have hb0 : 0 < b := ha.trans hab
  have ha2b2 : a ^ 2 ≤ b ^ 2 :=
    (sq_le_sq₀ ha.le hb0.le).2 hab.le
  have hb2sigma : b ^ 2 ≤ sigma := by
    rw [← Real.sq_sqrt hsigma.le]
    exact (sq_le_sq₀ hb0.le (Real.sqrt_nonneg sigma)).2 hb.le
  have hregB : Icc (T - b ^ 2) T ⊆ D.regular := by
    intro q hq
    exact hreg ⟨(sub_le_sub_left hb2sigma T).trans hq.1, hq.2⟩
  have hRmB : ∀ q ∈ Icc (T - b ^ 2) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric q) z 4 (S.base.rm04 q z) ≤ K := by
    intro q hq z
    exact hRm q ⟨(sub_le_sub_left hb2sigma T).trans hq.1, hq.2⟩ z
  have hregA : Icc (T - a ^ 2) T ⊆ D.regular := by
    intro q hq
    exact hregB ⟨(sub_le_sub_left ha2b2 T).trans hq.1, hq.2⟩
  have hRmA : ∀ q ∈ Icc (T - a ^ 2) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric q) z 4 (S.base.rm04 q z) ≤ K := by
    intro q hq z
    exact hRmB q ⟨(sub_le_sub_left ha2b2 T).trans hq.1, hq.2⟩ z
  obtain ⟨ya, Za, hZaMin, hZaEnd, hvalA, hminA⟩ :=
    exists_redMin_vec (I := I) S hS K T hg (a ^ 2) (sq_pos_of_pos ha)
      hregA hRmA x
  obtain ⟨yb, Zb, hZbMin, hZbEnd, hvalB, hminB⟩ :=
    exists_redMin_vec (I := I) S hS K T hg (b ^ 2) (sq_pos_of_pos hb0)
      hregB hRmB x
  have hZaDom : a ∈ lRegularizedDomain S T x Za := by
    have hdom := (((mem_lExpPosDom S T x Za (a ^ 2)).1
      ((mem_lMinDomain S T x Za (a ^ 2)).1 hZaMin).1).2).2
    simpa only [lExpDomain, Real.sqrt_sq_eq_abs, abs_of_pos ha] using hdom
  have hZbDom : b ∈ lRegularizedDomain S T x Zb := by
    have hdom := (((mem_lExpPosDom S T x Zb (b ^ 2)).1
      ((mem_lMinDomain S T x Zb (b ^ 2)).1 hZbMin).1).2).2
    simpa only [lExpDomain, Real.sqrt_sq_eq_abs, abs_of_pos hb0] using hdom
  have hcurveA : lRegularizedCurve S T x Za a = ya := by
    simpa only [lExp, Real.sqrt_sq ha.le] using hZaEnd
  have hactA : lRegularizedAction S T (lRegularizedCurve S T x Za) 0 a =
      redMinAct S T x a :=
    redMinAct_eq (I := I) S T x ya a ha Za hZaMin hZaEnd hminA
  have hactB : lRegularizedAction S T (lRegularizedCurve S T x Zb) 0 b =
      redMinAct S T x b :=
    redMinAct_eq (I := I) S T x yb b hb0 Zb hZbMin hZbEnd hminB
  have hregBackB : ∀ s ∈ Icc (0 : Real) b,
      T - s ^ 2 ∈ D.regular := by
    intro s hs
    apply hregB
    have hs2 : s ^ 2 ≤ b ^ 2 :=
      (sq_le_sq₀ hs.1 hb0.le).2 hs.2
    exact ⟨by linarith, by nlinarith [sq_nonneg s]⟩
  have hbdd := lRegularizedCosts_bdd_rm (I := I) S hS K T 0 b le_rfl hb0.le
    hregB hRmB x ya
  have hjoin := lCost_le_join_bdd (I := I) S hS T b hb0 x ya
    ha hab hbdd hregBackB (lRegularizedCurve S T x Za) (fun _ : Real ↦ ya)
    (lRegularizedCurve_c1On (I := I) S hS T x Za hZaDom)
    contMDiff_const.contMDiffOn hcurveA
    (by simp only [lRegularizedCurve_zero]) rfl
  have hconst := lRegularizedAct_const_le (I := I) S hS K T sigma a b hsigma.le
    ha.le hab.le hb.le hreg hRm ya
  have hminCostB : redMinAct S T x b ≤ lCost S T x ya (b ^ 2) := by
    calc
      redMinAct S T x b = 2 * b * redLength S T x yb (b ^ 2) := by
        rw [redMinAct, hvalB]
      _ ≤ 2 * b * redLength S T x ya (b ^ 2) :=
        mul_le_mul_of_nonneg_left (hminB ya)
          (mul_nonneg (by norm_num) hb0.le)
      _ = lCost S T x ya (b ^ 2) := by
        rw [redLength, Real.sqrt_sq hb0.le]
        field_simp [hb0.ne']
  have hupp : redMinAct S T x b ≤
      redMinAct S T x a + redPotBound E K sigma * (b - a) := by
    calc
      redMinAct S T x b ≤ lCost S T x ya (b ^ 2) := hminCostB
      _ ≤ lRegularizedAction S T (lRegularizedCurve S T x Za) 0 a +
          lRegularizedAction S T (fun _ : Real ↦ ya) a b := hjoin
      _ ≤ redMinAct S T x a + redPotBound E K sigma * (b - a) := by
        rw [hactA]
        simpa only [add_comm] using add_le_add_left hconst (redMinAct S T x a)
  have hZbA : a ∈ lRegularizedDomain S T x Zb :=
    lRegularizedDomain_segment S T x Zb hZbDom ha.le hab.le
  have hcurveB := lRegularizedCurve_c1On (I := I) S hS T x Zb hZbDom
  have hcurveHead : ContMDiffOn (modelWithCornersSelf Real Real) I 1
      (lRegularizedCurve S T x Zb) (Icc (0 : Real) a) :=
    hcurveB.mono fun s hs ↦ ⟨hs.1, hs.2.trans hab.le⟩
  have hcurveTail : ContMDiffOn (modelWithCornersSelf Real Real) I 1
      (lRegularizedCurve S T x Zb) (Icc a b) :=
    hcurveB.mono fun s hs ↦ ⟨ha.le.trans hs.1, hs.2⟩
  have hheadInt := intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one (I := I) S hS.smoothMetric
    ⟨hS.scalarCont⟩ T 0 a ha.le (lRegularizedCurve S T x Zb) hcurveHead
      (fun s hs ↦ lRegularizedDomain_regularity S T x Zb
        (lRegularizedDomain_segment S T x Zb hZbDom hs.1 (hs.2.trans hab.le)))
  have htailInt := intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one (I := I) S hS.smoothMetric
    ⟨hS.scalarCont⟩ T a b hab.le (lRegularizedCurve S T x Zb) hcurveTail
      (fun s hs ↦ lRegularizedDomain_regularity S T x Zb
        (lRegularizedDomain_segment S T x Zb hZbDom (ha.le.trans hs.1) hs.2))
  have hadd := lRegularizedAction_add (I := I) S T (lRegularizedCurve S T x Zb) 0 a b
    hheadInt htailInt
  have htail := lRegularizedAct_tail_ge (I := I) S hS K T sigma a b hsigma.le
    ha.le hab.le hb.le hreg hRm (lRegularizedCurve S T x Zb) hcurveTail
  have hminCostA : redMinAct S T x a ≤
      lCost S T x (lRegularizedCurve S T x Zb a) (a ^ 2) := by
    calc
      redMinAct S T x a = 2 * a * redLength S T x ya (a ^ 2) := by
        rw [redMinAct, hvalA]
      _ ≤ 2 * a * redLength S T x (lRegularizedCurve S T x Zb a) (a ^ 2) :=
        mul_le_mul_of_nonneg_left (hminA (lRegularizedCurve S T x Zb a))
          (mul_nonneg (by norm_num) ha.le)
      _ = lCost S T x (lRegularizedCurve S T x Zb a) (a ^ 2) := by
        rw [redLength, Real.sqrt_sq ha.le]
        field_simp [ha.ne']
  have hbddA := lRegularizedCosts_bdd_rm (I := I) S hS K T 0 a le_rfl ha.le
    hregA hRmA x (lRegularizedCurve S T x Zb a)
  have hcostRayA := lCost_le_ray_bdd (I := I) S hS T x Zb a ha hZbA hbddA
  have hheadLe : lRegularizedAction S T (lRegularizedCurve S T x Zb) 0 a ≤
      redMinAct S T x b + redPotBound E K sigma * (b - a) := by
    rw [← hactB, ← hadd]
    linarith
  have hlow : redMinAct S T x a ≤
      redMinAct S T x b + redPotBound E K sigma * (b - a) := by
    calc
      redMinAct S T x a ≤
          lCost S T x (lRegularizedCurve S T x Zb a) (a ^ 2) := hminCostA
      _ ≤ lRegularizedAction S T (lRegularizedCurve S T x Zb) 0 a := hcostRayA
      _ ≤ redMinAct S T x b + redPotBound E K sigma * (b - a) := hheadLe
  rw [abs_le]
  constructor <;> linarith

theorem redMinAct_lip [ConnectedSpace M]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (K T sigma : Real)
    (hg : RiemannianMetricComplete (I := I) (S.base.metric T))
    (hsigma : 0 < sigma)
    (hreg : Icc (T - sigma) T ⊆ D.regular)
    (hRm : ∀ q ∈ Icc (T - sigma) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric q) z 4 (S.base.rm04 q z) ≤ K)
    (x : M) :
    ∃ C : NNReal, LipschitzOnWith C (redMinAct S T x)
      (Ioo 0 (Real.sqrt sigma)) := by
  let P : Real := redPotBound E K sigma
  refine ⟨Real.toNNReal P,
    LipschitzOnWith.of_dist_le' (K := P) ?_⟩
  intro a ha b hb
  rcases lt_trichotomy a b with hab | hab | hab
  · have hord := redMinAct_ord (I := I) S hS K T sigma hg hsigma hreg hRm x
      ha.1 hab hb.2
    simpa only [P, Real.dist_eq, abs_sub_comm,
      abs_of_nonpos (sub_nonpos.mpr hab.le), neg_sub] using hord
  · subst b
    simp only [dist_self, mul_zero, le_refl]
  · rw [dist_comm (redMinAct S T x a) (redMinAct S T x b), dist_comm a b]
    have hord := redMinAct_ord (I := I) S hS K T sigma hg hsigma hreg hRm x
      hb.1 hab ha.2
    simpa only [P, Real.dist_eq, abs_sub_comm,
      abs_of_nonpos (sub_nonpos.mpr hab.le), neg_sub] using hord

theorem redMinVal_cont [ConnectedSpace M]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (K T sigma : Real)
    (hg : RiemannianMetricComplete (I := I) (S.base.metric T))
    (hsigma : 0 < sigma)
    (hreg : Icc (T - sigma) T ⊆ D.regular)
    (hRm : ∀ q ∈ Icc (T - sigma) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric q) z 4 (S.base.rm04 q z) ≤ K)
    (x : M) :
    ContinuousOn (redMinVal S T x) (Ioo 0 sigma) := by
  obtain ⟨C, hC⟩ := redMinAct_lip (I := I) S hS K T sigma hg hsigma hreg hRm x
  have hsqrt : MapsTo Real.sqrt (Ioo (0 : Real) sigma)
      (Ioo 0 (Real.sqrt sigma)) := by
    intro tau htau
    exact ⟨Real.sqrt_pos.2 htau.1,
      Real.sqrt_lt_sqrt htau.1.le htau.2⟩
  have hnum : ContinuousOn
      (fun tau : Real ↦ redMinAct S T x (Real.sqrt tau)) (Ioo 0 sigma) :=
    hC.continuousOn.comp' continuousOn_id.sqrt hsqrt
  have hden : ContinuousOn (fun tau : Real ↦ 2 * Real.sqrt tau)
      (Ioo 0 sigma) :=
    continuousOn_const.mul continuousOn_id.sqrt
  have hquot : ContinuousOn
      (fun tau : Real ↦ redMinAct S T x (Real.sqrt tau) /
        (2 * Real.sqrt tau)) (Ioo 0 sigma) :=
    hnum.div₀ hden fun tau htau ↦
      mul_ne_zero (by norm_num) (Real.sqrt_pos.2 htau.1).ne'
  refine hquot.congr ?_
  intro tau htau
  change redMinVal S T x tau =
    redMinAct S T x (Real.sqrt tau) / (2 * Real.sqrt tau)
  rw [redMinAct, Real.sq_sqrt htau.1.le]
  field_simp [(Real.sqrt_pos.2 htau.1).ne']

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/ReducedLength/Minimum/TimeRegularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/ReducedLength/Minimum/DimensionBound.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter Function Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold NNReal _root_.Topology

open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Tensor0SBundle

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M]
variable {D : RealTimeInterval}

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem exists_redMin_seed [ConnectedSpace M]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (K T sigma tau : Real)
    (hg : RiemannianMetricComplete (I := I) (S.base.metric T))
    (htau : 0 < tau) (htausigma : tau < sigma)
    (hreg : Icc (T - sigma) T ⊆ D.regular)
    (hRm : ∀ q ∈ Icc (T - sigma) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric q) z 4 (S.base.rm04 q z) ≤ K)
    (x : M) :
    ∃ a ∈ Ioo (0 : Real) tau,
      redMinVal S T x a ≤ (Module.finrank Real E : Real) / 2 := by
  have hsigma : 0 < sigma := htau.trans htausigma
  have hT : T ∈ D.regular := by
    apply hreg
    exact ⟨by linarith, le_rfl⟩
  let Z0 : TangentSpace I x := 0
  have hzeroDom : (0 : Real) ∈ lRegularizedDomain S T x Z0 :=
    zero_mem_lRegularizedDomain S hS T x Z0 hT
  have hdomEv : ∀ᶠ s in 𝓝[>] (0 : Real),
      s ∈ lRegularizedDomain S T x Z0 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      ((lRegularizedDomain_isOpen S T x Z0).mem_nhds hzeroDom)
  have hnpos : 0 < (Module.finrank Real E : Real) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Module.finrank Real E))
  have hn2 : 0 < (Module.finrank Real E : Real) / 2 := div_pos hnpos (by norm_num)
  have hlim : Tendsto
      (fun s : Real ↦ lRegularizedAction S T (lRegularizedCurve S T x Z0) 0 s / (2 * s))
      (𝓝[>] (0 : Real)) (nhds 0) := by
    simpa only [Z0, ContinuousLinearMap.map_zero] using
      tendsto_lRegularizedAction_div_at_zero (I := I) S hS T x Z0 hT
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : Real),
      lRegularizedAction S T (lRegularizedCurve S T x Z0) 0 s / (2 * s) <
        (Module.finrank Real E : Real) / 2 :=
    hlim.eventually (Iio_mem_nhds hn2)
  have htime : ∀ᶠ s in 𝓝[>] (0 : Real),
      s ∈ Ioo (0 : Real) (Real.sqrt tau) :=
    Ioo_mem_nhdsGT (Real.sqrt_pos.2 htau)
  obtain ⟨s, ⟨hsact, hstime⟩, hsdom⟩ :=
    Filter.Eventually.exists ((hsmall.and htime).and hdomEv)
  let a : Real := s ^ 2
  have ha : 0 < a := by simpa only [a] using sq_pos_of_pos hstime.1
  have hatau : a < tau := by
    dsimp only [a]
    rw [← Real.sq_sqrt htau.le]
    exact (sq_lt_sq₀ hstime.1.le (Real.sqrt_nonneg tau)).2 hstime.2
  have hasigma : a < sigma := hatau.trans htausigma
  have hregA : Icc (T - a) T ⊆ D.regular := by
    intro q hq
    apply hreg
    exact ⟨(sub_le_sub_left hasigma.le T).trans hq.1, hq.2⟩
  have hRmA : ∀ q ∈ Icc (T - a) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric q) z 4 (S.base.rm04 q z) ≤ K := by
    intro q hq z
    exact hRm q ⟨(sub_le_sub_left hasigma.le T).trans hq.1, hq.2⟩ z
  obtain ⟨y, _Z, _hZmin, _hZend, hval, hmin⟩ :=
    exists_redMin_vec (I := I) S hS K T hg a ha hregA hRmA x
  have hbdd := lRegularizedCosts_bdd_rm (I := I) S hS K T 0 s le_rfl hstime.1.le
    (by simpa only [a] using hregA) (by simpa only [a] using hRmA)
    x (lRegularizedCurve S T x Z0 s)
  have hcost := lCost_le_ray_bdd (I := I) S hS T x Z0 s hstime.1 hsdom hbdd
  have hred : redLength S T x (lRegularizedCurve S T x Z0 s) a ≤
      lRegularizedAction S T (lRegularizedCurve S T x Z0) 0 s / (2 * s) := by
    rw [redLength, show Real.sqrt a = s by
      simpa only [a] using Real.sqrt_sq hstime.1.le]
    exact (div_le_div_iff_of_pos_right (mul_pos (by norm_num) hstime.1)).2 hcost
  refine ⟨a, ⟨ha, hatau⟩, ?_⟩
  rw [hval]
  exact (hmin (lRegularizedCurve S T x Z0 s)).trans (hred.trans hsact.le)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_redLen_le [ConnectedSpace M]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (K T sigma tau : Real)
    (hg : RiemannianMetricComplete (I := I) (S.base.metric T))
    (htau : 0 < tau) (htausigma : tau < sigma)
    (hreg : Icc (T - sigma) T ⊆ D.regular)
    (hRm : ∀ q ∈ Icc (T - sigma) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric q) z 4 (S.base.rm04 q z) ≤ K)
    (x : M) :
    ∃ y : M, redLength S T x y tau ≤
      (Module.finrank Real E : Real) / 2 := by
  have hsigma : 0 < sigma := htau.trans htausigma
  obtain ⟨a, ha, hseed⟩ :=
    exists_redMin_seed (I := I) S hS K T sigma tau hg htau htausigma hreg hRm x
  let f : Real → Real := redMinVal S T x
  have hfcont : ContinuousOn f (Icc a tau) := by
    apply (redMinVal_cont (I := I) S hS K T sigma hg hsigma hreg hRm x).mono
    intro r hr
    exact ⟨ha.1.trans_le hr.1, hr.2.trans_lt htausigma⟩
  have hfence : ∀ r ∈ Icc a tau,
      f r ≤ (Module.finrank Real E : Real) / 2 := by
    apply le_of_upper_support hfcont (by simpa only [f] using hseed)
    intro t ht hbad
    have ht0 : 0 < t := ha.1.trans_le ht.1
    have htsigma : t < sigma := ht.2.trans htausigma
    have hregT : Icc (T - t) T ⊆ D.regular := by
      intro q hq
      exact hreg ⟨(sub_le_sub_left htsigma.le T).trans hq.1, hq.2⟩
    have hRmT : ∀ q ∈ Icc (T - t) T, ∀ z : M,
        normSq0S (I := I) (S.base.metric q) z 4 (S.base.rm04 q z) ≤ K := by
      intro q hq z
      exact hRm q ⟨(sub_le_sub_left htsigma.le T).trans hq.1, hq.2⟩ z
    obtain ⟨y, _Z, _hZmin, _hZend, hval, hmin⟩ :=
      exists_redMin_vec (I := I) S hS K T hg t ht0 hregT hRmT x
    let eps : Real :=
      (f t - (Module.finrank Real E : Real) / 2) / (2 * t)
    have heps : 0 < eps := by
      exact div_pos (sub_pos.mpr hbad) (mul_pos (by norm_num) ht0)
    obtain ⟨U, J, Phi, d, hUopen, hyU, hJopen, htJ, hJsub,
        hsupport, htouch, hPhiSmooth, hderiv, hbar⟩ :=
      exists_redWeak_sup (I := I) S hS K T sigma t hg ht0 htsigma
        hreg hRm x y eps heps
    have hPhiMin : IsLocalMin (fun z : M ↦ Phi z t) y := by
      filter_upwards [hUopen.mem_nhds hyU] with z hz
      calc
        Phi y t = redLength S T x y t := htouch
        _ ≤ redLength S T x z t := hmin z
        _ ≤ Phi z t := hsupport z hz t htJ
    have hPhiMD :
        MDifferentiableAt I 𝓘(Real, Real) (fun z : M ↦ Phi z t) y :=
      ((hPhiSmooth y hyU).contMDiffAt
        (hUopen.mem_nhds hyU)).mdifferentiableAt (by simp)
    have hPhiMDnear : ∀ᶠ z in nhds y,
        MDifferentiableAt I 𝓘(Real, Real) (fun w : M ↦ Phi w t) z := by
      filter_upwards [hUopen.mem_nhds hyU] with z hz
      exact ((hPhiSmooth z hz).contMDiffAt
        (hUopen.mem_nhds hz)).mdifferentiableAt (by simp)
    have hgrad := gradientFun_mdiffOn (E := E) (I := I) (M := M)
      (S.base.metric (T - t)) hUopen hPhiSmooth hyU
    have hmc : IsMetricCompatible (I := I)
        (LeviCivita (I := I) (S.base.metric (T - t)))
        (S.base.metric (T - t)) := by
      simpa only [LeviCivita] using
        (leviCivitaConnectionOfMetric_isMetricCompatible
          (I := I) (S.base.metric (T - t)))
    have hlap : 0 ≤ laplacian (I := I)
        (LeviCivita (I := I) (S.base.metric (T - t)))
        (S.base.metric (T - t)) (fun z : M ↦ Phi z t) y :=
      laplacian_nonneg_at_spatial_min_of_metricCompatible
        (I := I) (LeviCivita (I := I) (S.base.metric (T - t)))
        (S.base.metric (T - t)) hmc hPhiMin hPhiMD hPhiMDnear hgrad
    have hbar' : d + laplacian (I := I)
          (LeviCivita (I := I) (S.base.metric (T - t)))
          (S.base.metric (T - t)) (fun z : M ↦ Phi z t) y ≤
        ((Module.finrank Real E : Real) / 2 - f t) / t + eps := by
      simpa only [f, hval] using hbar
    have hrhs : ((Module.finrank Real E : Real) / 2 - f t) / t + eps =
        -eps := by
      dsimp only [eps]
      field_simp [ht0.ne']
      ring
    have hdneg : d < 0 := by
      rw [hrhs] at hbar'
      linarith
    have hupperNhds : f ≤ᶠ[nhds t] Phi y := by
      filter_upwards [hJopen.mem_nhds htJ] with rho hrho
      have hrange := hJsub hrho
      have hregRho : Icc (T - rho) T ⊆ D.regular := by
        intro q hq
        exact hreg ⟨(sub_le_sub_left hrange.2.le T).trans hq.1, hq.2⟩
      have hRmRho : ∀ q ∈ Icc (T - rho) T, ∀ z : M,
          normSq0S (I := I) (S.base.metric q) z 4 (S.base.rm04 q z) ≤ K := by
        intro q hq z
        exact hRm q ⟨(sub_le_sub_left hrange.2.le T).trans hq.1, hq.2⟩ z
      obtain ⟨w, _W, _hWmin, _hWend, hvalRho, hminRho⟩ :=
        exists_redMin_vec (I := I) S hS K T hg rho hrange.1
          hregRho hRmRho x
      change redMinVal S T x rho ≤ Phi y rho
      calc
        redMinVal S T x rho = redLength S T x w rho := hvalRho
        _ ≤ redLength S T x y rho := hminRho y
        _ ≤ Phi y rho := hsupport y hyU rho hrho
    have hright : f ≤ᶠ[nhdsWithin t (Ioi t)] Phi y :=
      hupperNhds.filter_mono nhdsWithin_le_nhds
    have htouchF : Phi y t = f t := by
      simpa only [f, hval] using htouch
    exact ⟨Phi y, d, htouchF, hright, hderiv, hdneg⟩
  have hfinal := hfence tau ⟨ha.2.le, le_rfl⟩
  have hregTau : Icc (T - tau) T ⊆ D.regular := by
    intro q hq
    exact hreg ⟨(sub_le_sub_left htausigma.le T).trans hq.1, hq.2⟩
  have hRmTau : ∀ q ∈ Icc (T - tau) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric q) z 4 (S.base.rm04 q z) ≤ K := by
    intro q hq z
    exact hRm q ⟨(sub_le_sub_left htausigma.le T).trans hq.1, hq.2⟩ z
  obtain ⟨y, hy⟩ :=
    exists_redMin_rm (I := I) S hS K T hg tau htau hregTau hRmTau x
  refine ⟨y, ?_⟩
  rw [← redMinVal_eq S T x y tau hy]
  simpa only [f] using hfinal

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/ReducedLength/Minimum/DimensionBound.lean ======
