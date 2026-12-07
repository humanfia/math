-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/Noncollapsing/TerminalTime.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/AncientPointedFlowLimitNoncollapsing.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/AncientPointedFlowLimitTerminalNoncollapsing.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.VolumeDistortion
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Parabolic
import Submission.DG.Geometry.Comparison.LocalDistanceComparison
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.AncientLimitCanonicalWitness
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ParabolicNoncollapseLimit
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.AncientPointedFlowLimitCurvature

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/Noncollapsing/TerminalTime.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
variable {D : RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem FlowMetricBall.isKappaNoncollapsed_of_forall_time_lt
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn (I := I) S)
    (hreg : interior D.carrier ⊆ D.regular) {κ ρ : ℝ} {T : D.FlowTime}
    (hlt : ∀ (t : D.FlowTime) (B : FlowMetricBall S t), (t : ℝ) < T → B.radius ≤ ρ →
      B.IsParabolicallyRmControlled → B.IsKappaNoncollapsed κ)
    (B : FlowMetricBall S T) (hρ : B.radius ≤ ρ) (hB : B.IsParabolicallyRmControlled) :
    B.IsKappaNoncollapsed κ := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  set t₀ : ℝ := (T : ℝ)
  set r : ℝ := B.radius
  set x : M := B.center
  set n : ℕ := Module.finrank ℝ E
  have hr : 0 < r := B.radius_pos
  obtain ⟨hwin, hcurv⟩ := hB
  have hslabreg : Ioo (t₀ - r ^ 2) t₀ ⊆ D.regular := fun u hu =>
    hreg (interior_mono hwin (by rw [interior_Icc]; exact hu))
  set V : Set M := riemannianBallOf (S.base.metric t₀) x r
  have hVmeas : MeasurableSet V :=
    (isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist (S.base.metric t₀) x)
      continuous_const).measurableSet
  have htI : t₀ ∈ Icc (t₀ - r ^ 2) t₀ := ⟨by nlinarith, le_rfl⟩
  have hkey : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      0 < κ ∧ ENNReal.ofReal (κ * (Real.exp (-((n : ℝ) ^ 2 / r ^ 2 * (r ^ 2 * δ ^ 2))) *
        (r * (1 - δ))) ^ n * Real.exp (-((n : ℝ) ^ 3 / r ^ 2 * (r ^ 2 * δ ^ 2)))) ≤
        B.volume := by
    intro δ hδ hδ2
    set s : ℝ := t₀ - r ^ 2 * δ ^ 2 with hsdef
    have hrδ : 0 < r ^ 2 * δ ^ 2 := by positivity
    have hδ1 : δ ^ 2 ≤ 1 := by nlinarith
    have hsI : s ∈ Icc (t₀ - r ^ 2) t₀ :=
      ⟨by nlinarith [mul_le_of_le_one_right (sq_nonneg r) hδ1], by linarith⟩
    have hsT : s < t₀ := by linarith
    have habs1 : |t₀ - s| = r ^ 2 * δ ^ 2 := by
      rw [hsdef, sub_sub_cancel, abs_of_pos hrδ]
    have habs2 : |s - t₀| = r ^ 2 * δ ^ 2 := by rw [abs_sub_comm]; exact habs1
    set a : ℝ := (n : ℝ) ^ 2 / r ^ 2 * (r ^ 2 * δ ^ 2)
    set b : ℝ := (n : ℝ) ^ 3 / r ^ 2 * (r ^ 2 * δ ^ 2)
    set c : ℝ := Real.exp (-a) with hcdef
    set R : ℝ := r * (1 - δ)
    set r' : ℝ := c * R
    have ha : 0 ≤ a := by positivity
    have hc : 0 < c := Real.exp_pos _
    have hc1 : c ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hR : 0 < R := mul_pos hr (by linarith)
    have hRr : R < r := by nlinarith
    have hr' : 0 < r' := mul_pos hc hR
    have hr'R : r' ≤ R := by nlinarith [mul_le_mul_of_nonneg_right hc1 hR.le]
    have hsub : riemannianBallOf (S.base.metric s) x r' ⊆ V := by
      intro y hy
      have hbound : ∀ z : M, riemannianEDistOf (S.base.metric t₀) x z ≤ ENNReal.ofReal R →
          ∀ v : TangentSpace I z,
            c ^ 2 * (S.base.metric t₀).inner z v v ≤ (S.base.metric s).inner z v v := by
        intro z hz v
        have hzV : z ∈ V := lt_of_le_of_lt hz ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hRr)
        have hcmp := inner_le_exp_mul_inner_of_rmNormSq_le hS hr hwin hslabreg
          (fun u hu => hcurv u hu z hzV) htI hsI v
        rw [habs1] at hcmp
        have hc2 : c ^ 2 * Real.exp (2 * a) = 1 := by
          rw [hcdef, sq, ← Real.exp_add, ← Real.exp_add]
          ring_nf
          exact Real.exp_zero
        calc
          c ^ 2 * (S.base.metric t₀).inner z v v ≤
              c ^ 2 * (Real.exp (2 * a) * (S.base.metric s).inner z v v) :=
            mul_le_mul_of_nonneg_left hcmp (by positivity)
          _ = (S.base.metric s).inner z v v := by rw [← mul_assoc, hc2, one_mul]
      have hdist := Geometry.Riemannian.riemannianEDistOf_le_of_metric_lower_on_ball
        (S.base.metric t₀) (S.base.metric s) x y hc hbound hy
      have hlt' : (riemannianEDistOf (S.base.metric s) x y).toReal < c * R :=
        ENNReal.toReal_lt_of_lt_ofReal hy
      have hdiv : (riemannianEDistOf (S.base.metric s) x y).toReal / c < r := by
        rw [div_lt_iff₀ hc]
        nlinarith
      exact lt_of_le_of_lt hdist ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hdiv)
    let s' : D.FlowTime := ⟨s, hwin hsI⟩
    let B' : FlowMetricBall S s' := ⟨x, r', hr'⟩
    have hwin' : Icc (s - r' ^ 2) s ⊆ Icc (t₀ - r ^ 2) t₀ := by
      intro u hu
      refine ⟨?_, hu.2.trans hsI.2⟩
      have h1 : r' ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr'.le hr'R 2
      have h2 : 0 ≤ r ^ 2 * (δ * (1 - δ)) :=
        mul_nonneg (sq_nonneg r) (mul_nonneg hδ.le (by linarith))
      nlinarith [hu.1]
    have hB' : B'.IsParabolicallyRmControlled := by
      refine ⟨hwin'.trans hwin, fun u hu y hy => ?_⟩
      have h1 := hcurv u (hwin' hu) y (hsub hy)
      have hr4 : r' ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ hr'.le (hr'R.trans hRr.le) 4
      change r' ^ 4 * FlowMetricBall.rmNormSq S u y ≤ 1
      rcases le_or_gt (FlowMetricBall.rmNormSq S u y) 0 with h | h
      · nlinarith [pow_pos hr' 4]
      · nlinarith [mul_le_mul_of_nonneg_right hr4 h.le]
    obtain ⟨hκ, hvol⟩ := hlt s' B' hsT ((hr'R.trans hRr.le).trans hρ) hB'
    have hvolcmp := riemannianVolumeMeasure_le_exp_mul_of_rmNormSq_le hS hr hwin hslabreg hVmeas
      (fun u hu y hy => hcurv u hu y hy) (subset_refl V) hsI htI
    rw [habs2] at hvolcmp
    have hmono : B'.volume ≤ riemannianVolumeMeasure I M (S.base.metric s) V :=
      measure_mono hsub
    have hchain : ENNReal.ofReal κ * ENNReal.ofReal r' ^ n ≤
        ENNReal.ofReal (Real.exp b) * B.volume :=
      hvol.trans (hmono.trans hvolcmp)
    refine ⟨hκ, ?_⟩
    calc
      ENNReal.ofReal (κ * r' ^ n * Real.exp (-b)) =
          ENNReal.ofReal (Real.exp (-b)) * (ENNReal.ofReal κ * ENNReal.ofReal r' ^ n) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hκ.le,
          ENNReal.ofReal_pow hr'.le, mul_comm]
      _ ≤ ENNReal.ofReal (Real.exp (-b)) * (ENNReal.ofReal (Real.exp b) * B.volume) :=
        mul_le_mul' le_rfl hchain
      _ = B.volume := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  let f : ℝ → ℝ := fun δ => κ * (Real.exp (-((n : ℝ) ^ 2 / r ^ 2 * (r ^ 2 * δ ^ 2))) *
    (r * (1 - δ))) ^ n * Real.exp (-((n : ℝ) ^ 3 / r ^ 2 * (r ^ 2 * δ ^ 2)))
  have hf : Continuous f := by fun_prop
  have hf0 : f 0 = κ * r ^ n := by simp [f]
  have hδ : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1) / 2) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (2 : ℝ)
  have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (f (1 / ((k : ℝ) + 1) / 2))) atTop
      (𝓝 (ENNReal.ofReal (κ * r ^ n))) := by
    have h := (hf.tendsto 0).comp hδ
    rw [hf0] at h
    exact (ENNReal.continuous_ofReal.tendsto _).comp h
  have hδpos : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) / 2 := fun k => by positivity
  have hδle : ∀ k : ℕ, 1 / ((k : ℝ) + 1) / 2 ≤ 1 / 2 := fun k => by
    have h : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [k.cast_nonneg (α := ℝ)]
    linarith
  have hκ : 0 < κ := (hkey (1 / 2) (by norm_num) le_rfl).1
  refine ⟨hκ, ?_⟩
  have hle := le_of_tendsto' hlim (fun k => (hkey _ (hδpos k) (hδle k)).2)
  rwa [ENNReal.ofReal_mul hκ.le, ENNReal.ofReal_pow hr.le] at hle

theorem parabolicallyKappaNoncollapsedBelowScale_of_forall_time_lt
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn (I := I) S)
    (hreg : interior D.carrier ⊆ D.regular) {κ ρ T : ℝ} (hρ : 0 < ρ)
    (hT : D.carrier ⊆ Iic T)
    (hlt : ∀ (t : D.FlowTime) (B : FlowMetricBall S t), (t : ℝ) < T → B.radius ≤ ρ →
      B.IsParabolicallyRmControlled → B.IsKappaNoncollapsed κ) :
    ParabolicallyKappaNoncollapsedBelowScale S κ ρ := by
  refine ⟨hρ, fun t B hr hB => ?_⟩
  rcases (show (t : ℝ) ≤ T from hT t.2).lt_or_eq with ht | ht
  · exact hlt t B ht hr hB
  · exact B.isKappaNoncollapsed_of_forall_time_lt hS hreg
      (fun t' B' ht' => hlt t' B' (ht ▸ ht')) hr hB

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/Noncollapsing/TerminalTime.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/AncientPointedFlowLimitNoncollapsing.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open private opensInclusion opensInclusion_symm_apply mfderiv_restrict_open_apply from
  Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.AncientLimitCanonicalWitness

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

private local instance {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [SigmaCompactSpace M] (U : Opens M) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I3 U.isOpen)

private theorem le_sq_mul_of_one_sub_mul_le {a b eps : ℝ} (h0 : 0 ≤ a) (heps : eps ≤ 1 / 10)
    (he : (1 - eps) * a ≤ b) : a ≤ (10 / 9) ^ 2 * b := by
  nlinarith

private theorem rmNormSq_le_of_mul_pow_four_le {r a : ℝ} (hr : 0 < r) (h : r ^ 4 * a ≤ 1) :
    a ≤ (1 / r ^ 2) ^ 2 := by
  have hr4 : 0 < r ^ 4 := by positivity
  have hval : (1 / r ^ 2) ^ 2 = 1 / r ^ 4 := by ring
  rw [hval, le_div_iff₀ hr4]
  linarith

private theorem pow_four_mul_le_one_of_le_324 {r a : ℝ} (hr : 0 < r)
    (h : a ≤ 324 * (1 / r ^ 2) ^ 2) : (r / 5) ^ 4 * a ≤ 1 := by
  have hval : (r / 5) ^ 4 * (324 * (1 / r ^ 2) ^ 2) = 324 / 625 := by
    field_simp
    ring
  have hmul := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (r / 5) ^ 4)
  linarith

section Transfer

variable {N M : Type u} [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold I3 ∞ N]
  [T2Space N] [SigmaCompactSpace N] [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem MetricComparisonOn.volume_ball_ge_of_image_parabolic_volume_bound
    {G : ℝ → SmoothRiemannianMetric I3 N} {g : ℝ → SmoothRiemannianMetric I3 M}
    {E : PartialDiffeomorph I3 I3 N M ∞} {t r eps κ : ℝ} {p : N}
    (C : MetricComparisonOn G g E (riemannianClosedBallOf (G t) p r) (Icc (t - r ^ 2) t) 2 eps)
    (hr : 0 < r) (hcomplete : RiemannianMetricComplete (G t))
    (hsrc : riemannianClosedBallOf (G t) p r ⊆ E.source)
    (heps : 0 < eps) (heps10 : eps ≤ 1 / 10) (hepsK : 40 * eps ≤ 1 / r ^ 2) (hκ : 0 ≤ κ)
    (hcurvG : ∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ riemannianBallOf (G t) p r,
      r ^ 4 * normSq0S (G s) y 4 (metricRm04At (G s) y) ≤ 1)
    (htest : IsCompact (riemannianClosedBallOf (g t) (E p) (r / 5)) →
      (∀ s ∈ Icc (t - (r / 5) ^ 2) t, ∀ w ∈ riemannianBallOf (g t) (E p) (r / 5),
        (r / 5) ^ 4 * curvDerivNormSq 0 (g s) w ≤ 1) →
      ENNReal.ofReal (κ * (r / 5) ^ 3) ≤
        riemannianVolumeMeasure I3 M (g t) (riemannianBallOf (g t) (E p) (r / 5))) :
    ENNReal.ofReal (κ / 250) * ENNReal.ofReal r ^ 3 ≤
      riemannianVolumeMeasure I3 N (G t) (riemannianBallOf (G t) p r) := by
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hcpt : ∀ ρ : ℝ, IsCompact (riemannianClosedBallOf (G t) p ρ) :=
    fun ρ => hcomplete.closedEBall_isCompact p ρ
  have httimes : t ∈ Icc (t - r ^ 2) t := ⟨by nlinarith only [hr], le_rfl⟩
  have hsmall : riemannianClosedBallOf (G t) p (r / 4) ⊆ riemannianClosedBallOf (G t) p r :=
    riemannianClosedBallOf_mono _ _ (by linarith)
  have hsmallB : riemannianClosedBallOf (G t) p (r / 4) ⊆ riemannianBallOf (G t) p r := by
    intro y hy
    exact lt_of_le_of_lt hy ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith))
  have hcap : riemannianBallOf (g t) (E p) (9 * r / 40) ⊆
      (E : N → M) '' riemannianClosedBallOf (G t) p (r / 4) := by
    have hlower : ∀ y ∈ riemannianClosedBallOf (G t) p (r / 4), ∀ v : TangentSpace I3 y,
        (G t).inner y v v ≤ (10 / 9) ^ 2 * (g t).inner (E y)
          (mfderiv I3 I3 (E : N → M) y v) (mfderiv I3 I3 (E : N → M) y v) := by
      intro y hy v
      have hy' := hsmall hy
      have he := (C.equivalence t httimes y hy' v).1
      rw [C.pullback_eq t y hy' (fun _ => v)] at he
      exact le_sq_mul_of_one_sub_mul_le (inner_self_nonneg (G t) y v) heps10 he
    have hcap := ball_subset_image_of_metric_lower_crossModel (G t) (g t) E p
      (R := r / 4) (L := 10 / 9) (by positivity) (by norm_num) (hcpt _) (hsmall.trans hsrc)
      hlower
    have hrad : r / 4 / (10 / 9) = 9 * r / 40 := by ring
    rwa [hrad] at hcap
  have hball5 : riemannianBallOf (g t) (E p) (r / 5) ⊆
      riemannianBallOf (g t) (E p) (9 * r / 40) :=
    riemannianBallOf_mono _ _ (by linarith)
  have hcpt5 : IsCompact (riemannianClosedBallOf (g t) (E p) (r / 5)) := by
    refine IsCompact.of_isClosed_subset ((hcpt (r / 4)).image_of_continuousOn
      (E.contMDiffOn_toFun.continuousOn.mono (hsmall.trans hsrc)))
      (Geometry.Metric.isClosed_riemannianClosedBallOf (g t) (E p) (r / 5)) ?_
    intro y hy
    refine hcap ?_
    exact lt_of_le_of_lt hy ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
  have hsub : Icc (t - (r / 5) ^ 2) t ⊆ Icc (t - r ^ 2) t := by
    intro s hs
    exact ⟨by nlinarith only [hs.1, hr], hs.2⟩
  have hcurv : ∀ s ∈ Icc (t - (r / 5) ^ 2) t, ∀ w ∈ riemannianBallOf (g t) (E p) (r / 5),
      (r / 5) ^ 4 * curvDerivNormSq 0 (g s) w ≤ 1 := by
    intro s hs w hw
    obtain ⟨y, hy, rfl⟩ := hcap (hball5 hw)
    have hyr := hsmall hy
    have hrm := rmNormSq_le_of_mul_pow_four_le hr (hcurvG s (hsub hs) y (hsmallB hy))
    have htr := C.rmNormSq_image_le_of_rmNormSq_le (G t) hcomplete p hr heps.le
      heps10 hepsK le_rfl (hsub hs) (hsrc hyr) hyr hrm
    exact pow_four_mul_le_one_of_le_324 hr htr
  have hV : IsOpen (riemannianBallOf (G t) p r) :=
    isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist (G t) p) continuous_const
  have hballsub : riemannianBallOf (G t) p r ⊆ riemannianClosedBallOf (G t) p r := fun y hy =>
    show riemannianEDistOf (G t) p y ≤ ENNReal.ofReal r from le_of_lt hy
  have himg := MetricComparisonOn.volume_image_le E C httimes heps.le (by linarith) hV
    hballsub (hballsub.trans hsrc) (hcpt _) hsmallB
  have hsqrt : Real.sqrt ((1 + eps) ^ Module.finrank ℝ ThreeSpace) ≤ 2 := by
    rw [hdim, Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    have h1 : 1 + eps ≤ 11 / 10 := by linarith
    have h2 : (1 + eps) ^ 3 ≤ (11 / 10) ^ 3 := pow_le_pow_left₀ (by linarith) h1 3
    nlinarith only [h2]
  have hchain : ENNReal.ofReal (κ * (r / 5) ^ 3) ≤
      ENNReal.ofReal 2 * riemannianVolumeMeasure I3 N (G t) (riemannianBallOf (G t) p r) := by
    calc ENNReal.ofReal (κ * (r / 5) ^ 3)
        ≤ riemannianVolumeMeasure I3 M (g t) (riemannianBallOf (g t) (E p) (r / 5)) :=
          htest hcpt5 hcurv
      _ ≤ riemannianVolumeMeasure I3 M (g t)
          ((E : N → M) '' riemannianClosedBallOf (G t) p (r / 4)) :=
          MeasureTheory.measure_mono (hball5.trans hcap)
      _ ≤ ENNReal.ofReal (Real.sqrt ((1 + eps) ^ Module.finrank ℝ ThreeSpace)) *
          riemannianVolumeMeasure I3 N (G t) (riemannianClosedBallOf (G t) p (r / 4)) := himg
      _ ≤ ENNReal.ofReal 2 * riemannianVolumeMeasure I3 N (G t)
            (riemannianBallOf (G t) p r) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hsqrt) (MeasureTheory.measure_mono hsmallB)
  have heq : ENNReal.ofReal (κ * (r / 5) ^ 3) =
      ENNReal.ofReal 2 * (ENNReal.ofReal (κ / 250) * ENNReal.ofReal r ^ 3) := by
    rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [heq] at hchain
  exact (ENNReal.mul_le_mul_iff_right (by simp) ENNReal.ofReal_ne_top).mp hchain

end Transfer

theorem isKappaNoncollapsed_of_local_flow_limit
    {X : PointedRiemannianSeq.{u, 0, 0} I3} {P : PointedRiemannianManifold.{u, 0, 0} I3}
    {W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M}
    {h : ∀ k n, ℝ → SmoothRiemannianMetric I3 (W k n)}
    (hsol : ∀ k : ℕ, ∀ᶠ n in atTop, IsSolutionOn ({ base.metric := h k n } :
      SolutionOn (I := I3) (M := W k n)
        (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 (neg_nonpos.mpr (Nat.cast_nonneg _)))))
    {κ : ℝ} (hκ : 0 < κ) {radii : ℕ → ℝ} (hradii : Tendsto radii atTop atTop)
    (hnc : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ σ ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0, ∀ z : W k n,
      ∀ r : ℝ, 0 < r → r ≤ radii n → Icc (σ - r ^ 2) σ ⊆ Icc (-((k + 2 : ℕ) : ℝ)) 0 →
      IsCompact (riemannianClosedBallOf (h k n σ) z r) →
      (∀ s ∈ Icc (σ - r ^ 2) σ, ∀ w ∈ riemannianBallOf (h k n σ) z r,
        r ^ 4 * curvDerivNormSq 0 (h k n s) w ≤ 1) →
      ENNReal.ofReal (κ * r ^ 3) ≤
        riemannianVolumeMeasure I3 (W k n) (h k n σ) (riemannianBallOf (h k n σ) z r))
    {f : ℕ → ℕ} (hf : StrictMono f) (F : PointedRiemannianConvergenceMaps X P f)
    {V : ℕ → Opens P.M} (hVmono : Monotone V) (hVcover : ∀ x : P.M, ∃ k, x ∈ V k)
    {N : ℕ → ℕ} (hVF : ∀ k j, N k ≤ j → (V k : Set P.M) ⊆ F.source j)
    (φ : ∀ k j, N k ≤ j → V k → W k (f j))
    (hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph I3 I3 ∞ (φ k j hj))
    (hφF : ∀ k j (hj : N k ≤ j) (z : V k),
      ((φ k j hj z : W k (f j)) : (X.obj (f j)).M) = F.map j z)
    {G : ℝ → SmoothRiemannianMetric I3 P.M}
    (hG : IsSolutionOn ({ base.metric := G } :
      SolutionOn (I := I3) (M := P.M) ancientTimeInterval))
    (hcomplete : ∀ t ≤ 0, RiemannianMetricComplete (G t))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hconv : ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ s ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
        metricDerivNormSupOn K p
          (localPullMetric (h k (f (ψ i)) s) (φ k (ψ i) hi) (hφ k (ψ i) hi))
          ((G s).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η)
    {time : ancientTimeInterval.FlowTime}
    (B : FlowMetricBall ({ base.metric := G } :
      SolutionOn (I := I3) (M := P.M) ancientTimeInterval) time)
    (hB : B.IsParabolicallyRmControlled) :
    B.IsKappaNoncollapsed (κ / 250) := by
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  set t : ℝ := (time : ℝ)
  set r : ℝ := B.radius
  set p : P.M := B.center
  have hr : 0 < r := B.radius_pos
  have ht0 : t ≤ 0 := time.2
  have hcpt : ∀ ρ : ℝ, IsCompact (riemannianClosedBallOf (G t) p ρ) :=
    fun ρ => (hcomplete t ht0).closedEBall_isCompact p ρ
  obtain ⟨k₁, hk₁⟩ := (hcpt r).elim_directed_cover (fun k => (V k : Set P.M))
    (fun k => (V k).isOpen) (fun x _ => mem_iUnion.2 (hVcover x)) hVmono.directed_le
  obtain ⟨k₂, hk₂⟩ := exists_nat_ge (r ^ 2 - t)
  set k : ℕ := max k₁ k₂
  have hKV : riemannianClosedBallOf (G t) p r ⊆ (V k : Set P.M) :=
    hk₁.trans (hVmono (le_max_left k₁ k₂))
  have hk : r ^ 2 - t ≤ (k : ℝ) :=
    hk₂.trans (Nat.cast_le.mpr (le_max_right k₁ k₂))
  have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hk2 : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
  have hpK : p ∈ riemannianClosedBallOf (G t) p r := by
    change riemannianEDistOf _ _ _ ≤ _
    rw [riemannianEDistOf_self]
    exact bot_le
  have hpV : p ∈ (V k : Set P.M) := hKV hpK
  set eps : ℝ := min (1 / 10) (1 / (40 * r ^ 2))
  have hr2 : 0 < r ^ 2 := by positivity
  have heps : 0 < eps := lt_min (by norm_num) (by positivity)
  have heps10 : eps ≤ 1 / 10 := min_le_left _ _
  have hepsK : 40 * eps ≤ 1 / r ^ 2 := by
    have h1 : eps ≤ 1 / (40 * r ^ 2) := min_le_right _ _
    have h2 : 40 * (1 / (40 * r ^ 2)) = 1 / r ^ 2 := by field_simp
    linarith
  have hfψ : Tendsto (fun i => f (ψ i)) atTop atTop := (hf.comp hψ).tendsto_atTop
  have hev : ∀ᶠ i in atTop, N k ≤ ψ i ∧
      IsSolutionOn ({ base.metric := h k (f (ψ i)) } :
        SolutionOn (I := I3) (M := W k (f (ψ i)))
          (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0
            (neg_nonpos.mpr (Nat.cast_nonneg _)))) ∧
      r / 5 ≤ radii (f (ψ i)) ∧
      ∀ σ ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0, ∀ z : W k (f (ψ i)),
        ∀ r' : ℝ, 0 < r' → r' ≤ radii (f (ψ i)) →
        Icc (σ - r' ^ 2) σ ⊆ Icc (-((k + 2 : ℕ) : ℝ)) 0 →
        IsCompact (riemannianClosedBallOf (h k (f (ψ i)) σ) z r') →
        (∀ s ∈ Icc (σ - r' ^ 2) σ, ∀ w ∈ riemannianBallOf (h k (f (ψ i)) σ) z r',
          r' ^ 4 * curvDerivNormSq 0 (h k (f (ψ i)) s) w ≤ 1) →
        ENNReal.ofReal (κ * r' ^ 3) ≤
          riemannianVolumeMeasure I3 (W k (f (ψ i))) (h k (f (ψ i)) σ)
            (riemannianBallOf (h k (f (ψ i)) σ) z r') :=
    (hψ.tendsto_atTop.eventually (eventually_ge_atTop (N k))).and
      ((hfψ.eventually (hsol k)).and (((hradii.comp hfψ).eventually_ge_atTop (r / 5)).and
        (hfψ.eventually (hnc k))))
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 hev
  set m : ℕ → ℕ := fun i => ψ (i + i₀)
  have hm : ∀ i, i₀ ≤ i + i₀ := fun i => Nat.le_add_left _ _
  have hNk : ∀ i, N k ≤ m i := fun i => (hi₀ _ (hm i)).1
  let E : ∀ i, PartialDiffeomorph I3 I3 P.M (W k (f (m i))) ∞ := fun i =>
    (F.partialDiffeomorph (m i)).trans
      (opensInclusion (W k (f (m i))) (φ k (m i) (hNk i) ⟨p, hpV⟩)).symm
  have hsrcE : ∀ i, (V k : Set P.M) ⊆ (E i).source := by
    intro i z hz
    refine ⟨hVF k (m i) (hNk i) hz, ?_⟩
    have h1 := (φ k (m i) (hNk i) ⟨z, hz⟩).2
    rw [hφF] at h1
    exact h1
  have hEφ : ∀ i (z : V k), (E i) z = φ k (m i) (hNk i) z := by
    intro i z
    have hmem : (F.partialDiffeomorph (m i)) z ∈ W k (f (m i)) := by
      have h1 := (φ k (m i) (hNk i) z).2
      rw [hφF] at h1
      exact h1
    change (opensInclusion (W k (f (m i))) _).symm ((F.partialDiffeomorph (m i)) z) = _
    rw [opensInclusion_symm_apply _ _ hmem]
    exact Subtype.ext (hφF k (m i) (hNk i) z).symm
  let Sw : ∀ i, SolutionOn (I := I3) (M := V k)
      (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 (neg_nonpos.mpr (Nat.cast_nonneg _))) :=
    fun i => ({ base.metric := h k (f (m i)) } : SolutionOn (I := I3) (M := W k (f (m i)))
      (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0
        (neg_nonpos.mpr (Nat.cast_nonneg _)))).localPullback
      (φ k (m i) (hNk i)) (hφ k (m i) (hNk i))
  have hSw : ∀ i, IsSolutionOn (Sw i) := fun i =>
    (hi₀ _ (hm i)).2.1.localPullback _ _
  let Glim : SolutionOn (I := I3) (M := P.M)
      (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 (neg_nonpos.mpr (Nat.cast_nonneg _))) :=
    ({ base.metric := G } : SolutionOn (I := I3) (M := P.M) ancientTimeInterval).timeRestrict _
  have hGlim : IsSolutionOn Glim :=
    isSolutionOn_timeRestrict hG (fun s hs => (show s ≤ 0 from hs.2))
      (fun s hs => (show s < 0 from hs.2))
  have hpair : ∀ i s, ∀ x : V k, ∀ v w : TangentSpace I3 x,
      ((Sw i).base.metric s).inner x v w =
        (h k (f (m i)) s).inner (E i x) (mfderiv I3 I3 (E i) (x : P.M) v)
          (mfderiv I3 I3 (E i) (x : P.M) w) := by
    intro i s x v w
    have hfun : φ k (m i) (hNk i) = fun z : V k => E i z := funext fun z => (hEφ i z).symm
    change (localPullMetric (h k (f (m i)) s) (φ k (m i) (hNk i)) (hφ k (m i) (hNk i))).inner
      x v w = _
    rw [localPullMetric_inner, hfun, mfderiv_restrict_open_apply _ _ (hsrcE i),
      mfderiv_restrict_open_apply _ _ (hsrcE i)]
  have hconvW : ∀ K : Set (V k), IsCompact K → ∀ q : ℕ, ∀ e : ℝ, 0 < e →
      ∃ N' : ℕ, ∀ i ≥ N', ∀ s ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
        metricDerivNormSupOn K q ((Sw i).base.metric s)
          ((Glim.base.metric s).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < e := by
    intro K hK q e he
    obtain ⟨j₀, hj⟩ := hconv k K hK q e he
    refine ⟨j₀, fun i hi s hs => ?_⟩
    obtain ⟨_, hb⟩ := hj (i + i₀) (by omega)
    exact hb s hs
  have hJ : Icc (t - r ^ 2) t ⊆ Icc (-((k + 1 : ℕ) : ℝ)) 0 := by
    intro s hs
    refine ⟨?_, hs.2.trans ht0⟩
    rw [hk1]
    linarith [hs.1]
  have hcmp := eventually_metricComparisonOn_of_local_flow_convergence (V k) Sw hSw Glim hGlim
    (a := -((k + 2 : ℕ) : ℝ)) (c := -((k + 1 : ℕ) : ℝ)) (b := 0)
    (by rw [hk1, hk2]; linarith) (by rw [hk1]; linarith) rfl (fun _ hx => hx)
    (P.metric.restrictOpen (V k)) hconvW (fun i => h k (f (m i)))
    (fun i => (E i : P.M → W k (f (m i)))) hpair
    (uniqueDiffOn_Icc (show t - r ^ 2 < t by linarith)) hJ (hcpt r) hKV 2 heps
  obtain ⟨i, ⟨C⟩⟩ := hcmp.exists
  have hti := hi₀ _ (hm i)
  have htk : t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0 := ⟨by rw [hk1]; linarith, ht0⟩
  have hwin5 : Icc (t - (r / 5) ^ 2) t ⊆ Icc (-((k + 2 : ℕ) : ℝ)) 0 := by
    intro s hs
    refine ⟨?_, hs.2.trans ht0⟩
    nlinarith only [hs.1, hr, hk, hk2]
  have hcurvG : ∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ riemannianBallOf (G t) p r,
      r ^ 4 * normSq0S (G s) y 4 (metricRm04At (G s) y) ≤ 1 := by
    intro s hs y hy
    simpa only [FlowMetricBall.rmNormSq, SolutionFamily.rm04, metricRm04_apply] using
      hB.2 s hs y hy
  refine ⟨by positivity, ?_⟩
  rw [hdim]
  exact C.volume_ball_ge_of_image_parabolic_volume_bound hr (hcomplete t ht0)
    (hKV.trans (hsrcE i)) heps heps10 hepsK hκ.le hcurvG
    (hti.2.2.2 t htk (E i p) (r / 5) (by positivity) hti.2.2.1 hwin5)

theorem parabolicallyKappaNoncollapsedBelowScale_of_local_flow_limit
    {X : PointedRiemannianSeq.{u, 0, 0} I3} {P : PointedRiemannianManifold.{u, 0, 0} I3}
    {W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M}
    {h : ∀ k n, ℝ → SmoothRiemannianMetric I3 (W k n)}
    (hsol : ∀ k : ℕ, ∀ᶠ n in atTop, IsSolutionOn ({ base.metric := h k n } :
      SolutionOn (I := I3) (M := W k n)
        (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 (neg_nonpos.mpr (Nat.cast_nonneg _)))))
    {κ : ℝ} (hκ : 0 < κ) {radii : ℕ → ℝ} (hradii : Tendsto radii atTop atTop)
    (hnc : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ σ ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0, ∀ z : W k n,
      ∀ r : ℝ, 0 < r → r ≤ radii n → Icc (σ - r ^ 2) σ ⊆ Icc (-((k + 2 : ℕ) : ℝ)) 0 →
      IsCompact (riemannianClosedBallOf (h k n σ) z r) →
      (∀ s ∈ Icc (σ - r ^ 2) σ, ∀ w ∈ riemannianBallOf (h k n σ) z r,
        r ^ 4 * curvDerivNormSq 0 (h k n s) w ≤ 1) →
      ENNReal.ofReal (κ * r ^ 3) ≤
        riemannianVolumeMeasure I3 (W k n) (h k n σ) (riemannianBallOf (h k n σ) z r))
    {f : ℕ → ℕ} (hf : StrictMono f) (F : PointedRiemannianConvergenceMaps X P f)
    {V : ℕ → Opens P.M} (hVmono : Monotone V) (hVcover : ∀ x : P.M, ∃ k, x ∈ V k)
    {N : ℕ → ℕ} (hVF : ∀ k j, N k ≤ j → (V k : Set P.M) ⊆ F.source j)
    (φ : ∀ k j, N k ≤ j → V k → W k (f j))
    (hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph I3 I3 ∞ (φ k j hj))
    (hφF : ∀ k j (hj : N k ≤ j) (z : V k),
      ((φ k j hj z : W k (f j)) : (X.obj (f j)).M) = F.map j z)
    {G : ℝ → SmoothRiemannianMetric I3 P.M}
    (hG : IsSolutionOn ({ base.metric := G } :
      SolutionOn (I := I3) (M := P.M) ancientTimeInterval))
    (hcomplete : ∀ t ≤ 0, RiemannianMetricComplete (G t))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hconv : ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ s ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
        metricDerivNormSupOn K p
          (localPullMetric (h k (f (ψ i)) s) (φ k (ψ i) hi) (hφ k (ψ i) hi))
          ((G s).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ParabolicallyKappaNoncollapsedBelowScale ({ base.metric := G } :
      SolutionOn (I := I3) (M := P.M) ancientTimeInterval) (κ / 250) ρ :=
  ⟨hρ, fun _ B _ hB => isKappaNoncollapsed_of_local_flow_limit hsol hκ hradii hnc hf F hVmono
    hVcover hVF φ hφ hφF hG hcomplete hψ hconv B hB⟩

theorem parabolicallyKappaNoncollapsedBelowScale_of_local_pinching_flow_limit
    {X : PointedRiemannianSeq.{u, 0, 0} I3} {P : PointedRiemannianManifold.{u, 0, 0} I3}
    {W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M}
    {h : ∀ k n, ℝ → SmoothRiemannianMetric I3 (W k n)}
    (hsol : ∀ k : ℕ, ∀ᶠ n in atTop, IsSolutionOn ({ base.metric := h k n } :
      SolutionOn (I := I3) (M := W k n)
        (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 (neg_nonpos.mpr (Nat.cast_nonneg _)))))
    {κ : ℝ} (hκ : 0 < κ) {R : ℕ → ℝ} (hRlim : Tendsto R atTop atTop) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hnc : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ σ ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0, ∀ z : W k n,
      ∀ r : ℝ, 0 < r → r ≤ ρ₀ * Real.sqrt (R n) →
      Icc (σ - r ^ 2) σ ⊆ Icc (-((k + 2 : ℕ) : ℝ)) 0 →
      IsCompact (riemannianClosedBallOf (h k n σ) z r) →
      (∀ s ∈ Icc (σ - r ^ 2) σ, ∀ w ∈ riemannianBallOf (h k n σ) z r,
        r ^ 4 * curvDerivNormSq 0 (h k n s) w ≤ 1) →
      ENNReal.ofReal (κ * r ^ 3) ≤
        riemannianVolumeMeasure I3 (W k n) (h k n σ) (riemannianBallOf (h k n σ) z r))
    {f : ℕ → ℕ} (hf : StrictMono f) (F : PointedRiemannianConvergenceMaps X P f)
    (hPc : MetricComplete P) (hconn : ConnectedSpace P.M) {V : ℕ → Opens P.M}
    (hV : ∀ k, (V k : Set P.M) = riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2))
    {N : ℕ → ℕ} (hVF : ∀ k j, N k ≤ j → (V k : Set P.M) ⊆ F.source j)
    (φ : ∀ k j, N k ≤ j → V k → W k (f j))
    (hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph I3 I3 ∞ (φ k j hj))
    (hφF : ∀ k j (hj : N k ≤ j) (z : V k),
      ((φ k j hj z : W k (f j)) : (X.obj (f j)).M) = F.map j z)
    {G : ℝ → SmoothRiemannianMetric I3 P.M} (hG0 : G 0 = P.metric)
    (hG : IsSolutionOn ({ base.metric := G } :
      SolutionOn (I := I3) (M := P.M) ancientTimeInterval))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hconv : ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ s ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
        metricDerivNormSupOn K p
          (localPullMetric (h k (f (ψ i)) s) (φ k (ψ i) hi) (hφ k (ψ i) hi))
          ((G s).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η)
    {Q : ℕ → ℝ} (hQ : Tendsto Q atTop atTop) {Phi : ℝ → ℝ}
    (hPhi : AdmissiblePinchingFunction Phi)
    (hpinch : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0, ∀ x : W k n,
      curvatureOperatorLowerBoundAt (h k n t) x (metricAlgebraicCurvatureTensorAt (h k n t) x)
        (rescalePinchingFunction (Q n) Phi (metricScalarAt (h k n t) x)))
    (ρ : ℝ) (hρ : 0 < ρ) :
    ParabolicallyKappaNoncollapsedBelowScale ({ base.metric := G } :
      SolutionOn (I := I3) (M := P.M) ancientTimeInterval) (κ / 250) ρ := by
  have hmono : Monotone V := by
    intro k l hkl z hz
    change z ∈ (V l : Set P.M)
    have hz' : z ∈ (V k : Set P.M) := hz
    rw [hV] at hz' ⊢
    refine riemannianBallOf_mono _ _ ?_ hz'
    have : ((k + 1 : ℕ) : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hkl 1
    linarith
  have hcover : ∀ x : P.M, ∃ k, x ∈ V k := by
    intro x
    have hne := riemannianEDistOf_ne_top P.metric P.basepoint x
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * (riemannianEDistOf P.metric P.basepoint x).toReal)
    refine ⟨k, ?_⟩
    change x ∈ (V k : Set P.M)
    rw [hV]
    refine (ENNReal.lt_ofReal_iff_toReal_lt hne).mpr ?_
    push_cast
    linarith
  have hcomplete := (ancient_pointed_flow_limit_curvatureOperator_nonnegative_and_complete hf hPc
    hconn hV hG0 hG hψ hconv hQ hPhi hpinch).2
  have hradii : Tendsto (fun n => ρ₀ * Real.sqrt (R n)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp hRlim).const_mul_atTop hρ₀
  exact parabolicallyKappaNoncollapsedBelowScale_of_local_flow_limit hsol hκ hradii hnc hf F hmono
    hcover hVF φ hφ hφF hG hcomplete hψ hconv ρ hρ

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/AncientPointedFlowLimitNoncollapsing.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/AncientPointedFlowLimitTerminalNoncollapsing.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open private opensInclusion opensInclusion_symm_apply mfderiv_restrict_open_apply from
  Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.AncientLimitCanonicalWitness

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

private local instance {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [SigmaCompactSpace M] (U : Opens M) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I3 U.isOpen)

theorem isKappaNoncollapsed_of_local_flow_limit_of_time_lt
    {X : PointedRiemannianSeq.{u, 0, 0} I3} {P : PointedRiemannianManifold.{u, 0, 0} I3}
    {W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M}
    {h : ∀ k n, ℝ → SmoothRiemannianMetric I3 (W k n)}
    (hsol : ∀ k : ℕ, ∀ᶠ n in atTop, IsSolutionOn ({ base.metric := h k n } :
      SolutionOn (I := I3) (M := W k n)
        (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 (neg_nonpos.mpr (Nat.cast_nonneg _)))))
    {κ : ℝ} (hκ : 0 < κ) {radii : ℕ → ℝ} (hradii : Tendsto radii atTop atTop)
    (hnc : ∀ k : ℕ, ∀ σ ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0, σ < 0 → ∀ᶠ n in atTop, ∀ z : W k n,
      ∀ r : ℝ, 0 < r → r ≤ radii n → Icc (σ - r ^ 2) σ ⊆ Icc (-((k + 2 : ℕ) : ℝ)) 0 →
      IsCompact (riemannianClosedBallOf (h k n σ) z r) →
      (∀ s ∈ Icc (σ - r ^ 2) σ, ∀ w ∈ riemannianBallOf (h k n σ) z r,
        r ^ 4 * curvDerivNormSq 0 (h k n s) w ≤ 1) →
      ENNReal.ofReal (κ * r ^ 3) ≤
        riemannianVolumeMeasure I3 (W k n) (h k n σ) (riemannianBallOf (h k n σ) z r))
    {f : ℕ → ℕ} (hf : StrictMono f) (F : PointedRiemannianConvergenceMaps X P f)
    {V : ℕ → Opens P.M} (hVmono : Monotone V) (hVcover : ∀ x : P.M, ∃ k, x ∈ V k)
    {N : ℕ → ℕ} (hVF : ∀ k j, N k ≤ j → (V k : Set P.M) ⊆ F.source j)
    (φ : ∀ k j, N k ≤ j → V k → W k (f j))
    (hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph I3 I3 ∞ (φ k j hj))
    (hφF : ∀ k j (hj : N k ≤ j) (z : V k),
      ((φ k j hj z : W k (f j)) : (X.obj (f j)).M) = F.map j z)
    {G : ℝ → SmoothRiemannianMetric I3 P.M}
    (hG : IsSolutionOn ({ base.metric := G } :
      SolutionOn (I := I3) (M := P.M) ancientTimeInterval))
    (hcomplete : ∀ t ≤ 0, RiemannianMetricComplete (G t))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hconv : ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ s ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
        metricDerivNormSupOn K p
          (localPullMetric (h k (f (ψ i)) s) (φ k (ψ i) hi) (hφ k (ψ i) hi))
          ((G s).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η)
    {time : ancientTimeInterval.FlowTime}
    (B : FlowMetricBall ({ base.metric := G } :
      SolutionOn (I := I3) (M := P.M) ancientTimeInterval) time)
    (hB : B.IsParabolicallyRmControlled) (htime : (time : ℝ) < 0) :
    B.IsKappaNoncollapsed (κ / 250) := by
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  set t : ℝ := (time : ℝ)
  set r : ℝ := B.radius
  set p : P.M := B.center
  have hr : 0 < r := B.radius_pos
  have ht0 : t ≤ 0 := time.2
  have hcpt : ∀ ρ : ℝ, IsCompact (riemannianClosedBallOf (G t) p ρ) :=
    fun ρ => (hcomplete t ht0).closedEBall_isCompact p ρ
  obtain ⟨k₁, hk₁⟩ := (hcpt r).elim_directed_cover (fun k => (V k : Set P.M))
    (fun k => (V k).isOpen) (fun x _ => mem_iUnion.2 (hVcover x)) hVmono.directed_le
  obtain ⟨k₂, hk₂⟩ := exists_nat_ge (r ^ 2 - t)
  set k : ℕ := max k₁ k₂
  have hKV : riemannianClosedBallOf (G t) p r ⊆ (V k : Set P.M) :=
    hk₁.trans (hVmono (le_max_left k₁ k₂))
  have hk : r ^ 2 - t ≤ (k : ℝ) :=
    hk₂.trans (Nat.cast_le.mpr (le_max_right k₁ k₂))
  have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hk2 : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
  have hpK : p ∈ riemannianClosedBallOf (G t) p r := by
    change riemannianEDistOf _ _ _ ≤ _
    rw [riemannianEDistOf_self]
    exact bot_le
  have hpV : p ∈ (V k : Set P.M) := hKV hpK
  set eps : ℝ := min (1 / 10) (1 / (40 * r ^ 2))
  have hr2 : 0 < r ^ 2 := by positivity
  have heps : 0 < eps := lt_min (by norm_num) (by positivity)
  have heps10 : eps ≤ 1 / 10 := min_le_left _ _
  have hepsK : 40 * eps ≤ 1 / r ^ 2 := by
    have h1 : eps ≤ 1 / (40 * r ^ 2) := min_le_right _ _
    have h2 : 40 * (1 / (40 * r ^ 2)) = 1 / r ^ 2 := by field_simp
    linarith
  have htk : t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0 := ⟨by rw [hk1]; linarith, ht0⟩
  have hfψ : Tendsto (fun i => f (ψ i)) atTop atTop := (hf.comp hψ).tendsto_atTop
  have hev : ∀ᶠ i in atTop, N k ≤ ψ i ∧
      IsSolutionOn ({ base.metric := h k (f (ψ i)) } :
        SolutionOn (I := I3) (M := W k (f (ψ i)))
          (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0
            (neg_nonpos.mpr (Nat.cast_nonneg _)))) ∧
      r / 5 ≤ radii (f (ψ i)) ∧
      ∀ z : W k (f (ψ i)),
        ∀ r' : ℝ, 0 < r' → r' ≤ radii (f (ψ i)) →
        Icc (t - r' ^ 2) t ⊆ Icc (-((k + 2 : ℕ) : ℝ)) 0 →
        IsCompact (riemannianClosedBallOf (h k (f (ψ i)) t) z r') →
        (∀ s ∈ Icc (t - r' ^ 2) t, ∀ w ∈ riemannianBallOf (h k (f (ψ i)) t) z r',
          r' ^ 4 * curvDerivNormSq 0 (h k (f (ψ i)) s) w ≤ 1) →
        ENNReal.ofReal (κ * r' ^ 3) ≤
          riemannianVolumeMeasure I3 (W k (f (ψ i))) (h k (f (ψ i)) t)
            (riemannianBallOf (h k (f (ψ i)) t) z r') :=
    (hψ.tendsto_atTop.eventually (eventually_ge_atTop (N k))).and
      ((hfψ.eventually (hsol k)).and (((hradii.comp hfψ).eventually_ge_atTop (r / 5)).and
        (hfψ.eventually (hnc k t htk htime))))
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 hev
  set m : ℕ → ℕ := fun i => ψ (i + i₀)
  have hm : ∀ i, i₀ ≤ i + i₀ := fun i => Nat.le_add_left _ _
  have hNk : ∀ i, N k ≤ m i := fun i => (hi₀ _ (hm i)).1
  let E : ∀ i, PartialDiffeomorph I3 I3 P.M (W k (f (m i))) ∞ := fun i =>
    (F.partialDiffeomorph (m i)).trans
      (opensInclusion (W k (f (m i))) (φ k (m i) (hNk i) ⟨p, hpV⟩)).symm
  have hsrcE : ∀ i, (V k : Set P.M) ⊆ (E i).source := by
    intro i z hz
    refine ⟨hVF k (m i) (hNk i) hz, ?_⟩
    have h1 := (φ k (m i) (hNk i) ⟨z, hz⟩).2
    rw [hφF] at h1
    exact h1
  have hEφ : ∀ i (z : V k), (E i) z = φ k (m i) (hNk i) z := by
    intro i z
    have hmem : (F.partialDiffeomorph (m i)) z ∈ W k (f (m i)) := by
      have h1 := (φ k (m i) (hNk i) z).2
      rw [hφF] at h1
      exact h1
    change (opensInclusion (W k (f (m i))) _).symm ((F.partialDiffeomorph (m i)) z) = _
    rw [opensInclusion_symm_apply _ _ hmem]
    exact Subtype.ext (hφF k (m i) (hNk i) z).symm
  let Sw : ∀ i, SolutionOn (I := I3) (M := V k)
      (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 (neg_nonpos.mpr (Nat.cast_nonneg _))) :=
    fun i => ({ base.metric := h k (f (m i)) } : SolutionOn (I := I3) (M := W k (f (m i)))
      (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0
        (neg_nonpos.mpr (Nat.cast_nonneg _)))).localPullback
      (φ k (m i) (hNk i)) (hφ k (m i) (hNk i))
  have hSw : ∀ i, IsSolutionOn (Sw i) := fun i =>
    (hi₀ _ (hm i)).2.1.localPullback _ _
  let Glim : SolutionOn (I := I3) (M := P.M)
      (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 (neg_nonpos.mpr (Nat.cast_nonneg _))) :=
    ({ base.metric := G } : SolutionOn (I := I3) (M := P.M) ancientTimeInterval).timeRestrict _
  have hGlim : IsSolutionOn Glim :=
    isSolutionOn_timeRestrict hG (fun s hs => (show s ≤ 0 from hs.2))
      (fun s hs => (show s < 0 from hs.2))
  have hpair : ∀ i s, ∀ x : V k, ∀ v w : TangentSpace I3 x,
      ((Sw i).base.metric s).inner x v w =
        (h k (f (m i)) s).inner (E i x) (mfderiv I3 I3 (E i) (x : P.M) v)
          (mfderiv I3 I3 (E i) (x : P.M) w) := by
    intro i s x v w
    have hfun : φ k (m i) (hNk i) = fun z : V k => E i z := funext fun z => (hEφ i z).symm
    change (localPullMetric (h k (f (m i)) s) (φ k (m i) (hNk i)) (hφ k (m i) (hNk i))).inner
      x v w = _
    rw [localPullMetric_inner, hfun, mfderiv_restrict_open_apply _ _ (hsrcE i),
      mfderiv_restrict_open_apply _ _ (hsrcE i)]
  have hconvW : ∀ K : Set (V k), IsCompact K → ∀ q : ℕ, ∀ e : ℝ, 0 < e →
      ∃ N' : ℕ, ∀ i ≥ N', ∀ s ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
        metricDerivNormSupOn K q ((Sw i).base.metric s)
          ((Glim.base.metric s).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < e := by
    intro K hK q e he
    obtain ⟨j₀, hj⟩ := hconv k K hK q e he
    refine ⟨j₀, fun i hi s hs => ?_⟩
    obtain ⟨_, hb⟩ := hj (i + i₀) (by omega)
    exact hb s hs
  have hJ : Icc (t - r ^ 2) t ⊆ Icc (-((k + 1 : ℕ) : ℝ)) 0 := by
    intro s hs
    refine ⟨?_, hs.2.trans ht0⟩
    rw [hk1]
    linarith [hs.1]
  have hcmp := eventually_metricComparisonOn_of_local_flow_convergence (V k) Sw hSw Glim hGlim
    (a := -((k + 2 : ℕ) : ℝ)) (c := -((k + 1 : ℕ) : ℝ)) (b := 0)
    (by rw [hk1, hk2]; linarith) (by rw [hk1]; linarith) rfl (fun _ hx => hx)
    (P.metric.restrictOpen (V k)) hconvW (fun i => h k (f (m i)))
    (fun i => (E i : P.M → W k (f (m i)))) hpair
    (uniqueDiffOn_Icc (show t - r ^ 2 < t by linarith)) hJ (hcpt r) hKV 2 heps
  obtain ⟨i, ⟨C⟩⟩ := hcmp.exists
  have hti := hi₀ _ (hm i)
  have hwin5 : Icc (t - (r / 5) ^ 2) t ⊆ Icc (-((k + 2 : ℕ) : ℝ)) 0 := by
    intro s hs
    refine ⟨?_, hs.2.trans ht0⟩
    nlinarith only [hs.1, hr, hk, hk2]
  have hcurvG : ∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ riemannianBallOf (G t) p r,
      r ^ 4 * normSq0S (G s) y 4 (metricRm04At (G s) y) ≤ 1 := by
    intro s hs y hy
    simpa only [FlowMetricBall.rmNormSq, SolutionFamily.rm04, metricRm04_apply] using
      hB.2 s hs y hy
  refine ⟨by positivity, ?_⟩
  rw [hdim]
  exact C.volume_ball_ge_of_image_parabolic_volume_bound hr (hcomplete t ht0)
    (hKV.trans (hsrcE i)) heps heps10 hepsK hκ.le hcurvG
    (hti.2.2.2 (E i p) (r / 5) (by positivity) hti.2.2.1 hwin5)

theorem parabolicallyKappaNoncollapsedBelowScale_of_local_pinching_flow_limit_of_time_lt
    {X : PointedRiemannianSeq.{u, 0, 0} I3} {P : PointedRiemannianManifold.{u, 0, 0} I3}
    {W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M}
    {h : ∀ k n, ℝ → SmoothRiemannianMetric I3 (W k n)}
    (hsol : ∀ k : ℕ, ∀ᶠ n in atTop, IsSolutionOn ({ base.metric := h k n } :
      SolutionOn (I := I3) (M := W k n)
        (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 (neg_nonpos.mpr (Nat.cast_nonneg _)))))
    {κ : ℝ} (hκ : 0 < κ) {R : ℕ → ℝ} (hRlim : Tendsto R atTop atTop) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hnc : ∀ k : ℕ, ∀ σ ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0, σ < 0 → ∀ᶠ n in atTop, ∀ z : W k n,
      ∀ r : ℝ, 0 < r → r ≤ ρ₀ * Real.sqrt (R n) →
      Icc (σ - r ^ 2) σ ⊆ Icc (-((k + 2 : ℕ) : ℝ)) 0 →
      IsCompact (riemannianClosedBallOf (h k n σ) z r) →
      (∀ s ∈ Icc (σ - r ^ 2) σ, ∀ w ∈ riemannianBallOf (h k n σ) z r,
        r ^ 4 * curvDerivNormSq 0 (h k n s) w ≤ 1) →
      ENNReal.ofReal (κ * r ^ 3) ≤
        riemannianVolumeMeasure I3 (W k n) (h k n σ) (riemannianBallOf (h k n σ) z r))
    {f : ℕ → ℕ} (hf : StrictMono f) (F : PointedRiemannianConvergenceMaps X P f)
    (hPc : MetricComplete P) (hconn : ConnectedSpace P.M) {V : ℕ → Opens P.M}
    (hV : ∀ k, (V k : Set P.M) = riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2))
    {N : ℕ → ℕ} (hVF : ∀ k j, N k ≤ j → (V k : Set P.M) ⊆ F.source j)
    (φ : ∀ k j, N k ≤ j → V k → W k (f j))
    (hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph I3 I3 ∞ (φ k j hj))
    (hφF : ∀ k j (hj : N k ≤ j) (z : V k),
      ((φ k j hj z : W k (f j)) : (X.obj (f j)).M) = F.map j z)
    {G : ℝ → SmoothRiemannianMetric I3 P.M} (hG0 : G 0 = P.metric)
    (hG : IsSolutionOn ({ base.metric := G } :
      SolutionOn (I := I3) (M := P.M) ancientTimeInterval))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hconv : ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ s ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
        metricDerivNormSupOn K p
          (localPullMetric (h k (f (ψ i)) s) (φ k (ψ i) hi) (hφ k (ψ i) hi))
          ((G s).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η)
    {Q : ℕ → ℝ} (hQ : Tendsto Q atTop atTop) {Phi : ℝ → ℝ}
    (hPhi : AdmissiblePinchingFunction Phi)
    (hpinch : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0, ∀ x : W k n,
      curvatureOperatorLowerBoundAt (h k n t) x (metricAlgebraicCurvatureTensorAt (h k n t) x)
        (rescalePinchingFunction (Q n) Phi (metricScalarAt (h k n t) x)))
    (ρ : ℝ) (hρ : 0 < ρ) :
    ParabolicallyKappaNoncollapsedBelowScale ({ base.metric := G } :
      SolutionOn (I := I3) (M := P.M) ancientTimeInterval) (κ / 250) ρ := by
  have hmono : Monotone V := by
    intro k l hkl z hz
    change z ∈ (V l : Set P.M)
    have hz' : z ∈ (V k : Set P.M) := hz
    rw [hV] at hz' ⊢
    refine riemannianBallOf_mono _ _ ?_ hz'
    have : ((k + 1 : ℕ) : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hkl 1
    linarith
  have hcover : ∀ x : P.M, ∃ k, x ∈ V k := by
    intro x
    have hne := riemannianEDistOf_ne_top P.metric P.basepoint x
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * (riemannianEDistOf P.metric P.basepoint x).toReal)
    refine ⟨k, ?_⟩
    change x ∈ (V k : Set P.M)
    rw [hV]
    refine (ENNReal.lt_ofReal_iff_toReal_lt hne).mpr ?_
    push_cast
    linarith
  have hcomplete := (ancient_pointed_flow_limit_curvatureOperator_nonnegative_and_complete hf hPc
    hconn hV hG0 hG hψ hconv hQ hPhi hpinch).2
  have hradii : Tendsto (fun n => ρ₀ * Real.sqrt (R n)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp hRlim).const_mul_atTop hρ₀
  refine parabolicallyKappaNoncollapsedBelowScale_of_forall_time_lt hG ?_ hρ (fun _ hs => hs)
    fun time B htime _ hB => isKappaNoncollapsed_of_local_flow_limit_of_time_lt hsol hκ hradii
      hnc hf F hmono hcover hVF φ hφ hφF hG hcomplete hψ hconv B hB htime
  change interior (Iic (0 : ℝ)) ⊆ Iio 0
  rw [interior_Iic]

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/AncientPointedFlowLimitTerminalNoncollapsing.lean ======
