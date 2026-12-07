-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/Measure/Estimates/GaussianTail.lean, DifferentialGeometry/Analysis/Integration/Measure/Riemannian/GaussianTail.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Submission.DG.Analysis.Estimates.GaussianSeries
import Submission.DG.Bundle.FiberBundleHausdorff
import Submission.DG.Geometry.Comparison.HopfRinow.Proper
import Submission.DG.Geometry.Comparison.Volume.Bishop.CompactBall

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/Measure/Estimates/GaussianTail.lean ======
section


section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.Measure

def gaussianShell (d : ℕ) (decay : ℝ) (k : ℕ) : ℝ :=
  (((k + 1 : ℕ) : ℝ) ^ d) *
    Real.exp (-decay * (k : ℝ) ^ 2)

private def exponentialShell (d : ℕ) (decay : ℝ) (k : ℕ) : ℝ :=
  (((k + 1 : ℕ) : ℝ) ^ d) *
    Real.exp (-decay * (k : ℝ))

private theorem summable_exponentialShell (d : ℕ) {decay : ℝ} (hdecay : 0 < decay) :
    Summable (exponentialShell d decay) := by
  have hbase := Real.summable_pow_mul_exp_neg_nat_mul d hdecay
  have hsucc := hbase.comp_injective Nat.succ_injective
  have hmul := hsucc.mul_left (Real.exp decay)
  refine hmul.congr fun k ↦ ?_
  simp only [exponentialShell, Function.comp_apply, Nat.cast_succ]
  have hexp :
      Real.exp (-decay * (k : ℝ)) =
        Real.exp decay * Real.exp (-decay * ((k : ℝ) + 1)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

private theorem gaussianShell_le_exponentialShell (d : ℕ) {decay : ℝ} (hdecay : 0 < decay)
    (k : ℕ) : gaussianShell d decay k ≤ exponentialShell d decay k := by
  have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    cases k with
    | zero => norm_num
    | succ k =>
        have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
        nlinarith [sq_nonneg ((k : ℝ) + 1)]
  unfold gaussianShell exponentialShell
  apply mul_le_mul_of_nonneg_left
  · exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hk_sq (neg_nonpos.mpr hdecay.le))
  · positivity

theorem summable_gaussianShell (d : ℕ) {decay : ℝ} (hdecay : 0 < decay) :
    Summable (gaussianShell d decay) :=
  Summable.of_nonneg_of_le
    (fun k => by unfold gaussianShell; positivity)
    (gaussianShell_le_exponentialShell d hdecay) (summable_exponentialShell d hdecay)

def gaussianTail (d : ℕ) (decay : ℝ) (N : ℕ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (gaussianShell d decay (k + N))

theorem tendsto_gaussianTail (d : ℕ) {decay : ℝ} (hdecay : 0 < decay) :
    Tendsto (gaussianTail d decay) atTop (nhds 0) := by
  exact ENNReal.tendsto_sum_nat_add
    (fun k => ENNReal.ofReal (gaussianShell d decay k))
    (summable_gaussianShell d hdecay).tsum_ofReal_ne_top

private def unitAnnulus {X : Type*} [PseudoMetricSpace X]
    (q : X) (N k : ℕ) : Set X :=
  {x | (((N + k : ℕ) : ℝ) ≤ dist q x) ∧
    dist q x < (((N + k + 1 : ℕ) : ℝ))}

private theorem compl_ball_subset_iUnion_unitAnnulus {X : Type*} [PseudoMetricSpace X]
    (q : X) (N : ℕ) :
    (Metric.ball q (N : ℝ))ᶜ ⊆ ⋃ k : ℕ, unitAnnulus q N k := by
  intro x hx
  have hxN : (N : ℝ) ≤ dist q x := by
    rw [mem_compl_iff, Metric.mem_ball, not_lt] at hx
    simpa only [dist_comm] using hx
  let a : ℝ := dist q x - (N : ℝ)
  have ha0 : 0 ≤ a := sub_nonneg.mpr hxN
  let k : ℕ := ⌊a⌋₊
  have hklo : (k : ℝ) ≤ a := Nat.floor_le ha0
  have hkhi : a < (k : ℝ) + 1 := Nat.lt_floor_add_one a
  refine mem_iUnion.2 ⟨k, ?_⟩
  constructor
  · norm_num only [Nat.cast_add]
    linarith
  · norm_num only [Nat.cast_add, Nat.cast_one]
    linarith

private theorem lintegral_gaussian_unitAnnulus_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) (q : X) (d N k : ℕ)
    (C : ℝ≥0∞) {decay : ℝ} (hdecay : 0 < decay)
    (hball : ∀ r : ℝ, 1 ≤ r →
      μ (Metric.ball q r) ≤ C * ENNReal.ofReal (r ^ d)) :
    ∫⁻ x in unitAnnulus q N k,
        ENNReal.ofReal (Real.exp (-decay * dist q x ^ 2)) ∂μ ≤
      C * ENNReal.ofReal (gaussianShell d decay (N + k)) := by
  let r : ℝ := ((N + k : ℕ) : ℝ)
  let R : ℝ := ((N + k + 1 : ℕ) : ℝ)
  let e : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-decay * r ^ 2))
  have hr0 : 0 ≤ r := by positivity
  have hR1 : 1 ≤ R := by
    dsimp only [R]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le (N + k))
  have hpoint : ∀ x ∈ unitAnnulus q N k,
      ENNReal.ofReal (Real.exp (-decay * dist q x ^ 2)) ≤ e := by
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left
    · exact (sq_le_sq₀ hr0 (dist_nonneg : 0 ≤ dist q x)).2 hx.1
    · exact neg_nonpos.mpr hdecay.le
  have hann_ball : unitAnnulus q N k ⊆ Metric.ball q R := by
    intro x hx
    rw [Metric.mem_ball, dist_comm]
    exact hx.2
  have hpoly0 : 0 ≤ R ^ d := pow_nonneg (by positivity) d
  calc
    (∫⁻ x in unitAnnulus q N k,
        ENNReal.ofReal (Real.exp (-decay * dist q x ^ 2)) ∂μ) ≤
        ∫⁻ _x in unitAnnulus q N k, e ∂μ :=
      setLIntegral_mono measurable_const hpoint
    _ = e * μ (unitAnnulus q N k) := setLIntegral_const _ _
    _ ≤ e * μ (Metric.ball q R) :=
      mul_le_mul_right (measure_mono hann_ball) e
    _ ≤ e * (C * ENNReal.ofReal (R ^ d)) :=
      mul_le_mul_right (hball R hR1) e
    _ = C * ENNReal.ofReal ((R ^ d) * Real.exp (-decay * r ^ 2)) := by
      dsimp only [e]
      rw [ENNReal.ofReal_mul hpoly0]
      ac_rfl
    _ = C * ENNReal.ofReal (gaussianShell d decay (N + k)) := by
      rfl

theorem lintegral_gaussian_le_of_ball_growth {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) (q : X) (d : ℕ) (C : ℝ≥0∞)
    {decay : ℝ} (hdecay : 0 < decay)
    (hball : ∀ r : ℝ, 1 ≤ r →
      μ (Metric.ball q r) ≤ C * ENNReal.ofReal (r ^ d)) (N : ℕ) :
    ∫⁻ x in (Metric.ball q (N : ℝ))ᶜ,
        ENNReal.ofReal (Real.exp (-decay * dist q x ^ 2)) ∂μ ≤
      C * gaussianTail d decay N := by
  calc
    (∫⁻ x in (Metric.ball q (N : ℝ))ᶜ,
        ENNReal.ofReal (Real.exp (-decay * dist q x ^ 2)) ∂μ) ≤
        ∫⁻ x in ⋃ k : ℕ, unitAnnulus q N k,
          ENNReal.ofReal (Real.exp (-decay * dist q x ^ 2)) ∂μ :=
      lintegral_mono_set (compl_ball_subset_iUnion_unitAnnulus q N)
    _ ≤ ∑' k : ℕ, ∫⁻ x in unitAnnulus q N k,
          ENNReal.ofReal (Real.exp (-decay * dist q x ^ 2)) ∂μ :=
      lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ,
        C * ENNReal.ofReal (gaussianShell d decay (N + k)) :=
      ENNReal.tsum_le_tsum fun k =>
        lintegral_gaussian_unitAnnulus_le μ q d N k C hdecay hball
    _ = C * gaussianTail d decay N := by
      rw [ENNReal.tsum_mul_left]
      unfold gaussianTail
      refine congrArg (fun s : ℝ≥0∞ => C * s) ?_
      exact tsum_congr fun k => by rw [Nat.add_comm N k]


theorem lintegral_gaussian_lt_top_of_exponential_ball_growth
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (q : X) {C : ℝ≥0∞} (hC : C ≠ ∞) {growth decay : ℝ}
    (hdecay : 0 < decay)
    (hball : ∀ r : ℝ, 1 ≤ r →
      μ (Metric.ball q r) ≤ C * ENNReal.ofReal (Real.exp (growth * r))) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-decay * dist q x ^ 2)) ∂μ) < ∞ := by
  have hterm (k : ℕ) :
      (∫⁻ x in unitAnnulus q 0 k,
        ENNReal.ofReal (Real.exp (-decay * dist q x ^ 2)) ∂μ) ≤
      C * ENNReal.ofReal (Real.exp growth) *
        ENNReal.ofReal (Real.exp (-decay * (k : ℝ) ^ 2 + growth * k)) := by
    let e : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-decay * (k : ℝ) ^ 2))
    have hpoint : ∀ x ∈ unitAnnulus q 0 k,
        ENNReal.ofReal (Real.exp (-decay * dist q x ^ 2)) ≤ e := by
      intro x hx
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hdecay.le)
      exact (sq_le_sq₀ (Nat.cast_nonneg k) dist_nonneg).2 (by simpa [unitAnnulus] using hx.1)
    have hsub : unitAnnulus q 0 k ⊆ Metric.ball q ((k : ℝ) + 1) := by
      intro x hx
      rw [Metric.mem_ball, dist_comm]
      simpa [unitAnnulus, Nat.cast_add, Nat.cast_one] using hx.2
    calc
      _ ≤ ∫⁻ _x in unitAnnulus q 0 k, e ∂μ := setLIntegral_mono measurable_const hpoint
      _ = e * μ (unitAnnulus q 0 k) := setLIntegral_const _ _
      _ ≤ e * μ (Metric.ball q ((k : ℝ) + 1)) :=
        mul_le_mul_right (measure_mono hsub) e
      _ ≤ e * (C * ENNReal.ofReal (Real.exp (growth * ((k : ℝ) + 1)))) :=
        mul_le_mul_right (hball _ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])) e
      _ = _ := by
        dsimp only [e]
        rw [show growth * ((k : ℝ) + 1) = growth + growth * k by ring,
          Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
          Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
        ac_rfl
  have hcover : (Set.univ : Set X) ⊆ ⋃ k : ℕ, unitAnnulus q 0 k := by
    simpa only [Nat.cast_zero, Metric.ball_zero, compl_empty] using
      compl_ball_subset_iUnion_unitAnnulus q 0
  calc
    _ = ∫⁻ x in (Set.univ : Set X),
        ENNReal.ofReal (Real.exp (-decay * dist q x ^ 2)) ∂μ := by rw [Measure.restrict_univ]
    _ ≤ ∫⁻ x in ⋃ k : ℕ, unitAnnulus q 0 k,
        ENNReal.ofReal (Real.exp (-decay * dist q x ^ 2)) ∂μ := lintegral_mono_set hcover
    _ ≤ ∑' k : ℕ, ∫⁻ x in unitAnnulus q 0 k,
        ENNReal.ofReal (Real.exp (-decay * dist q x ^ 2)) ∂μ := lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, C * ENNReal.ofReal (Real.exp growth) *
        ENNReal.ofReal (Real.exp (-decay * (k : ℝ) ^ 2 + growth * k)) :=
      ENNReal.tsum_le_tsum hterm
    _ = (C * ENNReal.ofReal (Real.exp growth)) *
        ∑' k : ℕ, ENNReal.ofReal (Real.exp (-decay * (k : ℝ) ^ 2 + growth * k)) :=
      ENNReal.tsum_mul_left
    _ < ∞ := ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hC) ENNReal.ofReal_lt_top)
      (DifferentialGeometry.Analysis.tsum_ofReal_exp_neg_mul_sq_add_mul_lt_top decay growth hdecay)

theorem integrable_gaussian_of_exponential_ball_growth
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) (q : X) {C : ℝ≥0∞} (hC : C ≠ ∞) {growth decay : ℝ}
    (hdecay : 0 < decay)
    (hball : ∀ r : ℝ, 1 ≤ r →
      μ (Metric.ball q r) ≤ C * ENNReal.ofReal (Real.exp (growth * r))) :
    Integrable (fun x => Real.exp (-decay * dist q x ^ 2)) μ := by
  have hmeas : AEStronglyMeasurable (fun x => Real.exp (-decay * dist q x ^ 2)) μ :=
    (by fun_prop : Continuous (fun x => Real.exp (-decay * dist q x ^ 2))).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le))]
  exact lintegral_gaussian_lt_top_of_exponential_ball_growth μ q hC hdecay hball

theorem integrable_mul_gaussian_of_exponential_ball_growth
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) (q : X) {C : ℝ≥0∞} (hC : C ≠ ∞) {growth decay : ℝ}
    (hdecay : 0 < decay)
    (hball : ∀ r : ℝ, 1 ≤ r →
      μ (Metric.ball q r) ≤ C * ENNReal.ofReal (Real.exp (growth * r)))
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ) {K : ℝ}
    (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ K) :
    Integrable (fun x => f x * Real.exp (-decay * dist q x ^ 2)) μ := by
  have hg := integrable_gaussian_of_exponential_ball_growth μ q hC hdecay hball
  apply (hg.const_mul K).mono (hf.mul hg.aestronglyMeasurable)
  filter_upwards [hbound] with x hx
  change ‖f x * Real.exp (-decay * dist q x ^ 2)‖ ≤
    ‖K * Real.exp (-decay * dist q x ^ 2)‖
  rw [norm_mul, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact hx.trans (by simpa only [Real.norm_eq_abs] using le_abs_self K)

end DifferentialGeometry.Analysis.Measure

end

end

section

namespace DifferentialGeometry.Analysis.Measure

theorem antitone_gaussianTail_decay (d N : ℕ) :
    Antitone (fun decay : ℝ => gaussianTail d decay N) := by
  intro a b hab
  unfold gaussianTail
  apply ENNReal.tsum_le_tsum
  intro k
  apply ENNReal.ofReal_le_ofReal
  unfold gaussianShell
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hab) (sq_nonneg _))

end DifferentialGeometry.Analysis.Measure

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Measure/Estimates/GaussianTail.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Measure/Riemannian/GaussianTail.lean ======
section


section

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace DifferentialGeometry.Integral.Measure

open DifferentialGeometry.Analysis.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  [T2Space M]
  [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem lintegral_gaussian_riemannianEDistOf_le [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (p : M) {decay : ℝ} (hdecay : 0 < decay)
    (hRic : RicciBoundedBelow (I := I) g 0) (N : ℕ) :
    ∫⁻ y in {y : M | (N : ℝ) ≤
          (riemannianEDistOf (I := I) g p y).toReal},
        ENNReal.ofReal (Real.exp (-decay *
          (riemannianEDistOf (I := I) g p y).toReal ^ 2))
        ∂riemannianVolumeMeasure (I := I) (M := M) g ≤
      (((MeasureTheory.volume : MeasureTheory.Measure
          (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere Set.univ) *
        ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹)) *
        gaussianTail (Module.finrank ℝ E) decay N := by
  classical
  let : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M :=
    Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let cg : Bundle.ContinuousRiemannianMetric E
      (TangentSpace I : M → Type _) :=
    g.toContinuousRiemannianMetric
  let : RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨cg.toRiemannianMetric⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M :=
    (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : CompleteSpace M := hcomplete.complete
  let : MetricSpace M :=
    DifferentialGeometry.Geometry.Riemannian.HopfRinow.riemMetricSpace
      (I := I) (M := M)
  have hEnorm : IsMetricNorm (I := I) (M := M) g := by
    intro x v
    exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  let n : ℕ := Module.finrank ℝ E
  let C : ℝ≥0∞ :=
    ((MeasureTheory.volume : MeasureTheory.Measure
        (EuclideanSpace ℝ (Fin n))).toSphere Set.univ) *
      ENNReal.ofReal ((n : ℝ)⁻¹)
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hmodel (r : ℝ) (hr : 0 ≤ r) :
      ENNReal.ofReal (hyperbolicRadialVolume 0 (n - 1) r) =
        ENNReal.ofReal (r ^ n) * ENNReal.ofReal ((n : ℝ)⁻¹) := by
    have hnR : ((n - 1 : ℕ) : ℝ) + 1 = n := by
      rw [Nat.cast_sub hn]
      norm_num
    rw [hyperbolicRadialVolume_zero, Nat.sub_add_cancel hn, hnR, div_eq_mul_inv,
      ENNReal.ofReal_mul (pow_nonneg hr n)]
  have hball : ∀ r : ℝ, 1 ≤ r →
      riemannianVolumeMeasure (I := I) (M := M) g (Metric.ball p r) ≤
        C * ENNReal.ofReal (r ^ n) := by
    intro r hr
    have hrpos : 0 < r := zero_lt_one.trans_le hr
    have hcpt : @IsCompact M PseudoEMetricSpace.toUniformSpace.toTopologicalSpace
        (Metric.closedEBall p (ENNReal.ofReal r)) := by
      have hc := RiemannianMetricComplete.closedEBall_isCompact (I := I) hcomplete p r
      have hset : Metric.closedEBall p (ENNReal.ofReal r) =
          {y | riemannianEDistOf (I := I) g p y ≤ ENNReal.ofReal r} := by
        ext y
        rw [Metric.mem_closedEBall', IsRiemannianManifold.out (I := I)]
        simp only [mem_ofPred_eq, riemannianEDistOf_eq_riemannianEDist (I := I) g hEnorm]
      rw [hset]
      exact hc
    have hvol := riemannianVolumeMeasure_ball_le_hyperbolic_of_isCompact_closedEBall (I := I) g hEnorm p
      (q := 0) (R := r) (by positivity) hrpos hcpt
      (fun y v _ => by simpa using hRic y v)
    have hset : Metric.ball p r =
        {y : M | riemannianEDist I p y < ENNReal.ofReal r} := by
      ext y
      simp only [Metric.mem_ball, mem_ofPred_eq]
      rw [dist_comm]
      rw [DifferentialGeometry.Geometry.Riemannian.HopfRinow.riemMetric_dist_eq
        (I := I) (M := M) p y]
      exact (ENNReal.lt_ofReal_iff_toReal_lt
        (DifferentialGeometry.Geometry.Riemannian.Exponential.riemannianEDist_ne_top
          (I := I) p y)).symm
    rw [← hset] at hvol
    rw [show Module.finrank ℝ E - 1 = n - 1 by rfl,
      hmodel r hrpos.le] at hvol
    simpa only [C, mul_assoc, mul_left_comm, mul_comm] using hvol
  have hgauss := lintegral_gaussian_le_of_ball_growth
    (riemannianVolumeMeasure (I := I) (M := M) g) p n C
      hdecay hball N
  have hdist (y : M) :
      dist p y = (riemannianEDistOf (I := I) g p y).toReal := by
    rw [riemannianEDistOf_eq_riemannianEDist (I := I) g hEnorm]
    exact
      DifferentialGeometry.Geometry.Riemannian.HopfRinow.riemMetric_dist_eq
        (I := I) (M := M) p y
  have htail : (Metric.ball p (N : ℝ))ᶜ =
      {y : M | (N : ℝ) ≤
        (riemannianEDistOf (I := I) g p y).toReal} := by
    ext y
    simp only [mem_compl_iff, Metric.mem_ball, mem_ofPred_eq, not_lt]
    rw [dist_comm, hdist]
  rw [htail] at hgauss
  simpa only [hdist, C, n] using hgauss

end DifferentialGeometry.Integral.Measure

end

end

section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Integral.Measure

open DifferentialGeometry.Analysis.Measure
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem lintegral_exp_neg_le_gaussianTail_of_quadratic_lower_bound
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hRic : RicciBoundedBelow (I := I) g 0) (p : M)
    {ell : M → ℝ} {decay B A : ℝ} (hdecay : 0 < decay) (hA : 0 ≤ A)
    (hlower : ∀ x, decay * (riemannianEDistOf (I := I) g p x).toReal ^ 2 - B ≤ ell x)
    (N : ℕ) :
    (∫⁻ x in {x : M | (N : ℝ) ≤ (riemannianEDistOf (I := I) g p x).toReal},
      ENNReal.ofReal (A * Real.exp (-ell x)) ∂riemannianVolumeMeasure (I := I) (M := M) g) ≤
    ENNReal.ofReal (A * Real.exp B) *
      (((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere univ *
        ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹)) *
        gaussianTail (Module.finrank ℝ E) decay N) := by
  have hpoint (x : M) : ENNReal.ofReal (A * Real.exp (-ell x)) ≤
      ENNReal.ofReal (A * Real.exp B) * ENNReal.ofReal (Real.exp
        (-decay * (riemannianEDistOf (I := I) g p x).toReal ^ 2)) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg hA (Real.exp_pos B).le)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hA
    exact Real.exp_le_exp.mpr (by linarith [hlower x])
  calc
    _ ≤ ∫⁻ x in {x : M | (N : ℝ) ≤ (riemannianEDistOf (I := I) g p x).toReal},
        ENNReal.ofReal (A * Real.exp B) * ENNReal.ofReal (Real.exp
          (-decay * (riemannianEDistOf (I := I) g p x).toReal ^ 2))
          ∂riemannianVolumeMeasure (I := I) (M := M) g := lintegral_mono hpoint
    _ = ENNReal.ofReal (A * Real.exp B) *
        ∫⁻ x in {x : M | (N : ℝ) ≤ (riemannianEDistOf (I := I) g p x).toReal},
          ENNReal.ofReal (Real.exp
            (-decay * (riemannianEDistOf (I := I) g p x).toReal ^ 2))
            ∂riemannianVolumeMeasure (I := I) (M := M) g :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_right
      (lintegral_gaussian_riemannianEDistOf_le g hcomplete p hdecay hRic N) _

theorem exists_uniform_exp_neg_tail_bound_of_quadratic_lower_bound
    {decay B A : ℝ} (hdecay : 0 < decay) (hA : 0 ≤ A)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (g : SmoothRiemannianMetric I M),
      RiemannianMetricComplete (I := I) g → RicciBoundedBelow (I := I) g 0 →
      ∀ (p : M) (ell : M → ℝ),
        (∀ x, decay * (riemannianEDistOf (I := I) g p x).toReal ^ 2 - B ≤ ell x) →
      (∫⁻ x in {x : M | (N : ℝ) ≤ (riemannianEDistOf (I := I) g p x).toReal},
        ENNReal.ofReal (A * Real.exp (-ell x))
          ∂riemannianVolumeMeasure (I := I) (M := M) g) < ε := by
  let C : ℝ≥0∞ := ENNReal.ofReal (A * Real.exp B) *
    ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere univ *
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹))
  have hC : C ≠ (⊤ : ℝ≥0∞) := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (measure_ne_top (volume.toSphere) univ) ENNReal.ofReal_ne_top)
  have hlim : Tendsto (fun N => C * gaussianTail (Module.finrank ℝ E) decay N)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul
        (tendsto_gaussianTail (Module.finrank ℝ E) hdecay) (Or.inr hC)
  obtain ⟨N, hN⟩ := (hlim.eventually (Iio_mem_nhds hε)).exists
  refine ⟨N, ?_⟩
  intro g hcomplete hRic p ell hlower
  apply lt_of_le_of_lt
    (lintegral_exp_neg_le_gaussianTail_of_quadratic_lower_bound g hcomplete hRic p
      hdecay hA hlower N)
  simpa only [C, mul_assoc] using hN

end DifferentialGeometry.Integral.Measure

end

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Measure/Riemannian/GaussianTail.lean ======
