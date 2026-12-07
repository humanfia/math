-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/Gaussian/AnnularIntegral.lean, DifferentialGeometry/Analysis/Integration/Measure/Estimates/DistanceExponential.lean, DifferentialGeometry/Geometry/Comparison/Volume/HyperbolicGrowth.lean, DifferentialGeometry/Analysis/Integration/Measure/Riemannian/DistanceExponential.lean, DifferentialGeometry/Analysis/Integration/Measure/Riemannian/ExponentialWeight.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Submission.DG.Analysis.Integration.Gaussian.VolumeTail
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.SpecialFunctions.Exp
import Submission.DG.Geometry.Comparison.HopfRinow.Proper
import Submission.DG.Analysis.Estimates.GaussianSeries
import Submission.DG.Geometry.Comparison.Volume.Model
import Submission.DG.Geometry.Comparison.Volume.Segment.Ball.EuclideanUpper
import Submission.DG.Geometry.Comparison.Volume.Segment.Count
import Submission.DG.Geometry.Metric.Distance.ExponentialWeight

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/Gaussian/AnnularIntegral.lean ======
section



set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open MeasureTheory Set

private theorem radial_inner_annuli_cover {X : Type*} (d : X → ℝ)
    {r : ℝ} (hr : 0 < r) :
    {x | d x < r} ∪
      (⋃ j : ℕ, {x | r * ((j : ℝ) + 1) ≤ d x ∧ d x < r * ((j : ℝ) + 2)}) = univ := by
  ext x
  constructor
  · intro _
    trivial
  · intro _
    by_cases hx : d x < r
    · exact Or.inl hx
    · have hdr : r ≤ d x := le_of_not_gt hx
      have hratio : 1 ≤ d x / r := (le_div_iff₀ hr).mpr (by simpa using hdr)
      have hfloor : 1 ≤ ⌊d x / r⌋₊ := (Nat.one_le_floor_iff _).mpr hratio
      let j : ℕ := ⌊d x / r⌋₊ - 1
      have hj : (j : ℝ) + 1 = (⌊d x / r⌋₊ : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hfloor
      have hlower : r * ((j : ℝ) + 1) ≤ d x := by
        rw [hj, mul_comm]
        exact (le_div_iff₀ hr).mp (Nat.floor_le (by linarith))
      have hupper : d x < r * ((j : ℝ) + 2) := by
        calc
          d x < ((⌊d x / r⌋₊ : ℝ) + 1) * r :=
            (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (d x / r))
          _ = r * ((j : ℝ) + 2) := by rw [← hj]; ring
      exact Or.inr (mem_iUnion.mpr ⟨j, hlower, hupper⟩)


theorem radial_lintegral_le_inner_add_annuli
    {X : Type*} [MeasurableSpace X] (mu : Measure X) (d : X → ℝ)
    {r : ℝ} (hr : 0 < r) (f : X → ENNReal) (inner : ENNReal) (annular : ℕ → ENNReal)
    (hinner : ∀ x, d x < r → f x ≤ inner)
    (hannular : ∀ j : ℕ, ∀ x, r * ((j : ℝ) + 1) ≤ d x →
      d x < r * ((j : ℝ) + 2) → f x ≤ annular j) :
    (∫⁻ x, f x ∂mu) ≤ inner * mu {x | d x < r} +
      ∑' j : ℕ, annular j * mu {x | r * ((j : ℝ) + 1) ≤ d x ∧
        d x < r * ((j : ℝ) + 2)} := by
  let A : ℕ → Set X := fun j =>
    {x | r * ((j : ℝ) + 1) ≤ d x ∧ d x < r * ((j : ℝ) + 2)}
  have hfirst : (∫⁻ x in {x | d x < r}, f x ∂mu) ≤ inner * mu {x | d x < r} := by
    have h := setLIntegral_mono (μ := mu) (s := {x | d x < r}) measurable_const hinner
    simpa only [lintegral_const, Measure.restrict_apply_univ] using h
  have hshell (j : ℕ) : (∫⁻ x in A j, f x ∂mu) ≤ annular j * mu (A j) := by
    have h := setLIntegral_mono (μ := mu) (s := A j) measurable_const
      (fun x hx => hannular j x hx.1 hx.2)
    simpa only [lintegral_const, Measure.restrict_apply_univ] using h
  calc
    (∫⁻ x, f x ∂mu) = ∫⁻ x in {x | d x < r} ∪ ⋃ j, A j, f x ∂mu := by
      rw [radial_inner_annuli_cover d hr, Measure.restrict_univ]
    _ ≤ (∫⁻ x in {x | d x < r}, f x ∂mu) + ∫⁻ x in ⋃ j, A j, f x ∂mu :=
      lintegral_union_le f _ _
    _ ≤ inner * mu {x | d x < r} + ∑' j, annular j * mu (A j) :=
      add_le_add hfirst ((lintegral_iUnion_le A f).trans (ENNReal.tsum_le_tsum hshell))

private theorem gaussian_cost_annular_bound {X : Type*}
    (d ell : X → ℝ) {r theta B : ℝ} (hr : 0 < r) (htheta : 0 < theta)
    (hcoercive : ∀ x, collapsedVolumeChi * (d x) ^ 2 / (theta * r ^ 2) - B ≤ ell x)
    (j : ℕ) (x : X) (hx : r * ((j : ℝ) + 1) ≤ d x) :
    Real.exp (-ell x) ≤ Real.exp B *
      Real.exp (-collapsedVolumeChi * ((j : ℝ) + 1) ^ 2 / theta) := by
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  have hradial : 0 ≤ r * ((j : ℝ) + 1) := by positivity
  have hsquare := pow_le_pow_left₀ hradial hx 2
  have hratio : ((j : ℝ) + 1) ^ 2 / theta ≤ (d x) ^ 2 / (theta * r ^ 2) := by
    apply (div_le_div_iff₀ htheta (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hsquare htheta.le]
  have hscaled : collapsedVolumeChi * ((j : ℝ) + 1) ^ 2 / theta ≤
      collapsedVolumeChi * (d x) ^ 2 / (theta * r ^ 2) := by
    simpa only [mul_div_assoc] using
      mul_le_mul_of_nonneg_left hratio collapsedVolumeChi_pos.le
  have hcost := hcoercive x
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [neg_mul, neg_div]
  linarith


theorem gaussian_lintegral_le_inner_add_cubic_tail
    {X : Type*} [MeasurableSpace X] (mu : Measure X) (d ell : X → ℝ)
    {r theta A B v W : ℝ} (hr : 0 < r) (htheta : 0 < theta)
    (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hnonneg : ∀ x, 0 ≤ ell x)
    (hcoercive : ∀ x, collapsedVolumeChi * (d x) ^ 2 / (theta * r ^ 2) - B ≤ ell x)
    (hinnerVolume : mu {x | d x < r} ≤ ENNReal.ofReal (v * r ^ 3))
    (houterVolume : ∀ j : ℕ,
      mu {x | d x < r * ((j : ℝ) + 2)} ≤ ENNReal.ofReal (W * ((j : ℝ) + 2) ^ 3 * r ^ 3)) :
    (∫⁻ x, ENNReal.ofReal (A * Real.exp (-ell x)) ∂mu) ≤
      ENNReal.ofReal (A * v * r ^ 3) +
        ENNReal.ofReal (A * Real.exp B * W * r ^ 3 *
          ∑' j : ℕ, ((j : ℝ) + 2) ^ 3 *
            Real.exp (-collapsedVolumeChi * ((j : ℝ) + 1) ^ 2 / theta)) := by
  let a : ℕ → ENNReal := fun j => ENNReal.ofReal
    (A * Real.exp B * Real.exp (-collapsedVolumeChi * ((j : ℝ) + 1) ^ 2 / theta))
  have hsum := radial_lintegral_le_inner_add_annuli mu d hr
    (fun x => ENNReal.ofReal (A * Real.exp (-ell x))) (ENNReal.ofReal A) a
    (fun x _hx => ENNReal.ofReal_le_ofReal (by
      have he : Real.exp (-ell x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hnonneg x])
      nlinarith [mul_le_mul_of_nonneg_left he hA]))
    (fun j x hx _hupper => ENNReal.ofReal_le_ofReal (by
      have h := mul_le_mul_of_nonneg_left
        (gaussian_cost_annular_bound d ell hr htheta hcoercive j x hx) hA
      simpa only [mul_assoc] using h))
  apply hsum.trans
  apply add_le_add
  · have h := mul_le_mul_of_nonneg_left hinnerVolume (bot_le : (0 : ENNReal) ≤ ENNReal.ofReal A)
    simpa only [← ENNReal.ofReal_mul hA, mul_assoc] using h
  · have hterm (j : ℕ) :
        a j * mu {x | r * ((j : ℝ) + 1) ≤ d x ∧ d x < r * ((j : ℝ) + 2)} ≤
        ENNReal.ofReal (A * Real.exp B * W * r ^ 3) * ENNReal.ofReal
          (((j : ℝ) + 2) ^ 3 * Real.exp (-collapsedVolumeChi * ((j : ℝ) + 1) ^ 2 / theta)) := by
      have hvolume : mu {x | r * ((j : ℝ) + 1) ≤ d x ∧ d x < r * ((j : ℝ) + 2)} ≤
          ENNReal.ofReal (W * ((j : ℝ) + 2) ^ 3 * r ^ 3) :=
        (measure_mono (s := {x | r * ((j : ℝ) + 1) ≤ d x ∧ d x < r * ((j : ℝ) + 2)})
          (fun _ hx => hx.2)).trans (houterVolume j)
      have h := mul_le_mul_of_nonneg_left hvolume (bot_le : (0 : ENNReal) ≤ a j)
      dsimp only [a] at h ⊢
      rw [← ENNReal.ofReal_mul (by positivity)] at h
      rw [← ENNReal.ofReal_mul (by positivity)]
      convert h using 1; congr 1
      ring
    have h := ENNReal.tsum_le_tsum hterm
    rw [ENNReal.tsum_mul_left,
      ← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
        (collapsedVolumeTail_summable htheta),
      ← ENNReal.ofReal_mul (by positivity)] at h
    exact h

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Gaussian/AnnularIntegral.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Measure/Estimates/DistanceExponential.lean ======
section


noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Measure

private theorem neg_mul_le_abs_of_mem_unit_interval (a x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : -a * x ≤ |a| := by
  calc
    -a * x ≤ |a| * x := mul_le_mul_of_nonneg_right (neg_le_abs a) hx0
    _ ≤ |a| * 1 := mul_le_mul_of_nonneg_left hx1 (abs_nonneg a)
    _ = |a| := mul_one _

theorem lintegral_exp_neg_mul_dist_lt_top_of_exponential_ball_growth
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (q : X) {C : ℝ≥0∞} (hC : C ≠ ∞) {growth decay : ℝ}
    (hdecay : growth < decay)
    (hball : ∀ r : ℝ, 1 ≤ r →
      μ (Metric.ball q r) ≤ C * ENNReal.ofReal (Real.exp (growth * r))) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-decay * dist q x)) ∂μ) < ∞ := by
  let w : ℕ → ℝ≥0∞ := fun j =>
    ENNReal.ofReal (Real.exp (|decay| - decay * ((j : ℝ) + 1)))
  have hbound :=
    DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions.radial_lintegral_le_inner_add_annuli
      μ (fun x => dist q x) (r := 1) zero_lt_one
      (fun x => ENNReal.ofReal (Real.exp (-decay * dist q x)))
      (ENNReal.ofReal (Real.exp |decay|)) w
      (fun x hx => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (neg_mul_le_abs_of_mem_unit_interval decay (dist q x) dist_nonneg hx.le)))
      (fun j x hlo hhi => by
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        have hy0 : 0 ≤ dist q x - ((j : ℝ) + 1) := by simpa using sub_nonneg.mpr hlo
        have hy1 : dist q x - ((j : ℝ) + 1) ≤ 1 := by
          simp only [one_mul] at hhi
          linarith
        have h := neg_mul_le_abs_of_mem_unit_interval decay _ hy0 hy1
        nlinarith)
  have hinner : μ {x | dist q x < 1} < ∞ := by
    have hset : {x | dist q x < 1} = Metric.ball q 1 := by
      ext x
      simp only [mem_ofPred_eq, Metric.mem_ball, dist_comm]
    rw [hset]
    exact (hball 1 le_rfl).trans_lt
      (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hC) ENNReal.ofReal_lt_top)
  have hterm (j : ℕ) :
      w j * μ {x | 1 * ((j : ℝ) + 1) ≤ dist q x ∧
        dist q x < 1 * ((j : ℝ) + 2)} ≤
      (C * ENNReal.ofReal (Real.exp (|decay| + 2 * growth - decay))) *
        ENNReal.ofReal (Real.exp ((j : ℝ) * (growth - decay))) := by
    have hsub : {x | 1 * ((j : ℝ) + 1) ≤ dist q x ∧
        dist q x < 1 * ((j : ℝ) + 2)} ⊆ Metric.ball q ((j : ℝ) + 2) := by
      intro x hx
      simpa only [Metric.mem_ball, dist_comm, one_mul] using hx.2
    calc
      _ ≤ w j * μ (Metric.ball q ((j : ℝ) + 2)) :=
        mul_le_mul_right (measure_mono hsub) (w j)
      _ ≤ w j * (C * ENNReal.ofReal (Real.exp (growth * ((j : ℝ) + 2)))) :=
        mul_le_mul_right (hball _ (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])) (w j)
      _ = _ := by
        dsimp only [w]
        have he : |decay| - decay * ((j : ℝ) + 1) + growth * ((j : ℝ) + 2) =
            (|decay| + 2 * growth - decay) + (j : ℝ) * (growth - decay) := by ring
        rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← Real.exp_add, he, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
        ac_rfl
  have hsum : (∑' j : ℕ, ENNReal.ofReal (Real.exp ((j : ℝ) * (growth - decay)))) < ∞ :=
    (Real.summable_exp_nat_mul_iff.mpr (sub_neg.mpr hdecay)).tsum_ofReal_lt_top
  refine hbound.trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hinner
  · refine (ENNReal.tsum_le_tsum hterm).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hC) ENNReal.ofReal_lt_top) hsum

theorem integrable_exp_neg_mul_dist_of_exponential_ball_growth
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) (q : X) {C : ℝ≥0∞} (hC : C ≠ ∞) {growth decay : ℝ}
    (hdecay : growth < decay)
    (hball : ∀ r : ℝ, 1 ≤ r →
      μ (Metric.ball q r) ≤ C * ENNReal.ofReal (Real.exp (growth * r))) :
    Integrable (fun x => Real.exp (-decay * dist q x)) μ := by
  have hmeas : AEStronglyMeasurable (fun x => Real.exp (-decay * dist q x)) μ :=
    (by fun_prop : Continuous (fun x => Real.exp (-decay * dist q x))).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le))]
  exact lintegral_exp_neg_mul_dist_lt_top_of_exponential_ball_growth μ q hC hdecay hball

theorem integrable_mul_exp_neg_mul_dist_of_exponential_ball_growth
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) (q : X) {C : ℝ≥0∞} (hC : C ≠ ∞) {growth decay : ℝ}
    (hdecay : growth < decay)
    (hball : ∀ r : ℝ, 1 ≤ r →
      μ (Metric.ball q r) ≤ C * ENNReal.ofReal (Real.exp (growth * r)))
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ) {K : ℝ}
    (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ K) :
    Integrable (fun x => f x * Real.exp (-decay * dist q x)) μ := by
  have hg := integrable_exp_neg_mul_dist_of_exponential_ball_growth μ q hC hdecay hball
  apply (hg.const_mul K).mono (hf.mul hg.aestronglyMeasurable)
  filter_upwards [hbound] with x hx
  change ‖f x * Real.exp (-decay * dist q x)‖ ≤ ‖K * Real.exp (-decay * dist q x)‖
  rw [norm_mul, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact hx.trans (by simpa only [Real.norm_eq_abs] using le_abs_self K)

end DifferentialGeometry.Analysis.Measure

end

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Measure

theorem integrable_exp_neg_mul_of_dist_sub_le_of_exponential_ball_growth
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (q : X) {C : ℝ≥0∞} (hC : C ≠ ∞) {growth decay : ℝ}
    (hdecay : 0 ≤ decay) (hgap : growth < decay)
    (hball : ∀ r : ℝ, 1 ≤ r →
      μ (Metric.ball q r) ≤ C * ENNReal.ofReal (Real.exp (growth * r)))
    {ρ : X → ℝ} (hρ : AEMeasurable ρ μ) {offset : ℝ}
    (hlower : ∀ᵐ x ∂μ, dist q x - offset ≤ ρ x) :
    Integrable (fun x => Real.exp (-decay * ρ x)) μ := by
  have hdist := lintegral_exp_neg_mul_dist_lt_top_of_exponential_ball_growth μ q hC hgap hball
  have hmeas : AEStronglyMeasurable (fun x => Real.exp (-decay * ρ x)) μ :=
    (aemeasurable_const.mul hρ).exp.aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le))]
  have hbound : (∫⁻ x, ENNReal.ofReal (Real.exp (-decay * ρ x)) ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (decay * offset)) *
        ENNReal.ofReal (Real.exp (-decay * dist q x)) ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [hlower] with x hx
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr hdecay)
    linarith
  refine hbound.trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdist

theorem integrable_mul_exp_neg_mul_of_dist_sub_le_of_exponential_ball_growth
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (q : X) {C : ℝ≥0∞} (hC : C ≠ ∞) {growth decay : ℝ}
    (hdecay : 0 ≤ decay) (hgap : growth < decay)
    (hball : ∀ r : ℝ, 1 ≤ r →
      μ (Metric.ball q r) ≤ C * ENNReal.ofReal (Real.exp (growth * r)))
    {ρ : X → ℝ} (hρ : AEMeasurable ρ μ) {offset : ℝ}
    (hlower : ∀ᵐ x ∂μ, dist q x - offset ≤ ρ x)
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ) {K : ℝ}
    (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ K) :
    Integrable (fun x => f x * Real.exp (-decay * ρ x)) μ := by
  have hg := integrable_exp_neg_mul_of_dist_sub_le_of_exponential_ball_growth
    μ q hC hdecay hgap hball hρ hlower
  exact hg.bdd_mul hf hbound

end DifferentialGeometry.Analysis.Measure

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Measure/Estimates/DistanceExponential.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Volume/HyperbolicGrowth.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ENNReal Manifold

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Integral.Measure


theorem modelVolume_neg_sq_le (n : ℕ) {q R : ℝ} (hn : 1 ≤ n)
    (hq : 0 ≤ q) (hR : 0 ≤ R) :
    modelVolume (-(q ^ 2)) n R ≤
      (n : ℝ) * euclideanUnitBallVolume n * R ^ n *
        Real.exp (q * ((n - 1 : ℕ) : ℝ) * R) := by
  have hmodel := hyperbolicRadialVolume_le (n - 1) hq hR
  have hcoeff : 0 ≤ (n : ℝ) * euclideanUnitBallVolume n :=
    mul_nonneg (Nat.cast_nonneg n) (euclideanUnitBallVolume_pos n).le
  rw [modelVolume_neg_sq q n R hq]
  calc
    (n : ℝ) * euclideanUnitBallVolume n * hyperbolicRadialVolume q (n - 1) R ≤
        (n : ℝ) * euclideanUnitBallVolume n *
          (R ^ ((n - 1) + 1) * Real.exp (q * ((n - 1 : ℕ) : ℝ) * R)) :=
      mul_le_mul_of_nonneg_left hmodel hcoeff
    _ = (n : ℝ) * euclideanUnitBallVolume n * R ^ n *
        Real.exp (q * ((n - 1 : ℕ) : ℝ) * R) := by
      rw [Nat.sub_add_cancel hn]
      ring


def hyperbolicGrowthRate (n : ℕ) (lambda : ℝ) : ℝ :=
  lambda * ((n - 1 : ℕ) : ℝ) + n


def hyperbolicGrowthConstant (n : ℕ) (lambda : ℝ) : ℝ :=
  (n : ℝ) * euclideanUnitBallVolume n *
    Real.exp (lambda * ((n - 1 : ℕ) : ℝ))

theorem hyperbolicGrowthRate_nonneg (n : ℕ) {lambda : ℝ} (hlambda : 0 ≤ lambda) :
    0 ≤ hyperbolicGrowthRate n lambda := by
  unfold hyperbolicGrowthRate
  exact add_nonneg (mul_nonneg hlambda (Nat.cast_nonneg (n - 1))) (Nat.cast_nonneg n)

theorem hyperbolicGrowthConstant_pos (n : ℕ) (lambda : ℝ) (hn : 1 ≤ n) :
    0 < hyperbolicGrowthConstant n lambda := by
  unfold hyperbolicGrowthConstant
  exact mul_pos
    (mul_pos (Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one hn))
      (euclideanUnitBallVolume_pos n))
    (Real.exp_pos _)

@[simp] theorem hyperbolicGrowthRate_zero (n : ℕ) :
    hyperbolicGrowthRate n 0 = n := by
  simp [hyperbolicGrowthRate]

@[simp] theorem hyperbolicGrowthConstant_zero (n : ℕ) :
    hyperbolicGrowthConstant n 0 = (n : ℝ) * euclideanUnitBallVolume n := by
  simp [hyperbolicGrowthConstant]

theorem modelVolume_neg_sq_nat_succ_le_exp (n k : ℕ) {lambda : ℝ}
    (hn : 1 ≤ n) (hlambda : 0 ≤ lambda) :
    modelVolume (-(lambda ^ 2)) n ((k : ℝ) + 1) ≤
      hyperbolicGrowthConstant n lambda *
        Real.exp (hyperbolicGrowthRate n lambda * (k : ℝ)) := by
  have hR0 : 0 ≤ (k : ℝ) + 1 := by positivity
  have hcoeff : 0 ≤ (n : ℝ) * euclideanUnitBallVolume n :=
    mul_nonneg (Nat.cast_nonneg n) (euclideanUnitBallVolume_pos n).le
  have hpow : ((k : ℝ) + 1) ^ n ≤ Real.exp ((n : ℝ) * (k : ℝ)) := by
    calc
      ((k : ℝ) + 1) ^ n ≤ Real.exp (k : ℝ) ^ n :=
        pow_le_pow_left₀ hR0 (Real.add_one_le_exp (k : ℝ)) n
      _ = Real.exp ((n : ℝ) * (k : ℝ)) := by
        rw [← Real.exp_nat_mul]
  calc
    modelVolume (-(lambda ^ 2)) n ((k : ℝ) + 1) ≤
        (n : ℝ) * euclideanUnitBallVolume n * ((k : ℝ) + 1) ^ n *
          Real.exp (lambda * ((n - 1 : ℕ) : ℝ) * ((k : ℝ) + 1)) :=
      modelVolume_neg_sq_le n hn hlambda hR0
    _ ≤ (n : ℝ) * euclideanUnitBallVolume n *
          Real.exp ((n : ℝ) * (k : ℝ)) *
          Real.exp (lambda * ((n - 1 : ℕ) : ℝ) * ((k : ℝ) + 1)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow hcoeff) (Real.exp_pos _).le
    _ = hyperbolicGrowthConstant n lambda *
        Real.exp (hyperbolicGrowthRate n lambda * (k : ℝ)) := by
      unfold hyperbolicGrowthConstant hyperbolicGrowthRate
      have hexp :
          Real.exp ((n : ℝ) * (k : ℝ)) *
              Real.exp (lambda * ((n - 1 : ℕ) : ℝ) * ((k : ℝ) + 1)) =
            Real.exp (lambda * ((n - 1 : ℕ) : ℝ)) *
              Real.exp
                ((lambda * ((n - 1 : ℕ) : ℝ) + (n : ℝ)) * (k : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      calc
        (n : ℝ) * euclideanUnitBallVolume n * Real.exp ((n : ℝ) * (k : ℝ)) *
            Real.exp (lambda * ((n - 1 : ℕ) : ℝ) * ((k : ℝ) + 1)) =
            ((n : ℝ) * euclideanUnitBallVolume n) *
              (Real.exp ((n : ℝ) * (k : ℝ)) *
                Real.exp (lambda * ((n - 1 : ℕ) : ℝ) * ((k : ℝ) + 1))) := by
          ring
        _ = ((n : ℝ) * euclideanUnitBallVolume n) *
              (Real.exp (lambda * ((n - 1 : ℕ) : ℝ)) *
                Real.exp
                  ((lambda * ((n - 1 : ℕ) : ℝ) + (n : ℝ)) * (k : ℝ))) := by
          rw [hexp]
        _ = (n : ℝ) * euclideanUnitBallVolume n *
              Real.exp (lambda * ((n - 1 : ℕ) : ℝ)) *
                Real.exp
                  ((lambda * ((n - 1 : ℕ) : ℝ) + (n : ℝ)) * (k : ℝ)) := by
          ring


theorem modelVolume_zero_nat_succ_le_exp (n k : ℕ) (hn : 1 ≤ n) :
    modelVolume 0 n ((k : ℝ) + 1) ≤
      hyperbolicGrowthConstant n 0 *
        Real.exp (hyperbolicGrowthRate n 0 * (k : ℝ)) := by
  simpa using
    (modelVolume_neg_sq_nat_succ_le_exp n k (lambda := 0) hn (le_refl 0))

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : WithTop ℕ∞) M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem global_ball_volume_le_hyperbolic_model
    [ConnectedSpace M] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (x : M) (hn : 2 ≤ Module.finrank ℝ E)
    {lambda R : ℝ} (hlambda : 0 ≤ lambda) (hR : 0 < R)
    (hRic : BonnetMyers.RicciBoundedBelow (I := I) g
      (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * lambda ^ 2))) :
    riemannianVolumeMeasure (I := I) (M := M) g
        {y : M | riemannianEDist I x y < ENNReal.ofReal R} ≤
      ENNReal.ofReal (modelVolume (-(lambda ^ 2)) (Module.finrank ℝ E) R) := by
  have hupper := segmentBall_vol_le_euclidean (I := I) g hEnorm x hlambda hR hRic
  rw [ofReal_modelVolume_neg_sq lambda R (Module.finrank ℝ E)
    (by omega) hlambda]
  exact hupper

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem global_annulus_volume_le_exp
    [ConnectedSpace M] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (x : M) (hn : 2 ≤ Module.finrank ℝ E)
    {lambda : ℝ} (hlambda : 0 ≤ lambda)
    (hRic : BonnetMyers.RicciBoundedBelow (I := I) g
      (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * lambda ^ 2)))
    (k : ℕ) :
    riemannianVolumeMeasure (I := I) (M := M) g
        ({y : M | riemannianEDist I x y < ENNReal.ofReal ((k : ℝ) + 1)} \
          {y : M | riemannianEDist I x y < ENNReal.ofReal (k : ℝ)}) ≤
      ENNReal.ofReal
        (hyperbolicGrowthConstant (Module.finrank ℝ E) lambda *
          Real.exp (hyperbolicGrowthRate (Module.finrank ℝ E) lambda * (k : ℝ))) := by
  calc
    riemannianVolumeMeasure (I := I) (M := M) g
        ({y : M | riemannianEDist I x y < ENNReal.ofReal ((k : ℝ) + 1)} \
          {y : M | riemannianEDist I x y < ENNReal.ofReal (k : ℝ)}) ≤
        riemannianVolumeMeasure (I := I) (M := M) g
          {y : M | riemannianEDist I x y < ENNReal.ofReal ((k : ℝ) + 1)} :=
      measure_mono Set.sdiff_subset
    _ ≤ ENNReal.ofReal
        (modelVolume (-(lambda ^ 2)) (Module.finrank ℝ E) ((k : ℝ) + 1)) :=
      global_ball_volume_le_hyperbolic_model g hEnorm x hn hlambda (by positivity) hRic
    _ ≤ ENNReal.ofReal
        (hyperbolicGrowthConstant (Module.finrank ℝ E) lambda *
          Real.exp (hyperbolicGrowthRate (Module.finrank ℝ E) lambda * (k : ℝ))) :=
      ENNReal.ofReal_le_ofReal
        (modelVolume_neg_sq_nat_succ_le_exp (Module.finrank ℝ E) k
          (by omega) hlambda)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem global_gaussian_annuli_tsum_lt_top
    [ConnectedSpace M] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (x : M) (hn : 2 ≤ Module.finrank ℝ E)
    {lambda c : ℝ} (hlambda : 0 ≤ lambda) (hc : 0 < c)
    (hRic : BonnetMyers.RicciBoundedBelow (I := I) g
      (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * lambda ^ 2))) :
    (∑' k : ℕ, ENNReal.ofReal (Real.exp (-c * (k : ℝ) ^ 2)) *
      riemannianVolumeMeasure (I := I) (M := M) g
        ({y : M | riemannianEDist I x y < ENNReal.ofReal ((k : ℝ) + 1)} \
          {y : M | riemannianEDist I x y < ENNReal.ofReal (k : ℝ)})) < ⊤ := by
  let n := Module.finrank ℝ E
  let C₁ := hyperbolicGrowthConstant n lambda
  let C₂ := hyperbolicGrowthRate n lambda
  have hseries := DifferentialGeometry.Analysis.tsum_ofReal_exp_neg_mul_sq_add_mul_lt_top c C₂ hc
  have hC₁ : 0 ≤ C₁ := by
    dsimp [C₁, n]
    exact (hyperbolicGrowthConstant_pos (Module.finrank ℝ E) lambda (by omega)).le
  have hpoint (k : ℕ) :
      ENNReal.ofReal (Real.exp (-c * (k : ℝ) ^ 2)) *
          riemannianVolumeMeasure (I := I) (M := M) g
            ({y : M | riemannianEDist I x y < ENNReal.ofReal ((k : ℝ) + 1)} \
              {y : M | riemannianEDist I x y < ENNReal.ofReal (k : ℝ)}) ≤
        ENNReal.ofReal C₁ * ENNReal.ofReal
          (Real.exp (-c * (k : ℝ) ^ 2 + C₂ * (k : ℝ))) := by
    calc
      ENNReal.ofReal (Real.exp (-c * (k : ℝ) ^ 2)) *
          riemannianVolumeMeasure (I := I) (M := M) g
            ({y : M | riemannianEDist I x y < ENNReal.ofReal ((k : ℝ) + 1)} \
              {y : M | riemannianEDist I x y < ENNReal.ofReal (k : ℝ)}) ≤
          ENNReal.ofReal (Real.exp (-c * (k : ℝ) ^ 2)) *
            ENNReal.ofReal (C₁ * Real.exp (C₂ * (k : ℝ))) := by
        gcongr
        exact global_annulus_volume_le_exp g hEnorm x hn hlambda hRic k
      _ = ENNReal.ofReal C₁ * ENNReal.ofReal
          (Real.exp (-c * (k : ℝ) ^ 2 + C₂ * (k : ℝ))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul hC₁]
        congr 1
        rw [Real.exp_add]
        ring
  calc
    (∑' k : ℕ, ENNReal.ofReal (Real.exp (-c * (k : ℝ) ^ 2)) *
        riemannianVolumeMeasure (I := I) (M := M) g
          ({y : M | riemannianEDist I x y < ENNReal.ofReal ((k : ℝ) + 1)} \
            {y : M | riemannianEDist I x y < ENNReal.ofReal (k : ℝ)})) ≤
        ∑' k : ℕ, ENNReal.ofReal C₁ * ENNReal.ofReal
          (Real.exp (-c * (k : ℝ) ^ 2 + C₂ * (k : ℝ))) :=
      ENNReal.tsum_le_tsum hpoint
    _ = ENNReal.ofReal C₁ *
        ∑' k : ℕ, ENNReal.ofReal
          (Real.exp (-c * (k : ℝ) ^ 2 + C₂ * (k : ℝ))) :=
      ENNReal.tsum_mul_left
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hseries

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

open scoped ContDiff

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem riemannianVolumeMeasure_ball_le_exponential
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (p : M) {q R : ℝ} (hq : 0 ≤ q) (hR : 0 < R)
    (hRic : RicciBoundedBelow (I := I) g
      (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2))) :
    riemannianVolumeMeasure (I := I) (M := M) g
        {y : M | riemannianEDistOf (I := I) g p y < ENNReal.ofReal R} ≤
      ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere univ) *
        ENNReal.ofReal (Real.exp
          ((q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + Module.finrank ℝ E) * R)) := by
  classical
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let cg : Bundle.ContinuousRiemannianMetric E (TangentSpace I : M → Type _) :=
    g.toContinuousRiemannianMetric
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨cg.toRiemannianMetric⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M :=
    (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  have hEnorm : IsMetricNorm (I := I) (M := M) g := by
    intro x v
    exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  have hcpt : @IsCompact M PseudoEMetricSpace.toUniformSpace.toTopologicalSpace
      (Metric.closedEBall p (ENNReal.ofReal R)) := by
    have hc := RiemannianMetricComplete.closedEBall_isCompact (I := I) hcomplete p R
    have hset : Metric.closedEBall p (ENNReal.ofReal R) =
        {y | riemannianEDistOf (I := I) g p y ≤ ENNReal.ofReal R} := by
      ext y
      rw [Metric.mem_closedEBall', IsRiemannianManifold.out (I := I)]
      simp only [mem_ofPred_eq, riemannianEDistOf_eq_riemannianEDist (I := I) g hEnorm]
    rw [hset]
    exact hc
  have hvol := riemannianVolumeMeasure_ball_le_hyperbolic_of_isCompact_closedEBall
    (I := I) g hEnorm p hq hR hcpt (fun y v _ => hRic y v)
  have hn : 1 ≤ Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hpow : R ^ Module.finrank ℝ E ≤ Real.exp ((Module.finrank ℝ E : ℝ) * R) := by
    calc
      R ^ Module.finrank ℝ E ≤ Real.exp R ^ Module.finrank ℝ E :=
        pow_le_pow_left₀ hR.le ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp R)) _
      _ = Real.exp ((Module.finrank ℝ E : ℝ) * R) := by rw [← Real.exp_nat_mul]
  have hmodel : hyperbolicRadialVolume q (Module.finrank ℝ E - 1) R ≤
      Real.exp ((q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + Module.finrank ℝ E) * R) := by
    calc
      hyperbolicRadialVolume q (Module.finrank ℝ E - 1) R ≤
          R ^ Module.finrank ℝ E * Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * R) := by
        simpa only [Nat.sub_add_cancel hn] using hyperbolicRadialVolume_le (Module.finrank ℝ E - 1) hq hR.le
      _ ≤ Real.exp ((Module.finrank ℝ E : ℝ) * R) *
          Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * R) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ = Real.exp ((q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + Module.finrank ℝ E) * R) := by
        rw [← Real.exp_add]
        congr 1
        ring
  simp only [riemannianEDistOf_eq_riemannianEDist (I := I) g hEnorm]
  exact hvol.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hmodel))

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Volume/HyperbolicGrowth.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Measure/Riemannian/DistanceExponential.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace DifferentialGeometry.Integral.Measure

open DifferentialGeometry.Analysis.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem integrable_exp_neg_mul_of_riemannianEDistOf_sub_le [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (p : M) {q decay offset : ℝ} (hq : 0 ≤ q)
    (hRic : RicciBoundedBelow (I := I) g
      (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2)))
    (hgap : q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + Module.finrank ℝ E < decay)
    {ρ : M → ℝ} (hρ : AEMeasurable ρ (riemannianVolumeMeasure (I := I) (M := M) g))
    (hlower : ∀ᵐ x ∂riemannianVolumeMeasure (I := I) (M := M) g,
      (riemannianEDistOf (I := I) g p x).toReal - offset ≤ ρ x) :
    Integrable (fun x => Real.exp (-decay * ρ x)) (riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  let : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let cg : Bundle.ContinuousRiemannianMetric E (TangentSpace I : M → Type _) :=
    g.toContinuousRiemannianMetric
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨cg.toRiemannianMetric⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M :=
    (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : CompleteSpace M := hcomplete.complete
  let : MetricSpace M :=
    DifferentialGeometry.Geometry.Riemannian.HopfRinow.riemMetricSpace (I := I) (M := M)
  have hEnorm : IsMetricNorm (I := I) (M := M) g := by
    intro x v
    exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  have hdist (x : M) : dist p x = (riemannianEDistOf (I := I) g p x).toReal := by
    rw [riemannianEDistOf_eq_riemannianEDist (I := I) g hEnorm]
    exact DifferentialGeometry.Geometry.Riemannian.HopfRinow.riemMetric_dist_eq
      (I := I) (M := M) p x
  let C : ℝ≥0∞ :=
    (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere univ
  have hball : ∀ R : ℝ, 1 ≤ R →
      riemannianVolumeMeasure (I := I) (M := M) g (Metric.ball p R) ≤
        C * ENNReal.ofReal (Real.exp
          ((q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + Module.finrank ℝ E) * R)) := by
    intro R hR
    have hset : Metric.ball p R =
        {x : M | riemannianEDistOf (I := I) g p x < ENNReal.ofReal R} := by
      ext x
      simp only [Metric.mem_ball, mem_ofPred_eq]
      rw [dist_comm, hdist]
      exact (ENNReal.lt_ofReal_iff_toReal_lt
        (riemannianEDistOf_ne_top (I := I) g p x)).symm
    rw [hset]
    exact riemannianVolumeMeasure_ball_le_exponential g hcomplete p hq
      (zero_lt_one.trans_le hR) hRic
  have hdecay : 0 ≤ decay := le_trans (by positivity) hgap.le
  apply integrable_exp_neg_mul_of_dist_sub_le_of_exponential_ball_growth
    (riemannianVolumeMeasure (I := I) (M := M) g) p (measure_ne_top _ _) hdecay hgap hball hρ
  simpa only [hdist] using hlower

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem integrable_exp_neg_mul_riemannianEDistOf [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (p : M) {q decay : ℝ} (hq : 0 ≤ q)
    (hRic : RicciBoundedBelow (I := I) g
      (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2)))
    (hgap : q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + Module.finrank ℝ E < decay) :
    Integrable (fun x => Real.exp (-decay * (riemannianEDistOf (I := I) g p x).toReal))
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  let cg : Bundle.ContinuousRiemannianMetric E (TangentSpace I : M → Type _) :=
    g.toContinuousRiemannianMetric
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨cg.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  have hcont : Continuous (fun x => riemannianEDistOf (I := I) g p x) := by
    simpa only [riemannianEDistOf] using
      DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist g p
  have hcontReal : Continuous (fun x => (riemannianEDistOf (I := I) g p x).toReal) :=
    ENNReal.continuousOn_toReal.comp_continuous hcont
      (fun x => riemannianEDistOf_ne_top (I := I) g p x)
  exact integrable_exp_neg_mul_of_riemannianEDistOf_sub_le g hcomplete p hq hRic hgap
    hcontReal.measurable.aemeasurable (offset := 0)
    (Filter.Eventually.of_forall fun x => by simp)

end DifferentialGeometry.Integral.Measure

end

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace DifferentialGeometry.Integral.Measure

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem integrable_sq_of_exp_riemannianDistance_bound
    [ConnectedSpace M] (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g) (p : M)
    {q a offset : ℝ} (hq : 0 ≤ q)
    (hRic : RicciBoundedBelow (I := I) g
      (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2)))
    (hgap : q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + Module.finrank ℝ E < 2 * a)
    {η : M → ℝ}
    (hη : AEStronglyMeasurable η (riemannianVolumeMeasure (I := I) (M := M) g))
    (hbound : ∀ᵐ x ∂riemannianVolumeMeasure (I := I) (M := M) g,
      |η x| ≤ Real.exp (-a * ((riemannianEDistOf (I := I) g p x).toReal - offset))) :
    Integrable (fun x => (η x) ^ 2) (riemannianVolumeMeasure (I := I) (M := M) g) := by
  have hexp := integrable_exp_neg_mul_riemannianEDistOf g hcomplete p hq hRic hgap
  have hmajor := hexp.const_mul (Real.exp (2 * a * offset))
  apply hmajor.mono (hη.pow 2)
  filter_upwards [hbound] with x hx
  have heta : (η x) ^ 2 ≤ Real.exp (-a *
      ((riemannianEDistOf (I := I) g p x).toReal - offset)) ^ 2 := by
    exact (sq_le_sq₀ (abs_nonneg _) (Real.exp_pos _).le).2 hx |>.trans' (by rw [sq_abs])
  have hrewrite : Real.exp (-a *
      ((riemannianEDistOf (I := I) g p x).toReal - offset)) ^ 2 =
      Real.exp (2 * a * offset) * Real.exp (-(2 * a) *
        (riemannianEDistOf (I := I) g p x).toReal) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
    abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
  exact heta.trans_eq hrewrite

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem integrable_mul_sq_of_exp_riemannianDistance_bound
    [ConnectedSpace M] (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g) (p : M)
    {q a offset : ℝ} (hq : 0 ≤ q)
    (hRic : RicciBoundedBelow (I := I) g
      (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2)))
    (hgap : q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + Module.finrank ℝ E < 2 * a)
    {η : M → ℝ}
    (hη : AEStronglyMeasurable η (riemannianVolumeMeasure (I := I) (M := M) g))
    (hbound : ∀ᵐ x ∂riemannianVolumeMeasure (I := I) (M := M) g,
      |η x| ≤ Real.exp (-a * ((riemannianEDistOf (I := I) g p x).toReal - offset)))
    {f : M → ℝ} (hf : AEStronglyMeasurable f (riemannianVolumeMeasure (I := I) (M := M) g))
    {K : ℝ} (hK : ∀ᵐ x ∂riemannianVolumeMeasure (I := I) (M := M) g, ‖f x‖ ≤ K) :
    Integrable (fun x => f x * (η x) ^ 2)
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
  (integrable_sq_of_exp_riemannianDistance_bound g hcomplete p hq hRic hgap hη hbound).bdd_mul hf hK

end DifferentialGeometry.Integral.Measure
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Measure/Riemannian/DistanceExponential.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Measure/Riemannian/ExponentialWeight.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace DifferentialGeometry.Integral.Measure

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_positive_smooth_exp_distance_weight_integrable_sq
    [ConnectedSpace M] (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g) (p : M)
    {q a : ℝ} (hq : 0 ≤ q)
    (hRic : RicciBoundedBelow (I := I) g
      (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2)))
    (hgap : q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + Module.finrank ℝ E < 2 * a) :
    ∃ η : C^∞⟮I, M; ℝ⟯,
      (∀ x, 0 < η x) ∧
      (∀ x, Real.exp (-a * ((riemannianEDistOf (I := I) g p x).toReal + 1)) ≤ η x ∧
        η x ≤ Real.exp (-a * ((riemannianEDistOf (I := I) g p x).toReal - 1))) ∧
      (∀ x, Tensor0SBundle.normSq0S g x 1
        (Geometry.Operator.differential1FormFun η x) ≤ 9 * a ^ 2 * (η x) ^ 2) ∧
      Integrable (fun x => (η x) ^ 2) (riemannianVolumeMeasure (I := I) (M := M) g) := by
  have ha : 0 ≤ a := by
    have hnonneg : 0 ≤ q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + Module.finrank ℝ E := by positivity
    linarith
  obtain ⟨η, hηpos, hηbounds, hηgrad⟩ := exists_positive_smooth_exp_distance_weight g p ha
  refine ⟨η, hηpos, hηbounds, hηgrad, ?_⟩
  have hηsmooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ (η : M → ℝ) := η.contMDiff
  apply integrable_sq_of_exp_riemannianDistance_bound g hcomplete p hq hRic hgap
    (η := (η : M → ℝ)) (offset := 1) hηsmooth.continuous.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    rw [abs_of_pos (hηpos x)]
    exact (hηbounds x).2

end DifferentialGeometry.Integral.Measure
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Measure/Riemannian/ExponentialWeight.lean ======
