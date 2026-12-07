-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Inverse/Derivative.lean, DifferentialGeometry/Analysis/Complex/Beltrami/Conformality.lean, DifferentialGeometry/Analysis/SpecialFunctions/Sqrt/GramDeterminant.lean, DifferentialGeometry/Geometry/Metric/Pullback/Regularization.lean, DifferentialGeometry/Geometry/Measure/Area/Regularization.lean, DifferentialGeometry/Geometry/Coordinates/Isothermal/PullbackBeltrami.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Calculus.Inverse.LocalInverse
import Mathlib.Tactic.LinearCombination
import Submission.DG.Analysis.Complex.Beltrami.LinearParts
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Submission.DG.Geometry.Metric.Pullback.Coefficients
import Submission.DG.Geometry.Metric.Construction.OpenCoefficients
import Submission.DG.Geometry.Metric.Pullback.Continuity
import Submission.DG.Geometry.Measure.Area.Manifold

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Inverse/Derivative.lean ======
section


section

noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace OpenPartialHomeomorph

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem fderiv_comp_symm_eq_id
    (e : OpenPartialHomeomorph E F) {z : F} (hz : z ∈ e.target)
    (he : DifferentiableAt ℝ e (e.symm z)) (hi : DifferentiableAt ℝ e.symm z) :
    (fderiv ℝ e (e.symm z)).comp (fderiv ℝ e.symm z) = ContinuousLinearMap.id ℝ F := by
  have hh := (he.hasFDerivAt.comp z hi.hasFDerivAt).fderiv
  have heq : (fun w => e (e.symm w)) =ᶠ[𝓝 z] id := e.eventually_right_inverse hz
  have hd := heq.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (fun w => e (e.symm w)) z = _ at hh
  rw [hh] at hd
  exact hd.trans fderiv_id

theorem fderiv_ne_zero_of_differentiable_symm [Nontrivial F]
    (e : OpenPartialHomeomorph E F) {z : F} (hz : z ∈ e.target)
    (he : DifferentiableAt ℝ e (e.symm z)) (hi : DifferentiableAt ℝ e.symm z) :
    fderiv ℝ e (e.symm z) ≠ 0 := by
  intro hzero
  have hh := e.fderiv_comp_symm_eq_id hz he hi
  rw [hzero, ContinuousLinearMap.zero_comp] at hh
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  have hc := congrArg (fun L : F →L[ℝ] F => L v) hh
  exact hv hc.symm

end OpenPartialHomeomorph

end

end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Inverse/Derivative.lean ======

-- ====== begin DifferentialGeometry/Analysis/Complex/Beltrami/Conformality.lean ======
section


section

noncomputable section
open scoped ComplexConjugate

namespace DifferentialGeometry.Analysis

theorem normSq_add_beltrami_mul_conj
    {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * b - c ^ 2) (z : ℂ) :
    (a + b + 2 * Real.sqrt (a * b - c ^ 2)) / 4 *
        Complex.normSq (z + beltramiCoefficient a b c * conj z) =
      a * z.re ^ 2 + 2 * c * z.re * z.im + b * z.im ^ 2 := by
  have hb : 0 < b := by nlinarith [sq_nonneg c]
  let d := Real.sqrt (a * b - c ^ 2)
  have hd : 0 < d := Real.sqrt_pos.mpr hdet
  have hd2 : d ^ 2 = a * b - c ^ 2 := Real.sq_sqrt hdet.le
  have hs : a + b + 2 * d ≠ 0 := (by positivity : 0 < a + b + 2 * d).ne'
  change (a + b + 2 * d) / 4 *
    Complex.normSq (z + (((a - b : ℝ) + (2 * c : ℝ) * Complex.I) /
      (a + b + 2 * d : ℝ)) * conj z) = _
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
  field_simp
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

end DifferentialGeometry.Analysis

namespace DifferentialGeometry.Analysis

theorem beltrami_eq_iff_metric_columns
    {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * b - c ^ 2) (u v : ℂ) :
    u + Complex.I * v = beltramiCoefficient a b c * (u - Complex.I * v) ↔
      v = ((c : ℂ) + Real.sqrt (a * b - c ^ 2) * Complex.I) / a * u := by
  have hb : 0 < b := by nlinarith [sq_nonneg c]
  let d := Real.sqrt (a * b - c ^ 2)
  let μ := beltramiCoefficient a b c
  let η : ℂ := ((c : ℂ) + d * Complex.I) / a
  have hd : 0 < d := Real.sqrt_pos.mpr hdet
  have hd2 : d ^ 2 = a * b - c ^ 2 := Real.sq_sqrt hdet.le
  have hs : a + b + 2 * d ≠ 0 := (by positivity : 0 < a + b + 2 * d).ne'
  have hμ : (1 - μ) + Complex.I * (1 + μ) * η = 0 := by
    apply Complex.ext <;>
      simp only [μ, beltramiCoefficient, η, d, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
        Complex.zero_re, Complex.zero_im]
    all_goals
      dsimp only [d] at hs hd2
      field_simp
      nlinarith
  have hne : 1 + μ ≠ 0 := by
    intro hh
    have heq : μ = -1 := eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using hh)
    have hn := norm_beltramiCoefficient_lt_one ha hdet
    change ‖μ‖ < 1 at hn
    rw [heq, norm_neg, norm_one] at hn
    exact (lt_irrefl _ hn)
  have hid : u + Complex.I * v - μ * (u - Complex.I * v) =
      (Complex.I * (1 + μ)) * (v - η * u) := by
    linear_combination u * hμ
  change u + Complex.I * v = μ * (u - Complex.I * v) ↔ v = η * u
  rw [← sub_eq_zero, hid, mul_eq_zero,
    or_iff_right (mul_ne_zero Complex.I_ne_zero hne), sub_eq_zero]

end DifferentialGeometry.Analysis

end

end

section

noncomputable section
open scoped ComplexConjugate

namespace DifferentialGeometry.Analysis

theorem metric_columns_iff_oriented_conformal_gram
    {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * b - c ^ 2) (u v : ℂ) :
    v = ((c : ℂ) + Real.sqrt (a * b - c ^ 2) * Complex.I) / a * u ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ Complex.normSq u = lam * a ∧ Complex.normSq v = lam * b ∧
        (conj u * v).re = lam * c ∧ 0 ≤ (conj u * v).im := by
  let d := Real.sqrt (a * b - c ^ 2)
  have hd : 0 < d := Real.sqrt_pos.mpr hdet
  have hd2 : d ^ 2 = a * b - c ^ 2 := Real.sq_sqrt hdet.le
  have ha0 : a ≠ 0 := ha.ne'
  have hn : Complex.normSq (((c : ℂ) + d * Complex.I) / a) = b / a := by
    rw [Complex.normSq_div, Complex.normSq_add_mul_I, Complex.normSq_ofReal]
    field_simp
    nlinarith
  constructor
  · intro hv
    refine ⟨Complex.normSq u / a, div_nonneg (Complex.normSq_nonneg u) ha.le, ?_, ?_, ?_, ?_⟩
    · field_simp
    · rw [hv, Complex.normSq_mul, hn]
      ring
    · rw [hv]
      have heq : conj u * (((c : ℂ) + d * Complex.I) / a * u) =
          ((Complex.normSq u : ℝ) : ℂ) * (((c : ℂ) + d * Complex.I) / a) := by
        rw [Complex.normSq_eq_conj_mul_self]
        ring
      rw [heq]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofReal_re,
        Complex.add_re, Complex.mul_re, Complex.I_re, mul_zero]
      ring
    · rw [hv]
      have heq : conj u * (((c : ℂ) + d * Complex.I) / a * u) =
          ((Complex.normSq u : ℝ) : ℂ) * (((c : ℂ) + d * Complex.I) / a) := by
        rw [Complex.normSq_eq_conj_mul_self]
        ring
      rw [heq]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofReal_im,
        Complex.add_im, Complex.I_im, mul_one, zero_mul, add_zero, zero_add]
      exact mul_nonneg (Complex.normSq_nonneg u) (div_nonneg hd.le ha.le)
  · rintro ⟨lam, hlam, hu, hv, hreal, him⟩
    have hsq : (conj u * v).im ^ 2 = (lam * d) ^ 2 := by
      have hnorm := Complex.normSq_mul (conj u) v
      rw [Complex.normSq_conj, hu, hv, Complex.normSq_apply, hreal] at hnorm
      nlinarith
    have himag : (conj u * v).im = lam * d := (sq_eq_sq₀ him (mul_nonneg hlam hd.le)).mp hsq
    have hpair : conj u * v = (lam : ℂ) * ((c : ℂ) + d * Complex.I) := by
      apply Complex.ext
      · simpa using hreal
      · simpa using himag
    by_cases hu0 : u = 0
    · subst u
      have hlam0 : lam = 0 := (mul_eq_zero.mp (by simpa using hu.symm)).resolve_right ha0
      have hv0 : v = 0 := Complex.normSq_eq_zero.mp (by rw [hv, hlam0, zero_mul])
      rw [hv0, mul_zero]
    · apply mul_left_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr hu0)
      rw [hpair]
      have hn : conj u * u = (lam : ℂ) * a := by
        rw [← Complex.normSq_eq_conj_mul_self, hu, Complex.ofReal_mul]
      change (lam : ℂ) * ((c : ℂ) + d * Complex.I) =
        conj u * (((c : ℂ) + d * Complex.I) / a * u)
      calc
        _ = ((c : ℂ) + d * Complex.I) / a * ((lam : ℂ) * a) := by
          field_simp [Complex.ofReal_ne_zero.mpr ha0]
        _ = ((c : ℂ) + d * Complex.I) / a * (conj u * u) := by rw [hn]
        _ = _ := by ring

theorem beltrami_eq_iff_oriented_conformal_gram
    {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * b - c ^ 2)
    (L : ℂ →L[ℝ] ℂ) :
    complexAntilinearPart L = beltramiCoefficient a b c * complexLinearPart L ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ Complex.normSq (L 1) = lam * a ∧
        Complex.normSq (L Complex.I) = lam * b ∧ (conj (L 1) * L Complex.I).re = lam * c ∧
          0 ≤ (conj (L 1) * L Complex.I).im := by
  have heq : complexAntilinearPart L = beltramiCoefficient a b c * complexLinearPart L ↔
      L 1 + Complex.I * L Complex.I =
        beltramiCoefficient a b c * (L 1 - Complex.I * L Complex.I) := by
    rw [complexAntilinearPart, complexLinearPart, ← mul_div_assoc]
    exact div_left_inj' (by norm_num : (2 : ℂ) ≠ 0)
  rw [heq, beltrami_eq_iff_metric_columns ha hdet]
  exact metric_columns_iff_oriented_conformal_gram ha hdet (L 1) (L Complex.I)

theorem beltrami_eq_iff_positive_conformal_gram
    {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * b - c ^ 2)
    (L : ℂ →L[ℝ] ℂ) (hL : L ≠ 0) :
    complexAntilinearPart L = beltramiCoefficient a b c * complexLinearPart L ↔
      ∃ lam : ℝ, 0 < lam ∧ Complex.normSq (L 1) = lam * a ∧
        Complex.normSq (L Complex.I) = lam * b ∧ (conj (L 1) * L Complex.I).re = lam * c ∧
          0 < (conj (L 1) * L Complex.I).im := by
  constructor
  · intro h
    obtain ⟨lam, hlam, h1, hI, hc, hi⟩ :=
      (beltrami_eq_iff_oriented_conformal_gram ha hdet L).mp h
    have hlam0 : lam ≠ 0 := by
      intro hz
      have hL1 : L 1 = 0 := Complex.normSq_eq_zero.mp (by rw [h1, hz, zero_mul])
      have hLI : L Complex.I = 0 := Complex.normSq_eq_zero.mp (by rw [hI, hz, zero_mul])
      apply hL
      ext z
      have he := apply_eq_complexLinearPart_mul_add_complexAntilinearPart_mul_conj L z
      simpa only [complexLinearPart, complexAntilinearPart, hL1, hLI, mul_zero,
        add_zero, sub_zero, zero_div, zero_add, zero_mul, zero_apply] using he
    have hp : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hlam0)
    have hnorm := Complex.normSq_mul (conj (L 1)) (L Complex.I)
    rw [Complex.normSq_conj, h1, hI, Complex.normSq_apply, hc] at hnorm
    have hj : 0 < (conj (L 1) * L Complex.I).im := by
      have hpos : 0 < lam ^ 2 * (a * b - c ^ 2) := mul_pos (sq_pos_of_pos hp) hdet
      nlinarith
    exact ⟨lam, hp, h1, hI, hc, hj⟩
  · rintro ⟨lam, hlam, h1, hI, hc, hi⟩
    exact (beltrami_eq_iff_oriented_conformal_gram ha hdet L).mpr
      ⟨lam, hlam.le, h1, hI, hc, hi.le⟩

end DifferentialGeometry.Analysis

end

end
end
-- ====== end DifferentialGeometry/Analysis/Complex/Beltrami/Conformality.lean ======

-- ====== begin DifferentialGeometry/Analysis/SpecialFunctions/Sqrt/GramDeterminant.lean ======
section


section

namespace Real

theorem sqrt_regularized_gram_sub_le
    {a b c δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ^ 2 ≤ a * b) (hδ : 0 ≤ δ) :
    0 ≤ Real.sqrt ((a + δ) * (b + δ) - c ^ 2) - Real.sqrt (a * b - c ^ 2) ∧
      Real.sqrt ((a + δ) * (b + δ) - c ^ 2) - Real.sqrt (a * b - c ^ 2) ≤
        Real.sqrt (δ * (a + b) + δ ^ 2) := by
  have hbase : 0 ≤ a * b - c ^ 2 := sub_nonneg.mpr hc
  have herr : 0 ≤ δ * (a + b) + δ ^ 2 := by positivity
  have heq : (a + δ) * (b + δ) - c ^ 2 = (a * b - c ^ 2) + (δ * (a + b) + δ ^ 2) := by ring
  rw [heq]
  refine ⟨sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith)), ?_⟩
  have hsq : Real.sqrt ((a * b - c ^ 2) + (δ * (a + b) + δ ^ 2)) ≤
      Real.sqrt (a * b - c ^ 2) + Real.sqrt (δ * (a + b) + δ ^ 2) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
    nlinarith [Real.sq_sqrt hbase, Real.sq_sqrt herr,
      mul_nonneg (Real.sqrt_nonneg (a * b - c ^ 2)) (Real.sqrt_nonneg (δ * (a + b) + δ ^ 2))]
  linarith

theorem sqrt_regularized_gram_sub_le_of_trace_le
    {a b c δ C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ^ 2 ≤ a * b)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hC : a + b ≤ C) :
    |Real.sqrt ((a + δ) * (b + δ) - c ^ 2) - Real.sqrt (a * b - c ^ 2)| ≤
      Real.sqrt δ * Real.sqrt (C + 1) := by
  have hh := sqrt_regularized_gram_sub_le ha hb hc hδ
  rw [abs_of_nonneg hh.1]
  apply hh.2.trans
  rw [← Real.sqrt_mul hδ]
  apply Real.sqrt_le_sqrt
  have hmul := mul_le_mul_of_nonneg_left hC hδ
  have hsq : δ ^ 2 ≤ δ := by nlinarith
  nlinarith

end Real

end
end
-- ====== end DifferentialGeometry/Analysis/SpecialFunctions/Sqrt/GramDeterminant.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Pullback/Regularization.lean ======
section


section

noncomputable section
open Set Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {V E H M : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_smoothMetric_regularized_pullback
    (g : SmoothRiemannianMetric I M) (Ω : TopologicalSpace.Opens V) {q : V → M}
    (hq : ContMDiffOn 𝓘(ℝ, V) I ∞ q Ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : SmoothRiemannianMetric 𝓘(ℝ, V) Ω,
      (∀ (x : Ω) (v w : V), h.inner x v w =
        pullbackMetricCoefficients g q x.1 v w + δ * inner ℝ v w) ∧
      ∀ (x : Ω) (v : V), δ * ‖v‖ ^ 2 ≤ h.inner x v v := by
  let A := pullbackMetricCoefficients g q
  let J : V →L[ℝ] V →L[ℝ] ℝ := by exact innerSL ℝ
  let B (x : V) : V →L[ℝ] V →L[ℝ] ℝ := A x + δ • J
  have hA : ContDiffOn ℝ ∞ A Ω := contDiffOn_pullback_metric_coefficients g Ω.isOpen hq
  have hsym (x : V) (hx : x ∈ Ω) (v w : V) : B x v w = B x w v := by
    change A x v w + δ * inner ℝ v w = A x w v + δ * inner ℝ w v
    rw [show A x v w = A x w v from g.symm _ _ _, real_inner_comm v w]
  have hpos (x : V) (hx : x ∈ Ω) (v : V) (hv : v ≠ 0) : 0 < B x v v := by
    have hbase : 0 ≤ A x v v := metric_inner_self_nonneg g (q x) _
    have hinner : 0 < inner ℝ v v := real_inner_self_pos.mpr hv
    change 0 < A x v v + δ * inner ℝ v v
    exact add_pos_of_nonneg_of_pos hbase (mul_pos hδ hinner)
  obtain ⟨h, hh⟩ := exists_smoothMetric_of_contDiffOn_bilinearField Ω B hsym hpos
    (hA.add contDiffOn_const)
  have hh' (x : Ω) (v w : V) : h.inner x v w = A x v w + δ * inner ℝ v w :=
    hh x v w
  refine ⟨h, hh', ?_⟩
  intro x v
  rw [hh']
  rw [real_inner_self_eq_norm_sq]
  exact le_add_of_nonneg_left (metric_inner_self_nonneg g (q x) _)

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Pullback/Regularization.lean ======

-- ====== begin DifferentialGeometry/Geometry/Measure/Area/Regularization.lean ======
section


section

noncomputable section
open Set Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def regularizedPullbackAreaDensity (g : SmoothRiemannianMetric I M) (q : ℂ → M)
    (δ : ℝ) (z : ℂ) : ℝ :=
  Real.sqrt ((pullbackMetricCoefficients g q z 1 1 + δ) *
    (pullbackMetricCoefficients g q z Complex.I Complex.I + δ) -
      (pullbackMetricCoefficients g q z 1 Complex.I) ^ 2)

theorem regularizedPullbackAreaDensity_zero (g : SmoothRiemannianMetric I M) (q : ℂ → M) :
    regularizedPullbackAreaDensity g q 0 = riemannianAreaDensity g q := by
  funext z
  simp only [regularizedPullbackAreaDensity, add_zero, riemannianAreaDensity, tangentTwoJacobian,
    pullbackMetricCoefficients_apply]

theorem regularizedPullbackAreaDensity_sub_le
    (g : SmoothRiemannianMetric I M) (q : ℂ → M) {δ : ℝ} (hδ : 0 ≤ δ) (z : ℂ) :
    0 ≤ regularizedPullbackAreaDensity g q δ z - riemannianAreaDensity g q z ∧
      regularizedPullbackAreaDensity g q δ z - riemannianAreaDensity g q z ≤
        Real.sqrt (δ * (pullbackMetricCoefficients g q z 1 1 +
          pullbackMetricCoefficients g q z Complex.I Complex.I) + δ ^ 2) := by
  have hgram := tangentTwoJacobian_sq g
    (mfderiv 𝓘(ℝ, ℂ) I q z (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) I q z Complex.I)
  apply Real.sqrt_regularized_gram_sub_le
    (metric_inner_self_nonneg g (q z) _) (metric_inner_self_nonneg g (q z) _) _ hδ
  have hs := sq_nonneg (tangentTwoJacobian g
    (mfderiv 𝓘(ℝ, ℂ) I q z (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) I q z Complex.I))
  rw [hgram] at hs
  exact sub_nonneg.mp hs

theorem continuousOn_regularizedPullbackAreaDensity
    (g : SmoothRiemannianMetric I M) {q : ℂ → M} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hq : ContMDiffOn 𝓘(ℝ, ℂ) I 1 q Ω) (δ : ℝ) :
    ContinuousOn (regularizedPullbackAreaDensity g q δ) Ω := by
  have hc := continuousOn_pullback_metric_coefficients_of_contMDiffOn_one g hΩ hq
  apply ContinuousOn.sqrt
  have h1 := (hc.clm_apply (continuousOn_const (c := (1 : ℂ)))).clm_apply
    (continuousOn_const (c := (1 : ℂ)))
  exact ((h1.add continuousOn_const).mul
    (((hc.clm_apply continuousOn_const).clm_apply continuousOn_const).add continuousOn_const)).sub
      (((hc.clm_apply continuousOn_const).clm_apply continuousOn_const).pow 2)

theorem exists_uniform_regularizedPullbackAreaDensity_bound
    (g : SmoothRiemannianMetric I M) {q : ℂ → M} {Ω K : Set ℂ} (hΩ : IsOpen Ω)
    (hq : ContMDiffOn 𝓘(ℝ, ℂ) I 1 q Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Icc (0 : ℝ) 1, ∀ z ∈ K,
      |regularizedPullbackAreaDensity g q δ z - riemannianAreaDensity g q z| ≤ C * Real.sqrt δ := by
  let A := pullbackMetricCoefficients g q
  have hc := continuousOn_pullback_metric_coefficients_of_contMDiffOn_one g hΩ hq
  have ht : ContinuousOn (fun z => A z 1 1 + A z Complex.I Complex.I) K :=
    (((hc.clm_apply continuousOn_const).clm_apply continuousOn_const).add
      ((hc.clm_apply continuousOn_const).clm_apply continuousOn_const)).mono hKΩ
  obtain ⟨B, hB⟩ := hK.bddAbove_image ht
  refine ⟨Real.sqrt (B + 1), Real.sqrt_nonneg _, ?_⟩
  intro δ hδ z hz
  have hgram := tangentTwoJacobian_sq g
    (mfderiv 𝓘(ℝ, ℂ) I q z (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) I q z Complex.I)
  have hdet : (A z 1 Complex.I) ^ 2 ≤ A z 1 1 * A z Complex.I Complex.I := by
    have hs := sq_nonneg (tangentTwoJacobian g
      (mfderiv 𝓘(ℝ, ℂ) I q z (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) I q z Complex.I))
    rw [hgram] at hs
    exact sub_nonneg.mp hs
  have hh := Real.sqrt_regularized_gram_sub_le_of_trace_le
    (metric_inner_self_nonneg g (q z) (mfderiv 𝓘(ℝ, ℂ) I q z (1 : ℂ)))
    (metric_inner_self_nonneg g (q z) (mfderiv 𝓘(ℝ, ℂ) I q z Complex.I))
    hdet hδ.1 hδ.2 (hB (mem_image_of_mem _ hz))
  simpa only [regularizedPullbackAreaDensity, riemannianAreaDensity, tangentTwoJacobian,
    A, pullbackMetricCoefficients_apply, mul_comm] using hh

theorem tendsto_integral_regularizedPullbackAreaDensity
    (g : SmoothRiemannianMetric I M) {q : ℂ → M} {Ω K : Set ℂ} (hΩ : IsOpen Ω)
    (hq : ContMDiffOn 𝓘(ℝ, ℂ) I 1 q Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    Tendsto (fun δ : ℝ => ∫ z in K, regularizedPullbackAreaDensity g q δ z)
      (𝓝[≥] (0 : ℝ)) (𝓝 (riemannianArea g q K)) := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_regularizedPullbackAreaDensity_bound g hΩ hq hK hKΩ
  have hI (δ : ℝ) : IntegrableOn (regularizedPullbackAreaDensity g q δ) K :=
    ((continuousOn_regularizedPullbackAreaDensity g hΩ hq δ).mono hKΩ).integrableOn_compact hK
  have harea : IntegrableOn (riemannianAreaDensity g q) K :=
    integrableOn_riemannianAreaDensity_of_contMDiffOn g hΩ hq hK hKΩ
  have hδ : ∀ᶠ δ : ℝ in 𝓝[≥] (0 : ℝ), δ ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with δ h0 h1
    exact ⟨h0, h1.le⟩
  have hnorm : ∀ᶠ δ : ℝ in 𝓝[≥] (0 : ℝ),
      ‖(∫ z in K, regularizedPullbackAreaDensity g q δ z) - riemannianArea g q K‖ ≤
        C * Real.sqrt δ * volume.real K := by
    filter_upwards [hδ] with δ hδ
    rw [riemannianArea, ← integral_sub (hI δ) harea]
    exact norm_setIntegral_le_of_norm_le_const hK.measure_lt_top (fun z hz => by
      simpa only [Real.norm_eq_abs] using hbound δ hδ z hz)
  have hlim : Tendsto (fun δ : ℝ => C * Real.sqrt δ * volume.real K)
      (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
    have hs : Tendsto Real.sqrt (𝓝[≥] (0 : ℝ)) (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    have hh := hs.const_mul C
    simpa only [Real.sqrt_zero, mul_zero, zero_mul] using hh.mul_const (volume.real K)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hnorm hlim)

theorem exists_pos_integral_regularizedPullbackAreaDensity_lt
    (g : SmoothRiemannianMetric I M) {q : ℂ → M} {Ω K : Set ℂ} (hΩ : IsOpen Ω)
    (hq : ContMDiffOn 𝓘(ℝ, ℂ) I 1 q Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      (∫ z in K, regularizedPullbackAreaDensity g q δ z) < riemannianArea g q K + ε := by
  have hlim := (tendsto_integral_regularizedPullbackAreaDensity g hΩ hq hK hKΩ).mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝[≥] (0 : ℝ) from nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hh := hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, harea⟩ := (hpos.and hh).exists
  exact ⟨δ, hδ, harea⟩

end DifferentialGeometry.Geometry

end

end

section

noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem regularizedPullbackAreaDensity_eq_sqrt_metric_gram
    (g : SmoothRiemannianMetric I M) {q : ℂ → M} (Ω : TopologicalSpace.Opens ℂ)
    (h : SmoothRiemannianMetric 𝓘(ℝ, ℂ) Ω) (δ : ℝ)
    (heq : ∀ (x : Ω) (v w : ℂ), h.inner x v w =
      pullbackMetricCoefficients g q x.1 v w + δ * inner ℝ v w) (z : Ω) :
    regularizedPullbackAreaDensity g q δ z.1 =
      Real.sqrt (h.inner z (1 : ℂ) (1 : ℂ) * h.inner z Complex.I Complex.I -
        h.inner z (1 : ℂ) Complex.I ^ 2) := by
  rw [heq, heq, heq]
  norm_num [regularizedPullbackAreaDensity, Complex.inner, RCLike.inner_apply]

theorem exists_regularized_pullback_disk_metric_area_lt
    (g : SmoothRiemannianMetric I M) {q : ℂ → M} (Ω : TopologicalSpace.Opens ℂ)
    (hq : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ q Ω)
    (hD : Metric.closedBall (0 : ℂ) 1 ⊆ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (h : SmoothRiemannianMetric 𝓘(ℝ, ℂ) Ω), 0 < δ ∧
      (∀ (x : Ω) (v w : ℂ), h.inner x v w =
        pullbackMetricCoefficients g q x.1 v w + δ * inner ℝ v w) ∧
      (∀ (x : Ω) (v : ℂ), δ * ‖v‖ ^ 2 ≤ h.inner x v v) ∧
      (∫ z in Metric.closedBall (0 : ℂ) 1, regularizedPullbackAreaDensity g q δ z) <
        riemannianArea g q (Metric.closedBall 0 1) + ε := by
  obtain ⟨δ, hδ, harea⟩ := exists_pos_integral_regularizedPullbackAreaDensity_lt
    g Ω.isOpen (hq.of_le (by norm_cast)) (isCompact_closedBall (0 : ℂ) 1) hD hε
  obtain ⟨h, heq, hbound⟩ := exists_smoothMetric_regularized_pullback g Ω hq hδ
  exact ⟨δ, h, hδ, heq, hbound, harea⟩

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/Measure/Area/Regularization.lean ======

-- ====== begin DifferentialGeometry/Geometry/Coordinates/Isothermal/PullbackBeltrami.lean ======
section


section

noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry
open DifferentialGeometry.Analysis

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def pullbackBeltramiCoefficient (g : SmoothRiemannianMetric I M) (q : ℂ → M)
    (δ : ℝ) (z : ℂ) : ℂ :=
  beltramiCoefficient (pullbackMetricCoefficients g q z 1 1 + δ)
    (pullbackMetricCoefficients g q z Complex.I Complex.I + δ)
    (pullbackMetricCoefficients g q z 1 Complex.I)

theorem regularized_pullback_gram_pos
    (g : SmoothRiemannianMetric I M) (q : ℂ → M) {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    0 < (pullbackMetricCoefficients g q z 1 1 + δ) *
      (pullbackMetricCoefficients g q z Complex.I Complex.I + δ) -
        (pullbackMetricCoefficients g q z 1 Complex.I) ^ 2 := by
  have ha := metric_inner_self_nonneg g (q z) (mfderiv 𝓘(ℝ, ℂ) I q z (1 : ℂ))
  have hb := metric_inner_self_nonneg g (q z) (mfderiv 𝓘(ℝ, ℂ) I q z Complex.I)
  have hgram := tangentTwoJacobian_sq g
    (mfderiv 𝓘(ℝ, ℂ) I q z (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) I q z Complex.I)
  have hs := sq_nonneg (tangentTwoJacobian g
    (mfderiv 𝓘(ℝ, ℂ) I q z (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) I q z Complex.I))
  rw [hgram] at hs
  simp only [pullbackMetricCoefficients_apply]
  nlinarith [sq_pos_of_pos hδ]

theorem norm_pullbackBeltramiCoefficient_lt_one
    (g : SmoothRiemannianMetric I M) (q : ℂ → M) {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    ‖pullbackBeltramiCoefficient g q δ z‖ < 1 :=
  norm_beltramiCoefficient_lt_one
    (add_pos_of_nonneg_of_pos (metric_inner_self_nonneg g (q z) _) hδ)
    (regularized_pullback_gram_pos g q hδ z)

theorem contDiffOn_pullbackBeltramiCoefficient
    (g : SmoothRiemannianMetric I M) {q : ℂ → M} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hq : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ q Ω) {δ : ℝ} (hδ : 0 < δ) :
    ContDiffOn ℝ ∞ (pullbackBeltramiCoefficient g q δ) Ω := by
  have hA := contDiffOn_pullback_metric_coefficients g hΩ hq
  apply contDiffOn_beltramiCoefficient
    (((hA.clm_apply contDiffOn_const).clm_apply contDiffOn_const).add contDiffOn_const)
    (((hA.clm_apply contDiffOn_const).clm_apply contDiffOn_const).add contDiffOn_const)
    ((hA.clm_apply contDiffOn_const).clm_apply contDiffOn_const)
  · exact fun z _ => add_pos_of_nonneg_of_pos (metric_inner_self_nonneg g (q z) _) hδ
  · exact fun z _ => regularized_pullback_gram_pos g q hδ z

theorem continuousOn_pullbackBeltramiCoefficient
    (g : SmoothRiemannianMetric I M) {q : ℂ → M} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hq : ContMDiffOn 𝓘(ℝ, ℂ) I 1 q Ω) {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (pullbackBeltramiCoefficient g q δ) Ω := by
  have hc := continuousOn_pullback_metric_coefficients_of_contMDiffOn_one g hΩ hq
  have hA : ContDiffOn ℝ 0 (pullbackMetricCoefficients g q) Ω := contDiffOn_zero.mpr hc
  have hh : ContDiffOn ℝ 0 (pullbackBeltramiCoefficient g q δ) Ω := by
    apply contDiffOn_beltramiCoefficient
      (((hA.clm_apply contDiffOn_const).clm_apply contDiffOn_const).add contDiffOn_const)
      (((hA.clm_apply contDiffOn_const).clm_apply contDiffOn_const).add contDiffOn_const)
      ((hA.clm_apply contDiffOn_const).clm_apply contDiffOn_const)
    · exact fun z _ => add_pos_of_nonneg_of_pos (metric_inner_self_nonneg g (q z) _) hδ
    · exact fun z _ => regularized_pullback_gram_pos g q hδ z
  exact hh.continuousOn

theorem exists_uniform_norm_pullbackBeltramiCoefficient_lt_one
    (g : SmoothRiemannianMetric I M) {q : ℂ → M} {Ω K : Set ℂ} (hΩ : IsOpen Ω)
    (hq : ContMDiffOn 𝓘(ℝ, ℂ) I 1 q Ω) {δ : ℝ} (hδ : 0 < δ)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ z ∈ K, ‖pullbackBeltramiCoefficient g q δ z‖ ≤ k := by
  by_cases hne : K.Nonempty
  · have hc := (continuousOn_pullbackBeltramiCoefficient g hΩ hq hδ).norm.mono hKΩ
    obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne hc
    exact ⟨‖pullbackBeltramiCoefficient g q δ x‖, norm_nonneg _,
      norm_pullbackBeltramiCoefficient_lt_one g q hδ x, fun z hz => hmax hz⟩
  · exact ⟨0, le_rfl, zero_lt_one, fun z hz => (hne ⟨z, hz⟩).elim⟩

theorem exists_neighborhood_uniform_norm_pullbackBeltramiCoefficient_lt_one
    (g : SmoothRiemannianMetric I M) {q : ℂ → M} {Ω K : Set ℂ} (hΩ : IsOpen Ω)
    (hq : ContMDiffOn 𝓘(ℝ, ℂ) I 1 q Ω) {δ : ℝ} (hδ : 0 < δ)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ ε k : ℝ, 0 < ε ∧ 0 ≤ k ∧ k < 1 ∧ Metric.cthickening ε K ⊆ Ω ∧
      ∀ z ∈ Metric.cthickening ε K, ‖pullbackBeltramiCoefficient g q δ z‖ ≤ k := by
  obtain ⟨ε, hε, hsub⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  obtain ⟨k, hk, hk1, hbound⟩ := exists_uniform_norm_pullbackBeltramiCoefficient_lt_one
    g hΩ hq hδ (hK.cthickening (r := ε)) hsub
  exact ⟨ε, k, hε, hk, hk1, hsub, hbound⟩

end DifferentialGeometry.Geometry

end

end

section

noncomputable section
open Set Manifold
open scoped Topology ContDiff Manifold ComplexConjugate

namespace DifferentialGeometry.Geometry
open DifferentialGeometry.Analysis

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem quadratic_complex_basis
    (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (hB : ∀ v w, B v w = B w v) (z : ℂ) :
    B z z = B 1 1 * z.re ^ 2 + 2 * B 1 Complex.I * z.re * z.im +
      B Complex.I Complex.I * z.im ^ 2 := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hz]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hB Complex.I 1]
  ring

theorem regularized_pullback_normSq_beltrami_factor
    (g : SmoothRiemannianMetric I M) (q : ℂ → M) {δ : ℝ} (hδ : 0 < δ) (x z : ℂ) :
    ((pullbackMetricCoefficients g q x 1 1 + δ) +
      (pullbackMetricCoefficients g q x Complex.I Complex.I + δ) +
        2 * regularizedPullbackAreaDensity g q δ x) / 4 *
      Complex.normSq (z + pullbackBeltramiCoefficient g q δ x * conj z) =
        pullbackMetricCoefficients g q x z z + δ * inner ℝ z z := by
  let A := pullbackMetricCoefficients g q x
  have hidentity := normSq_add_beltrami_mul_conj
    (add_pos_of_nonneg_of_pos (metric_inner_self_nonneg g (q x) _) hδ)
    (regularized_pullback_gram_pos g q hδ x) z
  change _ = A z z + δ * inner ℝ z z
  rw [quadratic_complex_basis A (fun v w => g.symm _ _ _) z]
  have hinner : inner ℝ z z = z.re ^ 2 + z.im ^ 2 := by
    simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hinner]
  dsimp only [pullbackBeltramiCoefficient, regularizedPullbackAreaDensity]
  calc
    _ = (A 1 1 + δ) * z.re ^ 2 + 2 * A 1 Complex.I * z.re * z.im +
        (A Complex.I Complex.I + δ) * z.im ^ 2 := hidentity
    _ = _ := by ring

theorem beltrami_eq_iff_conformal_regularized_pullback
    (g : SmoothRiemannianMetric I M) (q : ℂ → M) {δ : ℝ} (hδ : 0 < δ) (x : ℂ)
    (L : ℂ →L[ℝ] ℂ) :
    complexAntilinearPart L = pullbackBeltramiCoefficient g q δ x * complexLinearPart L ↔
      ∃ lam : ℝ, 0 ≤ lam ∧
        (∀ z : ℂ, Complex.normSq (L z) = lam *
          (pullbackMetricCoefficients g q x z z + δ * inner ℝ z z)) ∧
        0 ≤ (conj (L 1) * L Complex.I).im := by
  let A := pullbackMetricCoefficients g q x
  have ha : 0 < A 1 1 + δ := add_pos_of_nonneg_of_pos (metric_inner_self_nonneg g (q x) _) hδ
  have heq := beltrami_eq_iff_oriented_conformal_gram ha
    (regularized_pullback_gram_pos g q hδ x) L
  change complexAntilinearPart L = beltramiCoefficient (A 1 1 + δ)
    (A Complex.I Complex.I + δ) (A 1 Complex.I) * complexLinearPart L ↔ _
  rw [heq]
  constructor
  · rintro ⟨lam, hlam, h1, hI, hc, hi⟩
    refine ⟨lam, hlam, ?_, hi⟩
    intro z
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by apply Complex.ext <;> simp
    have hLz : L z = z.re • L 1 + z.im • L Complex.I := by
      conv_lhs => rw [hz, map_add, map_smul, map_smul]
    have hgram : Complex.normSq (L z) =
        Complex.normSq (L 1) * z.re ^ 2 + 2 * (conj (L 1) * L Complex.I).re * z.re * z.im +
          Complex.normSq (L Complex.I) * z.im ^ 2 := by
      rw [hLz]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.smul_re,
        Complex.smul_im, smul_eq_mul, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [hgram, h1, hI, hc, quadratic_complex_basis A (fun v w => g.symm _ _ _) z]
    have hzz : inner ℝ z z = z.re ^ 2 + z.im ^ 2 := by
      simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [hzz]
    ring
  · rintro ⟨lam, hlam, hnorm, hi⟩
    change ∀ z : ℂ, Complex.normSq (L z) = lam * (A z z + δ * inner ℝ z z) at hnorm
    have h1 := hnorm 1
    have hI := hnorm Complex.I
    have hsum := hnorm (1 + Complex.I)
    have h11 : inner ℝ (1 : ℂ) 1 = 1 := by simp
    have hII : inner ℝ Complex.I Complex.I = 1 := by simp
    have hsumI : inner ℝ (1 + Complex.I) (1 + Complex.I) = 2 := by
      norm_num [Complex.inner, Complex.sq_norm, Complex.normSq_apply]
    rw [h11, mul_one] at h1
    rw [hII, mul_one] at hI
    rw [hsumI] at hsum
    have hcross : (conj (L 1) * L Complex.I).re = lam * A 1 Complex.I := by
      rw [map_add] at hsum
      simp only [map_add, add_apply, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.conj_re, Complex.conj_im] at hsum h1 hI ⊢
      have hs : A Complex.I 1 = A 1 Complex.I := g.symm _ _ _
      rw [hs] at hsum
      nlinarith
    exact ⟨lam, hlam, h1, hI, hcross, hi⟩

theorem beltrami_eq_iff_conformal_regularized_metric
    (g : SmoothRiemannianMetric I M) (q : ℂ → M) (Ω : TopologicalSpace.Opens ℂ)
    (h : SmoothRiemannianMetric 𝓘(ℝ, ℂ) Ω) {δ : ℝ} (hδ : 0 < δ)
    (heq : ∀ (x : Ω) (v w : ℂ), h.inner x v w =
      pullbackMetricCoefficients g q x.1 v w + δ * inner ℝ v w)
    (x : Ω) (L : ℂ →L[ℝ] ℂ) :
    complexAntilinearPart L = pullbackBeltramiCoefficient g q δ x.1 * complexLinearPart L ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ (∀ z : ℂ, Complex.normSq (L z) = lam * h.inner x z z) ∧
        0 ≤ (conj (L 1) * L Complex.I).im := by
  simp_rw [heq]
  exact beltrami_eq_iff_conformal_regularized_pullback g q hδ x.1 L

theorem beltrami_eq_iff_positive_conformal_regularized_metric
    (g : SmoothRiemannianMetric I M) (q : ℂ → M) (Ω : TopologicalSpace.Opens ℂ)
    (h : SmoothRiemannianMetric 𝓘(ℝ, ℂ) Ω) {δ : ℝ} (hδ : 0 < δ)
    (heq : ∀ (x : Ω) (v w : ℂ), h.inner x v w =
      pullbackMetricCoefficients g q x.1 v w + δ * inner ℝ v w)
    (x : Ω) (L : ℂ →L[ℝ] ℂ) (hL : L ≠ 0) :
    complexAntilinearPart L = pullbackBeltramiCoefficient g q δ x.1 * complexLinearPart L ↔
      ∃ lam : ℝ, 0 < lam ∧ (∀ z : ℂ, Complex.normSq (L z) = lam * h.inner x z z) ∧
        0 < (conj (L 1) * L Complex.I).im := by
  constructor
  · intro hBeltrami
    obtain ⟨lam, hlam, hnorm, hi⟩ :=
      (beltrami_eq_iff_conformal_regularized_metric g q Ω h hδ heq x L).mp hBeltrami
    have hlam0 : lam ≠ 0 := by
      intro hz
      apply hL
      ext z
      exact Complex.normSq_eq_zero.mp (by rw [hnorm z, hz, zero_mul])
    have hp : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hlam0)
    have ha := add_pos_of_nonneg_of_pos
      (metric_inner_self_nonneg g (q x) (mfderiv 𝓘(ℝ, ℂ) I q x (1 : ℂ))) hδ
    have hpos := (beltrami_eq_iff_positive_conformal_gram ha
      (regularized_pullback_gram_pos g q hδ x) L hL).mp hBeltrami
    exact ⟨lam, hp, hnorm, hpos.choose_spec.2.2.2.2⟩
  · rintro ⟨lam, hlam, hnorm, hi⟩
    exact (beltrami_eq_iff_conformal_regularized_metric g q Ω h hδ heq x L).mpr
      ⟨lam, hlam.le, hnorm, hi.le⟩

end DifferentialGeometry.Geometry

end

end

section

noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology Manifold

namespace DifferentialGeometry.Geometry
open DifferentialGeometry.Analysis

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_conformal_inverse_of_regularized_metric_beltrami
    (g : SmoothRiemannianMetric I M) (q : ℂ → M) (Ω : TopologicalSpace.Opens ℂ)
    (h : SmoothRiemannianMetric 𝓘(ℝ, ℂ) Ω) {δ : ℝ} (hδ : 0 < δ)
    (hinner : ∀ (x : Ω) (ξ ζ : ℂ), h.inner x ξ ζ =
      pullbackMetricCoefficients g q x.1 ξ ζ + δ * inner ℝ ξ ζ)
    (e : OpenPartialHomeomorph ℂ ℂ) (hes : e.source ⊆ Ω)
    (he : DifferentiableOn ℝ e e.source) (hei : DifferentiableOn ℝ e.symm e.target)
    (hBel : ∀ z ∈ e.source, complexAntilinearPart (fderiv ℝ e z) =
      pullbackBeltramiCoefficient g q δ z * complexLinearPart (fderiv ℝ e z)) :
    ∀ (z : ℂ) (hz : z ∈ e.target), ∃ lam : ℝ, 0 < lam ∧ ∀ ξ : ℂ,
      h.inner ⟨e.symm z, hes (e.map_target hz)⟩
        (fderiv ℝ e.symm z ξ) (fderiv ℝ e.symm z ξ) = lam * Complex.normSq ξ := by
  intro z hz
  have hx := e.map_target hz
  have hfd := he.differentiableAt (e.open_source.mem_nhds hx)
  have hid := hei.differentiableAt (e.open_target.mem_nhds hz)
  have hnon := e.fderiv_ne_zero_of_differentiable_symm hz hfd hid
  obtain ⟨lam, hlam, hnorm, _⟩ :=
    (beltrami_eq_iff_positive_conformal_regularized_metric g q Ω h hδ hinner
      ⟨e.symm z, hes hx⟩ (fderiv ℝ e (e.symm z)) hnon).mp (hBel _ hx)
  refine ⟨lam⁻¹, inv_pos.mpr hlam, ?_⟩
  intro ξ
  have hLK := congrArg (fun L : ℂ →L[ℝ] ℂ => L ξ) (e.fderiv_comp_symm_eq_id hz hfd hid)
  have hh := hnorm (fderiv ℝ e.symm z ξ)
  change Complex.normSq ((fderiv ℝ e (e.symm z)) (fderiv ℝ e.symm z ξ)) = _ at hh
  change (fderiv ℝ e (e.symm z)) (fderiv ℝ e.symm z ξ) = ξ at hLK
  rw [hLK] at hh
  rw [hh, ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/Coordinates/Isothermal/PullbackBeltrami.lean ======
