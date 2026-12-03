import Submission.Obl.k4_general_parent_projected_layers.Signal
import Submission.Obl.k4_stable_native_signal_oscillation.GoodSet

namespace Submission.Obl.k4_general_parent_projected_layers

open Set MeasureTheory

noncomputable section

def GoodLine (K : ℝ) (P : MvPolynomial (Fin 4) ℝ) (b : Fin 6 → ℝ) : Prop :=
  |b 0| + |b 1| + |b 3| + |b 4| ≤ K ∧
    (∀ t ∈ Icc (0 : ℝ) 1, |signal P b t| ≤ K) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, |signal (MvPolynomial.pderiv 3 P) b t| ≤ K) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, |signal (MvPolynomial.pderiv 3 (MvPolynomial.pderiv 3 P)) b t| ≤ K)

theorem measurableSet_goodLine {α : Type*} [MeasurableSpace α] {b : α → Fin 6 → ℝ}
    (hb : Measurable b) (K : ℝ) (P : MvPolynomial (Fin 4) ℝ) :
    MeasurableSet {l | GoodLine K P (b l)} := by
  have he (i : Fin 6) := (measurable_pi_apply i).comp hb
  have hbase : MeasurableSet {l | |b l 0| + |b l 1| + |b l 3| + |b l 4| ≤ K} :=
    measurableSet_le ((((he 0).abs.add (he 1).abs).add (he 3).abs).add (he 4).abs) measurable_const
  exact hbase.inter ((measurableSet_signal_bound hb P K).inter
    ((measurableSet_signal_bound hb (MvPolynomial.pderiv 3 P) K).inter
      (measurableSet_signal_bound hb (MvPolynomial.pderiv 3 (MvPolynomial.pderiv 3 P)) K)))

theorem ae_goodLine_of_data {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (μ : Measure (α × ℝ))
    (b : α → Fin 6 → ℝ) (K : ℝ) (P : MvPolynomial (Fin 4) ℝ)
    (hdom : μ ≤ ENNReal.ofReal K • (ν.prod volume))
    (hbase : ∀ᵐ l ∂ν, |b l 0| + |b l 1| + |b l 3| + |b l 4| ≤ K)
    (hjet : ∀ᵐ p ∂μ, ∀ t ∈ Icc (0 : ℝ) 1,
      |signal P (b p.1) t| ≤ K ∧ |signal (MvPolynomial.pderiv 3 P) (b p.1) t| ≤ K ∧
        |signal (MvPolynomial.pderiv 3 (MvPolynomial.pderiv 3 P)) (b p.1) t| ≤ K) :
    ∀ᵐ p ∂μ, GoodLine K P (b p.1) := by
  have hprod : ∀ᵐ p : α × ℝ ∂ν.prod volume,
      |b p.1 0| + |b p.1 1| + |b p.1 3| + |b p.1 4| ≤ K :=
    Measure.quasiMeasurePreserving_fst.ae hbase
  have hsmul : ∀ᵐ p : α × ℝ ∂ENNReal.ofReal K • (ν.prod volume),
      |b p.1 0| + |b p.1 1| + |b p.1 3| + |b p.1 4| ≤ K := Measure.ae_smul_measure hprod (ENNReal.ofReal K)
  filter_upwards [ae_mono hdom hsmul, hjet] with p hb hp
  exact ⟨hb, fun t ht => (hp t ht).1, fun t ht => (hp t ht).2.1, fun t ht => (hp t ht).2.2⟩

theorem GoodLine.base_coeff_bounds {K : ℝ} {P : MvPolynomial (Fin 4) ℝ} {b : Fin 6 → ℝ}
    (h : GoodLine K P b) : |b 0| ≤ K ∧ |b 1| ≤ K ∧ |b 3| ≤ K ∧ |b 4| ≤ K := by
  have h0 := abs_nonneg (b 0)
  have h1 := abs_nonneg (b 1)
  have h3 := abs_nonneg (b 3)
  have h4 := abs_nonneg (b 4)
  exact ⟨by linarith [h.1], by linarith [h.1], by linarith [h.1], by linarith [h.1]⟩

def incidencePoint {α : Type*} (b : α → Fin 6 → ℝ) (p : α × ℝ) :
    EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (point (b p.1) p.2)

theorem measurable_incidencePoint {α : Type*} [MeasurableSpace α]
    {b : α → Fin 6 → ℝ} (hb : Measurable b) : Measurable (incidencePoint b) := by
  unfold incidencePoint point
  fun_prop

theorem measurable_incidenceSignal {α : Type*} [MeasurableSpace α]
    {b : α → Fin 6 → ℝ} (hb : Measurable b) (P : MvPolynomial (Fin 4) ℝ) :
    Measurable (fun p : α × ℝ => signal P (b p.1) p.2) := by
  apply P.continuous_eval.measurable.comp
  unfold point
  fun_prop

/-- The native base norm has a fixed subpower bound; hidden positions and
velocities never enter it. -/
theorem GoodLine.nativeBase_bound {K : ℝ} {P : MvPolynomial (Fin 4) ℝ} {b : Fin 6 → ℝ}
    (hK : 1 ≤ K) (hb : GoodLine K P b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖Submission.Obl.k4_stable_native_signal_oscillation.nativeBase (WithLp.toLp 2 (point b t))‖ ≤ 8 * K := by
  have h0 := hb.base_coeff_bounds
  have ht1 : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
  have hZ : |b 0 + t * b 3| ≤ 2 * K := by
    calc
      _ ≤ |b 0| + |t| * |b 3| := by rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ K + 1 * K := add_le_add h0.1 (mul_le_mul ht1 h0.2.2.1 (abs_nonneg _) zero_le_one)
      _ = _ := by ring
  have hY : |b 1 + t * b 4| ≤ 2 * K := by
    calc
      _ ≤ |b 1| + |t| * |b 4| := by rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ K + 1 * K := add_le_add h0.2.1 (mul_le_mul ht1 h0.2.2.2 (abs_nonneg _) zero_le_one)
      _ = _ := by ring
  have hn := Submission.Obl.k4_scalar_coefficient_clustering.coeff_norm_le_abs_add
    (Submission.Obl.k4_stable_native_signal_oscillation.nativeBase (WithLp.toLp 2 (point b t)))
  change ‖_‖ ≤ |t| + |b 0 + t * b 3| + |b 1 + t * b 4| at hn
  linarith

/-- A regular true fit and the original bounded native signal supply the
native kernel's good-set conditions with a fixed subpower parameter. -/
theorem native_good_of_true_fit {K a : ℝ} {P F : MvPolynomial (Fin 4) ℝ}
    {b : Fin 6 → ℝ} {t : ℝ} (hK : 1 ≤ K) (ha : 0 < a)
    (hP : P.totalDegree ≤ 2) (hF : F.totalDegree ≤ 2)
    (hb : GoodLine K P b) (ht : t ∈ Icc (0 : ℝ) 1)
    (hval : |signal F b t| ≤ K * a)
    (hlo : K⁻¹ ≤ |signal (MvPolynomial.pderiv 3 F) b t|)
    (hhi : |signal (MvPolynomial.pderiv 3 F) b t| ≤ K)
    (hsecond : |signal (MvPolynomial.pderiv 3 (MvPolynomial.pderiv 3 F)) b t| ≤ K / a) :
    WithLp.toLp 2 (point b t) ∈
      Submission.Obl.k4_stable_native_signal_oscillation.goodSet (8 * K) a F P := by
  have hK0 : 0 < K := by linarith
  have hcurvF : |Submission.Obl.k4_quadratic_atlas_normalization.curvature F 3| ≤ K / a := by
    simpa only [signal, Submission.Obl.k4_quadratic_atlas_normalization.second_pderiv_eq_curvature F hF,
      MvPolynomial.eval_C] using hsecond
  have hcurvP : |Submission.Obl.k4_quadratic_atlas_normalization.curvature P 3| ≤ K := by
    simpa only [signal, Submission.Obl.k4_quadratic_atlas_normalization.second_pderiv_eq_curvature P hP,
      MvPolynomial.eval_C] using hb.2.2.2 t ht
  refine ⟨hb.nativeBase_bound hK ht, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hval.trans (by nlinarith)
  · apply le_trans ?_ hlo
    exact inv_anti₀ hK0 (by linarith)
  · exact hhi.trans (by linarith)
  · exact hcurvF.trans (div_le_div_of_nonneg_right (by linarith : K ≤ 8 * K) ha.le)
  · exact (hb.2.1 t ht).trans (by linarith)
  · exact (hb.2.2.1 t ht).trans (by linarith)
  · exact hcurvP.trans (by linarith)

end

end Submission.Obl.k4_general_parent_projected_layers
