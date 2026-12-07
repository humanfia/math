import Submission.Obl.Root.WeakJacobianEnergy
import Submission.Obl.Root.WeakTransportPairing
import Submission.Obl.Root.NormalizationBounds
import Submission.Obl.Entropy__continuous_jacobian_of_l2_limit.GaussianDensity

/-! Gaussian finite-difference energy for an already bi-Lipschitz transport. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.Root.WeakJacobianEnergy

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ
local notation "γ" => stdGaussian E

lemma trace_le_dim_mul_norm (A : Mat) : A.trace ≤ m*‖A‖ := by
  have he (i : Fin m) : A i i ≤ ‖A‖ := by
    let v : E := PiLp.single 2 i 1
    have hn := A.l2_opNorm_mulVec v
    have hc := PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin m) ℝ).symm (A *ᵥ v)) i
    have hv : ‖v‖ = 1 := by simp [v]
    rw [hv, mul_one] at hn
    have he : ((EuclideanSpace.equiv (Fin m) ℝ).symm (A *ᵥ v)) i = A i i := by
      simp [v]
    rw [he] at hc
    exact (le_abs_self _).trans (hc.trans hn)
  have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => he i)
  simpa only [Matrix.trace, Matrix.diag_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] using hh

lemma aestronglyMeasurable_matrix_inv {μ : Measure E} {J : E → Mat}
    (hJ : AEStronglyMeasurable J μ) : AEStronglyMeasurable (fun x => (J x)⁻¹) μ := by
  have hd : AEStronglyMeasurable (fun x => (J x).det) μ :=
    continuous_id.matrix_det.comp_aestronglyMeasurable hJ
  have ha : AEStronglyMeasurable (fun x => (J x).adjugate) μ :=
    continuous_id.matrix_adjugate.comp_aestronglyMeasurable hJ
  have hi : AEStronglyMeasurable (fun x => (J x).det⁻¹) μ :=
    hd.aemeasurable.inv.aestronglyMeasurable
  convert! hi.smul ha using 1
  ext x i j
  simp [Matrix.inv_def, Ring.inverse_eq_inv]

lemma integrable_score_translate {μ : Measure E} [IsFiniteMeasure μ]
    {F : E → E} {V : E → ℝ} {K B : NNReal} (hF : LipschitzWith K F)
    (hDV : LipschitzWith B (fderiv ℝ V)) (h2 : MemLp (fun x : E => x) 2 μ) (h : E) :
    Integrable (fun x => fderiv ℝ V (F x) (F (x+h))) μ := by
  have hD2 := LipschitzDensityIBP.memLp_of_lipschitz (hDV.comp hF) h2
  have hF2 := LipschitzDensityIBP.memLp_of_lipschitz
    (hF.comp (isometry_add_right h).lipschitz) h2
  have hc : Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2) := by fun_prop
  apply (hD2.norm.integrable_mul hF2.norm).mono'
    (hc.comp_aestronglyMeasurable (hD2.aestronglyMeasurable.prodMk hF2.aestronglyMeasurable))
  exact Eventually.of_forall fun x => ContinuousLinearMap.le_opNorm _ _

/-- A positive spectral floor and a finite Jacobian bound yield a Gaussian H1
finite-difference bound, using only an almost-everywhere transport equation. -/
theorem gaussian_finite_difference_energy (F : E ≃ₜ E) {K D B : NNReal}
    (hF : LipschitzWith K F) (hFi : LipschitzWith D F.symm)
    {V : E → ℝ} (hV : ContDiff ℝ 1 V) (hVc : ConvexOn ℝ univ V)
    (hDV : LipschitzWith B (fderiv ℝ V))
    (hlaw : Measure.map F γ = volume.withDensity (fun y => ENNReal.ofReal (Real.exp (-V y))))
    {J : E → Mat} (hJm : AEStronglyMeasurable J volume)
    {c L C : ℝ} (hc : 0 < c) (hL : 0 ≤ L)
    (hJ : ∀ᵐ x ∂volume,
      HasFDerivAt F (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (J x)) x ∧
      (J x).PosDef ∧ c • (1 : Mat) ≤ J x ∧ ‖J x‖ ≤ L)
    (hMA : ∀ᵐ x ∂volume, Real.log (J x).det = V (F x)-‖x‖^2/2-C) (h : E) :
    Integrable (fun x => frobSq (J (x+h)-J x)) γ ∧
    (∫ x, frobSq (J (x+h)-J x) ∂γ) ≤
      2*(1+(m:ℝ)*(c⁻¹*L))*((m:ℝ)*L)^2*‖h‖^2 := by
  have hac : γ ≪ volume :=
    Submission.Obl.Entropy__continuous_jacobian_of_l2_limit.gaussian_absolutelyContinuous_volume
  have h2 : MemLp (fun x : E => x) 2 γ := IsGaussian.memLp_two_id
  have hJγ := hac hJ
  have hJh : ∀ᵐ x ∂γ,
      HasFDerivAt F (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (J (x+h))) (x+h) ∧
      (J (x+h)).PosDef ∧ c • (1 : Mat) ≤ J (x+h) ∧ ‖J (x+h)‖ ≤ L :=
    hac ((measurePreserving_add_right volume h).quasiMeasurePreserving.ae hJ)
  have hJμ := hJm.mono_ac hac
  have hJhm : AEStronglyMeasurable (fun x => J (x+h)) γ :=
    (hJm.comp_quasiMeasurePreserving
      (measurePreserving_add_right volume h).quasiMeasurePreserving).mono_ac hac
  have htrm : AEStronglyMeasurable (fun x => ((J x)⁻¹ * J (x+h)).trace) γ := by
    have ht : Continuous (fun A : Mat => A.trace) := by fun_prop
    exact ht.comp_aestronglyMeasurable ((aestronglyMeasurable_matrix_inv hJμ).mul hJhm)
  have hJ' : ∀ᵐ x ∂volume,
      HasFDerivAt F (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (J x)) x ∧ IsUnit (J x) :=
    hJ.mono (fun _ hx => ⟨hx.1,hx.2.1.isUnit⟩)
  have hpair := WeakTransportPairing.translated_jacobian_pairing_of_secondMoment
    F hF hFi hV hDV γ hac h2 hlaw hJ' h
  have hpair0 : (∫ x, fderiv ℝ V (F x) (F x) ∂γ) = m := by
    have hh := WeakTransportPairing.translated_jacobian_pairing_of_secondMoment
      F hF hFi hV hDV γ hac h2 hlaw hJ' 0
    simp only [add_zero] at hh
    rw [← hh]
    calc
      _ = ∫ _ : E, (m:ℝ) ∂γ := by
        apply integral_congr_ae
        filter_upwards [hJγ] with x hx
        rw [Matrix.nonsing_inv_mul (J x)
          ((Matrix.isUnit_iff_isUnit_det _).mp hx.2.1.isUnit), Matrix.trace_one, Fintype.card_fin]
      _ = _ := by simp
  apply finite_difference_energy γ hVc (hV.differentiable one_ne_zero) h
    (M := (m:ℝ)*(c⁻¹*L)) (N := (m:ℝ)*L) (C := C) (by positivity) hJμ hJhm htrm
  · filter_upwards [hJγ,hJh] with x hx hh
    exact ⟨hx.2.1,hh.2.1⟩
  · filter_upwards [hJγ,hJh] with x hx hh
    refine ⟨(trace_le_dim_mul_norm _).trans (mul_le_mul_of_nonneg_left hx.2.2.2 (by positivity)), ?_⟩
    apply (trace_le_dim_mul_norm _).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (norm_mul_le _ _).trans (mul_le_mul
      (NormalizationBounds.norm_inv_le_of_scalar_le hx.2.1 hc hx.2.2.1) hh.2.2.2
      (norm_nonneg _) (inv_nonneg.mpr hc.le))
  · filter_upwards [hac hMA,
      hac ((measurePreserving_add_right volume h).quasiMeasurePreserving.ae hMA)] with x hx hh
    exact ⟨hx,hh⟩
  · exact integrable_score_translate hF hDV h2 h
  · simpa only [add_zero] using integrable_score_translate hF hDV h2 0
  · exact (h2.integrable (by norm_num)).inner_const h
  · simpa only [integral_id_stdGaussian, inner_zero_right, real_inner_comm] using
      (integral_inner (𝕜 := ℝ) (h2.integrable (by norm_num)) h)
  · exact hpair
  · exact hpair0

end Submission.Obl.Root.WeakJacobianEnergy
