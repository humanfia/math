import Submission.Obl.Root.StrictLogDet
import Submission.Obl.Root.FenchelBasic

/-! A finite-difference energy estimate from the weak transport pairing. -/

open Set MeasureTheory Filter
open scoped Topology BigOperators MatrixOrder

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.Root.WeakJacobianEnergy

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ

/-- The translated Monge--Ampere equation and the target score pairing control
the squared Jacobian difference. No derivative of the Jacobian is assumed. -/
theorem finite_difference_energy
    (μ : Measure E) [IsProbabilityMeasure μ] {F : E → E} {V : E → ℝ}
    (hV : ConvexOn ℝ univ V) (hVd : Differentiable ℝ V)
    {J : E → Mat} (h : E) {M N C : ℝ} (hM : 0 ≤ M)
    (hJm : AEStronglyMeasurable J μ)
    (hJhm : AEStronglyMeasurable (fun x => J (x+h)) μ)
    (htrm : AEStronglyMeasurable (fun x => ((J x)⁻¹ * J (x+h)).trace) μ)
    (hpos : ∀ᵐ x ∂μ, (J x).PosDef ∧ (J (x+h)).PosDef)
    (hbound : ∀ᵐ x ∂μ, (J x).trace ≤ N ∧ ((J x)⁻¹ * J (x+h)).trace ≤ M)
    (hMA : ∀ᵐ x ∂μ, Real.log (J x).det = V (F x)-‖x‖^2/2-C ∧
      Real.log (J (x+h)).det = V (F (x+h))-‖x+h‖^2/2-C)
    (hsh : Integrable (fun x => fderiv ℝ V (F x) (F (x+h))) μ)
    (hs0 : Integrable (fun x => fderiv ℝ V (F x) (F x)) μ)
    (hlin : Integrable (fun x => inner ℝ x h) μ)
    (hmean : (∫ x, inner ℝ x h ∂μ) = 0)
    (hpair : (∫ x, ((J x)⁻¹ * J (x+h)).trace ∂μ) =
      ∫ x, fderiv ℝ V (F x) (F (x+h)) ∂μ)
    (hpair0 : (∫ x, fderiv ℝ V (F x) (F x) ∂μ) = m) :
    Integrable (fun x => frobSq (J (x+h)-J x)) μ ∧
    (∫ x, frobSq (J (x+h)-J x) ∂μ) ≤ 2*(1+M)*N^2*‖h‖^2 := by
  let T : E → ℝ := fun x => ((J x)⁻¹ * J (x+h)).trace
  let Sh : E → ℝ := fun x => fderiv ℝ V (F x) (F (x+h))
  let S0 : E → ℝ := fun x => fderiv ℝ V (F x) (F x)
  let R : E → ℝ := fun x => (T x-m)-(Sh x-S0 x)+inner ℝ x h+‖h‖^2/2
  let A : ℝ := 4*(1+M)*N^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hTi : Integrable T μ := by
    apply (integrable_const M).mono' htrm
    filter_upwards [hpos,hbound] with x hx hb
    have hn := Submission.Lib.MatrixEntropy.trace_mul_nonneg_of_posSemidef
      hx.1.inv.posSemidef hx.2.posSemidef
    simpa only [T, Real.norm_eq_abs, abs_of_nonneg hn] using hb.2
  have hRi : Integrable R μ :=
    (((hTi.sub (integrable_const (m:ℝ))).sub (hsh.sub hs0)).add hlin).add
      (integrable_const (‖h‖^2/2))
  have hRint : (∫ x, R x ∂μ) = ‖h‖^2/2 := by
    dsimp only [R]
    erw [integral_add (((hTi.sub (integrable_const (m:ℝ))).sub (hsh.sub hs0)).add hlin)
        (integrable_const _),
      integral_add ((hTi.sub (integrable_const (m:ℝ))).sub (hsh.sub hs0)) hlin,
      integral_sub (hTi.sub (integrable_const (m:ℝ))) (hsh.sub hs0),
      integral_sub hTi (integrable_const (m:ℝ)), integral_sub hsh hs0]
    simp only [T, hpair, hpair0, hmean, integral_const, Measure.real, measure_univ,
      ENNReal.toReal_one, smul_eq_mul, one_mul]
    ring
  have hestimate : ∀ᵐ x ∂μ, frobSq (J (x+h)-J x) ≤ A*R x := by
    filter_upwards [hpos,hbound,hMA] with x hx hb he
    have hstrict := log_det_tangent_gap_controls_frob_uniform hx.1 hx.2 hb.1 hb.2
    have ht := convex_gradient_tangent hV (hVd (F x)) (F (x+h))
    rw [inner_gradient_left, map_sub] at ht
    have hquad : ‖x+h‖^2/2-‖x‖^2/2 = inner ℝ x h+‖h‖^2/2 := by
      rw [norm_add_sq_real]
      ring
    have hgap : ((J x)⁻¹*(J (x+h)-J x)).trace - Real.log (J (x+h)).det +
        Real.log (J x).det ≤ R x := by
      rw [Matrix.mul_sub, Matrix.trace_sub,
        Matrix.nonsing_inv_mul (J x) ((Matrix.isUnit_iff_isUnit_det _).mp hx.1.isUnit),
        Matrix.trace_one, he.1, he.2]
      dsimp only [R,T,Sh,S0]
      simp only [Fintype.card_fin]
      linarith
    exact hstrict.trans (mul_le_mul_of_nonneg_left hgap hA)
  have hfm : AEStronglyMeasurable (fun x => frobSq (J (x+h)-J x)) μ := by
    have hc : Continuous (frobSq : Mat → ℝ) := by unfold frobSq; fun_prop
    exact hc.comp_aestronglyMeasurable (hJhm.sub hJm)
  have hfi : Integrable (fun x => frobSq (J (x+h)-J x)) μ :=
    (hRi.const_mul A).mono' hfm (by
      filter_upwards [hestimate] with x hx
      simpa only [Real.norm_eq_abs, abs_of_nonneg (frobSq_nonneg _)] using hx)
  refine ⟨hfi, ?_⟩
  calc
    _ ≤ ∫ x, A*R x ∂μ := integral_mono_ae hfi (hRi.const_mul A) hestimate
    _ = _ := by rw [integral_const_mul, hRint]; dsimp only [A]; ring

end Submission.Obl.Root.WeakJacobianEnergy
