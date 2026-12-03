import Submission.Obl.Root.WeakJacobianCalculus
import Submission.Obl.Root.WeakJacobianScoreEquation
import Submission.Obl.Root.WeakTransportCoordinates

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ContDiff MatrixOrder Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ
local notation "e" => fun r : Fin m => (PiLp.single 2 r (1 : ℝ) : E)

open GaussianH1Duality

/-- The twice differentiated Gaussian Monge--Ampere equation for a Lipschitz
transport, using the compatible L2 weak calculus of its Jacobian. -/
theorem transport_weak_jacobian_equation
    {F : E → E} {V : E → ℝ} {K B : NNReal}
    (hF : LipschitzWith K F) (hV : ContDiff ℝ 2 V) (hDV : LipschitzWith B (fderiv ℝ V))
    {J : E → Mat} (C : WeakJacobianCalculus J)
    (hJF : ∀ᵐ x ∂γ, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (J x)) x)
    (hpos : ∀ᵐ x ∂γ, (J x).PosDef)
    (hJ : ∀ i j, MemLp (fun x => J x i j) ⊤ γ)
    (hM : ∀ i j, MemLp (fun x => (J x)⁻¹ i j) ⊤ γ)
    {c : ℝ} (hlaw : (fun x => Real.log (J x).det) =ᵐ[γ]
      (fun x => V (F x)-‖x‖^2/2-c))
    (i j : Fin m) {z : E → ℝ} (hz : ContDiff ℝ ∞ z) (hzc : HasCompactSupport z) :
    (∫ x, z x*(-(if i=j then 1 else 0)+
      (J x*Matrix.of (fun u v => fderiv ℝ (fderiv ℝ V) (F x) (e u) (e v))*J x) i j+
      ((J x)⁻¹*C.derivative i x*(J x)⁻¹*C.derivative j x).trace) ∂γ) =
      -(∑ r, ∑ s, ∫ x, fderiv ℝ z x (e s)*(J x)⁻¹ s r*C.derivative r x i j ∂γ) := by
  classical
  obtain ⟨hscore,hS,hwscore⟩ := TransportedScore.transported_score hV hDV hF hJF
  let score : E → E := fun x => WithLp.toLp 2 (fun k => TransportedScore.score V F k x)
  let S : E → Mat := fun x k r => TransportedScore.scoreDerivative V F J r k x
  have hQ (r : Fin m) : MemLp
      (fun x => fderiv ℝ V (F x) (Matrix.toEuclideanCLM (𝕜 := ℝ) (J x) (e r))-x r) 2 γ := by
    have hs : MemLp (fun x => ∑ k, TransportedScore.score V F k x*J x k r) 2 γ :=
      memLp_finsetSum _ (fun k _ => (hscore k).mul (hJ k r))
    have hx : MemLp (fun x : E => x r) 2 γ := by
      simpa using coordinate_mul_memLp (memLp_const (1 : ℝ) (p := ⊤) (μ := γ)) r
    convert! hs.sub hx using 1
    funext x
    rw [clm_matrix_basis]
    rfl
  have hfirst : ∀ᵐ x ∂γ, ∀ b, ((J x)⁻¹*C.derivative b x).trace=
      (∑ u, score x u*J x u b)-x b := by
    apply ae_all_iff.mpr
    intro b
    have hh := first_logdet_identity hF (hV.of_le (by norm_num)) hJF C.log_weak C.log_memLp hQ hlaw b
    filter_upwards [hh] with x hx
    rw [hx,clm_matrix_basis]
    rfl
  have hsym := weak_hessian_symmetries (hpos.mono fun _ hx => hx.isHermitian)
    (lipschitz_map_weak_jacobian hF hJF) C.weak C.memLp
  have hJM : ∀ᵐ x ∂γ, J x*(J x)⁻¹=1 :=
    hpos.mono fun _ hx => Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hx.det_pos.ne')
  have he := weak_jacobian_equation_of_score hJ C.memLp hM C.inverse_memLp C.weak C.inverse_weak
    hsym hJM (Filter.Eventually.of_forall fun x r => rfl) hfirst hscore
    (fun k r => (hS r k).mono_exponent (p := 2) le_top) hwscore i j hz hzc
  have hcurv : ∀ᵐ x ∂γ, (∑ k, J x k i*S x k j)=
      (J x*Matrix.of (fun u v => fderiv ℝ (fderiv ℝ V) (F x) (e u) (e v))*J x) i j := by
    filter_upwards [hpos] with x hx
    simp only [S,scoreDerivative_matrix hV,Matrix.mul_apply,Matrix.of_apply,
      Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro k _
    have hsym : J x k i=J x i k := by simpa using hx.isHermitian.apply i k
    rw [hsym]
    ring
  calc
    _ = ∫ x, ((∑ k, J x k i*S x k j)-(if i=j then 1 else 0)+
        ((J x)⁻¹*C.derivative i x*(J x)⁻¹*C.derivative j x).trace)*z x ∂γ := by
      apply integral_congr_ae
      filter_upwards [hcurv] with x hx
      rw [hx]
      ring
    _ = -(∑ s, ∑ r, ∫ x, fderiv ℝ z x (e s)*(J x)⁻¹ s r*C.derivative r x i j ∂γ) := he
    _ = _ := by rw [Finset.sum_comm]

end Submission.Obl.Root
