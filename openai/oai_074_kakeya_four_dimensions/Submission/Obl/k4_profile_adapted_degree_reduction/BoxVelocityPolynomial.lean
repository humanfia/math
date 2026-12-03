import Submission.Obl.k4_profile_adapted_degree_reduction.NativeBox
import Submission.Obl.k4_profile_adapted_degree_reduction.VelocityPolynomial

namespace Submission.Obl.k4_profile_adapted_degree_reduction
namespace ConicEngine

open Set MvPolynomial
open Submission.Lib.K4ChartLifting Submission.Lib.K4PotentialPlaneMenus

noncomputable section

def boxDirection (K : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => 3*boxLin K v i

def velocityToBox (K : ℝ) : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] MvPolynomial (Fin 3) ℝ :=
  bind₁ (fun i => C (![1,2*K,2*K] i)*X i)

theorem boxDirection_coordinates (K : ℝ) (hK : K ≠ 0) (v : Fin 3 → ℝ) :
    boxDirection K v = ![v 0,v 1/(2*K),v 2/(2*K)] := by
  funext i
  fin_cases i <;> simp [boxDirection,boxLin] <;> field_simp <;> ring

theorem boxDirection_zero (K : ℝ) (v : Fin 3 → ℝ) : boxDirection K v 0 = v 0 :=
  nb_rescaled_zero K v

theorem eval_velocityToBox (K : ℝ) (hK : K ≠ 0) (v : Fin 3 → ℝ)
    (P : MvPolynomial (Fin 3) ℝ) :
    eval (boxDirection K v) (velocityToBox K P) = eval v P := by
  rw [velocityToBox,eval_bind₁']
  apply congrArg (fun f : Fin 3 → ℝ => eval f P)
  funext i
  fin_cases i <;> simp [boxDirection,boxLin] <;> field_simp <;> ring

theorem totalDegree_velocityToBox (K : ℝ) (P : MvPolynomial (Fin 3) ℝ) :
    (velocityToBox K P).totalDegree ≤ P.totalDegree := by
  apply totalDegree_bind₁_le_of_le_one
  intro i
  exact deg1_C_mul _ (deg1_X _)

theorem coeffL1_velocityToBox_le (K : ℝ) (hK : 1 ≤ K) (P : MvPolynomial (Fin 3) ℝ) :
    coeffL1 (velocityToBox K P) ≤ coeffL1 P*(2*K)^P.totalDegree := by
  apply coeffL1_bind₁_le _ _ (by linarith)
  intro i
  have hh := coeffL1_C_mul_le (![1,2*K,2*K] i) (X i)
  rw [coeffL1_X,mul_one] at hh
  apply hh.trans
  fin_cases i <;> simp [abs_of_nonneg (show 0 ≤ 2*K by linarith)] <;> linarith

theorem velocityToBox_normalized (q : ℕ) (K Cnorm : ℝ) (hK : 1 ≤ K)
    (P : MvPolynomial (Fin 3) ℝ) (hP : P.totalDegree ≤ q)
    (hc : ∀ m, |P.coeff m| ≤ Cnorm)
    (hlarge : ∃ omega : Fin 3 → ℝ, omega 0 = 1 ∧ |omega 1| ≤ 1 ∧ |omega 2| ≤ 1 ∧
      1 ≤ |eval omega P|) :
    (velocityToBox K P).totalDegree ≤ q ∧
    (∀ m, |(velocityToBox K P).coeff m| ≤ ((q : ℝ)+1)^3*Cnorm*(2*K)^q) ∧
    ∃ omega : Fin 3 → ℝ, omega 0 = 1 ∧ |omega 1| ≤ 1 ∧ |omega 2| ≤ 1 ∧
      1 ≤ |eval omega (velocityToBox K P)| := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hC : 0 ≤ Cnorm := (abs_nonneg _).trans (hc 0)
  refine ⟨(totalDegree_velocityToBox K P).trans hP,?_,?_⟩
  · intro m
    have hmass := coeffL1_le_of_coeff_le P hP Cnorm hc
    have hpow : (2*K)^P.totalDegree ≤ (2*K)^q := pow_le_pow_right₀ (by linarith) hP
    calc
      _ ≤ coeffL1 (velocityToBox K P) := abs_coeff_le_coeffL1 _ _
      _ ≤ coeffL1 P*(2*K)^P.totalDegree := coeffL1_velocityToBox_le K hK P
      _ ≤ (((q : ℝ)+1)^3*Cnorm)*(2*K)^q := by
        apply mul_le_mul _ hpow (by positivity) (by positivity)
        simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_one] using hmass
  · obtain ⟨omega,h0,h1,h2,hEval⟩ := hlarge
    refine ⟨boxDirection K omega,by rw [boxDirection_zero,h0],?_,?_,?_⟩
    · rw [boxDirection_coordinates K hK0.ne']
      change |omega 1/(2*K)| ≤ 1
      rw [abs_div,abs_of_pos (by positivity : 0 < 2*K)]
      exact (div_le_one (by positivity)).mpr (by linarith)
    · rw [boxDirection_coordinates K hK0.ne']
      change |omega 2/(2*K)| ≤ 1
      rw [abs_div,abs_of_pos (by positivity : 0 < 2*K)]
      exact (div_le_one (by positivity)).mpr (by linarith)
    · rw [eval_velocityToBox K hK0.ne']
      exact hEval

theorem boxDirection_determinant (K : ℝ) (hK : K ≠ 0) (u v w : Fin 3 → ℝ) :
    Matrix.det (Matrix.of fun r t : Fin 3 =>
        (![boxDirection K u,boxDirection K v,boxDirection K w] r) t) =
      Matrix.det (Matrix.of fun r t : Fin 3 => (![u,v,w] r) t)/(4*K^2) := by
  simp [Matrix.det_fin_three,boxDirection_coordinates K hK]
  field_simp [hK]
  <;> ring

theorem norm_boxDirection_le (K : ℝ) (hK : 1 ≤ K) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.toLp 2 (boxDirection K (fun i => v i))‖ ≤ 2*‖v‖ := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hv i : |v i| ≤ ‖v‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  have hcoord i : |boxDirection K (fun i => v i) i| ≤ ‖v‖ := by
    rw [boxDirection_coordinates K hK0.ne']
    fin_cases i
    · exact hv 0
    · change |v 1/(2*K)| ≤ _
      rw [abs_div,abs_of_pos (by positivity : 0 < 2*K)]
      exact ((div_le_self (abs_nonneg _) (by linarith : 1 ≤ 2*K))).trans (hv 1)
    · change |v 2/(2*K)| ≤ _
      rw [abs_div,abs_of_pos (by positivity : 0 < 2*K)]
      exact ((div_le_self (abs_nonneg _) (by linarith : 1 ≤ 2*K))).trans (hv 2)
  rw [EuclideanSpace.norm_eq,Real.sqrt_le_left (by positivity)]
  simp only [Fin.sum_univ_three,Real.norm_eq_abs]
  have hsq i : |boxDirection K (fun i => v i) i|^2 ≤ ‖v‖^2 :=
    pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
  nlinarith [hsq 0,hsq 1,hsq 2,sq_nonneg ‖v‖]

end
end ConicEngine
end Submission.Obl.k4_profile_adapted_degree_reduction
