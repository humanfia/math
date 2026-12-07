import Submission.Obl.Mazur__conductor_thirtyfive_quotient_points.Square35
namespace Submission.Obl.Mazur__conductor_thirtyfive_quotient_points
namespace Conductor35
noncomputable section
private theorem translate_norm (g : L) : ∃ S T N : ℚ, ∀ c : ℚ,
    Algebra.norm ℚ (algebraMap ℚ L c+g) = c^3+S*c^2+T*c+N := by
  let M := Algebra.leftMulMatrix basis g
  refine ⟨M 0 0+M 1 1+M 2 2,
    (M 0 0*M 1 1-M 0 1*M 1 0)+(M 0 0*M 2 2-M 0 2*M 2 0)+(M 1 1*M 2 2-M 1 2*M 2 1),
    M.det,?_⟩
  intro c
  rw [Algebra.norm_eq_matrix_det basis,map_add,AlgHom.commutes]
  change (algebraMap ℚ _ c+M).det = _
  simp [Algebra.algebraMap_eq_smul_one,Matrix.det_fin_three]
  ring
/-- If the image of x in the cubic field is a square, the elementary symmetric
functions of its three conjugate square roots construct a half of the point. -/
theorem predecessor (x y : ℚ) (he : y^2+y=x^3+x^2-x) :
    ∃ z w : ℚ, w^2+w=z^3+z^2-z ∧ z^4+2*z^2-2*z=x*(4*z^3+4*z^2-4*z+1) := by
  obtain ⟨r,hr⟩ := rational_square x y he
  let g := r/2
  have hg : g^2 = algebraMap ℚ L x+algebraMap ℚ L (1/4)*(theta^2+2)^2 := by
    dsimp [g]
    norm_num [map_mul] at hr ⊢
    linear_combination -hr/4
  obtain ⟨S,T,N,hP⟩ := translate_norm g
  have hh (c : ℚ) : (c^3+S*c^2+T*c+N)*((-c)^3+S*(-c)^2+T*(-c)+N) =
      (x-c^2)^3+(x-c^2)^2-(x-c^2)+1/4 := by
    rw [← hP,← hP,← map_mul]
    have hp : (algebraMap ℚ L c+g)*(algebraMap ℚ L (-c)+g) =
        algebraMap ℚ L (x-c^2)+algebraMap ℚ L (1/4)*(theta^2+2)^2 := by
      simp only [map_neg,map_sub,map_pow]
      linear_combination hg
    rw [hp,norm_shift]
    ring
  have hS : S^2-2*T=3*x+1 := by linear_combination (hh 2-4*hh 1+3*hh 0)/12
  have hT : T^2-2*S*N=3*x^2+2*x-1 := by linear_combination hS-hh 1+hh 0
  have hN : N^2=x^3+x^2-x+1/4 := by linear_combination hh 0
  let z := x+T
  let W := N-S*T
  have hw : W^2=z^3+z^2-z+1/4 := by
    dsimp only [z,W]
    linear_combination hN+T^2*hS+T*hT
  have hl : 3*z^2+2*z-1 = -2*W*S := by
    dsimp only [z,W]
    linear_combination -2*T*hS-hT
  have hs : S^2=x+2*z+1 := by dsimp only [z]; linear_combination hS
  refine ⟨z,W-1/2,by linear_combination hw,?_⟩
  have hh' : (3*z^2+2*z-1)^2=4*W^2*(x+2*z+1) := by rw [hl,← hs]; ring
  linear_combination hh'+4*(x+2*z+1)*hw
end
end Conductor35
end Submission.Obl.Mazur__conductor_thirtyfive_quotient_points
