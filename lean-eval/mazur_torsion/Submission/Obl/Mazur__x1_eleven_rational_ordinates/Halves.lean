import Submission.Obl.Mazur__x1_eleven_rational_ordinates.CubicField
namespace Submission.Obl.Mazur__x1_eleven_rational_ordinates
noncomputable section
/-- The norm of a translate of a cubic-field element is a monic cubic in the translation. -/
private theorem norm_translate (g : K) :
    ∃ S T N : ℚ, ∀ c : ℚ, Algebra.norm ℚ (algebraMap ℚ K c + g) =
      c^3 + S*c^2 + T*c + N := by
  let M := Algebra.leftMulMatrix basisK g
  refine ⟨M 0 0 + M 1 1 + M 2 2,
    M 0 0*M 1 1 + M 0 0*M 2 2 + M 1 1*M 2 2 -
      M 0 1*M 1 0 - M 0 2*M 2 0 - M 1 2*M 2 1, M.det, ?_⟩
  intro c
  rw [Algebra.norm_eq_matrix_det basisK, map_add, AlgHom.commutes]
  change (algebraMap ℚ _ c + M).det = _
  simp [Matrix.det_fin_three, Algebra.algebraMap_eq_smul_one]
  ring
theorem predecessor_of_square (x : ℚ) (hs : IsSquare (algebraMap ℚ K (4*x) + 2*rho)) :
    ∃ z w : ℚ, w^2+w = z^3-z^2 ∧ z^4-2*z+1 = x*(4*z^3-4*z^2+1) := by
  obtain ⟨a,ha⟩ := hs
  let g := a / 2
  have hg : g^2 = algebraMap ℚ K x + algebraMap ℚ K (1/2) * rho := by
    dsimp [g]
    norm_num [map_mul] at ha ⊢
    linear_combination -ha / 4
  obtain ⟨S,T,N,hN⟩ := norm_translate g
  have hc (c : ℚ) :
      (c^3+S*c^2+T*c+N)*((-c)^3+S*(-c)^2+T*(-c)+N) =
        (x-c^2)^3 - (x-c^2)^2 + 1/4 := by
    rw [← hN, ← hN, ← map_mul]
    have he : (algebraMap ℚ K c + g) * (algebraMap ℚ K (-c) + g) =
        algebraMap ℚ K (x-c^2) + algebraMap ℚ K (1/2) * rho := by
      simp only [map_neg, map_sub, map_pow]
      linear_combination hg
    rw [he, norm_linear]
    ring
  have hS : S^2 - 2*T = 3*x-1 := by
    linear_combination (hc 2 - 4 * hc 1 + 3 * hc 0) / 12
  have hT : T^2 - 2*S*N = 3*x^2-2*x := by
    linear_combination hS - hc 1 + hc 0
  have hN2 : N^2 = x^3-x^2+1/4 := by linear_combination hc 0
  let z := x+T
  let W := N-S*T
  have hW : W^2 = z^3-z^2+1/4 := by
    dsimp [z,W]
    linear_combination hN2 + T^2*hS + T*hT
  have ht : 3*z^2-2*z = -2*W*S := by
    dsimp [z,W]
    linear_combination -2*T*hS - hT
  have hS' : S^2 = x+2*z-1 := by dsimp [z]; linear_combination hS
  refine ⟨z,W-1/2, by linear_combination hW, ?_⟩
  have hsq : (3*z^2-2*z)^2 = 4*W^2*(x+2*z-1) := by rw [ht, ← hS']; ring
  linear_combination hsq + 4*(x+2*z-1)*hW
end
end Submission.Obl.Mazur__x1_eleven_rational_ordinates
