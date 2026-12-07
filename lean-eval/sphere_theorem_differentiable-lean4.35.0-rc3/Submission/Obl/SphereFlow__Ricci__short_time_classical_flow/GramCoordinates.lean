import Mathlib

/-! Recovering vector coordinates from metric pairings. -/

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.SystemGeometry

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {d : ℕ}

lemma basis_coordinates_inverse_gram (b : Module.Basis (Fin d) ℝ V)
    (G : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hG : ∀ v w, G v w = G w v)
    (hdet : (Matrix.of (fun i j => G (b i) (b j))).det ≠ 0) (v : V) (i : Fin d) :
    b.repr v i = ∑ j, (Matrix.of (fun k l => G (b k) (b l)))⁻¹ i j * G v (b j) := by
  let A : Matrix (Fin d) (Fin d) ℝ := fun k l => G (b k) (b l)
  have hpair : A.mulVec (b.repr v) = fun j => G v (b j) := by
    funext j
    change (∑ k, G (b j) (b k) * b.repr v k) = G v (b j)
    calc
      _ = G (b j) (∑ k, b.repr v k • b k) := by
        simp only [map_sum, map_smul, smul_eq_mul]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = G v (b j) := by rw [b.sum_repr, hG]
  have hinv : A⁻¹.mulVec (A.mulVec (b.repr v)) = b.repr v := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  have hh := congrFun hinv i
  rw [hpair] at hh
  exact hh.symm

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.SystemGeometry
