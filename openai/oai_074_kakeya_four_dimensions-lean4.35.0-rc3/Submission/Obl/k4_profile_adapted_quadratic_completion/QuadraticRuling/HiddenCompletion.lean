import Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.Tangency
import Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.SeparatedPencil

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
noncomputable section

/-- The hidden velocity that makes a prescribed visible velocity tangent. -/
def completedVelocity (g : Fin 4 → ℝ) (a b : ℝ) : Fin 3 → ℝ :=
  ![0,b,-(g 0+g 2*b)/g 3]

def completedDirection (g : Fin 4 → ℝ) (a : ℝ) : Fin 3 → ℝ :=
  ![1,a,-(g 1+g 2*a)/g 3]

/-- A visible velocity strip and a genuine tangent constraint determine
its hidden velocity; the hidden derivative is the only denominator. -/
theorem hidden_velocity_error (g : Fin 4 → ℝ) (a b v w u E δ : ℝ)
    (hg : g 3 ≠ 0) (hδ : 0 ≤ δ)
    (hstrip : |w-a*v-b| ≤ δ)
    (htan : |g 0+g 1*v+g 2*w+g 3*u| ≤ E) :
    |u-(completedVelocity g a b 2+v*completedDirection g a 2)| ≤
      (E+|g 2| * δ)/|g 3| := by
  have hid : g 3*(u-(completedVelocity g a b 2+v*completedDirection g a 2)) =
      (g 0+g 1*v+g 2*w+g 3*u)-g 2*(w-a*v-b) := by
    norm_num [completedVelocity,completedDirection]
    field_simp [hg]
    <;> ring
  apply (le_div_iff₀ (abs_pos.mpr hg)).mpr
  rw [← abs_mul,mul_comm _ (g 3),hid]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact add_le_add htan (mul_le_mul_of_nonneg_left hstrip (abs_nonneg _))

/-- The two visible errors and the manufactured hidden error give the
entire physical three-velocity pencil. -/
theorem full_velocity_error (g : Fin 4 → ℝ) (a b : ℝ) (v : Fin 3 → ℝ)
    {E δ : ℝ} (hg : g 3 ≠ 0) (hE : 0 ≤ E) (hδ : 0 ≤ δ)
    (hstrip : |v 1-a*v 0-b| ≤ δ)
    (htan : |g 0+g 1*v 0+g 2*v 1+g 3*v 2| ≤ E) :
    ∀ k, |v k-(completedVelocity g a b k+v 0*completedDirection g a k)| ≤
      δ+(E+|g 2| * δ)/|g 3| := by
  have hden : 0 ≤ (E+|g 2| * δ)/|g 3| := by positivity
  intro k
  fin_cases k
  · change |v 0-(0+v 0*1)| ≤ δ+(E+|g 2| * δ)/|g 3|
    simp only [mul_one,zero_add,sub_self,abs_zero]
    positivity
  · change |v 1-(b+v 0*a)| ≤ δ+(E+|g 2| * δ)/|g 3|
    convert hstrip.trans (by linarith : δ ≤ δ+(E+|g 2| * δ)/|g 3|) using 1 <;>
      congr 1 <;> ring
  · exact (hidden_velocity_error g a b (v 0) (v 1) (v 2) E δ hg hδ hstrip htan).trans
      (by linarith)

private theorem scalar_affine_close {a b u v t A B : ℝ}
    (hx : |a-b| ≤ A) (hv : |u-v| ≤ B) (ht : |t| ≤ 1) :
    |a+t*u-(b+t*v)| ≤ A+B := by
  calc
    _ = |(a-b)+t*(u-v)| := by congr 1; ring
    _ ≤ |a-b|+|t| * |u-v| := by simpa only [abs_mul] using abs_add_le (a-b) (t*(u-v))
    _ ≤ A+1*B := add_le_add hx (mul_le_mul ht hv (abs_nonneg _) (by norm_num))
    _ = A+B := by ring

/-- Ordinary actual row points remain close to the completed pencil for
EVERY time in the unit block. -/
theorem completed_row_close (g : Fin 4 → ℝ) (a b : ℝ)
    (x y : Fin 4 → ℝ) (v : Fin 3 → ℝ) {E δv δx t : ℝ}
    (hg : g 3 ≠ 0) (hE : 0 ≤ E) (hδv : 0 ≤ δv) (hδx : 0 ≤ δx)
    (ht : |t| ≤ 1) (hxy : ∀ k, |y k-x k| ≤ δx)
    (hstrip : |v 1-a*v 0-b| ≤ δv)
    (htan : |g 0+g 1*v 0+g 2*v 1+g 3*v 2| ≤ E) :
    ∀ k, |rowPoint y v 0 0 t k-
      rowPoint x (completedVelocity g a b) (completedDirection g a) (v 0) t k| ≤
      δx+δv+(E+|g 2| * δv)/|g 3| := by
  have hvel := full_velocity_error g a b v hg hE hδv hstrip htan
  have hd : 0 ≤ δv+(E+|g 2| * δv)/|g 3| := by positivity
  intro k
  fin_cases k <;> norm_num [rowPoint]
  · convert (hxy 0).trans (by linarith : δx ≤ δx+δv+(E+|g 2| * δv)/|g 3|) using 1 <;>
      congr 1 <;> ring
  · convert scalar_affine_close (hxy 1) (hvel 0) ht using 1 <;> ring
  · convert scalar_affine_close (hxy 2) (hvel 1) ht using 1 <;> ring
  · convert scalar_affine_close (hxy 3) (hvel 2) ht using 1 <;> ring

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
