import Mathlib

/-! Constant quadratic row fits on three separated pencil directions
control every entry of the resulting three dimensional Gram corner. -/
namespace Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling

open LinearMap

private theorem scalar_row_bounds {a b c E : ℝ} (h0 : |a| ≤ E)
    (hp : |a + 2*b + c| ≤ E) (hm : |a - 2*b + c| ≤ E) :
    |b| ≤ E ∧ |c| ≤ 2*E := by
  rcases abs_le.mp h0 with ⟨h0l,h0u⟩
  rcases abs_le.mp hp with ⟨hpl,hpu⟩
  rcases abs_le.mp hm with ⟨hml,hmu⟩
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

section Bilinear
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The full quadratic expansion, retaining its symmetric bilinear form. -/
theorem bilinear_row_identity (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hB : ∀ x y, B x y = B y x) (x d : V) (t : ℝ) :
    B (x + t • d) (x + t • d) = B x x + 2*t*B x d + t^2*B d d := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hB d x]
  ring

/-- Three actual row values bound the tangent and curvature entries. -/
theorem bilinear_row_bounds (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hB : ∀ x y, B x y = B y x) (x d : V) {E : ℝ}
    (h0 : |B x x| ≤ E)
    (hp : |B (x+d) (x+d)| ≤ E)
    (hm : |B (x-d) (x-d)| ≤ E) :
    |B x d| ≤ E ∧ |B d d| ≤ 2*E := by
  have hp' : |B x x + 2*B x d + B d d| ≤ E := by
    have h := bilinear_row_identity B hB x d (1:ℝ)
    simp only [one_smul, mul_one, one_mul, one_pow] at h
    rw [h] at hp
    exact hp
  have hm' : |B x x - 2*B x d + B d d| ≤ E := by
    have h := bilinear_row_identity B hB x d (-1:ℝ)
    simp only [neg_one_smul, ← sub_eq_add_neg] at h
    rw [h] at hm
    convert hm using 1 <;> congr 1 <;> ring
  exact scalar_row_bounds h0 hp' hm'

/-- A three point scalar grid, fixed before the source is selected. -/
def signedGrid : Fin 3 → ℝ := ![-1,0,1]

/-- An actual affine velocity pencil is tested in three directions and
at three times. No directional derivative or Hessian witness is assumed. -/
theorem pencil_gram_bounds (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hB : ∀ x y, B x y = B y x) (x d e : V) {E : ℝ} (hE : 0 ≤ E)
    (hfit : ∀ i j : Fin 3,
      |B (x + signedGrid j • (d + signedGrid i • e))
        (x + signedGrid j • (d + signedGrid i • e))| ≤ E) :
    ∀ i j : Fin 3, |B (![x,d,e] i) (![x,d,e] j)| ≤ 4*E := by
  have hxx : |B x x| ≤ E := by simpa [signedGrid] using hfit 1 1
  have hrow (i : Fin 3) :
      |B x (d + signedGrid i • e)| ≤ E ∧
        |B (d + signedGrid i • e) (d + signedGrid i • e)| ≤ 2*E := by
    apply bilinear_row_bounds B hB x (d + signedGrid i • e) hxx
    · simpa [signedGrid] using hfit i 2
    · have h := hfit i 0
      change |B (x + (-1:ℝ) • (d + signedGrid i • e))
        (x + (-1:ℝ) • (d + signedGrid i • e))| ≤ E at h
      simpa only [neg_one_smul, sub_eq_add_neg] using h
  have hxd : |B x d| ≤ E := by simpa [signedGrid] using (hrow 1).1
  have hdd : |B d d| ≤ 2*E := by simpa [signedGrid] using (hrow 1).2
  have hplus : |B x d + B x e| ≤ E := by
    simpa [signedGrid, map_add] using (hrow 2).1
  have hminus : |B x d - B x e| ≤ E := by
    simpa only [signedGrid, Matrix.cons_val_zero, neg_one_smul,
      map_add, map_neg, sub_eq_add_neg] using (hrow 0).1
  have hxe : |B x e| ≤ E := by
    apply abs_le.mpr
    have hp := abs_le.mp hplus
    have hm := abs_le.mp hminus
    constructor <;> linarith
  have hcurv := bilinear_row_bounds B hB d e hdd
    (by simpa [signedGrid] using (hrow 2).2)
    (by simpa [signedGrid, sub_eq_add_neg] using (hrow 0).2)
  have hdx : |B d x| ≤ E := by rw [hB d x]; exact hxd
  have hex : |B e x| ≤ E := by rw [hB e x]; exact hxe
  have hed : |B e d| ≤ 2*E := by rw [hB e d]; exact hcurv.1
  have hee : |B e e| ≤ 4*E := by convert hcurv.2 using 1 <;> ring
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons]
  · exact hxx.trans (by linarith)
  · exact hxd.trans (by linarith)
  · exact hxe.trans (by linarith)
  · exact hdx.trans (by linarith)
  · exact hdd.trans (by linarith)
  · exact hcurv.1.trans (by linarith)
  · exact hex.trans (by linarith)
  · exact hed.trans (by linarith)
  · exact hee

end Bilinear
end Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
