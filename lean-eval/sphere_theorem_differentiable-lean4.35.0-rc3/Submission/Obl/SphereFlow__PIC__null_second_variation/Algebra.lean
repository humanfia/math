import Submission.Obl.SphereFlow__PIC__null_second_variation.Cayley

/-!
# The algebra of the averaged second variation

Averaging the second-order terms over the null frame `e` and the rotated frame
`(e₁, -e₀, e₃, -e₂)` gives exactly twice the quadratic form `Hform`, and the in-plane correction
terms add up to a multiple of the isotropic expression. Both identities hold for every algebraic
four-tensor; they are linear combinations of the symmetry relations, as recorded below.
-/

namespace Submission.Obl.SphereFlow__PIC__null_second_variation

open Finset

variable {n : ℕ}

set_option maxHeartbeats 1000000 in
/-- The averaged quadratic terms give twice the second variation form. -/
lemma Q2_rot_add {R : Fin n → Fin n → Fin n → Fin n → ℝ} (hR : Alg R)
    (e w : Fin 4 → Fin n → ℝ) : Q2 R e w + Q2 R (rot e) w = 2 * Hform R e w := by
  simp only [Q2, Q2t, Hform, rot, Matrix.cons_val, Rm_neg1, Rm_neg2, Rm_neg3, Rm_neg4]
  linear_combination
    (2:ℝ) * Rm_skew12 hR (e 0) (e 1) (w 2) (w 3) +
    (-1:ℝ) * Rm_skew12 hR (e 0) (e 2) (w 0) (w 2) +
    (-1:ℝ) * Rm_skew34 hR (e 0) (e 2) (w 0) (w 2) +
    (-1:ℝ) * Rm_pair hR (e 0) (e 2) (w 0) (w 2) +
    (4:ℝ) * Rm_bianchi hR (e 0) (e 2) (w 0) (w 2) +
    (1:ℝ) * Rm_bianchi hR (e 0) (e 2) (w 2) (w 0) +
    (-4:ℝ) * Rm_skew12 hR (e 0) (w 0) (e 2) (w 2) +
    (2:ℝ) * Rm_skew34 hR (e 0) (w 0) (e 2) (w 2) +
    (1:ℝ) * Rm_pair hR (e 0) (w 0) (e 2) (w 2) +
    (1:ℝ) * Rm_bianchi hR (e 0) (w 0) (e 2) (w 2) +
    (-2:ℝ) * Rm_skew12 hR (e 0) (w 0) (w 2) (e 2) +
    (-1:ℝ) * Rm_skew12 hR (e 0) (w 2) (e 2) (w 0) +
    (1:ℝ) * Rm_skew34 hR (e 0) (w 2) (e 2) (w 0) +
    (-1:ℝ) * Rm_skew12 hR (e 0) (e 2) (w 1) (w 3) +
    (-1:ℝ) * Rm_skew34 hR (e 0) (e 2) (w 1) (w 3) +
    (-1:ℝ) * Rm_pair hR (e 0) (e 2) (w 1) (w 3) +
    (4:ℝ) * Rm_bianchi hR (e 0) (e 2) (w 1) (w 3) +
    (1:ℝ) * Rm_bianchi hR (e 0) (e 2) (w 3) (w 1) +
    (-4:ℝ) * Rm_skew12 hR (e 0) (w 1) (e 2) (w 3) +
    (1:ℝ) * Rm_pair hR (e 0) (w 1) (e 2) (w 3) +
    (1:ℝ) * Rm_bianchi hR (e 0) (w 1) (e 2) (w 3) +
    (-1:ℝ) * Rm_skew12 hR (e 0) (w 3) (e 2) (w 1) +
    (1:ℝ) * Rm_skew34 hR (e 0) (w 3) (e 2) (w 1) +
    (-1:ℝ) * Rm_skew12 hR (e 0) (e 3) (w 0) (w 3) +
    (-1:ℝ) * Rm_skew34 hR (e 0) (e 3) (w 0) (w 3) +
    (-1:ℝ) * Rm_pair hR (e 0) (e 3) (w 0) (w 3) +
    (4:ℝ) * Rm_bianchi hR (e 0) (e 3) (w 0) (w 3) +
    (1:ℝ) * Rm_bianchi hR (e 0) (e 3) (w 3) (w 0) +
    (-2:ℝ) * Rm_skew12 hR (e 0) (w 0) (e 3) (w 3) +
    (1:ℝ) * Rm_pair hR (e 0) (w 0) (e 3) (w 3) +
    (1:ℝ) * Rm_bianchi hR (e 0) (w 0) (e 3) (w 3) +
    (-1:ℝ) * Rm_skew12 hR (e 0) (w 3) (e 3) (w 0) +
    (1:ℝ) * Rm_skew34 hR (e 0) (w 3) (e 3) (w 0) +
    (1:ℝ) * Rm_skew12 hR (e 0) (e 3) (w 1) (w 2) +
    (1:ℝ) * Rm_skew34 hR (e 0) (e 3) (w 1) (w 2) +
    (1:ℝ) * Rm_pair hR (e 0) (e 3) (w 1) (w 2) +
    (-4:ℝ) * Rm_bianchi hR (e 0) (e 3) (w 1) (w 2) +
    (-1:ℝ) * Rm_bianchi hR (e 0) (e 3) (w 2) (w 1) +
    (4:ℝ) * Rm_skew12 hR (e 0) (w 1) (e 3) (w 2) +
    (-2:ℝ) * Rm_skew34 hR (e 0) (w 1) (e 3) (w 2) +
    (-1:ℝ) * Rm_pair hR (e 0) (w 1) (e 3) (w 2) +
    (-1:ℝ) * Rm_bianchi hR (e 0) (w 1) (e 3) (w 2) +
    (1:ℝ) * Rm_skew12 hR (e 0) (w 2) (e 3) (w 1) +
    (-1:ℝ) * Rm_skew34 hR (e 0) (w 2) (e 3) (w 1) +
    (1:ℝ) * Rm_skew12 hR (e 1) (e 2) (w 0) (w 3) +
    (1:ℝ) * Rm_skew34 hR (e 1) (e 2) (w 0) (w 3) +
    (1:ℝ) * Rm_pair hR (e 1) (e 2) (w 0) (w 3) +
    (-4:ℝ) * Rm_bianchi hR (e 1) (e 2) (w 0) (w 3) +
    (-1:ℝ) * Rm_bianchi hR (e 1) (e 2) (w 3) (w 0) +
    (2:ℝ) * Rm_skew12 hR (e 1) (w 0) (e 2) (w 3) +
    (-1:ℝ) * Rm_pair hR (e 1) (w 0) (e 2) (w 3) +
    (-1:ℝ) * Rm_bianchi hR (e 1) (w 0) (e 2) (w 3) +
    (1:ℝ) * Rm_skew12 hR (e 1) (w 3) (e 2) (w 0) +
    (-1:ℝ) * Rm_skew34 hR (e 1) (w 3) (e 2) (w 0) +
    (-1:ℝ) * Rm_skew12 hR (e 1) (e 2) (w 1) (w 2) +
    (-1:ℝ) * Rm_skew34 hR (e 1) (e 2) (w 1) (w 2) +
    (-1:ℝ) * Rm_pair hR (e 1) (e 2) (w 1) (w 2) +
    (4:ℝ) * Rm_bianchi hR (e 1) (e 2) (w 1) (w 2) +
    (1:ℝ) * Rm_bianchi hR (e 1) (e 2) (w 2) (w 1) +
    (-4:ℝ) * Rm_skew12 hR (e 1) (w 1) (e 2) (w 2) +
    (2:ℝ) * Rm_skew34 hR (e 1) (w 1) (e 2) (w 2) +
    (1:ℝ) * Rm_pair hR (e 1) (w 1) (e 2) (w 2) +
    (1:ℝ) * Rm_bianchi hR (e 1) (w 1) (e 2) (w 2) +
    (-1:ℝ) * Rm_skew12 hR (e 1) (w 2) (e 2) (w 1) +
    (1:ℝ) * Rm_skew34 hR (e 1) (w 2) (e 2) (w 1) +
    (-1:ℝ) * Rm_skew12 hR (e 1) (e 3) (w 0) (w 2) +
    (-1:ℝ) * Rm_skew34 hR (e 1) (e 3) (w 0) (w 2) +
    (-1:ℝ) * Rm_pair hR (e 1) (e 3) (w 0) (w 2) +
    (4:ℝ) * Rm_bianchi hR (e 1) (e 3) (w 0) (w 2) +
    (1:ℝ) * Rm_bianchi hR (e 1) (e 3) (w 2) (w 0) +
    (-4:ℝ) * Rm_skew12 hR (e 1) (w 0) (e 3) (w 2) +
    (2:ℝ) * Rm_skew34 hR (e 1) (w 0) (e 3) (w 2) +
    (1:ℝ) * Rm_pair hR (e 1) (w 0) (e 3) (w 2) +
    (1:ℝ) * Rm_bianchi hR (e 1) (w 0) (e 3) (w 2) +
    (-2:ℝ) * Rm_skew12 hR (e 1) (w 0) (w 2) (e 3) +
    (-1:ℝ) * Rm_skew12 hR (e 1) (w 2) (e 3) (w 0) +
    (1:ℝ) * Rm_skew34 hR (e 1) (w 2) (e 3) (w 0) +
    (-1:ℝ) * Rm_skew12 hR (e 1) (e 3) (w 1) (w 3) +
    (-1:ℝ) * Rm_skew34 hR (e 1) (e 3) (w 1) (w 3) +
    (-1:ℝ) * Rm_pair hR (e 1) (e 3) (w 1) (w 3) +
    (4:ℝ) * Rm_bianchi hR (e 1) (e 3) (w 1) (w 3) +
    (1:ℝ) * Rm_bianchi hR (e 1) (e 3) (w 3) (w 1) +
    (-4:ℝ) * Rm_skew12 hR (e 1) (w 1) (e 3) (w 3) +
    (1:ℝ) * Rm_pair hR (e 1) (w 1) (e 3) (w 3) +
    (1:ℝ) * Rm_bianchi hR (e 1) (w 1) (e 3) (w 3) +
    (-1:ℝ) * Rm_skew12 hR (e 1) (w 3) (e 3) (w 1) +
    (1:ℝ) * Rm_skew34 hR (e 1) (w 3) (e 3) (w 1) +
    (-2:ℝ) * Rm_skew34 hR (e 2) (w 0) (e 2) (w 0) +
    (2:ℝ) * Rm_skew12 hR (e 2) (w 0) (w 0) (e 2) +
    (-2:ℝ) * Rm_skew34 hR (e 2) (w 1) (e 2) (w 1) +
    (2:ℝ) * Rm_skew12 hR (e 2) (w 1) (w 1) (e 2) +
    (2:ℝ) * Rm_skew12 hR (e 2) (e 3) (w 0) (w 1) +
    (2:ℝ) * Rm_pair hR (e 2) (e 3) (w 0) (w 1) +
    (-2:ℝ) * Rm_pair hR (e 3) (e 2) (w 0) (w 1) +
    (-2:ℝ) * Rm_skew34 hR (e 3) (w 0) (e 3) (w 0) +
    (2:ℝ) * Rm_skew12 hR (e 3) (w 0) (w 0) (e 3) +
    (-2:ℝ) * Rm_skew34 hR (e 3) (w 1) (e 3) (w 1) +
    (2:ℝ) * Rm_skew12 hR (e 3) (w 1) (w 1) (e 3)

set_option maxHeartbeats 1000000 in
/-- The averaged in-plane first-order terms give a multiple of the isotropic expression. -/
lemma Df_rot_add {R : Fin n → Fin n → Fin n → Fin n → ℝ} (hR : Alg R)
    (e : Fin 4 → Fin n → ℝ) (Γ : Fin 4 → Fin 4 → ℝ) :
    Df R e (fun a => ∑ b, Γ a b • e b) + Df R (rot e) (fun a => ∑ b, Γ a b • rot e b) =
      2 * (∑ a, Γ a a) * isoF R e := by
  simp only [Df, D1t, isoF, rot, Matrix.cons_val, Fin.sum_univ_four, Rm_add1, Rm_add2, Rm_add3,
    Rm_add4, Rm_smul1, Rm_smul2, Rm_smul3, Rm_smul4, smul_neg, Rm_neg1, Rm_neg2, Rm_neg3, Rm_neg4]
  linear_combination
    (2:ℝ) * Γ 0 0 * Rm_skew34 hR (e 0) (e 1) (e 2) (e 3) +
    (-2:ℝ) * Γ 0 0 * Rm_skew12 hR (e 0) (e 1) (e 3) (e 2) +
    (-1:ℝ) * Γ 0 1 * Rm_skew12 hR (e 0) (e 0) (e 2) (e 3) +
    (2:ℝ) * Γ 0 1 * Rm_skew34 hR (e 0) (e 0) (e 2) (e 3) +
    (-1:ℝ) * Γ 0 1 * Rm_skew12 hR (e 1) (e 1) (e 2) (e 3) +
    (1:ℝ) * Γ 0 2 * Rm_skew34 hR (e 0) (e 2) (e 2) (e 2) +
    (-1:ℝ) * Γ 0 2 * Rm_pair hR (e 0) (e 2) (e 2) (e 2) +
    (-1/2:ℝ) * Γ 0 2 * Rm_skew34 hR (e 0) (e 2) (e 3) (e 3) +
    (1:ℝ) * Γ 0 2 * Rm_bianchi hR (e 0) (e 2) (e 3) (e 3) +
    (-1:ℝ) * Γ 0 2 * Rm_skew12 hR (e 0) (e 3) (e 2) (e 3) +
    (2:ℝ) * Γ 0 2 * Rm_skew34 hR (e 0) (e 3) (e 2) (e 3) +
    (-2:ℝ) * Γ 0 2 * Rm_skew12 hR (e 0) (e 3) (e 3) (e 2) +
    (-2:ℝ) * Γ 0 2 * Rm_skew12 hR (e 1) (e 2) (e 2) (e 3) +
    (2:ℝ) * Γ 0 2 * Rm_skew34 hR (e 1) (e 2) (e 2) (e 3) +
    (-1:ℝ) * Γ 0 2 * Rm_pair hR (e 1) (e 2) (e 3) (e 2) +
    (1:ℝ) * Γ 0 2 * Rm_skew34 hR (e 1) (e 3) (e 3) (e 3) +
    (-1:ℝ) * Γ 0 2 * Rm_pair hR (e 1) (e 3) (e 3) (e 3) +
    (2:ℝ) * Γ 0 3 * Rm_skew12 hR (e 0) (e 2) (e 3) (e 2) +
    (-1:ℝ) * Γ 0 3 * Rm_pair hR (e 0) (e 2) (e 3) (e 2) +
    (1:ℝ) * Γ 0 3 * Rm_skew34 hR (e 0) (e 3) (e 3) (e 3) +
    (-1:ℝ) * Γ 0 3 * Rm_pair hR (e 0) (e 3) (e 3) (e 3) +
    (-1:ℝ) * Γ 0 3 * Rm_skew34 hR (e 1) (e 2) (e 2) (e 2) +
    (1:ℝ) * Γ 0 3 * Rm_pair hR (e 1) (e 2) (e 2) (e 2) +
    (1/2:ℝ) * Γ 0 3 * Rm_skew34 hR (e 1) (e 2) (e 3) (e 3) +
    (-1:ℝ) * Γ 0 3 * Rm_bianchi hR (e 1) (e 2) (e 3) (e 3) +
    (-1:ℝ) * Γ 0 3 * Rm_skew12 hR (e 1) (e 3) (e 2) (e 3) +
    (-1:ℝ) * Γ 1 0 * Rm_skew12 hR (e 0) (e 0) (e 2) (e 3) +
    (-1:ℝ) * Γ 1 0 * Rm_skew12 hR (e 1) (e 1) (e 2) (e 3) +
    (2:ℝ) * Γ 1 0 * Rm_skew34 hR (e 1) (e 1) (e 2) (e 3) +
    (2:ℝ) * Γ 1 1 * Rm_skew34 hR (e 0) (e 1) (e 2) (e 3) +
    (-2:ℝ) * Γ 1 1 * Rm_skew12 hR (e 0) (e 1) (e 3) (e 2) +
    (-2:ℝ) * Γ 1 2 * Rm_skew34 hR (e 0) (e 2) (e 2) (e 3) +
    (1:ℝ) * Γ 1 2 * Rm_pair hR (e 0) (e 2) (e 3) (e 2) +
    (-1:ℝ) * Γ 1 2 * Rm_skew34 hR (e 0) (e 3) (e 3) (e 3) +
    (1:ℝ) * Γ 1 2 * Rm_pair hR (e 0) (e 3) (e 3) (e 3) +
    (1:ℝ) * Γ 1 2 * Rm_skew34 hR (e 1) (e 2) (e 2) (e 2) +
    (-1:ℝ) * Γ 1 2 * Rm_pair hR (e 1) (e 2) (e 2) (e 2) +
    (-1/2:ℝ) * Γ 1 2 * Rm_skew34 hR (e 1) (e 2) (e 3) (e 3) +
    (1:ℝ) * Γ 1 2 * Rm_bianchi hR (e 1) (e 2) (e 3) (e 3) +
    (-1:ℝ) * Γ 1 2 * Rm_skew12 hR (e 1) (e 3) (e 2) (e 3) +
    (2:ℝ) * Γ 1 2 * Rm_skew34 hR (e 1) (e 3) (e 2) (e 3) +
    (1:ℝ) * Γ 1 3 * Rm_skew34 hR (e 0) (e 2) (e 2) (e 2) +
    (-1:ℝ) * Γ 1 3 * Rm_pair hR (e 0) (e 2) (e 2) (e 2) +
    (-1/2:ℝ) * Γ 1 3 * Rm_skew34 hR (e 0) (e 2) (e 3) (e 3) +
    (1:ℝ) * Γ 1 3 * Rm_bianchi hR (e 0) (e 2) (e 3) (e 3) +
    (-1:ℝ) * Γ 1 3 * Rm_skew12 hR (e 0) (e 3) (e 2) (e 3) +
    (-1:ℝ) * Γ 1 3 * Rm_pair hR (e 1) (e 2) (e 3) (e 2) +
    (1:ℝ) * Γ 1 3 * Rm_skew34 hR (e 1) (e 3) (e 3) (e 3) +
    (-1:ℝ) * Γ 1 3 * Rm_pair hR (e 1) (e 3) (e 3) (e 3) +
    (1:ℝ) * Γ 2 0 * Rm_skew12 hR (e 0) (e 0) (e 0) (e 2) +
    (-1:ℝ) * Γ 2 0 * Rm_pair hR (e 0) (e 0) (e 0) (e 2) +
    (-1:ℝ) * Γ 2 0 * Rm_pair hR (e 0) (e 1) (e 0) (e 3) +
    (-1:ℝ) * Γ 2 0 * Rm_pair hR (e 1) (e 0) (e 1) (e 2) +
    (1:ℝ) * Γ 2 0 * Rm_skew12 hR (e 1) (e 1) (e 1) (e 3) +
    (-1:ℝ) * Γ 2 0 * Rm_pair hR (e 1) (e 1) (e 1) (e 3) +
    (-1:ℝ) * Γ 2 1 * Rm_skew12 hR (e 0) (e 0) (e 0) (e 3) +
    (1:ℝ) * Γ 2 1 * Rm_pair hR (e 0) (e 0) (e 0) (e 3) +
    (-1:ℝ) * Γ 2 1 * Rm_skew12 hR (e 0) (e 0) (e 1) (e 2) +
    (2:ℝ) * Γ 2 1 * Rm_bianchi hR (e 0) (e 0) (e 1) (e 2) +
    (-1:ℝ) * Γ 2 1 * Rm_pair hR (e 0) (e 1) (e 0) (e 2) +
    (-2:ℝ) * Γ 2 1 * Rm_skew12 hR (e 0) (e 1) (e 1) (e 3) +
    (1:ℝ) * Γ 2 1 * Rm_pair hR (e 1) (e 0) (e 1) (e 3) +
    (1:ℝ) * Γ 2 1 * Rm_skew12 hR (e 1) (e 1) (e 1) (e 2) +
    (-1:ℝ) * Γ 2 1 * Rm_pair hR (e 1) (e 1) (e 1) (e 2) +
    (2:ℝ) * Γ 2 2 * Rm_skew34 hR (e 0) (e 1) (e 2) (e 3) +
    (-2:ℝ) * Γ 2 2 * Rm_skew12 hR (e 0) (e 1) (e 3) (e 2) +
    (2:ℝ) * Γ 2 3 * Rm_skew12 hR (e 0) (e 1) (e 2) (e 2) +
    (-1:ℝ) * Γ 2 3 * Rm_skew34 hR (e 0) (e 1) (e 2) (e 2) +
    (-1:ℝ) * Γ 2 3 * Rm_skew34 hR (e 0) (e 1) (e 3) (e 3) +
    (1:ℝ) * Γ 3 0 * Rm_skew12 hR (e 0) (e 0) (e 0) (e 3) +
    (-1:ℝ) * Γ 3 0 * Rm_pair hR (e 0) (e 0) (e 0) (e 3) +
    (-2:ℝ) * Γ 3 0 * Rm_skew34 hR (e 0) (e 1) (e 0) (e 2) +
    (1:ℝ) * Γ 3 0 * Rm_pair hR (e 0) (e 1) (e 0) (e 2) +
    (2:ℝ) * Γ 3 0 * Rm_skew12 hR (e 0) (e 1) (e 1) (e 3) +
    (-2:ℝ) * Γ 3 0 * Rm_skew34 hR (e 0) (e 1) (e 1) (e 3) +
    (2:ℝ) * Γ 3 0 * Rm_skew12 hR (e 0) (e 1) (e 3) (e 1) +
    (-1:ℝ) * Γ 3 0 * Rm_pair hR (e 1) (e 0) (e 1) (e 3) +
    (-1:ℝ) * Γ 3 0 * Rm_skew12 hR (e 1) (e 1) (e 1) (e 2) +
    (1:ℝ) * Γ 3 0 * Rm_pair hR (e 1) (e 1) (e 1) (e 2) +
    (1:ℝ) * Γ 3 1 * Rm_skew12 hR (e 0) (e 0) (e 0) (e 2) +
    (-1:ℝ) * Γ 3 1 * Rm_pair hR (e 0) (e 0) (e 0) (e 2) +
    (2:ℝ) * Γ 3 1 * Rm_skew34 hR (e 0) (e 1) (e 0) (e 3) +
    (-1:ℝ) * Γ 3 1 * Rm_pair hR (e 0) (e 1) (e 0) (e 3) +
    (-2:ℝ) * Γ 3 1 * Rm_skew12 hR (e 0) (e 1) (e 3) (e 0) +
    (2:ℝ) * Γ 3 1 * Rm_skew12 hR (e 0) (e 1) (e 1) (e 2) +
    (-2:ℝ) * Γ 3 1 * Rm_skew34 hR (e 0) (e 1) (e 1) (e 2) +
    (-1:ℝ) * Γ 3 1 * Rm_pair hR (e 1) (e 0) (e 1) (e 2) +
    (1:ℝ) * Γ 3 1 * Rm_skew12 hR (e 1) (e 1) (e 1) (e 3) +
    (-1:ℝ) * Γ 3 1 * Rm_pair hR (e 1) (e 1) (e 1) (e 3) +
    (-1:ℝ) * Γ 3 2 * Rm_skew34 hR (e 0) (e 1) (e 2) (e 2) +
    (2:ℝ) * Γ 3 2 * Rm_skew12 hR (e 0) (e 1) (e 3) (e 3) +
    (-1:ℝ) * Γ 3 2 * Rm_skew34 hR (e 0) (e 1) (e 3) (e 3) +
    (2:ℝ) * Γ 3 3 * Rm_skew34 hR (e 0) (e 1) (e 2) (e 3) +
    (-2:ℝ) * Γ 3 3 * Rm_skew12 hR (e 0) (e 1) (e 3) (e 2)

end Submission.Obl.SphereFlow__PIC__null_second_variation
