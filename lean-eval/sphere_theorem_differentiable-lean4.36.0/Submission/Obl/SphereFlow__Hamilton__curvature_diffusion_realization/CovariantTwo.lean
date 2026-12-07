import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.LowBianchi

open Finset
open scoped Matrix
set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
namespace TensorConnection

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.BianchiAux

variable {A : Type*} [CommRing A] [Algebra ℝ A] {n : ℕ}

theorem bdM_commute (δ ε : Derivation ℝ A A) (h : ∀ f, δ (ε f) = ε (δ f))
    (G : Matrix (Fin n) (Fin n) A) : bdM δ (bdM ε G) = bdM ε (bdM δ G) := by
  ext i j
  exact h (G i j)

/-- Covariant differentiation of a bilinear form, in matrix notation. -/
def nablaTwo (δ : Derivation ℝ A A) (B H : Matrix (Fin n) (Fin n) A) :
    Matrix (Fin n) (Fin n) A := bdM δ H - Bᵀ * H - H * B

theorem nablaTwo_apply (δ : Derivation ℝ A A) (B H : Matrix (Fin n) (Fin n) A) (i j : Fin n) :
    nablaTwo δ B H i j = δ (H i j) - ∑ q, (B q i * H q j + B q j * H i q) := by
  simp only [nablaTwo, Matrix.sub_apply, bdM_apply, Matrix.mul_apply,
    Matrix.transpose_apply, sum_add_distrib]
  have hc : (∑ q, H i q * B q j) = ∑ q, B q j * H i q := sum_congr rfl fun _ _ => mul_comm _ _
  rw [hc]
  ring

theorem nablaTwo_symm (δ : Derivation ℝ A A) (B H : Matrix (Fin n) (Fin n) A)
    (hH : Hᵀ = H) : (nablaTwo δ B H)ᵀ = nablaTwo δ B H := by
  simp only [nablaTwo, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_transpose, ← bdM_transpose, hH]
  abel

/-- The commutator on bilinear forms. -/
theorem nablaTwo_commutator (δ ε : Derivation ℝ A A) (h : ∀ f, δ (ε f) = ε (δ f))
    (B C H : Matrix (Fin n) (Fin n) A) :
    nablaTwo δ B (nablaTwo ε C H) - nablaTwo ε C (nablaTwo δ B H) =
      -(bdM δ C - bdM ε B + B * C - C * B)ᵀ * H -
        H * (bdM δ C - bdM ε B + B * C - C * B) := by
  simp only [nablaTwo, bdM_sub, bdM_mul, bdM_transpose,
    Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul]
  rw [bdM_commute δ ε h H]
  noncomm_ring

/-- Covariant differentiation of a covariant three-tensor, with one index separated. -/
def nablaThree (d : Fin n → Derivation ℝ A A) (B : Fin n → Matrix (Fin n) (Fin n) A)
    (H : Fin n → Matrix (Fin n) (Fin n) A) (a b : Fin n) : Matrix (Fin n) (Fin n) A :=
  nablaTwo (d a) (B a) (H b) - ∑ q, B a q b • H q

theorem nablaThree_apply (d : Fin n → Derivation ℝ A A) (B : Fin n → Matrix (Fin n) (Fin n) A)
    (H : Fin n → Matrix (Fin n) (Fin n) A) (a b i j : Fin n) :
    nablaThree d B H a b i j = d a (H b i j) -
      ∑ q, (B a q b * H q i j + B a q i * H b q j + B a q j * H b i q) := by
  simp only [nablaThree, Matrix.sub_apply, nablaTwo_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, sum_add_distrib]
  ring

/-- The second covariant derivative of a bilinear form. -/
def hessianTwo (d : Fin n → Derivation ℝ A A) (B : Fin n → Matrix (Fin n) (Fin n) A)
    (H : Matrix (Fin n) (Fin n) A) (a b : Fin n) : Matrix (Fin n) (Fin n) A :=
  nablaThree d B (fun q => nablaTwo (d q) (B q) H) a b

theorem hessianTwo_commutator (d : Fin n → Derivation ℝ A A)
    (hd : ∀ a b f, d a (d b f) = d b (d a f))
    (B : Fin n → Matrix (Fin n) (Fin n) A) (hB : ∀ a b q, B a q b = B b q a)
    (H : Matrix (Fin n) (Fin n) A) (a b : Fin n) :
    hessianTwo d B H a b - hessianTwo d B H b a =
      -(bFM d B a b)ᵀ * H - H * bFM d B a b := by
  unfold hessianTwo nablaThree
  simp_rw [hB a b]
  rw [sub_sub_sub_cancel_right]
  exact nablaTwo_commutator (d a) (d b) (hd a b) (B a) (B b) H

/-- The alternating permutation appearing in the variation of Christoffel symbols. -/
def koszulCombination (N : Fin n → Matrix (Fin n) (Fin n) A) :
    Fin n → Matrix (Fin n) (Fin n) A := fun b k l => -(N b k l + N l b k - N k b l)

theorem nablaThree_koszulCombination (d : Fin n → Derivation ℝ A A)
    (B : Fin n → Matrix (Fin n) (Fin n) A)
    (N : Fin n → Matrix (Fin n) (Fin n) A) (a b k l : Fin n) :
    nablaThree d B (koszulCombination N) a b k l =
      -(nablaThree d B N a b k l + nablaThree d B N a l b k - nablaThree d B N a k b l) := by
  simp only [nablaThree_apply, koszulCombination, map_neg, map_add, map_sub,
    mul_neg, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, sum_neg_distrib]
  ring

/-- Differentiating metric compatibility gives the covariant derivative of the
metric variation without differentiating an inverse matrix. -/
theorem variation_metric_compatibility (d : Fin n → Derivation ℝ A A) (dt : Derivation ℝ A A)
    (hdt : ∀ a f, d a (dt f) = dt (d a f))
    (B : Fin n → Matrix (Fin n) (Fin n) A) (G : Matrix (Fin n) (Fin n) A)
    (hG : ∀ a, bdM (d a) G = (B a)ᵀ * G + G * B a) (a : Fin n) :
    nablaTwo (d a) (B a) (bdM dt G) = (bdM dt (B a))ᵀ * G + G * bdM dt (B a) := by
  unfold nablaTwo
  rw [bdM_commute (d a) dt (hdt a), hG]
  simp only [bdM_add, bdM_mul, bdM_transpose]
  noncomm_ring

end TensorConnection
end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
