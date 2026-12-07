import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.CovariantTwo

open Finset
open scoped Matrix
set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
namespace TensorConnection

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.BianchiAux

variable {A : Type*} [CommRing A] [Algebra ℝ A] {n : ℕ}

theorem bdM_smul (δ : Derivation ℝ A A) (r : ℝ) (H : Matrix (Fin n) (Fin n) A) :
    bdM δ (r • H) = r • bdM δ H := by ext i j; simp [bdM_apply]

theorem nablaTwo_smul (δ : Derivation ℝ A A) (B H : Matrix (Fin n) (Fin n) A) (r : ℝ) :
    nablaTwo δ B (r • H) = r • nablaTwo δ B H := by
  simp [nablaTwo, bdM_smul, smul_sub]

/-- The variation of the connection, with its output index lowered. -/
def lowConnectionVariation (dt : Derivation ℝ A A)
    (B : Fin n → Matrix (Fin n) (Fin n) A) (G : Matrix (Fin n) (Fin n) A)
    (a : Fin n) : Matrix (Fin n) (Fin n) A := G * bdM dt (B a)

theorem lowConnectionVariation_torsion (dt : Derivation ℝ A A)
    (B : Fin n → Matrix (Fin n) (Fin n) A) (G : Matrix (Fin n) (Fin n) A)
    (hB : ∀ a b q, B a q b = B b q a) (a k l : Fin n) :
    lowConnectionVariation dt B G a k l = lowConnectionVariation dt B G l k a := by
  simp only [lowConnectionVariation, Matrix.mul_apply, bdM_apply]
  exact sum_congr rfl fun q _ => by rw [hB a l q]

/-- Under `g' = -2 H`, the variation of the lowered connection is the alternating
covariant derivative of `H`. -/
theorem lowConnectionVariation_eq (d : Fin n → Derivation ℝ A A) (dt : Derivation ℝ A A)
    (hdt : ∀ a f, d a (dt f) = dt (d a f))
    (B : Fin n → Matrix (Fin n) (Fin n) A) (G H : Matrix (Fin n) (Fin n) A)
    (hG : ∀ a, bdM (d a) G = (B a)ᵀ * G + G * B a) (hGs : Gᵀ = G)
    (hB : ∀ a b q, B a q b = B b q a) (hflow : bdM dt G = (-2 : ℝ) • H) :
    lowConnectionVariation dt B G = koszulCombination (fun a => nablaTwo (d a) (B a) H) := by
  have hv (a : Fin n) : (-2 : ℝ) • nablaTwo (d a) (B a) H =
      (lowConnectionVariation dt B G a)ᵀ + lowConnectionVariation dt B G a := by
    rw [← nablaTwo_smul, ← hflow, variation_metric_compatibility d dt hdt B G hG]
    simp only [lowConnectionVariation, Matrix.transpose_mul, hGs]
  funext a k l
  have h1 := congrArg (fun N : Matrix (Fin n) (Fin n) A => N k l) (hv a)
  have h2 := congrArg (fun N : Matrix (Fin n) (Fin n) A => N a k) (hv l)
  have h3 := congrArg (fun N : Matrix (Fin n) (Fin n) A => N a l) (hv k)
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply] at h1 h2 h3
  rw [lowConnectionVariation_torsion dt B G hB l k a,
    lowConnectionVariation_torsion dt B G hB l a k] at h2
  rw [lowConnectionVariation_torsion dt B G hB k l a] at h3
  unfold koszulCombination
  linear_combination (norm := module) -(1 / 2 : ℝ) • h1 - (1 / 2 : ℝ) • h2 + (1 / 2 : ℝ) • h3

/-- The variation of gauge curvature is the covariant exterior derivative of the
variation of the connection. -/
theorem gauge_curvature_variation (d : Fin n → Derivation ℝ A A) (dt : Derivation ℝ A A)
    (hdt : ∀ a f, d a (dt f) = dt (d a f))
    (B : Fin n → Matrix (Fin n) (Fin n) A) (i j : Fin n) :
    bdM dt (bFM d B i j) =
      bdM (d i) (bdM dt (B j)) - bdM (d j) (bdM dt (B i)) +
      B i * bdM dt (B j) - bdM dt (B j) * B i -
      B j * bdM dt (B i) + bdM dt (B i) * B j := by
  simp only [bFM, bdM_sub, bdM_add, bdM_mul]
  rw [← bdM_commute (d i) dt (hdt i), ← bdM_commute (d j) dt (hdt j)]
  abel

/-- Lowering the connection variation is compatible with covariant differentiation. -/
theorem nabla_lowConnectionVariation (d : Fin n → Derivation ℝ A A) (dt : Derivation ℝ A A)
    (B : Fin n → Matrix (Fin n) (Fin n) A) (G : Matrix (Fin n) (Fin n) A)
    (hG : ∀ a, bdM (d a) G = (B a)ᵀ * G + G * B a) (i j : Fin n) :
    nablaTwo (d i) (B i) (lowConnectionVariation dt B G j) =
      G * (bdM (d i) (bdM dt (B j)) + B i * bdM dt (B j) - bdM dt (B j) * B i) := by
  simp only [nablaTwo, lowConnectionVariation, bdM_mul, hG]
  noncomm_ring

/-- Variation of the full lowered curvature tensor. -/
theorem lowerCurvature_variation (d : Fin n → Derivation ℝ A A) (dt : Derivation ℝ A A)
    (hdt : ∀ a f, d a (dt f) = dt (d a f))
    (B : Fin n → Matrix (Fin n) (Fin n) A) (G : Matrix (Fin n) (Fin n) A)
    (hG : ∀ a, bdM (d a) G = (B a)ᵀ * G + G * B a)
    (hB : ∀ a b q, B a q b = B b q a) (i j : Fin n) :
    bdM dt (G * bFM d B i j) = bdM dt G * bFM d B i j +
      nablaThree d B (lowConnectionVariation dt B G) i j -
      nablaThree d B (lowConnectionVariation dt B G) j i := by
  simp only [nablaThree, nabla_lowConnectionVariation d dt B G hG]
  simp_rw [hB i j]
  rw [bdM_mul, gauge_curvature_variation d dt hdt]
  noncomm_ring

/-- The full curvature variation under `g' = -2 H`, with all Hessian and
curvature terms retained. Taking `H` to be Ricci is the Ricci-flow variation formula. -/
theorem curvature_variation_hessian (d : Fin n → Derivation ℝ A A) (dt : Derivation ℝ A A)
    (hd : ∀ a b f, d a (d b f) = d b (d a f))
    (hdt : ∀ a f, d a (dt f) = dt (d a f))
    (B : Fin n → Matrix (Fin n) (Fin n) A) (G H : Matrix (Fin n) (Fin n) A)
    (hG : ∀ a, bdM (d a) G = (B a)ᵀ * G + G * B a) (hGs : Gᵀ = G)
    (hB : ∀ a b q, B a q b = B b q a) (hflow : bdM dt G = (-2 : ℝ) • H)
    (i j k l : Fin n) :
    dt (lowerCurvature d B G i j k l) =
      hessianTwo d B H i k j l - hessianTwo d B H i l j k -
      hessianTwo d B H j k i l + hessianTwo d B H j l i k +
      ((bFM d B i j)ᵀ * H - H * bFM d B i j) k l := by
  have hv := congrArg (fun N : Matrix (Fin n) (Fin n) A => N k l)
    (lowerCurvature_variation d dt hdt B G hG hB i j)
  rw [hflow, lowConnectionVariation_eq d dt hdt B G H hG hGs hB hflow] at hv
  simp only [Matrix.sub_apply, Matrix.add_apply, bdM_apply,
    smul_mul_assoc, Matrix.smul_apply, nablaThree_koszulCombination] at hv
  simp only [sub_neg_eq_add, ← sub_eq_add_neg] at hv
  change dt (lowerCurvature d B G i j k l) =
    (-2 : ℝ) • (H * bFM d B i j) k l -
      (hessianTwo d B H i j k l + hessianTwo d B H i l j k - hessianTwo d B H i k j l) +
      (hessianTwo d B H j i k l + hessianTwo d B H j l i k - hessianTwo d B H j k i l) at hv
  have hc := congrArg (fun N : Matrix (Fin n) (Fin n) A => N k l)
    (hessianTwo_commutator d hd B hB H i j)
  simp only [Matrix.sub_apply, neg_mul, Matrix.neg_apply] at hc
  simp only [Matrix.sub_apply]
  linear_combination (norm := module) hv - hc

end TensorConnection
end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
