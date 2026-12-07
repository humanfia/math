import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.CovariantFour

open Finset
open scoped Matrix
set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
namespace TensorConnection

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.BianchiAux

variable {A : Type*} [CommRing A] [Algebra ℝ A] {n : ℕ}

/-- Curvature with its output lowered, in the order used by Hamilton's reaction. -/
def lowerCurvature (d : Fin n → Derivation ℝ A A)
    (B : Fin n → Matrix (Fin n) (Fin n) A) (G : Matrix (Fin n) (Fin n) A) : Four (Fin n) A :=
  fun i j k l => (G * bFM d B i j) k l

/-- Metric compatibility converts the gauge derivative to the covariant derivative
of the curvature with its output lowered. -/
theorem nablaFour_lowerCurvature (d : Fin n → Derivation ℝ A A)
    (B : Fin n → Matrix (Fin n) (Fin n) A) (G : Matrix (Fin n) (Fin n) A)
    (hG : ∀ a, bdM (d a) G = (B a)ᵀ * G + G * B a) (a i j k l : Fin n) :
    nablaFour (d a) (B a) (lowerCurvature d B G) i j k l =
      (G * (bdM (d a) (bFM d B i j) + B a * bFM d B i j - bFM d B i j * B a)) k l -
        ∑ q, (B a q i * lowerCurvature d B G q j k l +
          B a q j * lowerCurvature d B G i q k l) := by
  have hm : bdM (d a) (G * bFM d B i j) - (B a)ᵀ * (G * bFM d B i j) -
      (G * bFM d B i j) * B a =
      G * (bdM (d a) (bFM d B i j) + B a * bFM d B i j - bFM d B i j * B a) := by
    rw [bdM_mul, hG]
    noncomm_ring
  have he := congrArg (fun N : Matrix (Fin n) (Fin n) A => N k l) hm
  simp only [Matrix.sub_apply, bdM_apply, Matrix.mul_apply, Matrix.transpose_apply] at he
  change d a (lowerCurvature d B G i j k l) -
      (∑ q, B a q k * lowerCurvature d B G i j q l) -
      (∑ q, lowerCurvature d B G i j k q * B a q l) =
      (G * (bdM (d a) (bFM d B i j) + B a * bFM d B i j - bFM d B i j * B a)) k l at he
  have hc : (∑ q, lowerCurvature d B G i j k q * B a q l) =
      ∑ q, B a q l * lowerCurvature d B G i j k q := sum_congr rfl fun _ _ => mul_comm _ _
  rw [hc] at he
  unfold nablaFour
  simp only [sum_add_distrib]
  linear_combination he

theorem lowerCurvature_first_skew (d : Fin n → Derivation ℝ A A)
    (B : Fin n → Matrix (Fin n) (Fin n) A) (G : Matrix (Fin n) (Fin n) A)
    (i j k l : Fin n) : lowerCurvature d B G i j k l = -lowerCurvature d B G j i k l := by
  unfold lowerCurvature
  rw [bFM_skew d B i j]
  simp

/-- The full second Bianchi identity for any torsion-free metric connection. -/
theorem lowerCurvature_second_bianchi (d : Fin n → Derivation ℝ A A)
    (hd : ∀ a b f, d a (d b f) = d b (d a f))
    (B : Fin n → Matrix (Fin n) (Fin n) A) (G : Matrix (Fin n) (Fin n) A)
    (hG : ∀ a, bdM (d a) G = (B a)ᵀ * G + G * B a)
    (hB : ∀ a b q, B a q b = B b q a) (a i j k l : Fin n) :
    nablaFour (d a) (B a) (lowerCurvature d B G) i j k l +
      nablaFour (d i) (B i) (lowerCurvature d B G) j a k l +
      nablaFour (d j) (B j) (lowerCurvature d B G) a i k l = 0 := by
  have hg := congrArg (fun N : Matrix (Fin n) (Fin n) A => (G * N) k l)
    (gauge_bianchi d hd B a i j)
  simp only [mul_add, Matrix.add_apply, mul_zero, Matrix.zero_apply] at hg
  have hs : ∑ q,
      ((B a q i * lowerCurvature d B G q j k l + B a q j * lowerCurvature d B G i q k l) +
       (B i q j * lowerCurvature d B G q a k l + B i q a * lowerCurvature d B G j q k l) +
       (B j q a * lowerCurvature d B G q i k l + B j q i * lowerCurvature d B G a q k l)) = 0 := by
    apply sum_eq_zero
    intro q _
    rw [hB i a, hB j a, hB j i,
      lowerCurvature_first_skew d B G j q k l,
      lowerCurvature_first_skew d B G q i k l,
      lowerCurvature_first_skew d B G q a k l]
    ring
  simp only [sum_add_distrib] at hs
  rw [nablaFour_lowerCurvature d B G hG, nablaFour_lowerCurvature d B G hG,
    nablaFour_lowerCurvature d B G hG]
  simp only [sum_add_distrib]
  linear_combination hg - hs

/-- The coordinate Levi-Civita connection is metric compatible as a matrix identity. -/
theorem christ_metric_matrix (d : Fin n → Derivation ℝ A A) (g P : Fin n → Fin n → A)
    (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
    (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0) (a : Fin n) :
    bdM (d a) (Matrix.of g) = (bAM d g P a)ᵀ * Matrix.of g + Matrix.of g * bAM d g P a := by
  rw [dg_eq d g hg, A_eq]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, PT_eq P hP]
  rw [Matrix.mul_assoc, PG_eq g P hPg, mul_one, ← Matrix.mul_assoc, GP_eq g P hgP, one_mul]

/-- Lowering the gauge curvature recovers the metric curvature formula. -/
theorem lowerCurvature_christ (d : Fin n → Derivation ℝ A A) (g P : Fin n → Fin n → A)
    (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
    (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0) :
    lowerCurvature d (bAM d g P) (Matrix.of g) =
      fun i j k l => riemLow (fun a => ⇑(d a)) g P i j l k := by
  funext i j k l
  unfold lowerCurvature
  rw [F_eq d g P hg hP hgP hPg, ← Matrix.mul_assoc, GP_eq g P hgP, one_mul]
  rfl

/-- The full second Bianchi identity for the coordinate metric curvature formula. -/
theorem riemLow_second_bianchi (d : Fin n → Derivation ℝ A A)
    (hd : ∀ a b f, d a (d b f) = d b (d a f)) (g P : Fin n → Fin n → A)
    (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
    (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0) (a i j k l : Fin n) :
    let T := fun i j k l => riemLow (fun a => ⇑(d a)) g P i j l k
    nablaFour (d a) (bAM d g P a) T i j k l +
      nablaFour (d i) (bAM d g P i) T j a k l +
      nablaFour (d j) (bAM d g P j) T a i k l = 0 := by
  simpa only [lowerCurvature_christ d g P hg hP hgP hPg] using
    lowerCurvature_second_bianchi d hd (bAM d g P) (Matrix.of g)
      (christ_metric_matrix d g P hg hP hgP hPg)
      (fun a b q => christ_symm d g P hg q a b) a i j k l

end TensorConnection
end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
