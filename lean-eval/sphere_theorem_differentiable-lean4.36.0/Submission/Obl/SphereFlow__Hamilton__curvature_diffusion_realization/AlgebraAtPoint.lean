import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.Contraction
import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.CurvatureSymmetry
import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.TensorEvolution

open Finset
open scoped Matrix
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
namespace TensorConnection

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.BianchiAux

variable {A : Type*} [CommRing A] [Algebra ℝ A] {n : ℕ}

/-- Evaluation of the Ricci-flow identity in a coordinate frame which is
orthonormal at the evaluation point. -/
theorem curvature_evolution_at_orthonormal_point
    (φ : A →ₐ[ℝ] ℝ) (d : Fin n → Derivation ℝ A A) (dt : Derivation ℝ A A)
    (hd : ∀ a b f, d a (d b f) = d b (d a f))
    (hdt : ∀ a f, d a (dt f) = dt (d a f)) (g P : Fin n → Fin n → A)
    (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
    (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0)
    (hflow : ∀ i j, dt (g i j) = (-2 : ℝ) • ricci (fun a => ⇑(d a)) g P i j)
    (horth : ∀ i j, φ (g i j) = if i = j then 1 else 0) :
    let T := fun i j k l => riemLow (fun a => ⇑(d a)) g P i j l k
    let R : CurvatureArray (Fin n) := fun i j k l => φ (T i j k l)
    let W : Fin n → Fin n → CurvatureArray (Fin n) :=
      fun a b i j k l => φ (hessianFour d (bAM d g P) T a b i j k l)
    (fun i j k l => φ (dt (T i j k l))) + ricciAction R = roughLaplacian W + reaction R := by
  obtain ⟨hfirst, hpair, hcyc⟩ := riemLow_symmetries d hd g P hg hP hgP hPg
  let T : Four (Fin n) A := fun i j k l => riemLow (fun a => ⇑(d a)) g P i j l k
  let R : CurvatureArray (Fin n) := fun i j k l => φ (T i j k l)
  let B := bAM d g P
  let H : Matrix (Fin n) (Fin n) A := Matrix.of (ricci (fun a => ⇑(d a)) g P)
  let W : Fin n → Fin n → CurvatureArray (Fin n) :=
    fun a b i j k l => φ (hessianFour d B T a b i j k l)
  change (fun i j k l => φ (dt (T i j k l))) + ricciAction R = roughLaplacian W + reaction R
  have hTlow : lowerCurvature d B (Matrix.of g) = T := lowerCurvature_christ d g P hg hP hgP hPg
  have hBt : ∀ a b q, B a q b = B b q a := fun a b q => christ_symm d g P hg q a b
  have hG : ∀ a, bdM (d a) (Matrix.of g) = (B a)ᵀ * Matrix.of g + Matrix.of g * B a :=
    christ_metric_matrix d g P hg hP hgP hPg
  have hPorth (i j : Fin n) : φ (P i j) = if i = j then 1 else 0 := by
    have he := congrArg φ (hgP i j)
    simpa only [map_sum, map_mul, horth, ite_mul, one_mul, zero_mul, sum_ite_eq,
      mem_univ, ite_true, apply_ite φ, map_one, map_zero] using he
  have hF (a b i j : Fin n) : φ (bFM d B a b i j) = R a b i j := by
    change _ = φ (T a b i j)
    rw [← hTlow]
    simp [lowerCurvature, Matrix.mul_apply, map_sum, map_mul, horth]
  have hcontract : contractTwo (Matrix.of P) T = H := rfl
  have hH (i j : Fin n) : φ (H i j) = ricciArray R i j := by
    rw [← hcontract]
    simp [contractTwo, map_sum, map_mul, hPorth, ricciArray, R]
  have hW (a b i j : Fin n) : φ (hessianTwo d B H a b i j) = ricciArray (W a b) i j := by
    rw [← hcontract, hessianTwo_contract d B (Matrix.of P) T
      (nablaP d g P hg hP hgP hPg)]
    simp [contractTwo, map_sum, map_mul, hPorth, ricciArray, W]
  have hRf : ∀ i j k l, R i j k l = -R j i k l := by
    intro i j k l
    exact (congrArg φ (hfirst i j k l)).trans (map_neg φ _)
  have hRp : ∀ i j k l, R i j k l = R k l i j := fun i j k l => congrArg φ (hpair i j k l)
  have hRc : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0 := by
    intro i j k l
    simpa only [map_add, map_zero] using congrArg φ (hcyc i j k l)
  have hWf : ∀ a b i j k l, W a b i j k l = -W a b j i k l := by
    intro a b i j k l
    simpa only [map_neg] using congrArg φ (hessianFour_first_skew d B T hfirst a b i j k l)
  have hWp : ∀ a b i j k l, W a b i j k l = W a b k l i j := by
    intro a b i j k l
    exact congrArg φ (hessianFour_pair_symm d B T hpair a b i j k l)
  have hWB : ∀ a b i j k l, W a b i j k l + W a i j b k l + W a j b i k l = 0 := by
    intro a b i j k l
    simpa only [map_add, map_zero] using congrArg φ (hessianFour_second_bianchi d B T
      (riemLow_second_bianchi d hd g P hg hP hgP hPg) a b i j k l)
  have hWC : ∀ a b i j k l, W a b i j k l - W b a i j k l = -curvatureAction R a b i j k l := by
    intro a b i j k l
    have he := congrArg φ (hessianFour_commutator d hd B hBt T a b i j k l)
    change φ (hessianFour d B T a b i j k l - hessianFour d B T b a i j k l) =
      φ (-∑ q, (bFM d B a b q i * T q j k l + bFM d B a b q j * T i q k l +
        bFM d B a b q k * T i j q l + bFM d B a b q l * T i j k q)) at he
    simpa only [map_sub, map_neg, map_sum, map_add, map_mul, hF, curvatureAction] using he
  apply moving_frame_evolution_algebra R hRf hRp hRc W hWf hWp hWB hWC
  intro i j k l
  have hGs : (Matrix.of g)ᵀ = Matrix.of g := PT_eq g hg
  have hflowM : bdM dt (Matrix.of g) = (-2 : ℝ) • H := by ext i j; exact hflow i j
  have he := congrArg φ (curvature_variation_hessian d dt hd hdt B (Matrix.of g) H hG hGs hBt hflowM i j k l)
  rw [hTlow] at he
  simp only [map_add, map_sub, hW, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.transpose_apply, map_sum, map_mul, hF, hH] at he
  have hskew (q : Fin n) : R i j q k = -R i j k q := array_last_skew R hRf hRp i j q k
  have hRic (q : Fin n) : ricciArray R q l = ricciArray R l q := by
    unfold ricciArray
    exact sum_congr rfl fun p _ => hRp p q p l
  simp only [ricciHessian]
  rw [← sum_sub_distrib] at he
  have hs : (∑ q, (R i j q k * ricciArray R q l - ricciArray R k q * R i j q l)) =
      -∑ q, (ricciArray R k q * R i j q l + ricciArray R l q * R i j k q) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun q _ => by rw [hskew q, hRic q]; ring
  rw [hs] at he
  simpa only [sub_eq_add_neg] using he

end TensorConnection
end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
