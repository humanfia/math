import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.TensorConnection

open Finset Function
open scoped Matrix
set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
namespace TensorConnection

variable {A : Type*} [CommRing A] [Algebra ℝ A]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Four-tensor components in curried form. -/
abbrev Four (ι A : Type*) := ι → ι → ι → ι → A

def packFour (T : Four ι A) : Components (Fin 4) ι A := fun v => T (v 0) (v 1) (v 2) (v 3)

/-- Coordinate covariant differentiation of a four-tensor. -/
def nablaFour (δ : Derivation ℝ A A) (B : Matrix ι ι A) (T : Four ι A) : Four ι A :=
  fun i j k l => δ (T i j k l) - ∑ q,
    (B q i * T q j k l + B q j * T i q k l + B q k * T i j q l + B q l * T i j k q)

theorem action_packFour (B : Matrix ι ι A) (T : Four ι A) (v : Fin 4 → ι) :
    action B (packFour T) v = ∑ q,
      (B q (v 0) * T q (v 1) (v 2) (v 3) + B q (v 1) * T (v 0) q (v 2) (v 3) +
       B q (v 2) * T (v 0) (v 1) q (v 3) + B q (v 3) * T (v 0) (v 1) (v 2) q) := by
  simp [action_apply, Fin.sum_univ_succ, packFour, sum_add_distrib, add_assoc]

theorem packFour_nabla (δ : Derivation ℝ A A) (B : Matrix ι ι A) (T : Four ι A) :
    packFour (nablaFour δ B T) = nabla δ B (packFour T) := by
  funext v
  simp [nabla, derivative_apply, action_packFour, packFour, nablaFour]

/-- Commuting two covariant derivatives gives the curvature action in all four slots. -/
theorem nablaFour_commutator (δ ε : Derivation ℝ A A) (h : ∀ f, δ (ε f) = ε (δ f))
    (B C : Matrix ι ι A) (T : Four ι A) (i j k l : ι) :
    nablaFour δ B (nablaFour ε C T) i j k l -
      nablaFour ε C (nablaFour δ B T) i j k l =
    -∑ q, ((C.map δ - B.map ε + B * C - C * B) q i * T q j k l +
      (C.map δ - B.map ε + B * C - C * B) q j * T i q k l +
      (C.map δ - B.map ε + B * C - C * B) q k * T i j q l +
      (C.map δ - B.map ε + B * C - C * B) q l * T i j k q) := by
  have he := congrArg (fun L : Module.End ℝ (Components (Fin 4) ι A) =>
    L (packFour T) ![i, j, k, l]) (nabla_commutator δ ε h B C)
  simpa [LinearMap.sub_apply, Pi.sub_apply, Module.End.mul_apply,
    ← packFour_nabla, LinearMap.neg_apply, Pi.neg_apply, action_packFour,
    packFour] using he

/-- The second covariant derivative includes the derivative-direction slot. -/
def hessianFour (d : ι → Derivation ℝ A A) (B : ι → Matrix ι ι A)
    (T : Four ι A) (a b : ι) : Four ι A := fun i j k l =>
  nablaFour (d a) (B a) (nablaFour (d b) (B b) T) i j k l -
    ∑ q, B a q b * nablaFour (d q) (B q) T i j k l

theorem hessianFour_commutator (d : ι → Derivation ℝ A A)
    (hd : ∀ a b f, d a (d b f) = d b (d a f))
    (B : ι → Matrix ι ι A) (hB : ∀ a b q, B a q b = B b q a)
    (T : Four ι A) (a b i j k l : ι) :
    hessianFour d B T a b i j k l - hessianFour d B T b a i j k l =
    -∑ q, (((B b).map (d a) - (B a).map (d b) + B a * B b - B b * B a) q i * T q j k l +
      ((B b).map (d a) - (B a).map (d b) + B a * B b - B b * B a) q j * T i q k l +
      ((B b).map (d a) - (B a).map (d b) + B a * B b - B b * B a) q k * T i j q l +
      ((B b).map (d a) - (B a).map (d b) + B a * B b - B b * B a) q l * T i j k q) := by
  unfold hessianFour
  simp_rw [hB a b]
  rw [sub_sub_sub_cancel_right]
  exact nablaFour_commutator (d a) (d b) (hd a b) (B a) (B b) T i j k l

/-- Covariant differentiation preserves antisymmetry in the first pair. -/
theorem nablaFour_first_skew (δ : Derivation ℝ A A) (B : Matrix ι ι A)
    (T : Four ι A) (hT : ∀ i j k l, T i j k l = -T j i k l) (i j k l : ι) :
    nablaFour δ B T i j k l = -nablaFour δ B T j i k l := by
  have hder : δ (T i j k l) = -δ (T j i k l) := by rw [hT i j k l, map_neg]
  have hs : (∑ q, (B q i * T q j k l + B q j * T i q k l +
      B q k * T i j q l + B q l * T i j k q)) =
      -∑ q, (B q j * T q i k l + B q i * T j q k l +
      B q k * T j i q l + B q l * T j i k q) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro q _
    rw [hT q j k l, hT i q k l, hT i j q l, hT i j k q]
    ring
  unfold nablaFour
  rw [hder, hs]
  ring

/-- Covariant differentiation preserves exchange of the two pairs. -/
theorem nablaFour_pair_symm (δ : Derivation ℝ A A) (B : Matrix ι ι A)
    (T : Four ι A) (hT : ∀ i j k l, T i j k l = T k l i j) (i j k l : ι) :
    nablaFour δ B T i j k l = nablaFour δ B T k l i j := by
  unfold nablaFour
  rw [hT i j k l]
  congr 1
  apply sum_congr rfl
  intro q _
  rw [hT q j k l, hT i q k l, hT i j q l, hT i j k q]
  ring

/-- The curvature Hessian has the same pair antisymmetry. -/
theorem hessianFour_first_skew (d : ι → Derivation ℝ A A) (B : ι → Matrix ι ι A)
    (T : Four ι A) (hT : ∀ i j k l, T i j k l = -T j i k l) (a b i j k l : ι) :
    hessianFour d B T a b i j k l = -hessianFour d B T a b j i k l := by
  unfold hessianFour
  rw [nablaFour_first_skew (d a) (B a) _ (nablaFour_first_skew (d b) (B b) T hT)]
  simp_rw [(fun q => nablaFour_first_skew (d q) (B q) T hT i j k l), mul_neg, sum_neg_distrib]
  ring

theorem hessianFour_pair_symm (d : ι → Derivation ℝ A A) (B : ι → Matrix ι ι A)
    (T : Four ι A) (hT : ∀ i j k l, T i j k l = T k l i j) (a b i j k l : ι) :
    hessianFour d B T a b i j k l = hessianFour d B T a b k l i j := by
  unfold hessianFour
  rw [nablaFour_pair_symm (d a) (B a) _ (nablaFour_pair_symm (d b) (B b) T hT)]
  simp_rw [(fun q => nablaFour_pair_symm (d q) (B q) T hT i j k l)]

/-- Differentiating the second Bianchi identity covariantly gives its Hessian form. -/
theorem hessianFour_second_bianchi (d : ι → Derivation ℝ A A) (B : ι → Matrix ι ι A)
    (T : Four ι A)
    (hT : ∀ b i j k l, nablaFour (d b) (B b) T i j k l +
      nablaFour (d i) (B i) T j b k l + nablaFour (d j) (B j) T b i k l = 0)
    (a b i j k l : ι) :
    hessianFour d B T a b i j k l + hessianFour d B T a i j b k l +
      hessianFour d B T a j b i k l = 0 := by
  let N := fun b => nablaFour (d b) (B b) T
  have hd : d a (N b i j k l) + d a (N i j b k l) + d a (N j b i k l) = 0 := by
    simpa only [map_add, map_zero] using congrArg (d a) (hT b i j k l)
  have hsum : ∑ q,
      ((B a q i * N b q j k l + B a q j * N b i q k l +
        B a q k * N b i j q l + B a q l * N b i j k q) + B a q b * N q i j k l +
       (B a q j * N i q b k l + B a q b * N i j q k l +
        B a q k * N i j b q l + B a q l * N i j b k q) + B a q i * N q j b k l +
       (B a q b * N j q i k l + B a q i * N j b q k l +
        B a q k * N j b i q l + B a q l * N j b i k q) + B a q j * N q b i k l) = 0 := by
    apply sum_eq_zero
    intro q _
    linear_combination (B a q b) * hT q i j k l + (B a q i) * hT b q j k l +
      (B a q j) * hT b i q k l + (B a q k) * hT b i j q l + (B a q l) * hT b i j k q
  simp only [sum_add_distrib] at hsum
  change (d a (N b i j k l) - _ - _) + (d a (N i j b k l) - _ - _) +
    (d a (N j b i k l) - _ - _) = 0
  simp only [sum_add_distrib]
  linear_combination hd - hsum

end TensorConnection
end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
