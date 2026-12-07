import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.LowBianchi

open Finset
open scoped Matrix
set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
namespace TensorConnection

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.BianchiAux

variable {A : Type*} [CommRing A] [Algebra ℝ A] {n : ℕ}

/-- The first Bianchi identity of a torsion-free connection in a coordinate frame. -/
theorem gauge_first_bianchi (d : Fin n → Derivation ℝ A A)
    (B : Fin n → Matrix (Fin n) (Fin n) A) (hB : ∀ a b q, B a q b = B b q a)
    (i j k q : Fin n) : bFM d B i j q k + bFM d B j k q i + bFM d B k i q j = 0 := by
  have hs : ∑ p, (B i q p * B j p k - B j q p * B i p k +
      (B j q p * B k p i - B k q p * B j p i) +
      (B k q p * B i p j - B i q p * B k p j)) = 0 := by
    apply sum_eq_zero
    intro p _
    rw [hB j k p, hB i k p, hB j i p]
    ring
  simp only [bFM, Matrix.sub_apply, Matrix.add_apply, bdM_apply, Matrix.mul_apply]
  rw [hB j k q, hB i k q, hB j i q]
  simp only [sum_add_distrib, sum_sub_distrib] at hs
  linear_combination hs

theorem lowerCurvature_cyclic_last (d : Fin n → Derivation ℝ A A)
    (B : Fin n → Matrix (Fin n) (Fin n) A) (G : Matrix (Fin n) (Fin n) A)
    (hB : ∀ a b q, B a q b = B b q a) (i j k l : Fin n) :
    lowerCurvature d B G i j k l + lowerCurvature d B G j l k i +
      lowerCurvature d B G l i k j = 0 := by
  simp only [lowerCurvature, Matrix.mul_apply, ← sum_add_distrib]
  apply sum_eq_zero
  intro q _
  linear_combination G k q * gauge_first_bianchi d B hB i j l q

/-- Skewness in each pair and the cyclic identity imply exchange of pairs. -/
theorem pair_symm_of_skew_bianchi {ι : Type*} (R : Four ι A)
    (hf : ∀ i j k l, R i j k l = -R j i k l)
    (hl : ∀ i j k l, R i j k l = -R i j l k)
    (hb : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)
    (i j k l : ι) : R i j k l = R k l i j := by
  have h1 := hb i j k l
  have h2 := hb i j l k
  have h3 := hb k l i j
  have h4 := hb k l j i
  rw [hf k i j l] at h1
  rw [hl i j l k, hf l i j k] at h2
  rw [hf l i k j, hl i l k j, hl i k l j] at h3
  rw [hl k l j i, hf l j k i, hl j l k i, hl j k l i] at h4
  linear_combination (norm := module)
    (1 / 2 : ℝ) • h1 - (1 / 2 : ℝ) • h2 - (1 / 2 : ℝ) • h3 + (1 / 2 : ℝ) • h4

/-- All algebraic curvature symmetries of the coordinate metric formula. -/
theorem riemLow_symmetries (d : Fin n → Derivation ℝ A A)
    (hd : ∀ a b f, d a (d b f) = d b (d a f)) (g P : Fin n → Fin n → A)
    (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
    (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0) :
    let T := fun i j k l => riemLow (fun a => ⇑(d a)) g P i j l k
    (∀ i j k l, T i j k l = -T j i k l) ∧
    (∀ i j k l, T i j k l = T k l i j) ∧
    (∀ i j k l, T i j k l + T j k i l + T k i j l = 0) := by
  let T : Four (Fin n) A := fun i j k l => riemLow (fun a => ⇑(d a)) g P i j l k
  have he : lowerCurvature d (bAM d g P) (Matrix.of g) = T :=
    lowerCurvature_christ d g P hg hP hgP hPg
  have hf : ∀ i j k l, T i j k l = -T j i k l := by
    intro i j k l
    simpa only [he] using lowerCurvature_first_skew d (bAM d g P) (Matrix.of g) i j k l
  have hl : ∀ i j k l, T i j k l = -T i j l k := by
    intro i j k l
    exact congrArg (fun N : Matrix (Fin n) (Fin n) A => N k l) (L_skew d hd g P hg hP i j)
  have hb : ∀ i j k l, T i j k l + T j k i l + T k i j l = 0 := by
    intro i j k l
    have hb := lowerCurvature_cyclic_last d (bAM d g P) (Matrix.of g)
      (fun a b q => christ_symm d g P hg q a b) i j l k
    rw [he, hl i j l k, hl j k l i, hl k i l j] at hb
    linear_combination -hb
  exact ⟨hf, pair_symm_of_skew_bianchi T hf hl hb, hb⟩

end TensorConnection
end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
