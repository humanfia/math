import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.RawTracefreeFlow

/-! Evaluation of the unreduced tracefree reaction in an orthonormal basis. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {R : Type*} [CommRing R] [Algebra ℝ R]

theorem frame_ricciReaction_eq
    (K : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hfirst : ∀ i j k l, K i j k l = -K j i k l)
    (hlast : ∀ i j k l, K i j k l = -K i j l k)
    (hpair : ∀ i j k l, K i j k l = K k l i j) (j k : Fin 3) :
    (∑ i, ∑ p, (K i j k p * frameRicci K p i + K i j i p * frameRicci K k p +
      K i k j p * frameRicci K p i + K i k i p * frameRicci K j p)) =
      2 * (∑ i, ∑ p, K i j k p * frameRicci K i p) -
        2 * ∑ p, frameRicci K j p * frameRicci K p k := by
  have hQ := frameRicci_symm K hfirst hlast hpair
  have h1 : (∑ i, ∑ p, K i j k p * frameRicci K p i) =
      ∑ i, ∑ p, K i j k p * frameRicci K i p := by
    exact sum_congr rfl fun i _ => sum_congr rfl fun p _ => by rw [hQ p i]
  have h2 (j k : Fin 3) : (∑ i, ∑ p, K i j i p * frameRicci K k p) =
      -(∑ p, frameRicci K j p * frameRicci K p k) := by
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun p _ => ?_
    simp only [hlast _ j _ p, neg_mul, sum_neg_distrib, ← sum_mul, hQ k p]
    rfl
  have h3 : (∑ i, ∑ p, K i k j p * frameRicci K p i) =
      ∑ i, ∑ p, K i j k p * frameRicci K i p := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun p _ => ?_
    rw [hpair p k j i, hfirst j i p k, hlast i j p k, neg_neg]
  have h4 : (∑ p, frameRicci K k p * frameRicci K p j) =
      ∑ p, frameRicci K j p * frameRicci K p k := by
    exact sum_congr rfl fun p _ => by rw [hQ k p, hQ p j]; ring
  simp only [sum_add_distrib]
  rw [h1, h2 j k, h3, h2 k j, h4]
  ring

theorem tracefreeRawReaction_eval
    (d : Fin 3 → Derivation ℝ R R) (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (g P : Fin 3 → Fin 3 → R) (hg : ∀ i j, g i j = g j i)
    (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i j, ∑ k, g i k * P k j = if i = j then 1 else 0)
    (hPg : ∀ i j, ∑ k, P i k * g k j = if i = j then 1 else 0)
    (φ : R →ₐ[ℝ] ℝ) (hg0 : ∀ i j, φ (g i j) = if i = j then 1 else 0)
    (hP0 : ∀ i j, φ (P i j) = if i = j then 1 else 0) (i j : Fin 3) :
    let Γ := christ (fun a => ⇑(d a)) g P
    let Rc := ricci (fun a => ⇑(d a)) g P
    let S := scal (fun a => ⇑(d a)) g P
    φ (tracefreeRawReaction d Γ g P Rc S i j) =
      tracefreeReactionPolynomial (φ S) (fun i j => φ (tracefreeTensor g Rc S i j)) i j := by
  let Γ := christ (fun a => ⇑(d a)) g P
  let Rc := ricci (fun a => ⇑(d a)) g P
  let S := scal (fun a => ⇑(d a)) g P
  let K := fun i j k l => φ (riemLow (fun a => ⇑(d a)) g P i j k l)
  have h1 : ∀ i j k l, K i j k l = -K j i k l := by
    intro i j k l
    simpa only [K, map_neg] using congrArg φ (coordinate_riemLow_first d g P i j k l)
  have h2 : ∀ i j k l, K i j k l = -K i j l k := by
    intro i j k l
    simpa only [K, map_neg] using congrArg φ (coordinate_riemLow_last d hd g P hg hP i j k l)
  have h3 : ∀ i j k l, K i j k l = K k l i j :=
    fun i j k l => congrArg φ (coordinate_riemLow_pair d hd g P hg hP i j k l)
  have hRc (i j : Fin 3) : φ (Rc i j) = frameRicci K i j := by
    simp only [Rc, ricci, map_sum, map_mul, hP0, ite_mul, one_mul, zero_mul,
      sum_ite_eq, mem_univ, ite_true, frameRicci, K]
  have hS : φ S = frameScalarCurvature K := by
    simp only [S, scal, map_sum, map_mul, hP0, ite_mul, one_mul, zero_mul,
      sum_ite_eq, mem_univ, ite_true, frameScalarCurvature, ← hRc, Rc]
  have hA (i j : Fin 3) : φ (tracefreeTensor g Rc S i j) =
      tracefreeArray (frameRicci K) i j := by
    simp only [tracefreeTensor, Pi.sub_apply, Pi.smul_apply, map_sub, map_smul,
      map_mul, smul_eq_mul, hS, hRc, hg0, tracefreeArray, frameScalarCurvature]
    ring
  have hK (a i j b : Fin 3) : φ (baseCurvature d Γ a i j b) = K i j b a := by
    have hl := congrArg φ (coordinate_riemLow_eq_lower d g P hg hP hgP hPg i j b a)
    simpa only [map_sum, map_mul, hg0, ite_mul, one_mul, zero_mul,
      sum_ite_eq, mem_univ, ite_true, K, Γ] using hl.symm
  change φ (tracefreeRawReaction d Γ g P Rc S i j) =
    tracefreeReactionPolynomial (φ S) (fun i j => φ (tracefreeTensor g Rc S i j)) i j
  have hrr : φ (ricciReaction d Γ P Rc i j) =
      2 * (∑ k, ∑ l, K k i j l * frameRicci K k l) -
        2 * ∑ k, frameRicci K i k * frameRicci K k j := by
    rw [ricciReaction_eq d hd]
    simp only [map_sum, map_mul, map_add, hP0, ite_mul, one_mul, zero_mul,
      sum_ite_eq, mem_univ, ite_true, hK, hRc]
    exact frame_ricciReaction_eq K h1 h2 h3 i j
  simp only [tracefreeRawReaction, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    map_sub, map_add, map_smul, map_mul, smul_eq_mul, hrr, hS, hRc, hg0,
    tensorSquareNorm_eval φ P hP0, hA]
  simpa only [tracefreeRicciReaction, tracefreeReactionPolynomial, mul_assoc] using
    tracefreeRicciReaction_eq K h1 h2 h3 i j

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
