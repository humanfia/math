import Submission.Obl.Quartic__addressed_candidate_verification.Lift
import Submission.Obl.Quartic__addressed_candidate_verification.Dimensions

set_option autoImplicit false

noncomputable section

namespace Submission.Obl.Quartic__addressed_candidate_verification

open QueryComplexity Matrix WireSimulation

/-- Ancillas introduced by the bit-wire adapter disappear from every product-law average. -/
theorem sum_embed_product {n N w r : ℕ} (fallback : Fin n)
    (f : Fin r → Virtual N w → ℂ) (g : (Fin r → Virtual N w) → ℝ) :
    (∑ u : Fin r → Space n N w,
      (∏ h, Complex.normSq (embed fallback (f h) (u h))) * g (fun h => decode (u h))) =
      ∑ v, (∏ h, Complex.normSq (f h (v h))) * g v := by
  classical
  let enc : (Fin r → Virtual N w) → Fin r → Space n N w :=
    fun v h => encode fallback (v h)
  let F : (Fin r → Space n N w) → ℝ := fun u =>
    (∏ h, Complex.normSq (embed fallback (f h) (u h))) * g (fun h => decode (u h))
  have hinj : Function.Injective enc := by
    intro v v' hv
    funext h
    simpa only [enc, decode_encode] using congrArg decode (congrFun hv h)
  have hzero : ∀ u, u ∉ Finset.univ.image enc → F u = 0 := by
    intro u hu
    have hbad : ∃ h, ¬ ((u h).1 = fallback ∧ (u h).2.1 = false) := by
      by_contra hn
      push Not at hn
      apply hu
      apply Finset.mem_image.mpr
      refine ⟨fun h => decode (u h), Finset.mem_univ _, ?_⟩
      funext h
      have hh := hn h
      rcases uh : u h with ⟨i, b, z⟩
      simp only [uh] at hh
      rcases hh with ⟨hi, hb⟩
      simp [enc, encode, decode, uh, hi, hb]
    obtain ⟨h, hh⟩ := hbad
    have hp : (∏ j, Complex.normSq (embed fallback (f j) (u j))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ h) (by simp [embed, hh])
    simp [F, hp]
  change (∑ u, F u) = _
  calc
    _ = ∑ u ∈ Finset.univ.image enc, F u := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro u _ hu
      exact hzero u hu
    _ = ∑ v, F (enc v) := by
      rw [Finset.sum_image (fun v _ v' _ hv => hinj hv)]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      simp [F, enc, embed, encode, decode]

/-- A fixed basis state used to seed a product of fresh algorithms. -/
def productSeed {n : ℕ} (fallback : Fin n) : QuantumAlgorithm n 1 0 :=
  ⟨fun _ => 1, (fallback, false, 0), fun _ => false⟩

/-- Decode all inputs with fresh retained workspaces, using the accepted tensor compiler. -/
theorem prepare_product {n N w q r : ℕ} (hn : 1 ≤ n)
    (A : QuantumAlgorithm N w q) (wire : Fin r → Fin N → Fin n ⊕ Bool)
    (fallback : Fin n) :
    ∃ (D : QuantumAlgorithm n
        (1 * (n * 2 * Fintype.card (Virtual N w)) ^ r) (0 + r * (2 * q)))
      (output : QBasis n (1 * (n * 2 * Fintype.card (Virtual N w)) ^ r) →
        Fin r → Virtual N w),
      ∀ x (g : (Fin r → Virtual N w) → ℝ),
        (∑ s, Complex.normSq (D.finalState x s) * g (output s)) =
          ∑ u, (∏ h, Complex.normSq
            (A.finalState (fun j => (wire h j).elim x id) (u h))) * g u := by
  classical
  let L := fun h => liftAlgorithm A (wire h) fallback
  obtain ⟨D, e, hD⟩ := tensor_fixed_workspace hn (productSeed fallback) r (fun _ h => L h)
  let output := fun s h => decode ((e s).2 h)
  refine ⟨D, output, ?_⟩
  intro x g
  calc
    _ = ∑ s : QBasis n 1, ∑ u : Fin r → Space n N w,
        Complex.normSq ((productSeed fallback).finalState x s) *
          ((∏ h, Complex.normSq ((L h).finalState x (u h))) * g (fun h => decode (u h))) := by
      rw [← Fintype.sum_prod_type (fun p : QBasis n 1 × (Fin r → Space n N w) =>
        Complex.normSq ((productSeed fallback).finalState x p.1) *
          ((∏ h, Complex.normSq ((L h).finalState x (p.2 h))) * g (fun h => decode (p.2 h))))]
      apply Fintype.sum_equiv e
      intro z
      have hz := hD x (e z).1 (e z).2
      simp only [Prod.mk.eta, Equiv.symm_apply_apply] at hz
      rw [hz]
      simp only [output, Complex.normSq_mul, map_prod, mul_assoc]
    _ = ∑ u : Fin r → Space n N w,
        (∏ h, Complex.normSq ((L h).finalState x (u h))) * g (fun h => decode (u h)) := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul,
        Submission.Obl.Quartic__quantum_list_verification.finalState_normSq, one_mul]
    _ = _ := by
      simp only [L, liftAlgorithm_finalState]
      exact sum_embed_product fallback _ g

end Submission.Obl.Quartic__addressed_candidate_verification
