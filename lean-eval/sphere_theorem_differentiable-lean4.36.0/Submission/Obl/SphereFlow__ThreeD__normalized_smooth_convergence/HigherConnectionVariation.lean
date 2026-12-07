import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.VariationOperator
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.HigherRicci

/-! All derivatives of connection variation are bounded by Ricci derivatives. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

variable {R : Type*} [CommRing R] [Algebra ℝ R]

theorem higher_connection_variation_bound
    (d : Fin 3 → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (hdt : ∀ i f, dt (d i f) = d i (dt f))
    (g P Rc : Fin 3 → Fin 3 → R) (hg : ∀ i j, g i j = g j i)
    (hPg : ∀ i j, ∑ k, P i k * g k j = if i = j then 1 else 0)
    (Γ : Fin 3 → Fin 3 → Fin 3 → R) (hΓ : ∀ k i j, Γ k i j = Γ k j i)
    (hmet : ∀ m i j, d m (g i j) = ∑ k, (Γ k m i * g k j + g i k * Γ k m j))
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (hflow : ∀ i j, dt (g i j) = -2 * Rc i j)
    (φ : R →ₐ[ℝ] ℝ) (hP0 : ∀ i j, |φ (P i j)| ≤ 1)
    (n : ℕ) {B : ℝ}
    (hRc : ∀ p, |φ (jetSection d (covTwoConnection Γ) Γ (Function.uncurry Rc) (1+n) p)| ≤ B)
    (p : JetIndex (Fin 3) (Fin 3 × (Fin 3 × Fin 3)) n) :
    |φ (jetSection d
      (jetConnection (endomorphismConnection (fun m a b => Γ a m b)) Γ 1) Γ
      (variationSection dt (fun m a b => Γ a m b)) n p)| ≤ 2187*B := by
  let good := fun ψ : R →ₐ[ℝ] ℝ => ∀ i j, |ψ (P i j)| ≤ 1
  let L := connectionVariationOperation d Γ P hP good (fun _ h => h)
  have he : variationSection dt (fun m a b => Γ a m b) =
      arrayLinear L.coeff (jetSection d (covTwoConnection Γ) Γ (Function.uncurry Rc) 1) := by
    funext ⟨i,a,j⟩
    rw [show L = connectionVariationOperation d Γ P hP good (fun _ h => h) from rfl,
      connectionVariationOperation_apply]
    simp only [variationSection, jetSection, jetConnection, ← covDerivativeTwo_eq]
    exact connection_variation d dt hdt g P Rc hg hPg Γ hΓ hmet hflow a i j
  have hu (q : JetIndex (Fin 3) (Fin 3 × (Fin 3 × Fin 3)) n) :
      |φ (jetSection d (jetConnection (covTwoConnection Γ) Γ 1) Γ
        (jetSection d (covTwoConnection Γ) Γ (Function.uncurry Rc) 1) n q)| ≤ B := by
    rw [jetSection_shift]
    exact hRc _
  rw [he]
  have hb := abs_parallelLinear_jet_le L.parallel Γ
    (jetSection d (covTwoConnection Γ) Γ (Function.uncurry Rc) 1) φ
    L.bound_nonneg (L.coeff_bound φ hP0) n hu p
  have hL : L.bound = 81 := by
    norm_num [L, connectionVariationOperation, BoundedParallelLinear.comp,
      raiseVariationOperation, variationCombinationOperation, Fintype.card_prod]
  rw [hL] at hb
  norm_num only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at hb
  convert hb using 1
  · rfl
  · ring

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
