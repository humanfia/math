import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.NonorthogonalHigherRicci
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.HigherConnectionVariation

/-! Fixed-coordinate bounds for all covariant derivatives of the connection variation. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

variable {R : Type*} [CommRing R] [Algebra ℝ R]

set_option maxHeartbeats 800000 in
theorem higher_connection_variation_coordinate_bound
    (d : Fin 3 → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (hdt : ∀ i f, dt (d i f) = d i (dt f))
    (g P Rc : Fin 3 → Fin 3 → R) (hg : ∀ i j, g i j = g j i)
    (hPg : ∀ i j, ∑ k, P i k * g k j = if i = j then 1 else 0)
    (Γ : Fin 3 → Fin 3 → Fin 3 → R) (hΓ : ∀ k i j, Γ k i j = Γ k j i)
    (hmet : ∀ m i j, d m (g i j) = ∑ k, (Γ k m i * g k j + g i k * Γ k m j))
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (hflow : ∀ i j, dt (g i j) = -2 * Rc i j)
    (φ : R →ₐ[ℝ] ℝ) {Cp B : ℝ} (hPC : 0 ≤ Cp) (hBC : 0 ≤ B)
    (hP0 : ∀ i j, |φ (P i j)| ≤ Cp)
    (n : ℕ)
    (hRc : ∀ p, |φ (jetSection d (covTwoConnection Γ) Γ (Function.uncurry Rc) (1+n) p)| ≤ B)
    (p : JetIndex (Fin 3) (Fin 3 × (Fin 3 × Fin 3)) n) :
    |φ (jetSection d
      (jetConnection (endomorphismConnection (fun m a b => Γ a m b)) Γ 1) Γ
      (variationSection dt (fun m a b => Γ a m b)) n p)| ≤ 9*Cp*B := by
  let L := connectionVariationOperation d Γ P hP (fun _ => False) (fun _ h => h.elim)
  have he : variationSection dt (fun m a b => Γ a m b) =
      arrayLinear L.coeff (jetSection d (covTwoConnection Γ) Γ (Function.uncurry Rc) 1) := by
    funext ⟨i,a,j⟩
    rw [show L = connectionVariationOperation d Γ P hP (fun _ => False) (fun _ h => h.elim) from rfl,
      connectionVariationOperation_apply]
    simp only [variationSection, jetSection, jetConnection, ← covDerivativeTwo_eq]
    exact connection_variation d dt hdt g P Rc hg hPg Γ hΓ hmet hflow a i j
  obtain ⟨v,⟨i,a,j⟩,rfl⟩ := jetIndexAt_surjective n p
  rw [he]
  erw [parallelLinear_jetSection_slice L.parallel Γ _ n v (i,(a,j))]
  let U := fun q => jetSection d (jetConnection (covTwoConnection Γ) Γ 1) Γ
    (jetSection d (covTwoConnection Γ) Γ (Function.uncurry Rc) 1) n (jetIndexAt v q)
  change |φ (arrayLinear L.coeff U (i,(a,j)))| ≤ _
  have hU (q : Fin 3 × (Fin 3 × Fin 3)) : |φ (U q)| ≤ B := by
    dsimp only [U]
    rw [jetSection_shift]
    exact hRc _
  dsimp only [L]
  rw [connectionVariationOperation_apply]
  simp only [map_neg, abs_neg, map_sum, map_mul, map_add, map_sub]
  have hb (l : Fin 3) : |φ (P a l)*(φ (U (i,(j,l)))+φ (U (j,(i,l)))-φ (U (l,(i,j))))| ≤ Cp*(3*B) := by
    rw [abs_mul]
    apply mul_le_mul (hP0 a l) _ (abs_nonneg _) hPC
    calc
      _ ≤ |φ (U (i,(j,l)))+φ (U (j,(i,l)))|+|φ (U (l,(i,j)))| := abs_sub _ _
      _ ≤ (|φ (U (i,(j,l)))|+|φ (U (j,(i,l)))|)+|φ (U (l,(i,j)))| :=
        add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (B+B)+B := add_le_add (add_le_add (hU _) (hU _)) (hU _)
      _ = 3*B := by ring
  convert abs_sum_le_card_bound _ (Cp*(3*B)) hb using 1 <;> norm_num <;> ring

/-- The scaling in a fixed coordinate frame produces an integrable connection rate. -/
theorem connection_coordinate_power_scaling {r G P B α : ℝ} (hr : 0 < r) :
    9*(P/r)*((1+18*(G*r)*(P/r))*(B*r^α)) =
      (9*P*(1+18*G*P)*B)*r^(α-1) := by
  rw [Real.rpow_sub_one (ne_of_gt hr)]
  field_simp [ne_of_gt hr]
  <;> ring

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
