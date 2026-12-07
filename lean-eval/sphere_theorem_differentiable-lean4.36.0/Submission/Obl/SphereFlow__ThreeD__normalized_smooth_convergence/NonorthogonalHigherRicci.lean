import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.HigherRicci

/-! Fixed-frame bounds for Ricci derivatives, without orthonormality. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

universe u

variable {R : Type*} [CommRing R] [Algebra ℝ R]

theorem parallelLinear_jetSection_slice
    {ι κ μ : Type u} [Fintype ι] [Fintype κ] [Fintype μ]
    {d : ι → Derivation ℝ R R} {A : ι → κ → κ → R} {B : ι → μ → μ → R}
    {L : μ → κ → R} (hL : IsParallelLinear d A B L)
    (Γ : ι → ι → ι → R) (u : κ → R) (k : ℕ) (v : Fin k → ι) (b : μ) :
    jetSection d B Γ (arrayLinear L u) k (jetIndexAt v b) =
      arrayLinear L (fun a => jetSection d A Γ u k (jetIndexAt v a)) b := by
  rw [parallelLinear_jetSection hL Γ u, linearJetCoeff_slice_apply]

set_option maxHeartbeats 800000 in
theorem higher_ricci_coordinate_bound
    (d : Fin 3 → Derivation ℝ R R) (Γ : Fin 3 → Fin 3 → Fin 3 → R)
    (g P Rc : Fin 3 → Fin 3 → R) (S : R)
    (hPg : ∀ i j, ∑ k, P i k * g k j = if i = j then 1 else 0)
    (hmet : ∀ m i j, d m (g i j) = ∑ k, (Γ k m i * g k j + g i k * Γ k m j))
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (hB : ∀ k, (2:ℝ) • (∑ i, ∑ l, P i l * covDerivativeTwo d Γ Rc i l k) = d k S)
    (φ : R →ₐ[ℝ] ℝ) {Cg Cp B : ℝ} (hgC : 0 ≤ Cg) (hPC : 0 ≤ Cp) (hBC : 0 ≤ B)
    (hg0 : ∀ i j, |φ (g i j)| ≤ Cg) (hP0 : ∀ i j, |φ (P i j)| ≤ Cp)
    (k : ℕ)
    (hA : ∀ p, |φ (jetSection d (covTwoConnection Γ) Γ
      (Function.uncurry (tracefreeTensor g Rc S)) (1+k) p)| ≤ B)
    (p : JetIndex (Fin 3) (Fin 3 × Fin 3) (1+k)) :
    |φ (jetSection d (covTwoConnection Γ) Γ (Function.uncurry Rc) (1+k) p)| ≤
      (1+18*Cg*Cp)*B := by
  let L := ricciDerivativeOperation d Γ g P hmet hP (fun _ => False)
    (fun _ h => h.elim) (fun _ h => h.elim)
  let A := Function.uncurry (tracefreeTensor g Rc S)
  have hrel : jetSection d (covTwoConnection Γ) Γ (Function.uncurry Rc) 1 =
      arrayLinear L.coeff (jetSection d (covTwoConnection Γ) Γ A 1) :=
    ricci_derivative_operation_eq d Γ g P Rc S hPg hmet hP hB (fun _ => False)
      (fun _ h => h.elim) (fun _ h => h.elim)
  obtain ⟨q,rfl⟩ := (jetIndexShift (ι := Fin 3) (κ := Fin 3 × Fin 3) 1 k).surjective p
  obtain ⟨v,⟨m,i,j⟩,rfl⟩ := jetIndexAt_surjective k q
  rw [← jetSection_shift, hrel]
  erw [parallelLinear_jetSection_slice L.parallel Γ _ k v (m,(i,j))]
  let U := fun a => jetSection d (jetConnection (covTwoConnection Γ) Γ 1) Γ
    (jetSection d (covTwoConnection Γ) Γ A 1) k (jetIndexAt v a)
  change |φ (arrayLinear L.coeff U (m,(i,j)))| ≤ _
  have hU (a : Fin 3 × (Fin 3 × Fin 3)) : |φ (U a)| ≤ B := by
    dsimp only [U]
    rw [jetSection_shift]
    exact hA _
  dsimp only [L]
  rw [ricciDerivativeOperation_apply]
  simp only [map_add, map_smul, smul_eq_mul, map_mul, map_sum]
  have hs : |∑ a : Fin 3, ∑ b : Fin 3, φ (P a b)*φ (U (a,(b,m)))| ≤ 9*(Cp*B) := by
    have hb : ∀ a : Fin 3, |∑ b : Fin 3, φ (P a b)*φ (U (a,(b,m)))| ≤ 3*(Cp*B) := by
      intro a
      convert abs_sum_le_card_bound (fun b : Fin 3 => φ (P a b)*φ (U (a,(b,m)))) (Cp*B)
        (fun b => by rw [abs_mul]; exact mul_le_mul (hP0 a b) (hU _) (abs_nonneg _) hPC) using 1 <;> norm_num
    convert abs_sum_le_card_bound _ (3*(Cp*B)) hb using 1 <;> norm_num <;> ring
  calc
    _ ≤ |φ (U (m,(i,j)))| + |2 * (φ (g i j) * ∑ a, ∑ b, φ (P a b)*φ (U (a,(b,m))))| := abs_add_le _ _
    _ ≤ B + 2*(Cg*(9*(Cp*B))) := by
      simp only [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
      gcongr
      · exact hU _
      · exact hg0 i j
    _ = _ := by ring

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
