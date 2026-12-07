import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.RicciDerivativeOperator
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.JetComponents
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.JetShift

/-! All positive Ricci derivatives are controlled by tracefree Ricci derivatives. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

universe u

variable {R : Type*} [CommRing R] [Algebra ℝ R]

theorem higher_jet_bound_of_gradient_relation
    {ι κ : Type u} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (P : ι → ι → R) (G : κ → κ → R) (u v : κ → R)
    (L : (ι × κ) → (ι × κ) → R)
    (hL : IsParallelLinear d (prolongedConnection A Γ) (prolongedConnection A Γ) L)
    (hrel : jetSection d A Γ v 1 = arrayLinear L (jetSection d A Γ u 1))
    (φ : R →ₐ[ℝ] ℝ) (hP : ∀ i j, φ (P i j) = if i = j then 1 else 0)
    (hG : ∀ a b, φ (G a b) = if a = b then 1 else 0)
    {C : ℝ} (hC : 0 ≤ C) (hcoeff : ∀ p q, |φ (L p q)| ≤ C)
    (k : ℕ) (p : JetIndex ι κ (1+k)) :
    |φ (jetSection d A Γ v (1+k) p)| ≤
      Fintype.card (ι × κ) * (C * Real.sqrt (φ (jetSquare d A Γ P G u (1+k)))) := by
  obtain ⟨q,rfl⟩ := (jetIndexShift (ι := ι) (κ := κ) 1 k).surjective p
  rw [← jetSection_shift, hrel]
  apply abs_parallelLinear_jet_le hL Γ _ φ hC hcoeff k
  intro q
  change |φ (jetSection d (jetConnection A Γ 1) Γ (jetSection d A Γ u 1) k q)| ≤ _
  rw [jetSection_shift d A Γ u 1 k q]
  exact abs_jetSection_component_le_sqrt d A Γ P G u φ hP hG (1+k) _

theorem ricciDerivativeOperation_bound
    (d : Fin 3 → Derivation ℝ R R) (Γ : Fin 3 → Fin 3 → Fin 3 → R)
    (g P : Fin 3 → Fin 3 → R)
    (hmet : ∀ m i j, d m (g i j) = ∑ k, (Γ k m i * g k j + g i k * Γ k m j))
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (good : (R →ₐ[ℝ] ℝ) → Prop)
    (hg0 : ∀ φ, good φ → ∀ i j, |φ (g i j)| ≤ 1)
    (hP0 : ∀ φ, good φ → ∀ i j, |φ (P i j)| ≤ 1) :
    (ricciDerivativeOperation d Γ g P hmet hP good hg0 hP0).bound = 118099 := by
  norm_num [ricciDerivativeOperation, BoundedParallelLinear.add, BoundedParallelLinear.comp,
    BoundedParallelLinear.lift, scalarIdentityOperation, swapTwoOperation, transposeTwoOperation,
    metricInsertOperation, traceTwoOperation, Fintype.card_prod]

theorem higher_ricci_bound
    (d : Fin 3 → Derivation ℝ R R) (Γ : Fin 3 → Fin 3 → Fin 3 → R)
    (g P Rc : Fin 3 → Fin 3 → R) (S : R)
    (hPg : ∀ i j, ∑ k, P i k * g k j = if i = j then 1 else 0)
    (hmet : ∀ m i j, d m (g i j) = ∑ k, (Γ k m i * g k j + g i k * Γ k m j))
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (hB : ∀ k, (2:ℝ) • (∑ i, ∑ l, P i l * covDerivativeTwo d Γ Rc i l k) = d k S)
    (φ : R →ₐ[ℝ] ℝ)
    (hg0 : ∀ i j, φ (g i j) = if i = j then 1 else 0)
    (hP0 : ∀ i j, φ (P i j) = if i = j then 1 else 0)
    (k : ℕ) (p : JetIndex (Fin 3) (Fin 3 × Fin 3) (1+k)) :
    |φ (jetSection d (covTwoConnection Γ) Γ (Function.uncurry Rc) (1+k) p)| ≤
      3188673 * Real.sqrt (φ (jetSquare d (covTwoConnection Γ) Γ P
        (prolongedMetric P P) (Function.uncurry (tracefreeTensor g Rc S)) (1+k))) := by
  let good := fun ψ : R →ₐ[ℝ] ℝ =>
    (∀ i j, |ψ (g i j)| ≤ 1) ∧ (∀ i j, |ψ (P i j)| ≤ 1)
  let L := ricciDerivativeOperation d Γ g P hmet hP good (fun _ h => h.1) (fun _ h => h.2)
  have hφ : good φ := by
    constructor
    · intro i j; rw [hg0]; split_ifs <;> norm_num
    · intro i j; rw [hP0]; split_ifs <;> norm_num
  have hb := higher_jet_bound_of_gradient_relation d (covTwoConnection Γ) Γ P
    (prolongedMetric P P) (Function.uncurry (tracefreeTensor g Rc S)) (Function.uncurry Rc)
    L.coeff L.parallel (ricci_derivative_operation_eq d Γ g P Rc S hPg hmet hP hB good
      (fun _ h => h.1) (fun _ h => h.2)) φ hP0
    (prolongedMetric_eval_identity φ P P hP0 hP0) L.bound_nonneg (L.coeff_bound φ hφ) k p
  dsimp only [L] at hb
  rw [ricciDerivativeOperation_bound] at hb
  norm_num only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at hb
  convert hb using 1 <;> ring

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
