import Submission.Lib.PermutationPotentials

set_option autoImplicit false

namespace Submission.Obl.RankEraseCoefficientRibbons

open Submission.Lib.PermutationPotentials

variable {D D' G : Type*} [Group G]

/-- Integrating a corner potential along a finite rotation segment. -/
theorem integrate_rotation (ρ : Equiv.Perm D) (z t : D → G)
    (ht : ∀ i, t (ρ i) = t i * z i) (i : D) (k : ℕ) :
    t ((ρ ^ k) i) = t i * orbitProduct ρ z i k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ht, ih, orbitProduct_succ, mul_assoc]

/-- First-return gap values are differences of the inherited corner potential. -/
theorem first_return_gap (ρ α : Equiv.Perm D) (ρ' α' : Equiv.Perm D')
    (e : D' → D) (k : D' → ℕ) (z t : D → G)
    (ha : ∀ i, α (α i) = i)
    (htρ : ∀ i, t (ρ i) = t i * z i)
    (htα : ∀ i, t (α i) = t i * z i)
    (heα : ∀ i, e (α' i) = α (e i))
    (heρ : ∀ i, e (ρ' i) = (ρ ^ (k i + 1)) (e i)) (i : D') :
    orbitProduct ρ z (ρ (e i)) (k i) =
      (t (α (e i)))⁻¹ * t (α (e ((α' * ρ') i))) := by
  have hstart : t (α (e i)) = t (ρ (e i)) := (htα _).trans (htρ _).symm
  have hend : t (α (e ((α' * ρ') i))) = t (e (ρ' i)) := by
    rw [Equiv.Perm.mul_apply, heα, ha]
  have hpath := integrate_rotation ρ z t htρ (ρ (e i)) (k i)
  have hend' : t (e (ρ' i)) =
      t (ρ (e i)) * orbitProduct ρ z (ρ (e i)) (k i) := by
    rw [heρ, pow_succ, Equiv.Perm.mul_apply]
    exact hpath
  rw [hstart, hend, hend']
  group

/-- A difference of potentials has ordered product one around every full orbit. -/
theorem cycle_product_of_potential (φ : Equiv.Perm D') (b U : D' → G)
    (hb : ∀ i, b i = (U i)⁻¹ * U (φ i)) (i : D') :
    orbitProduct φ b i (Function.minimalPeriod φ i) = 1 := by
  have h := cycleProduct_gauge φ (fun _ => (1 : G)) (fun j => (U j)⁻¹) i
  have he : (fun j => (U j)⁻¹ * (1 : G) * ((U (φ j))⁻¹)⁻¹) = b := by
    funext j
    simp only [mul_one, inv_inv]
    exact (hb j).symm
  rw [he] at h
  simpa [orbitProduct] using h

end Submission.Obl.RankEraseCoefficientRibbons
