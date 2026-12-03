import Submission.Obl.hs304_sphere_telescope_lower_connectivity.TelescopeStages

/-!
# Homological multipliers of finite bonding composites
-/

namespace Submission.Obl.hs304_odd_sphere_telescope_groups

open CategoryTheory
open Submission.Obl.hs304_sphere_telescope_lower_connectivity

/-- The degree multiplier between two stages of the factorial telescope. -/
def intervalMultiplier (i a : ℕ) : ℕ := ∏ k ∈ Finset.Ico i a, (k + 2)

theorem intervalMultiplier_self (i : ℕ) : intervalMultiplier i i = 1 := by
  simp [intervalMultiplier]

theorem intervalMultiplier_step {i a : ℕ} (hia : i ≤ a) :
    intervalMultiplier i (a + 1) = intervalMultiplier i a * (a + 2) :=
  Finset.prod_Ico_succ_top hia (fun k => k + 2)

theorem intervalMultiplier_pos (i a : ℕ) : 0 < intervalMultiplier i a := by
  apply Finset.prod_pos
  intro k hk
  omega

theorem intervalMultiplier_factorial {i a : ℕ} (hia : i ≤ a) :
    (i + 1).factorial * intervalMultiplier i a = (a + 1).factorial := by
  induction a generalizing i with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    simp [intervalMultiplier]
  | succ a ih =>
    by_cases hi : i ≤ a
    · rw [intervalMultiplier_step hi, ← mul_assoc, ih hi]
      simp [Nat.factorial_succ, Nat.add_assoc, mul_comm]
    · have hieq : i = a + 1 := by omega
      subst i
      simp [intervalMultiplier_self]

/-- Every positive integer divides the multiplier from any fixed stage to some
later stage: the interval contains a factor equal to a multiple of that integer. -/
theorem exists_dvd_intervalMultiplier (i q : ℕ) (hq : 0 < q) :
    ∃ a : ℕ, i ≤ a ∧ q ∣ intervalMultiplier i a := by
  let a : ℕ := q * (i + 2)
  have ha : i + 2 ≤ a := by
    simpa only [one_mul] using Nat.mul_le_mul_right (i + 2) (show 1 ≤ q by omega)
  have hmem : a - 2 ∈ Finset.Ico i a := by
    rw [Finset.mem_Ico]
    omega
  have hdiv : q ∣ (a - 2) + 2 := by
    rw [Nat.sub_add_cancel (show 2 ≤ a by omega)]
    exact dvd_mul_right q (i + 2)
  exact ⟨a, by omega, hdiv.trans (Finset.dvd_prod_of_mem (fun k => k + 2) hmem)⟩

/-- The bonding-map coordinate action determines the action of every finite
composite, for any functor into integer modules. -/
theorem coordinate_forwardComposite (F : TopCat.{0} ⥤ ModuleCat.{0} ℤ)
    {X : Type} [TopologicalSpace X] (f : ℕ → C(X, X))
    (e : F.obj (TopCat.of X) ≃ₗ[ℤ] ℤ)
    (hf : ∀ (k : ℕ) (z : F.obj (TopCat.of X)),
      e (F.map (TopCat.ofHom (f k)) z) = (k + 2 : ℕ) * e z)
    {i a : ℕ} (hia : i ≤ a) (z : F.obj (TopCat.of X)) :
    e (F.map (TopCat.ofHom (forwardComposite f i a)) z) =
      (intervalMultiplier i a : ℤ) * e z := by
  induction a generalizing i with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    simp [forwardComposite_self, intervalMultiplier_self]
  | succ a ih =>
    by_cases hi : i ≤ a
    · rw [forwardComposite_step f hi, TopCat.ofHom_comp, F.map_comp]
      change e (F.map (TopCat.ofHom (f a))
        (F.map (TopCat.ofHom (forwardComposite f i a)) z)) = _
      rw [hf, ih hi, intervalMultiplier_step hi]
      push_cast
      ring
    · have hieq : i = a + 1 := by omega
      subst i
      simp [forwardComposite_self, intervalMultiplier_self]

end Submission.Obl.hs304_odd_sphere_telescope_groups
