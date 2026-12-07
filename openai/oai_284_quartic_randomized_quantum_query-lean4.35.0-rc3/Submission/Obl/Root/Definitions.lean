import ChallengeDeps
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false
noncomputable section

namespace Submission.Obl.Root

def forrelation (k t : ℕ) : (Fin ((k + 2) * (4 ^ t)) → Bool) → Option Bool :=
  let m := 4 ^ t;
  let N := (k + 2) * m;
  let phi : (Fin N → Bool) → ℝ := fun a =>
    (∑ p : Fin (k + 2) → Fin m,
      (∏ h : Fin (k + 2), if a (finProdFinEquiv (h, p h)) then (-1 : ℝ) else 1) *
      (∏ h : Fin (k + 1), ∏ b : Fin (2 * t),
        if (p h.castSucc).val.testBit b.val && (p h.succ).val.testBit b.val
        then (-1 : ℝ) else 1)) /
    ((4 : ℝ) ^ t * (2 : ℝ) ^ (t * (k + 1)));
  let P : (Fin N → Bool) → Option Bool := fun a =>
    if 1 / (2 : ℝ) ^ (5 * (k + 2)) ≤ phi a then some true
    else if |phi a| ≤ 1 / (2 : ℝ) ^ (5 * (k + 2) + 1) then some false else none
  P

abbrev Layout (t N S : ℕ) :=
  (Fin (4 ^ t) × Fin (4 ^ t)) ⊕
    ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕
      (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) ×
        ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S))))

def winnerFunction (t N S : ℕ) (P : (Fin N → Bool) → Option Bool)
    (E : (Fin N → Bool) → Fin S → Bool)
    (decode : (Fin (2 * t) → Bool) ≃ Fin (4 ^ t)) :
    QueryComplexity.BoolFun (Fintype.card (Layout t N S)) :=
  let m := 4 ^ t;
  let r := 40 * (t + 1);
  let J := (Fin m × Fin m) ⊕
    ((Fin m × Fin r × Fin N) ⊕
      (Fin m × (Fin r → Bool) × ((Fin m × Fin (2 * t)) ⊕ (Fin r × Fin S))));
  let read : (Fin (Fintype.card J) → Bool) → J → Bool :=
    fun x j => x (Fintype.equivFin J j);
  let X := fun x i j => read x (Sum.inl (i, j));
  let A := fun x i h j => read x (Sum.inr (Sum.inl (i, h, j)));
  let ptr := fun x i s j => decode (fun b => read x (Sum.inr (Sum.inr (i, s, Sum.inl (j, b)))));
  let transcript := fun x i s h g => read x (Sum.inr (Sum.inr (i, s, Sum.inr (h, g))));
  let F : QueryComplexity.BoolFun (Fintype.card J) := fun x =>
    (fun (p : Prop) => @decide p (Classical.propDecidable p)) (∃ (i : Fin m) (s : Fin r → Bool),
      (∀ j, X x i j = true) ∧
      (∀ h, P (A x i h) = some (s h) ∧ transcript x i s h = E (A x i h)) ∧
      (∀ j, j ≠ i → X x j (ptr x i s j) = false));
  F

def lowerBudget (k t : ℕ) : ℕ :=
  Nat.floor (((4 : ℝ) ^ t) ^ (1 - 1 / (k + 2 : ℝ)) / (t + 1 : ℝ) ^ 2)

end Submission.Obl.Root
