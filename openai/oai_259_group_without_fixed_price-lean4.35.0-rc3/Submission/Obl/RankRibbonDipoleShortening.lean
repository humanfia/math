import Mathlib
import ChallengeDeps
import Submission.Obl.RankRibbonDipoleShortening.Assembly
set_option linter.unusedVariables false

/-!
# `Submission.RankRibbonDipoleShortening`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.RankRibbonDipoleShortening`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/RankRibbonDipoleShortening/`
belong to this obligation.
-/

theorem Submission.RankRibbonDipoleShortening : ∀ (n : ℕ) (c : Fin n → Fin 100 → Fin n) (A : Finset (Fin n)) (L : Type) (_ : Group L) (y : Fin n → L) (W : List (Fin n × Bool)) (N d E : ℕ) (r : Fin N → Fin n) (s : Fin N → Bool) (h : Option (Fin N) → ℕ) (q : Fin d → Option (Fin N)) (p : Option (Fin N) → List (Fin d)) (l : Fin d → Fin n × Bool) (g : Fin d → List (Fin n × Bool)) (ρ α φ : Equiv.Perm (Fin d)), (fun (Y : List (Fin n × Bool) → L) => (fun (R : Fin n → List (Fin n × Bool)) => (fun (S : Fin n → Bool → List (Fin n × Bool)) => (fun (B : Option (Fin N) → List (Fin n × Bool)) => (∀ v, Function.Injective (c (r v))) → ((∀ v, (p v).Nodup ∧ 0 < (p v).length ∧ (p v).rotate 1 = (p v).map ρ ∧ ∀ i, i ∈ p v ↔ q i = v) ∧ (∀ i, (l i).1 ∉ A ∧ ∀ u ∈ g i, u.1 ∈ A) ∧ (∀ v, ¬ (Finset.univ.image (c (r v))) ⊆ A) ∧ B none = W.rotate (h none) ∧ ∀ v, B (some v) = (S (r v) (s v)).rotate (h (some v))) → ((∀ i, α (α i) = i) ∧ ∀ i, l (α i) = ((l i).1, !(l i).2)) → (φ = α * ρ ∧ d = 2 * E ∧ N + 1 + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid φ)) = E + 2 * Nat.card (Quotient (Relation.EqvGen.setoid (fun i j : Fin d => j = α i ∨ j = ρ i)))) → (∀ i : Fin d, ((List.range (Function.minimalPeriod φ i)).map (fun j => Y (g ((φ ^ j) i)))).prod = 1) → (∀ i j : Fin d, Relation.EqvGen (fun a b => b = α a ∨ b = ρ a) i j) → ∀ (i : Fin d) (v w : Fin N), q i = some v → q (α i) = some w → v ≠ w → r v = r w → ∃ T : List (L × (Fin n × Bool)), T.length < N ∧ (T.map (fun e => e.1 * Y (S e.2.1 e.2.2) * e.1⁻¹)).prod = Y W) (fun v => (p v).flatMap (fun i => [l i] ++ g i))) (fun t b => if b then R t else (R t).reverse.map (fun u => (u.1, !u.2)))) (fun t => List.ofFn (fun i : Fin 100 => (c t i, true)))) (fun Z => (Z.map (fun u => if u.2 then y u.1 else (y u.1)⁻¹)).prod) := by
  intro n c A L inst y W N d E r s h q p l g ρ α φ hinj hreal hpair hsphere hfaces hc i v w hi hw hvw hr
  exact Submission.Obl.RankRibbonDipoleShortening.shorten c y W r s h q p l g ρ α φ
    hinj hreal.1 hreal.2.2.2.1 hreal.2.2.2.2 hpair.1 hpair.2 hsphere hfaces hc i v w hi hw hvw hr
