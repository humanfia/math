import Mathlib
import ChallengeDeps
import Submission.Obl.RankDiagramReduction.Assembly
import Submission.Obl.RankRibbonComponentFactorization
import Submission.Obl.RankRibbonDipoleShortening
set_option linter.unusedVariables false

/-!
# `Submission.RankDiagramReduction`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.RankDiagramReduction`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/RankDiagramReduction/`
belong to this obligation.
-/

theorem Submission.RankDiagramReduction : ∀ (n:ℕ) (c:Fin n → Fin 100 → Fin n) (A:Finset (Fin n)) (G L:Type) (_:Group G) (_:Group L) (x:Fin n → G) (y:Fin n → L) (W:List (Fin n × Bool)) (N d E:ℕ) (r:Fin N → Fin n) (s:Fin N → Bool) (h:Option (Fin N) → ℕ) (q:Fin d → Option (Fin N)) (p:Option (Fin N) → List (Fin d)) (l:Fin d → Fin n × Bool) (g:Fin d → List (Fin n × Bool)) (ρ α φ:Equiv.Perm (Fin d)),(fun (V:List (Fin n × Bool) → G) => (fun (Y:List (Fin n × Bool) → L) => (fun (R:Fin n → List (Fin n × Bool)) => (fun (S:Fin n → Bool → List (Fin n × Bool)) => (fun (B:Option (Fin N) → List (Fin n × Bool)) => (∀ t:Fin n,¬ (Finset.univ.image (c t)) ⊆ A → Function.Injective (c t)) → (∀ t u:Fin n,t ≠ u → ¬ (Finset.univ.image (c t)) ⊆ A → ¬ (Finset.univ.image (c u)) ⊆ A → ((Finset.univ.image (c t)) ∩ (Finset.univ.image (c u))).card ≤ 1) → (∀ u₀ u₁:List (Fin n × Bool),W = u₀ ++ u₁ → ∀ (a₀ a₁ a₂:List (Fin n × Bool)) (u:Fin n) (b:Bool),u₁ ++ u₀ = a₀ ++ [(u,b)] ++ a₁ ++ [(u,!b)] ++ a₂ → u ∉ A → (∀ z ∈ a₁,z.1 ∈ A) → V a₁ ≠ 1) → (∀ Z:List (Fin n × Bool),(∀ u ∈ Z,u.1 ∈ A) → V Z = 1 → Y Z = 1) → (∀ T:List (L × (Fin n × Bool)),(T.map (fun e => e.1 * Y (S e.2.1 e.2.2) * e.1⁻¹)).prod = Y W → N ≤ T.length) → ((∀ v,(p v).Nodup ∧ 0 < (p v).length ∧ (p v).rotate 1 = (p v).map ρ ∧ ∀ i,i ∈ p v ↔ q i = v) ∧ (∀ i,(l i).1 ∉ A ∧ ∀ u ∈ g i,u.1 ∈ A) ∧ (∀ v,¬ (Finset.univ.image (c (r v))) ⊆ A) ∧ B none = W.rotate (h none) ∧ ∀ v,B (some v) = (S (r v) (s v)).rotate (h (some v))) → ((∀ i,α (α i) = i) ∧ ∀ i,l (α i) = ((l i).1,!(l i).2)) → (φ = α * ρ ∧ d = 2 * E ∧ N + 1 + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid φ)) = E + 2 * Nat.card (Quotient (Relation.EqvGen.setoid (fun i j:Fin d => j = α i ∨ j = ρ i)))) → (∀ i:Fin d,((List.range (Function.minimalPeriod φ i)).map (fun j => V (g ((φ ^ j) i)))).prod = 1) → (∀ i j:Fin d,Relation.EqvGen (fun a b => b = α a ∨ b = ρ a) i j) ∧ (∀ v w:Fin N,(Finset.univ.filter (fun i:Fin d => q i = some v ∧ q (α i) = some w)).card ≤ if v = w then 0 else 1) ∧ (∀ i,φ i ≠ i) ∧ N + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid φ)) = E + 1) (fun v => (p v).flatMap (fun i => [l i] ++ g i))) (fun t b => (if b then R t else (R t).reverse.map (fun u => (u.1,!u.2))))) (fun t => (List.ofFn (fun i:Fin 100 => (c t i,true))))) (fun Z => (Z.map (fun u => if u.2 then y u.1 else (y u.1)⁻¹)).prod)) (fun Z => (Z.map (fun u => if u.2 then x u.1 else (x u.1)⁻¹)).prod) := by
  exact Submission.Obl.RankDiagramReduction.Encoding.compose
    Submission.RankRibbonComponentFactorization Submission.RankRibbonDipoleShortening
