import Mathlib
import ChallengeDeps
import Submission.Obl.RankCutTaggedPorts.Enumeration
import Submission.Obl.RankCutTaggedPorts.Ports
set_option linter.unusedVariables false

/-!
# `Submission.RankCutTaggedPorts`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.RankCutTaggedPorts`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/RankCutTaggedPorts/`
belong to this obligation.
-/

open Submission.Obl.RankCutTaggedPorts

theorem Submission.RankCutTaggedPorts : ∀ (K : ℕ) (b : Option (Fin K) → ℕ) (c : Fin K → ℕ) (X : Type) (L : ((Σ v : Option (Fin K), Fin (b v)) ⊕ (Σ i : Fin K, Fin (c i) × Bool)) → X), (∀ v, 0 < b v) → ∃ (W : List X) (d : ℕ) (u : ((Σ v : Option (Fin K), Fin (b v)) ⊕ (Σ i : Fin K, Fin (c i) × Bool)) ≃ Fin W.length) (r : (Σ v : Option (Fin K), Fin (b v)) ≃ Fin d) (q : Fin d → Option (Fin K)) (p : Option (Fin K) → List (Fin d)) (ρ : Equiv.Perm (Fin d)), W = (List.ofFn (fun j : Fin (b none) => (Sum.inl ⟨none, j⟩ : ((Σ v : Option (Fin K), Fin (b v)) ⊕ (Σ i : Fin K, Fin (c i) × Bool)))) ++ (List.finRange K).reverse.flatMap (fun i => List.ofFn (fun j : Fin (c i) => (Sum.inr ⟨i, (j, false)⟩ : ((Σ v : Option (Fin K), Fin (b v)) ⊕ (Σ i : Fin K, Fin (c i) × Bool)))) ++ List.ofFn (fun j : Fin (b (some i)) => (Sum.inl ⟨some i, j⟩ : ((Σ v : Option (Fin K), Fin (b v)) ⊕ (Σ i : Fin K, Fin (c i) × Bool)))) ++ (List.ofFn (fun j : Fin (c i) => (Sum.inr ⟨i, (j, true)⟩ : ((Σ v : Option (Fin K), Fin (b v)) ⊕ (Σ i : Fin K, Fin (c i) × Bool))))).reverse)).map L ∧ List.ofFn u.symm = (List.ofFn (fun j : Fin (b none) => (Sum.inl ⟨none, j⟩ : ((Σ v : Option (Fin K), Fin (b v)) ⊕ (Σ i : Fin K, Fin (c i) × Bool)))) ++ (List.finRange K).reverse.flatMap (fun i => List.ofFn (fun j : Fin (c i) => (Sum.inr ⟨i, (j, false)⟩ : ((Σ v : Option (Fin K), Fin (b v)) ⊕ (Σ i : Fin K, Fin (c i) × Bool)))) ++ List.ofFn (fun j : Fin (b (some i)) => (Sum.inl ⟨some i, j⟩ : ((Σ v : Option (Fin K), Fin (b v)) ⊕ (Σ i : Fin K, Fin (c i) × Bool)))) ++ (List.ofFn (fun j : Fin (c i) => (Sum.inr ⟨i, (j, true)⟩ : ((Σ v : Option (Fin K), Fin (b v)) ⊕ (Σ i : Fin K, Fin (c i) × Bool))))).reverse)) ∧ (∀ v, (p v).Nodup ∧ 0 < (p v).length ∧ (p v).rotate 1 = (p v).map ρ ∧ ∀ i, i ∈ p v ↔ q i = v) ∧ (∀ v, p v = List.ofFn (fun j : Fin (b v) => r ⟨v, j⟩)) ∧ (∀ (v : Option (Fin K)) (j : Fin (b v)), ρ (r ⟨v, j⟩) = r ⟨v, finRotate (b v) j⟩) ∧ ∀ t : ((Σ v : Option (Fin K), Fin (b v)) ⊕ (Σ i : Fin K, Fin (c i) × Bool)), W.get (u t) = L t := by
  classical
  intro K b c X L hb
  obtain ⟨W, u, hW, horder, hget⟩ :=
    labelled_enumeration (tagList b c) (tagList_nodup b c) (mem_tagList b c) L
  let d := Fintype.card (Boundary K b)
  let r : Boundary K b ≃ Fin d := Fintype.equivFin (Boundary K b)
  obtain ⟨q, p, ρ, hports, hp, hρ⟩ := ports_of_equiv b hb r
  exact ⟨W, d, u, r, q, p, ρ, hW, horder, hports, hp, hρ, hget⟩
