import Mathlib
import ChallengeDeps
import Submission.Obl.RankRibbonComponentFactorization.Conclusion
set_option linter.unusedVariables false

/-!
# `Submission.RankRibbonComponentFactorization`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.RankRibbonComponentFactorization`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/RankRibbonComponentFactorization/`
belong to this obligation.
-/

theorem Submission.RankRibbonComponentFactorization : ∀ (N d E : ℕ) (L : Type) (_ : Group L) (q : Fin d → Option (Fin N)) (p : Option (Fin N) → List (Fin d)) (z b : Fin d → L) (ρ α φ : Equiv.Perm (Fin d)), (fun (B : Option (Fin N) → L) => (fun (R : Fin d → Fin d → Prop) => (∀ v, (p v).Nodup ∧ 0 < (p v).length ∧ (p v).rotate 1 = (p v).map ρ ∧ ∀ i, i ∈ p v ↔ q i = v) → (∀ i, α (α i) = i) → (∀ i, α i ≠ i) → (∀ i, z (α i) = (z i)⁻¹) → (φ = α * ρ ∧ d = 2 * E ∧ N + 1 + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid φ)) = E + 2 * Nat.card (Quotient (Relation.EqvGen.setoid (fun i j : Fin d => j = α i ∨ j = ρ i)))) → (∀ i : Fin d, ((List.range (Function.minimalPeriod φ i)).map (fun j => b ((φ ^ j) i))).prod = 1) → ∀ o : Fin d, q o = none → ∃ T : List (L × Fin N), (T.map (fun e => e.2)).Nodup ∧ (∀ e ∈ T, ∀ i : Fin d, q i = some e.2 → R o i) ∧ (T.map (fun e => e.1 * (B (some e.2))⁻¹ * e.1⁻¹)).prod = B none) (Relation.EqvGen (fun i j : Fin d => j = α i ∨ j = ρ i))) (fun v => ((p v).map (fun i => z i * b i)).prod) := by
  classical
  intro N d E L _ q p z b ρ α φ hp hinv hfree hz hmap hface o ho
  obtain ⟨hφ, hd, heuler⟩ := hmap
  subst φ
  obtain ⟨w, t, hw, hprod⟩ :=
    Submission.Obl.RankRibbonComponentFactorization.exists_gaugedPortProducts ρ α z b p
      (fun v => ⟨(hp v).2.1, (hp v).2.2.1⟩) hinv hz hface
  obtain ⟨T, hn, hs, hT⟩ :=
    Submission.Obl.RankRibbonComponentFactorization.plain_port_factorization N d E L
      q p ρ α w hp hinv hfree hw hd heuler o ho
  exact Submission.Obl.RankRibbonComponentFactorization.factorization_of_gaugedPortProducts
    z b w p t (fun v => ∀ i, q i = some v →
      Relation.EqvGen (fun i j => j = α i ∨ j = ρ i) o i) hprod T hn hs hT
