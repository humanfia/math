import Mathlib
import ChallengeDeps
import Submission.Obl.RankRibbonNullPairing
import Submission.Obl.RankRibbonCutBoundary
import Submission.Obl.RankRibbonAlternatingPaths
import Submission.Obl.RankRibbonSmoothingEuler
set_option linter.unusedVariables false

/-!
# `Submission.RankFreeRibbon`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.RankFreeRibbon`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/RankFreeRibbon/`
belong to this obligation.
-/

theorem Submission.RankFreeRibbon : ∀ (n K:ℕ) (B:Option (Fin K) → List (Fin n × Bool)) (a:Fin K → FreeGroup (Fin n)),(∀ v,B v ≠ []) → (List.ofFn (fun i => a i * (FreeGroup.mk (B (some i)))⁻¹ * (a i)⁻¹)).prod = FreeGroup.mk (B none) → ∃ (d E:ℕ) (h:Option (Fin K) → ℕ) (q:Fin d → Option (Fin K)) (p:Option (Fin K) → List (Fin d)) (l:Fin d → Fin n × Bool) (ρ α:Equiv.Perm (Fin d)),((∀ v,(p v).Nodup ∧ 0 < (p v).length ∧ (p v).rotate 1 = (p v).map ρ ∧ ∀ i,i ∈ p v ↔ q i = v) ∧ (∀ v,(p v).map l = (B v).rotate (h v)) ∧ ((∀ i,α (α i) = i) ∧ ∀ i,l (α i) = ((l i).1,!(l i).2)) ∧ (d = 2 * E ∧ K + 1 + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (α * ρ))) = E + 2 * Nat.card (Quotient (Relation.EqvGen.setoid (fun i j:Fin d => j = α i ∨ j = ρ i))))) := by
  intro n K B a hne heq
  obtain ⟨W, d, h, q, p, l, ρ, e, τ, hW, hports, hspell, hlabels,
      hτinv, hτfixed, hτlabels, hτnc, hreturn⟩ :=
    Submission.RankRibbonCutBoundary n K B a hne heq
  obtain ⟨β, hβinv, hβfree, hβlabels, hβnc⟩ :=
    Submission.RankRibbonNullPairing n W hW
  obtain ⟨α, hαinv, hαfree, hαlabels, hpaths⟩ :=
    Submission.RankRibbonAlternatingPaths n W.length d W.get β τ e
      hβinv hβlabels hτinv hτfixed hτlabels
  obtain ⟨E, hsize, heuler⟩ :=
    Submission.RankRibbonSmoothingEuler W.length d K β τ e q p ρ α
      hβinv hβfree hβnc hτinv hτfixed hτnc hports hαinv hαfree hpaths hreturn
  refine ⟨d, E, h, q, p, l, ρ, α, hports, hspell, ⟨hαinv, ?_⟩, hsize, heuler⟩
  intro i
  simpa only [hlabels] using hαlabels i
