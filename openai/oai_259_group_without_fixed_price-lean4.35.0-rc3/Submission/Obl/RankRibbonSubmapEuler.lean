import Mathlib
import ChallengeDeps
import Submission.Obl.RankRibbonSubmapEuler.Submap
import Submission.Obl.RankRibbonVertexPotential.PortPotential
set_option linter.unusedVariables false

/-!
# `Submission.RankRibbonSubmapEuler`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.RankRibbonSubmapEuler`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/RankRibbonSubmapEuler/`
belong to this obligation.
-/

theorem Submission.RankRibbonSubmapEuler : ∀ (K K' d d' E:ℕ) (q:Fin d → Option (Fin K)) (p:Option (Fin K) → List (Fin d)) (q':Fin d' → Option (Fin K')) (p':Option (Fin K') → List (Fin d')) (ρ α:Equiv.Perm (Fin d)) (ρ' α':Equiv.Perm (Fin d')) (e:Fin d' ↪ Fin d) (k:Fin d' → ℕ), (∀ v,(p v).Nodup ∧ 0 < (p v).length ∧ (p v).rotate 1 = (p v).map ρ ∧ ∀ i,i ∈ p v ↔ q i = v) → (∀ v,(p' v).Nodup ∧ 0 < (p' v).length ∧ (p' v).rotate 1 = (p' v).map ρ' ∧ ∀ i,i ∈ p' v ↔ q' i = v) → (∀ i,α (α i) = i) → (∀ i,α i ≠ i) → (d = 2 * E ∧ K + 1 + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (α * ρ))) = E + 2 * Nat.card (Quotient (Relation.EqvGen.setoid (fun i j:Fin d => j = α i ∨ j = ρ i)))) → (∀ i,e (α' i) = α (e i)) → (∀ i,e (ρ' i) = (ρ ^ (k i + 1)) (e i) ∧ k i < Function.minimalPeriod ρ (e i) ∧ ∀ j:ℕ,j < k i → (ρ ^ (j + 1)) (e i) ∉ Set.range e) → ∃ E':ℕ,(d' = 2 * E' ∧ K' + 1 + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (α' * ρ'))) = E' + 2 * Nat.card (Quotient (Relation.EqvGen.setoid (fun i j:Fin d' => j = α' i ∨ j = ρ' i)))) := by
  classical
  intro K K' d d' E q p q' p' ρ α ρ' α' e k hp hp' hα hn hplan ha hr
  have hp₀ : Submission.Obl.RankBigonMatching.PortSystem q p ρ :=
    ⟨fun v => ⟨(hp v).1, (hp v).2.1, (hp v).2.2.1⟩, fun v => (hp v).2.2.2⟩
  have hp₁ : Submission.Obl.RankBigonMatching.PortSystem q' p' ρ' :=
    ⟨fun v => ⟨(hp' v).1, (hp' v).2.1, (hp' v).2.2.1⟩, fun v => (hp' v).2.2.2⟩
  have hv : Nat.card (Submission.Lib.RibbonPermutation.CycleClasses ρ) = K + 1 := by
    simpa using Submission.Obl.RankRibbonVertexPotential.cycleCount_eq_card_vertices q p ρ hp₀
  have hv' : Nat.card (Submission.Lib.RibbonPermutation.CycleClasses ρ') = K' + 1 := by
    simpa using Submission.Obl.RankRibbonVertexPotential.cycleCount_eq_card_vertices q' p' ρ' hp₁
  have hs : Submission.Lib.RibbonPermutation.Spherical α ρ :=
    (Submission.Lib.RibbonPermutation.spherical_iff_euler α ρ hα hn (K + 1) E hv
      (by simpa using hplan.1)).mpr hplan.2
  have hs' : Submission.Lib.RibbonPermutation.Spherical α' ρ' :=
    Submission.Obl.RankRibbonSubmapEuler.spherical_firstReturn α ρ α' ρ' e hα hs ha
      (fun i => ⟨k i, (hr i).1, (hr i).2.2⟩)
  have hα' : Function.Involutive α' := by
    intro i
    apply e.injective
    rw [ha, ha, hα]
  have hn' (i : Fin d') : α' i ≠ i := by
    intro hi
    exact hn (e i) ((ha i).symm.trans (congrArg e hi))
  let E' := Nat.card (Submission.Lib.RibbonPermutation.CycleClasses α')
  have he' : d' = 2 * E' := by
    simpa only [Fintype.card_fin] using
      Submission.Lib.RibbonPermutation.card_eq_two_mul_cycles α' hα' hn'
  refine ⟨E', he', ?_⟩
  exact (Submission.Lib.RibbonPermutation.spherical_iff_euler α' ρ' hα' hn'
    (K' + 1) E' hv' (by simpa using he')).mp hs'
