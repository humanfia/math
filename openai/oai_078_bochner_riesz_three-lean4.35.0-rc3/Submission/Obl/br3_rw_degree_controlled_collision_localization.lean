import Mathlib
import ChallengeDeps
import Submission.Obl.br3_rw_degree_controlled_collision_localization.Final
set_option linter.unusedVariables false

/-!
# `Submission.br3_rw_degree_controlled_collision_localization`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_rw_degree_controlled_collision_localization`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_rw_degree_controlled_collision_localization/`
belong to this obligation.
-/

theorem Submission.br3_rw_degree_controlled_collision_localization : (fun (E : Type) [MetricSpace E] [DecidableEq E] (u : E → Fin 2 → ℝ) => (fun q : ℝ → E → Fin 2 → ℤ => (fun p : ℝ → E → ℤ => (fun U : ℝ → ℝ → ℝ → Finset E → Prop => (fun L : ℝ → ℝ → ℝ → Finset E → Prop => (fun C : ℝ → ℝ → ℝ → ℝ → Finset E → ℕ → (E → Finset E) → Prop => (fun V : ℝ → Finset E → ℕ → (E → Finset E) → ℝ => (fun W : ℝ → ℝ → Finset E → ℕ → (E → Finset E) → ℝ => (fun A : ℝ → ℝ → ℝ → Prop => (fun B : ℝ → ℝ → ℝ → Prop => ∀ s d t : ℝ, 0 < s → s < 1 → s < t → t < d → d < 2 → t < 1 → A s d t → B s d t) (fun s d t => ∀ ν η D : ℝ, 0 < ν → 0 < η → 0 < D → ∃ ρ : ℝ, 0 < ρ ∧ ρ < D ∧ ρ < 1 ∧ ∃ P m T, C ρ η s d P m T ∧ L ρ η d P ∧ (∀ x ∈ P, L ρ η s (T x)) ∧ ((P.biUnion T).card : ℝ) < ρ^(-(t+ν))*m ∧ ρ^(s+ν) ≤ V ρ P m T)) (fun s d t => ∀ ζ : ℝ, 0 < ζ → ∃ β : ℝ, 0 < β ∧ β ≤ 1/2 ∧ ∀ e η D : ℝ, 0 < e → 0 < η → 0 < D → ∃ ρ : ℝ, 0 < ρ ∧ ρ < D ∧ ρ < 1 ∧ ∃ P m T, C ρ η s d P m T ∧ L ρ η d P ∧ (∀ x ∈ P, L ρ η s (T x)) ∧ ((P.biUnion T).card : ℝ) < ρ^(-(t+e))*m ∧ ∃ b : ℝ, β ≤ b ∧ b ≤ 1/2 ∧ ρ^(b*(s+ζ)) ≤ W (ρ^b) (ρ^(1-b)) P m T ∧ ∀ j : Fin 2 → ℤ, (((P.filter (fun x => ∃ l ∈ T x, q (ρ^(1-b)) l=j)).image (q (ρ^(1-b)))).card : ℝ) ≤ ρ^(-e)*(ρ^(1-b))^(t-d))) (fun h a P m T => ∑ i ∈ P.image (q a), (((P.filter (fun x => q a x=i)).card : ℝ)/P.card)*V h (P.filter (fun x => q a x=i)) m T)) (fun h P m T => ∑ k ∈ (P.biUnion T).image (p h), ((∑ x ∈ P, (((T x).filter (fun l => p h l=k)).card : ℝ))/((P.card : ℝ)*m))^2)) (fun ρ η s d P m T => P.Nonempty ∧ (∀ x ∈ P, |u x 0| ≤ 1 ∧ |u x 1| ≤ 1) ∧ (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) ∧ U ρ η d P ∧ 0 < m ∧ (∀ x ∈ P, (T x).card=m ∧ (∀ l ∈ T x, |u l 0| ≤ 1 ∧ |u l 1| ≤ 1) ∧ (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧ U ρ η s (T x) ∧ (∀ l ∈ T x, |u x 1-u l 0*u x 0-u l 1| ≤ ρ)))) (fun ρ η a S => ∀ x ∈ S, ∀ r, ρ ≤ r → r ≤ 1 → ρ^η*r^a*S.card ≤ ((S.filter (fun y => dist y x ≤ r)).card : ℝ))) (fun ρ η a S => ∀ z r, ρ ≤ r → r ≤ 1 → ((S.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ^(-η)*r^a*S.card)) (fun r l => ⌊u l 0/r⌋)) (fun r x j => ⌊u x j/r⌋)) (EuclideanSpace ℝ (Fin 2)) (fun x i => x i) := by
  change Submission.Obl.br3_rw_degree_controlled_collision_localization.Statement
  exact Submission.Obl.br3_rw_degree_controlled_collision_localization.complete_statement
