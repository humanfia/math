import Mathlib
import ChallengeDeps
import Submission.Lib.PermutationPotentials
import Submission.Lib.RibbonPermutation
import Submission.Lib.RankWordMatching

set_option autoImplicit false

namespace Submission.Obl.RankRibbonDipoleShortening

abbrev Letter (n : ℕ) := Fin n × Bool
abbrev Word (n : ℕ) := List (Letter n)

abbrev wordEval {n : ℕ} {L : Type} [Group L] (y : Fin n → L) (W : Word n) : L :=
  Submission.Lib.RankWordMatching.value y W

abbrev signedRow {n : ℕ} (c : Fin n → Fin 100 → Fin n) (t : Fin n) (b : Bool) : Word n :=
  if b then List.ofFn (fun j : Fin 100 => (c t j, true))
  else (List.ofFn (fun j : Fin 100 => (c t j, true))).reverse.map (fun u => (u.1, !u.2))

abbrev portWord {n : ℕ} {D : Type} (l : D → Letter n) (g : D → Word n) (P : List D) : Word n :=
  P.flatMap (fun i => [l i] ++ g i)

abbrev Ports {D V : Type} (q : D → V) (p : V → List D) (ρ : Equiv.Perm D) : Prop :=
  ∀ v, (p v).Nodup ∧ 0 < (p v).length ∧ (p v).rotate 1 = (p v).map ρ ∧
    ∀ i, i ∈ p v ↔ q i = v

abbrev Connected {D : Type} (α ρ : Equiv.Perm D) : Prop :=
  ∀ i j, Relation.EqvGen (fun a b => b = α a ∨ b = ρ a) i j

noncomputable abbrev faceCount {D : Type} (φ : Equiv.Perm D) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid φ))

noncomputable abbrev componentCount {D : Type} (α ρ : Equiv.Perm D) : ℕ :=
  Nat.card (Quotient (Relation.EqvGen.setoid (fun a b => b = α a ∨ b = ρ a)))

noncomputable def cut {D : Type} [DecidableEq D] (φ : Equiv.Perm D) (i : D) : Equiv.Perm D :=
  Equiv.swap i (φ i) * φ

noncomputable def bubbleFace {D : Type} [DecidableEq D] (α ρ : Equiv.Perm D) (i : D) :
    Equiv.Perm D := cut (cut (α * ρ) i) (α i)

noncomputable def bubbleRotation {D : Type} [DecidableEq D] (α ρ : Equiv.Perm D) (i : D) :
    Equiv.Perm D := α * bubbleFace α ρ i

end Submission.Obl.RankRibbonDipoleShortening
