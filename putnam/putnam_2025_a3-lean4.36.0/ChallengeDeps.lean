import Mathlib

open Finset Function

/-- `GameChainFrom R a l` holds when the relation `R` relates `a` to the head of `l` and
relates each pair of adjacent elements of `l` (this is the `List.Chain` predicate). -/
inductive GameChainFrom {α : Type*} (R : α → α → Prop) : α → List α → Prop where
  | nil (a : α) : GameChainFrom R a []
  | cons {a b : α} {l : List α} : R a b → GameChainFrom R b l → GameChainFrom R a (b :: l)

def GameString (n : ℕ) := Fin n → Fin 3

def initialState (n : ℕ) : GameString n := fun _ => 0

def isValidMove {n : ℕ} (s1 s2 : GameString n) : Prop :=
  (∃! i : Fin n, s1 i ≠ s2 i) ∧
  ∀ i : Fin n, s1 i ≠ s2 i →
    ((s1 i).val + 1 = (s2 i).val ∨ (s2 i).val + 1 = (s1 i).val)

def IsValidGamePlay {n : ℕ} (play : List (GameString n)) : Prop :=
  GameChainFrom (fun (s1 s2 : GameString n) => isValidMove s1 s2) (initialState n) play ∧
  (initialState n :: play).Nodup

inductive HasWinningStrategy (n : ℕ) : List (GameString n) → Prop where
  | win (play : List (GameString n)) (s : GameString n) :
      IsValidGamePlay (play ++ [s]) →
      (∀ s', IsValidGamePlay (play ++ [s, s']) → HasWinningStrategy n (play ++ [s, s'])) →
      HasWinningStrategy n play

def AliceHasWinningStrategy (n : ℕ) : Prop := HasWinningStrategy n []
