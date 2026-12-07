import Mathlib
import ChallengeDeps

namespace Submission.Obl.RankRibbonCutBoundary

abbrev Boundary (K : ℕ) (b : Option (Fin K) → ℕ) :=
  Σ v : Option (Fin K), Fin (b v)

abbrev Tag (K : ℕ) (b : Option (Fin K) → ℕ) (c : Fin K → ℕ) :=
  Boundary K b ⊕ (Σ i : Fin K, Fin (c i) × Bool)

def tagList (K : ℕ) (b : Option (Fin K) → ℕ) (c : Fin K → ℕ) :
    List (Tag K b c) :=
  List.ofFn (fun j : Fin (b none) => Sum.inl ⟨none, j⟩) ++
    (List.finRange K).reverse.flatMap (fun i =>
      List.ofFn (fun j : Fin (c i) => Sum.inr ⟨i, (j, false)⟩) ++
      List.ofFn (fun j : Fin (b (some i)) => Sum.inl ⟨some i, j⟩) ++
      (List.ofFn (fun j : Fin (c i) => Sum.inr ⟨i, (j, true)⟩)).reverse)

def seamFlip {K : ℕ} {b : Option (Fin K) → ℕ} {c : Fin K → ℕ} :
    Tag K b c → Tag K b c
  | Sum.inl t => Sum.inl t
  | Sum.inr t => Sum.inr ⟨t.1, (t.2.1, !t.2.2)⟩

theorem seamFlip_involutive {K : ℕ} {b : Option (Fin K) → ℕ}
    {c : Fin K → ℕ} : Function.Involutive (@seamFlip K b c) := by
  intro t
  cases t with
  | inl t => rfl
  | inr t =>
    simp only [seamFlip, Bool.not_not]

theorem seamFlip_fixed {K : ℕ} {b : Option (Fin K) → ℕ} {c : Fin K → ℕ}
    (t : Tag K b c) : seamFlip t = t ↔ ∃ z : Boundary K b, t = Sum.inl z := by
  cases t with
  | inl z => simp [seamFlip]
  | inr z =>
    constructor
    · intro h
      have hbit : (!z.2.2) = z.2.2 :=
        congrArg (fun y : Σ i : Fin K, Fin (c i) × Bool => y.2.2) (Sum.inr.inj h)
      cases hz : z.2.2 <;> simp [hz] at hbit
    · rintro ⟨w, h⟩
      cases h

def labels {n K : ℕ} (B : Option (Fin K) → List (Fin n × Bool))
    (C : Fin K → List (Fin n × Bool)) :
    Tag K (fun v => (B v).length) (fun i => (C i).length) → Fin n × Bool
  | Sum.inl t => (B t.1).get t.2
  | Sum.inr t => if t.2.2 then
      (((C t.1).get t.2.1).1, !((C t.1).get t.2.1).2)
    else (C t.1).get t.2.1

theorem labels_seamFlip {n K : ℕ}
    (B : Option (Fin K) → List (Fin n × Bool))
    (C : Fin K → List (Fin n × Bool))
    (t : Tag K (fun v => (B v).length) (fun i => (C i).length))
    (ht : seamFlip t ≠ t) :
    labels B C (seamFlip t) = ((labels B C t).1, !(labels B C t).2) := by
  cases t with
  | inl z => exact (ht rfl).elim
  | inr z =>
    rcases z with ⟨i, j, side⟩
    cases side <;> simp [labels, seamFlip]

def inverseWord {n : ℕ} (C : List (Fin n × Bool)) : List (Fin n × Bool) :=
  C.reverse.map (fun z => (z.1, !z.2))

def cutWord {n K : ℕ} (B : Option (Fin K) → List (Fin n × Bool))
    (C : Fin K → List (Fin n × Bool)) : List (Fin n × Bool) :=
  B none ++ (List.finRange K).reverse.flatMap (fun i =>
    C i ++ B (some i) ++ inverseWord (C i))

theorem tagList_map_labels {n K : ℕ}
    (B : Option (Fin K) → List (Fin n × Bool))
    (C : Fin K → List (Fin n × Bool)) :
    (tagList K (fun v => (B v).length) (fun i => (C i).length)).map (labels B C) =
      cutWord B C := by
  have hflip (D : List (Fin n × Bool)) :
      (List.ofFn fun j : Fin D.length => (D[(j : ℕ)].1, !D[(j : ℕ)].2)) =
        D.map (fun z => (z.1, !z.2)) := by
    exact List.ofFn_getElem_eq_map D (fun z => (z.1, !z.2))
  simp [tagList, labels, cutWord, inverseWord, List.map_flatMap, List.map_ofFn,
    List.map_reverse, Function.comp_def, hflip]

end Submission.Obl.RankRibbonCutBoundary
