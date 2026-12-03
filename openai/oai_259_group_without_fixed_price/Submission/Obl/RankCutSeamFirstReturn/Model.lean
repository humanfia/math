import Mathlib
import ChallengeDeps

namespace Submission.Obl.RankCutSeamFirstReturn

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

end Submission.Obl.RankCutSeamFirstReturn
