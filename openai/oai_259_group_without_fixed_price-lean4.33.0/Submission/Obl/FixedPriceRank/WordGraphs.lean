import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Data.List.Chain
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.List

set_option autoImplicit false

namespace Submission.Obl.FixedPriceRank

abbrev Letter (n : ℕ) := Fin n × Bool
abbrev Word (n : ℕ) := List (Letter n)

variable {n : ℕ} {G : Type} [Group G]

def evaluate (x : Fin n → G) (W : Word n) : G :=
  (W.map (fun d => if d.2 then x d.1 else (x d.1)⁻¹)).prod

def inverseWord (W : Word n) : Word n :=
  W.reverse.map (fun d => (d.1, !d.2))

def exterior (A : Finset (Fin n)) (W : Word n) : Word n :=
  W.filter (fun d => decide (d.1 ∉ A))

def wordSupport (W : Word n) : Finset (Fin n) :=
  (W.map (fun d => d.1)).toFinset

def isWalk {v m : ℕ} (s t : Fin m → Fin v)
    (P : List (Fin m × Bool)) (a b : Fin v) : Prop :=
  List.IsChain (fun u z : Fin v × Fin v => u.2 = z.1)
    ([(a, a)] ++ P.map (fun d => if d.2 then (s d.1, t d.1) else (t d.1, s d.1)) ++
      [(b, b)])

def readWalk {m : ℕ} (w : Fin m → Word n) (P : List (Fin m × Bool)) : Word n :=
  (P.map (fun d => if d.2 then w d.1 else inverseWord (w d.1))).flatten

def graphConnected {v m : ℕ} (s t : Fin m → Fin v) : Prop :=
  ∀ a b : Fin v, Relation.EqvGen (fun u z : Fin v => ∃ e : Fin m, s e = u ∧ t e = z) a b

def graphCost {m : ℕ} (w : Fin m → Word n) : ℕ :=
  (List.ofFn (fun e => (w e).length)).sum

def admissibleGraph (x : Fin n → G) (k : ℕ) {v m : ℕ}
    (s t : Fin m → Fin v) (w : Fin m → Word n) (p : Fin v) : Prop :=
  graphConnected s t ∧ m + 1 ≤ v + k ∧
    ∀ g : G, ∃ P : List (Fin m × Bool), isWalk s t P p p ∧ evaluate x (readWalk w P) = g

def minimumGraph (x : Fin n → G) (k : ℕ) {v m : ℕ}
    (_s _t : Fin m → Fin v) (w : Fin m → Word n) (_p : Fin v) : Prop :=
  ∀ (v₂ m₂ : ℕ) (s₂ t₂ : Fin m₂ → Fin v₂) (w₂ : Fin m₂ → Word n) (p₂ : Fin v₂),
    admissibleGraph x k s₂ t₂ w₂ p₂ → graphCost w ≤ graphCost w₂

def linearlyReduced (x : Fin n → G) (A : Finset (Fin n)) (W : Word n) : Prop :=
  ∀ (pre mid post : Word n) (u : Fin n) (b : Bool),
    W = pre ++ [(u, b)] ++ mid ++ [(u, !b)] ++ post → u ∉ A →
      (∀ d ∈ mid, d.1 ∈ A) → evaluate x mid ≠ 1

def shortSegment (x : Fin n → G) (A : Finset (Fin n)) (W : Word n) : Prop :=
  ∃ pre Q post z : Word n, W = pre ++ Q ++ post ∧
    88 ≤ (exterior A Q).length ∧ ((exterior A Q).map (fun d => d.1)).Nodup ∧
    (∀ d : Letter n, Q.head? = some d → d.1 ∉ A) ∧
    (∀ d : Letter n, Q.getLast? = some d → d.1 ∉ A) ∧
    1 ≤ z.length ∧ z.length ≤ 12 ∧ evaluate x z = evaluate x Q

def shortSegmentProperty (x : Fin n → G) (A : Finset (Fin n)) : Prop :=
  ∀ j : Fin n, j ∉ A → ∀ W : Word n,
    evaluate x W = x j → linearlyReduced x A W → (exterior A W).length ≠ 1 →
      shortSegment x A W

def cyclicSegmentProperty (x : Fin n → G) (A : Finset (Fin n)) : Prop :=
  ∀ P tail : Word n, evaluate x (P ++ tail) = 1 →
    (∀ pre post : Word n, P ++ tail = pre ++ post → linearlyReduced x A (post ++ pre)) →
    0 < (exterior A (P ++ tail)).length → (exterior A tail).length ≤ 1 →
      shortSegment x A P

def mixedRowConditions (c : Fin n → Fin 100 → Fin n) (A : Finset (Fin n)) : Prop :=
  (∀ t : Fin n, ¬ Finset.univ.image (c t) ⊆ A → Function.Injective (c t) ∧
    91 ≤ (Finset.univ.image (c t) \ A).card) ∧
  (∀ t u : Fin n, t ≠ u → ¬ Finset.univ.image (c t) ⊆ A →
    ¬ Finset.univ.image (c u) ⊆ A →
    (Finset.univ.image (c t) ∩ Finset.univ.image (c u)).card ≤ 1)

end Submission.Obl.FixedPriceRank
