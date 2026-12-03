import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.List
import Mathlib.Logic.Relation

set_option autoImplicit false

namespace Submission.Obl.RankGraphShortening

abbrev Letter (n : ℕ) := Fin n × Bool
abbrev Word (n : ℕ) := List (Letter n)
abbrev Dart (m : ℕ) := Fin m × Bool

def evaluate {n : ℕ} {G : Type} [Group G] (x : Fin n → G) (W : Word n) : G :=
  (W.map (fun d => if d.2 then x d.1 else (x d.1)⁻¹)).prod

def inverseWord {n : ℕ} (W : Word n) : Word n :=
  W.reverse.map (fun d => (d.1, !d.2))

def exterior {n : ℕ} (A : Finset (Fin n)) (W : Word n) : Word n :=
  W.filter (fun d => decide (d.1 ∉ A))

def isWalk {v m : ℕ} (s t : Fin m → Fin v) (P : List (Dart m))
    (a b : Fin v) : Prop :=
  List.IsChain (fun u z : Fin v × Fin v => u.2 = z.1)
    ([(a, a)] ++ P.map (fun d => if d.2 then (s d.1, t d.1) else (t d.1, s d.1)) ++
      [(b, b)])

def readWalk {n m : ℕ} (w : Fin m → Word n) (P : List (Dart m)) : Word n :=
  (P.map (fun d => if d.2 then w d.1 else inverseWord (w d.1))).flatten

def readLetters {n m : ℕ} (l : Fin m → Letter n) (P : List (Dart m)) : Word n :=
  readWalk (fun e => [l e]) P

def graphConnected {v m : ℕ} (s t : Fin m → Fin v) : Prop :=
  ∀ a b : Fin v,
    Relation.EqvGen (fun u z : Fin v => ∃ e : Fin m, s e = u ∧ t e = z) a b

def graphCost {n m : ℕ} (w : Fin m → Word n) : ℕ :=
  (List.ofFn (fun e => (w e).length)).sum

def admissible {n : ℕ} {G : Type} [Group G] (x : Fin n → G) (k : ℕ) {v m : ℕ}
    (s t : Fin m → Fin v) (w : Fin m → Word n) (p : Fin v) : Prop :=
  graphConnected s t ∧ m + 1 ≤ v + k ∧
    ∀ g : G, ∃ P : List (Dart m), isWalk s t P p p ∧ evaluate x (readWalk w P) = g

def minimumGraph {n : ℕ} {G : Type} [Group G] (x : Fin n → G) (k : ℕ)
    {m : ℕ} (w : Fin m → Word n) : Prop :=
  ∀ (v₂ m₂ : ℕ) (s₂ t₂ : Fin m₂ → Fin v₂) (w₂ : Fin m₂ → Word n) (p₂ : Fin v₂),
    admissible x k s₂ t₂ w₂ p₂ → graphCost w ≤ graphCost w₂

def unitAdmissible {n : ℕ} {G : Type} [Group G] (x : Fin n → G) (k : ℕ)
    {v m : ℕ} (s t : Fin m → Fin v) (l : Fin m → Letter n) (p : Fin v) : Prop :=
  admissible x k s t (fun e => [l e]) p

def minimumCost {n : ℕ} {G : Type} [Group G] (x : Fin n → G) (k c : ℕ) : Prop :=
  ∀ (v₂ m₂ : ℕ) (s₂ t₂ : Fin m₂ → Fin v₂) (w₂ : Fin m₂ → Word n) (p₂ : Fin v₂),
    admissible x k s₂ t₂ w₂ p₂ → c ≤ graphCost w₂

def linearlyReduced {n : ℕ} {G : Type} [Group G] (x : Fin n → G)
    (A : Finset (Fin n)) (W : Word n) : Prop :=
  ∀ (before inside after : Word n) (u : Fin n) (b : Bool),
    W = before ++ [(u, b)] ++ inside ++ [(u, !b)] ++ after → u ∉ A →
      (∀ d ∈ inside, d.1 ∈ A) → evaluate x inside ≠ 1

def nonbacktracking {m : ℕ} (P : List (Dart m)) : Prop :=
  List.IsChain (fun d e : Dart m => d ≠ (e.1, !e.2)) P

def saturated {n m : ℕ} (A : Finset (Fin n)) (w : Fin m → Word n) : Prop :=
  ∀ e : Fin m, (((w e).map (fun d => d.1)).toFinset \ A).card ≤ 30 →
    ((w e).map (fun d => d.1)).toFinset ⊆ A

def shortSegmentProperty {n : ℕ} {G : Type} [Group G] (x : Fin n → G)
    (A : Finset (Fin n)) : Prop :=
  ∀ j : Fin n, j ∉ A → ∀ W : Word n,
    evaluate x W = x j → linearlyReduced x A W → (exterior A W).length ≠ 1 →
      ∃ pre Q post z : Word n, W = pre ++ Q ++ post ∧
        88 ≤ (exterior A Q).length ∧ ((exterior A Q).map (fun d => d.1)).Nodup ∧
        (∀ d : Letter n, Q.head? = some d → d.1 ∉ A) ∧
        (∀ d : Letter n, Q.getLast? = some d → d.1 ∉ A) ∧
        1 ≤ z.length ∧ z.length ≤ 12 ∧ evaluate x z = evaluate x Q

def arcInterior {v m : ℕ} (t : Fin m → Fin v) (a : List (Fin m)) : List (Fin v) :=
  a.dropLast.map t

/-- Positive arc paths partition the edges; their interior vertices are fresh and disjoint. -/
def subdivisionCertificate {n v m v₁ m₁ : ℕ} (s t : Fin m → Fin v)
    (w : Fin m → Word n) (s₁ t₁ : Fin m₁ → Fin v₁) (l : Fin m₁ → Letter n)
    (i : Fin v ↪ Fin v₁) (arcs : Fin m → List (Fin m₁)) : Prop :=
  (List.ofFn arcs).flatten.Nodup ∧
  (∀ e : Fin m₁, e ∈ (List.ofFn arcs).flatten) ∧
  ∀ e : Fin m,
    isWalk s₁ t₁ ((arcs e).map (fun f => (f, true))) (i (s e)) (i (t e)) ∧
    (arcs e).map l = w e ∧
    (arcInterior t₁ (arcs e)).Nodup ∧
    (∀ z ∈ arcInterior t₁ (arcs e), ∀ u : Fin v, z ≠ i u) ∧
    ∀ f : Fin m, e ≠ f → ∀ z : Fin v₁,
      z ∈ arcInterior t₁ (arcs e) → z ∉ arcInterior t₁ (arcs f)

def pathInterior {v m : ℕ} (s t : Fin m → Fin v) (I : List (Dart m)) : List (Fin v) :=
  I.dropLast.map (fun d => if d.2 then t d.1 else s d.1)

/-- A private interval may have coincident endpoints, but has no repeated interior vertex. -/
def privateInterval {v m : ℕ} (s t : Fin m → Fin v) (p a b : Fin v)
    (I : List (Dart m)) : Prop :=
  isWalk s t I a b ∧
  (I.map (fun d => d.1)).Nodup ∧
  (pathInterior s t I).Nodup ∧
  (∀ z ∈ pathInterior s t I, z ≠ a ∧ z ≠ b ∧ z ≠ p) ∧
  ∀ e : Fin m, s e ∈ pathInterior s t I ∨ t e ∈ pathInterior s t I →
    e ∈ I.map (fun d => d.1)

def subdivisionContract : Prop :=
  ∀ (n : ℕ) (G : Type) (_ : Group G) (x : Fin n → G) (k v m : ℕ)
    (s t : Fin m → Fin v) (w : Fin m → Word n) (p : Fin v),
    (∀ e : Fin m, w e ≠ []) → admissible x k s t w p →
    ∃ (v₁ m₁ : ℕ) (s₁ t₁ : Fin m₁ → Fin v₁) (l : Fin m₁ → Letter n)
      (i : Fin v ↪ Fin v₁) (arcs : Fin m → List (Fin m₁)),
      unitAdmissible x k s₁ t₁ l (i p) ∧ m₁ = graphCost w ∧
      subdivisionCertificate s t w s₁ t₁ l i arcs

def foldReductionContract : Prop :=
  ∀ (n : ℕ) (G : Type) (_ : Group G) (x : Fin n → G) (k v m : ℕ)
    (s t : Fin m → Fin v) (l : Fin m → Letter n) (p : Fin v)
    (A : Finset (Fin n)) (g : G),
    unitAdmissible x k s t l p → minimumCost x k m →
    ∃ P : List (Dart m), isWalk s t P p p ∧ evaluate x (readLetters l P) = g ∧
      nonbacktracking P ∧ linearlyReduced x A (readLetters l P)

def privateSegmentContract : Prop :=
  ∀ (n v m v₁ m₁ : ℕ) (s t : Fin m → Fin v) (w : Fin m → Word n)
    (s₁ t₁ : Fin m₁ → Fin v₁) (l : Fin m₁ → Letter n)
    (i : Fin v ↪ Fin v₁) (arcs : Fin m → List (Fin m₁)) (p : Fin v)
    (A : Finset (Fin n)),
    (∀ e : Fin m, w e ≠ []) → subdivisionCertificate s t w s₁ t₁ l i arcs →
    saturated A w → ∀ P : List (Dart m₁),
    isWalk s₁ t₁ P (i p) (i p) → nonbacktracking P →
    (exterior A (readLetters l P)).length ≠ 1 ∧
    ∀ pre Q post : Word n, readLetters l P = pre ++ Q ++ post →
      88 ≤ (exterior A Q).length → ((exterior A Q).map (fun d => d.1)).Nodup →
      (∀ d : Letter n, Q.head? = some d → d.1 ∉ A) →
      (∀ d : Letter n, Q.getLast? = some d → d.1 ∉ A) →
      ∃ (a b q₀ q₁ : Fin v₁) (R₁ I R₂ : List (Dart m₁)),
        isWalk s₁ t₁ R₁ q₀ a ∧ privateInterval s₁ t₁ (i p) a b I ∧
        isWalk s₁ t₁ R₂ b q₁ ∧ 31 ≤ I.length ∧
        (∀ d ∈ R₁ ++ R₂, d.1 ∉ I.map (fun e => e.1)) ∧
        readLetters l (R₁ ++ I ++ R₂) = Q

def privateSurgeryContract : Prop :=
  ∀ (n : ℕ) (G : Type) (_ : Group G) (x : Fin n → G) (k v m : ℕ)
    (s t : Fin m → Fin v) (l : Fin m → Letter n) (p : Fin v),
    unitAdmissible x k s t l p →
    ∀ (q₀ a b q₁ : Fin v) (R₁ I R₂ : List (Dart m)) (z : Word n),
    isWalk s t R₁ q₀ a → privateInterval s t p a b I → isWalk s t R₂ b q₁ →
    (∀ d ∈ R₁ ++ R₂, d.1 ∉ I.map (fun e => e.1)) →
    1 ≤ z.length → z.length < I.length →
    evaluate x z = evaluate x (readLetters l (R₁ ++ I ++ R₂)) →
    ∃ (v₂ m₂ : ℕ) (s₂ t₂ : Fin m₂ → Fin v₂) (w₂ : Fin m₂ → Word n) (p₂ : Fin v₂),
      admissible x k s₂ t₂ w₂ p₂ ∧ graphCost w₂ < m ∧
      graphCost w₂ + I.length = m + z.length

end Submission.Obl.RankGraphShortening
