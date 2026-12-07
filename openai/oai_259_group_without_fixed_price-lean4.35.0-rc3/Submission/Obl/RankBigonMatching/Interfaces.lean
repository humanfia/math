import Mathlib
import ChallengeDeps

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Submission.Obl.RankBigonMatching

noncomputable section

def ports {N d : ℕ} (q : Fin d → Option (Fin N))
    (p : Option (Fin N) → List (Fin d)) (ρ : Equiv.Perm (Fin d)) : Prop :=
  ∀ v, (p v).Nodup ∧ 0 < (p v).length ∧ (p v).rotate 1 = (p v).map ρ ∧
    ∀ i, i ∈ p v ↔ q i = v

def innerSimple {N d : ℕ} (q : Fin d → Option (Fin N))
    (α : Equiv.Perm (Fin d)) : Prop :=
  ∀ v w : Fin N, (Finset.univ.filter (fun i : Fin d =>
    q i = some v ∧ q (α i) = some w)).card ≤ if v = w then 0 else 1

def pairing {n d : ℕ} (l : Fin d → Fin n × Bool)
    (α : Equiv.Perm (Fin d)) : Prop :=
  (∀ i, α (α i) = i) ∧ ∀ i, l (α i) = ((l i).1, !(l i).2)

def cornerWeight {N d : ℕ} (q : Fin d → Option (Fin N))
    (φ : Equiv.Perm (Fin d)) (i : Fin d) : ℝ :=
  if q i = none then 0 else if φ (φ i) = i then 0
  else if q (φ.symm i) = none then (if q (φ i) = none then 1 else 1 / 2)
  else if q (φ i) = none then 1 / 2 else 1 / 3

def localWeight {N d : ℕ} (q : Fin d → Option (Fin N))
    (ρ α φ : Equiv.Perm (Fin d)) (i : Fin d) : ℝ :=
  if φ (φ i) = i then 0
  else if q (α i) = none then (if q (α (ρ i)) = none then 1 else 1 / 2)
  else if q (α (ρ i)) = none then 1 / 2 else 1 / 3

def flagWeight {d : ℕ} (ρ : Equiv.Perm (Fin d)) (O B : Fin d → Bool)
    (i : Fin d) : ℝ :=
  if B i = true then 0
  else if O i = true then (if O (ρ i) = true then 1 else 1 / 2)
  else if O (ρ i) = true then 1 / 2 else 1 / 3

def fullMatch {n N d : ℕ} {G : Type} [Group G]
    (q : Fin d → Option (Fin N)) (p : Option (Fin N) → List (Fin d))
    (l : Fin d → Fin n × Bool) (h : Fin d → G) (ρ : Equiv.Perm (Fin d))
    (v : Fin N) (a b : Fin d) : Prop :=
  q a = none ∧ q b = some v ∧ (p none).length = (p (some v)).length ∧
    ∀ j : ℕ, j < (p none).length →
      l ((ρ ^ j) a) = ((l ((ρ⁻¹ ^ j) b)).1, !(l ((ρ⁻¹ ^ j) b)).2) ∧
      h ((ρ ^ j) a) = (h ((ρ⁻¹ ^ (j + 1)) b))⁻¹

def longMatch {n N d : ℕ} {G : Type} [Group G]
    (q : Fin d → Option (Fin N)) (p : Option (Fin N) → List (Fin d))
    (l : Fin d → Fin n × Bool) (h : Fin d → G) (ρ : Equiv.Perm (Fin d))
    (v : Fin N) (a b : Fin d) (k : ℕ) : Prop :=
  q a = none ∧ q b = some v ∧ 0 < k ∧ k ≤ (p none).length ∧
    k ≤ (p (some v)).length ∧ (p (some v)).length ≤ k + 3 ∧
    (∀ j : ℕ, j < k →
      l ((ρ ^ j) a) = ((l ((ρ⁻¹ ^ j) b)).1, !(l ((ρ⁻¹ ^ j) b)).2)) ∧
    ∀ j : ℕ, j + 1 < k → h ((ρ ^ j) a) = (h ((ρ⁻¹ ^ (j + 1)) b))⁻¹

def faceEquations {d : ℕ} {G : Type} [Group G] (h : Fin d → G)
    (φ : Equiv.Perm (Fin d)) : Prop :=
  ∀ i : Fin d, ((List.range (Function.minimalPeriod φ i)).map
    (fun j => h ((φ ^ j) i))).prod = 1

def CyclicRuns : Prop :=
  ∀ (d : ℕ) (L : List (Fin d)) (ρ : Equiv.Perm (Fin d)) (O B : Fin d → Bool),
    L.Nodup → 7 ≤ L.length → L.rotate 1 = L.map ρ →
    (∀ i, i ∈ L → B i = true → O i = true ∧ O (ρ i) = true) →
    (L.map (flagWeight ρ O B)).sum < 2 →
    (∀ i, i ∈ L → B i = true) ∨
      (1 ≤ (L.map (flagWeight ρ O B)).sum ∧ ∃ (b : Fin d) (k : ℕ),
        b ∈ L ∧ 0 < k ∧ k ≤ L.length ∧ L.length ≤ k + 3 ∧
        (∀ j : ℕ, j < k → O ((ρ⁻¹ ^ j) b) = true) ∧
        ∀ j : ℕ, j + 1 < k → B ((ρ⁻¹ ^ (j + 1)) b) = true)

def CornerModel : Prop :=
  ∀ (N d : ℕ) (q : Fin d → Option (Fin N))
    (p : Option (Fin N) → List (Fin d)) (ρ α φ : Equiv.Perm (Fin d)),
    ports q p ρ → (∀ i, α (α i) = i) → φ = α * ρ → innerSimple q α →
    (∀ v : Fin N, 7 ≤ (p (some v)).length) →
    (∀ i, q (ρ i) = q i) ∧
    (∀ i, Function.minimalPeriod ρ i = (p (q i)).length) ∧
    ∀ v : Fin N,
      (∀ i, q i = some v → φ (φ i) = i →
        q (α i) = none ∧ q (α (ρ i)) = none) ∧
      Finset.univ.sum (fun i : Fin d => if q i = some v then cornerWeight q φ i else 0) =
        ((p (some v)).map (localWeight q ρ α φ)).sum

def MatchReading : Prop :=
  ∀ (n N d : ℕ) (G : Type) (_ : Group G)
    (q : Fin d → Option (Fin N)) (p : Option (Fin N) → List (Fin d))
    (l : Fin d → Fin n × Bool) (h : Fin d → G) (ρ α φ : Equiv.Perm (Fin d)),
    ports q p ρ →
    (∀ i, q (ρ i) = q i) →
    (∀ i, Function.minimalPeriod ρ i = (p (q i)).length) →
    pairing l α → φ = α * ρ → faceEquations h φ → (∀ i, φ i ≠ i) →
    ∀ (v : Fin N) (b : Fin d), q b = some v →
      ((∀ i, q i = some v → q (α i) = none ∧ φ (φ i) = i) →
        fullMatch q p l h ρ v (α b) b) ∧
      (∀ k : ℕ, 0 < k → k ≤ (p (some v)).length → (p (some v)).length ≤ k + 3 →
        (∀ j : ℕ, j < k → q (α ((ρ⁻¹ ^ j) b)) = none) →
        (∀ j : ℕ, j + 1 < k →
          φ (φ ((ρ⁻¹ ^ (j + 1)) b)) = (ρ⁻¹ ^ (j + 1)) b) →
        longMatch q p l h ρ v (α b) b k ∧
          ∀ j : ℕ, j < k → α ((ρ ^ j) (α b)) = (ρ⁻¹ ^ j) b)

end

end Submission.Obl.RankBigonMatching
