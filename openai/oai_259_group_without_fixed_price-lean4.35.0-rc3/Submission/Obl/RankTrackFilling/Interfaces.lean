import Submission.Obl.RankTrackFilling.Algebra

set_option maxRecDepth 8192

namespace Submission.Obl.RankTrackFilling

/-- All letters are retained as darts in this ordinary free-alphabet diagram. -/
def FullRibbon {n K : ℕ} (B : Option (Fin K) → Word n) (d E : ℕ)
    (h : Option (Fin K) → ℕ) (q : Fin d → Option (Fin K))
    (p : Option (Fin K) → List (Fin d)) (l : Fin d → Fin n × Bool)
    (ρ α : Equiv.Perm (Fin d)) : Prop :=
  (∀ v, (p v).Nodup ∧ 0 < (p v).length ∧
    (p v).rotate 1 = (p v).map ρ ∧ ∀ i, i ∈ p v ↔ q i = v) ∧
  (∀ v, (p v).map l = (B v).rotate (h v)) ∧
  ((∀ i, α (α i) = i) ∧ ∀ i, l (α i) = ((l i).1, !(l i).2)) ∧
  (d = 2 * E ∧ K + 1 + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (α * ρ))) =
    E + 2 * Nat.card (Quotient
      (Relation.EqvGen.setoid (fun i j : Fin d => j = α i ∨ j = ρ i))))

/-- Coefficient spellings are kept as gaps between the surviving exterior darts. -/
def RelativeRibbon {n N : ℕ} {G : Type} [Group G] (x : Fin n → G)
    (A : Finset (Fin n)) (B : Option (Fin N) → Word n) (d E : ℕ)
    (h : Option (Fin N) → ℕ) (q : Fin d → Option (Fin N))
    (p : Option (Fin N) → List (Fin d)) (l : Fin d → Fin n × Bool)
    (g : Fin d → Word n) (ρ α φ : Equiv.Perm (Fin d)) : Prop :=
  ((∀ v, (p v).Nodup ∧ 0 < (p v).length ∧
      (p v).rotate 1 = (p v).map ρ ∧ ∀ i, i ∈ p v ↔ q i = v) ∧
    (∀ i, (l i).1 ∉ A ∧ ∀ u ∈ g i, u.1 ∈ A) ∧
    ∀ v, (p v).flatMap (fun i => [l i] ++ g i) = (B v).rotate (h v)) ∧
  ((∀ i, α (α i) = i) ∧ ∀ i, l (α i) = ((l i).1, !(l i).2)) ∧
  (φ = α * ρ ∧ d = 2 * E ∧
    N + 1 + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid φ)) =
      E + 2 * Nat.card (Quotient
        (Relation.EqvGen.setoid (fun i j : Fin d => j = α i ∨ j = ρ i)))) ∧
  ∀ i : Fin d, ((List.range (Function.minimalPeriod φ i)).map
    (fun j => value x (g ((φ ^ j) i)))).prod = 1

/-- The finite free-group equality records the disk orientations. -/
def FreeRibbonExists : Prop :=
  ∀ (n K : ℕ) (B : Option (Fin K) → Word n)
    (a : Fin K → FreeGroup (Fin n)),
    (∀ v, B v ≠ []) →
    (List.ofFn (fun i => a i * (FreeGroup.mk (B (some i)))⁻¹ * (a i)⁻¹)).prod =
      FreeGroup.mk (B none) →
    ∃ (d E : ℕ) (h : Option (Fin K) → ℕ) (q : Fin d → Option (Fin K))
      (p : Option (Fin K) → List (Fin d)) (l : Fin d → Fin n × Bool)
      (ρ α : Equiv.Perm (Fin d)), FullRibbon B d E h q p l ρ α

/-- Removing coefficient edges and coefficient-only disks is a finite ribbon operation. -/
def EraseCoefficients : Prop :=
  ∀ (n N M : ℕ) (G : Type) (_ : Group G) (x : Fin n → G)
    (A : Finset (Fin n)) (B : Option (Fin (N + M)) → Word n),
    (∀ v, value x (B v) = 1) →
    (∀ v : Option (Fin N),
      0 < ((B (v.map (Fin.castAdd M))).filter (fun u => decide (u.1 ∉ A))).length) →
    (∀ j : Fin M, ∀ u ∈ B (some (j.natAdd N)), u.1 ∈ A) →
    ∀ (d E : ℕ) (h : Option (Fin (N + M)) → ℕ)
      (q : Fin d → Option (Fin (N + M)))
      (p : Option (Fin (N + M)) → List (Fin d))
      (l : Fin d → Fin n × Bool) (ρ α : Equiv.Perm (Fin d)),
    FullRibbon B d E h q p l ρ α →
    ∃ (d' E' : ℕ) (h' : Option (Fin N) → ℕ) (q' : Fin d' → Option (Fin N))
      (p' : Option (Fin N) → List (Fin d')) (l' : Fin d' → Fin n × Bool)
      (g' : Fin d' → Word n) (ρ' α' φ' : Equiv.Perm (Fin d')),
      RelativeRibbon x A (fun v => B (v.map (Fin.castAdd M)))
        d' E' h' q' p' l' g' ρ' α' φ'

/-- Readable form of the frozen conclusion of the parent obligation. -/
def FillingWitness {n : ℕ} (c : Fin n → Fin 100 → Fin n) (A : Finset (Fin n))
    (x : Fin n → PresentedGroup
      (Submission.Lib.FixedPriceRankInfrastructure.rowRelations c)) (W : Word n) : Prop :=
  ∃ (L : Type) (_ : Group L) (y : Fin n → L),
    (∀ Z : Word n, (∀ u ∈ Z, u.1 ∈ A) → value x Z = 1 → value y Z = 1) ∧
    ∃ (N d E : ℕ) (r : Fin N → Fin n) (s : Fin N → Bool)
      (h : Option (Fin N) → ℕ) (q : Fin d → Option (Fin N))
      (p : Option (Fin N) → List (Fin d)) (l : Fin d → Fin n × Bool)
      (g : Fin d → Word n) (ρ α φ : Equiv.Perm (Fin d)),
      (∀ T : List (L × (Fin n × Bool)),
        (T.map (fun e => e.1 * value y (signedRow c e.2.1 e.2.2) * e.1⁻¹)).prod =
          value y W → N ≤ T.length) ∧
      ((∀ v, (p v).Nodup ∧ 0 < (p v).length ∧
          (p v).rotate 1 = (p v).map ρ ∧ ∀ i, i ∈ p v ↔ q i = v) ∧
        (∀ i, (l i).1 ∉ A ∧ ∀ u ∈ g i, u.1 ∈ A) ∧
        (∀ v, ¬ (Finset.univ.image (c (r v))) ⊆ A) ∧
        (p none).flatMap (fun i => [l i] ++ g i) = W.rotate (h none) ∧
        ∀ v, (p (some v)).flatMap (fun i => [l i] ++ g i) =
          (signedRow c (r v) (s v)).rotate (h (some v))) ∧
      ((∀ i, α (α i) = i) ∧ ∀ i, l (α i) = ((l i).1, !(l i).2)) ∧
      (φ = α * ρ ∧ d = 2 * E ∧
        N + 1 + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid φ)) =
          E + 2 * Nat.card (Quotient
            (Relation.EqvGen.setoid (fun i j : Fin d => j = α i ∨ j = ρ i)))) ∧
      ∀ i : Fin d, ((List.range (Function.minimalPeriod φ i)).map
        (fun j => value x (g ((φ ^ j) i)))).prod = 1

end Submission.Obl.RankTrackFilling
