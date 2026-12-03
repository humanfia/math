import Mathlib
import ChallengeDeps

set_option autoImplicit false

namespace Submission.Obl.RankDiagramReduction.Encoding

noncomputable def wordEval {n : ℕ} {G : Type} [Group G] (x : Fin n → G) (W : List (Fin n × Bool)) : G :=
  (W.map (fun u => if u.2 then x u.1 else (x u.1)⁻¹)).prod

noncomputable def inverseSignedWord {n : ℕ} (W : List (Fin n × Bool)) : List (Fin n × Bool) :=
  W.reverse.map (fun u => (u.1, !u.2))

noncomputable def positiveRowWord {n : ℕ} (c : Fin n → Fin 100 → Fin n) (t : Fin n) : List (Fin n × Bool) :=
  List.ofFn (fun i : Fin 100 => (c t i, true))

noncomputable def signedRow {n : ℕ} (c : Fin n → Fin 100 → Fin n) (t : Fin n) (b : Bool) : List (Fin n × Bool) :=
  if b then positiveRowWord c t else inverseSignedWord (positiveRowWord c t)

noncomputable def blockWord {n : ℕ} (B : List ((Fin n × Bool) × List (Fin n × Bool))) : List (Fin n × Bool) :=
  (B.map (fun e => [e.1] ++ e.2)).flatten

noncomputable def portWord {n N d : ℕ} (ports : Option (Fin N) → List (Fin d)) (letter : Fin d → Fin n × Bool) (gap : Fin d → List (Fin n × Bool)) (v : Option (Fin N)) : List (Fin n × Bool) :=
  (ports v).flatMap (fun i => [letter i] ++ gap i)

noncomputable def portSystem {N d : ℕ} (src : Fin d → Option (Fin N)) (ports : Option (Fin N) → List (Fin d)) (ρ : Equiv.Perm (Fin d)) : Prop :=
  ∀ v, (ports v).Nodup ∧ 0 < (ports v).length ∧ (ports v).rotate 1 = (ports v).map ρ ∧ ∀ i, i ∈ ports v ↔ src i = v

noncomputable def properGaps {n d : ℕ} (A : Finset (Fin n)) (letter : Fin d → Fin n × Bool) (gap : Fin d → List (Fin n × Bool)) : Prop :=
  ∀ i, (letter i).1 ∉ A ∧ ∀ u ∈ gap i, u.1 ∈ A

noncomputable def portRealize {n N d : ℕ} (c : Fin n → Fin 100 → Fin n) (A : Finset (Fin n)) (W : List (Fin n × Bool)) (r : Fin N → Fin n) (s : Fin N → Bool) (shift : Option (Fin N) → ℕ) (src : Fin d → Option (Fin N)) (ports : Option (Fin N) → List (Fin d)) (letter : Fin d → Fin n × Bool) (gap : Fin d → List (Fin n × Bool)) (ρ : Equiv.Perm (Fin d)) : Prop :=
  portSystem src ports ρ ∧ properGaps A letter gap ∧ (∀ v, ¬ (Finset.univ.image (c (r v))) ⊆ A) ∧ portWord ports letter gap none = W.rotate (shift none) ∧ ∀ v, portWord ports letter gap (some v) = (signedRow c (r v) (s v)).rotate (shift (some v))

noncomputable def pairingFin {n d : ℕ} (letter : Fin d → Fin n × Bool) (α : Equiv.Perm (Fin d)) : Prop :=
  (∀ i, α (α i) = i) ∧ ∀ i, letter (α i) = ((letter i).1, !(letter i).2)

noncomputable def faceCount {D : Type} (φ : Equiv.Perm D) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid φ))

noncomputable def connectedFin {d : ℕ} (ρ α : Equiv.Perm (Fin d)) : Prop :=
  ∀ i j : Fin d, Relation.EqvGen (fun a b => b = α a ∨ b = ρ a) i j

noncomputable def sphericalFin (N d E : ℕ) (ρ α φ : Equiv.Perm (Fin d)) : Prop :=
  φ = α * ρ ∧ d = 2 * E ∧ N + 1 + faceCount φ = E + 2 * Nat.card (Quotient (Relation.EqvGen.setoid (fun i j : Fin d => j = α i ∨ j = ρ i)))

noncomputable def faceEquationsFin {n d : ℕ} {G : Type} [Group G] (x : Fin n → G) (gap : Fin d → List (Fin n × Bool)) (φ : Equiv.Perm (Fin d)) : Prop :=
  ∀ i : Fin d, ((List.range (Function.minimalPeriod φ i)).map (fun j => wordEval x (gap ((φ ^ j) i)))).prod = 1

noncomputable def coefficientLift {n : ℕ} {G L : Type} [Group G] [Group L] (A : Finset (Fin n)) (x : Fin n → G) (y : Fin n → L) : Prop :=
  ∀ Z : List (Fin n × Bool), (∀ u ∈ Z, u.1 ∈ A) → wordEval x Z = 1 → wordEval y Z = 1

noncomputable def minimumRows {n : ℕ} {L : Type} [Group L] (c : Fin n → Fin 100 → Fin n) (y : Fin n → L) (W : List (Fin n × Bool)) (N : ℕ) : Prop :=
  ∀ T : List (L × (Fin n × Bool)), (T.map (fun e => e.1 * wordEval y (signedRow c e.2.1 e.2.2) * e.1⁻¹)).prod = wordEval y W → N ≤ T.length

noncomputable def innerSimpleFin {N d : ℕ} (src : Fin d → Option (Fin N)) (α : Equiv.Perm (Fin d)) : Prop :=
  ∀ v w : Fin N, (Finset.univ.filter (fun i : Fin d => src i = some v ∧ src (α i) = some w)).card ≤ if v = w then 0 else 1

noncomputable def cyclicReduced {n : ℕ} {G : Type} [Group G] (x : Fin n → G) (A : Finset (Fin n)) (W : List (Fin n × Bool)) : Prop :=
  ∀ pre post : List (Fin n × Bool), W = pre ++ post → ∀ (before inside after : List (Fin n × Bool)) (u : Fin n) (b : Bool), post ++ pre = before ++ [(u, b)] ++ inside ++ [(u, !b)] ++ after → u ∉ A → (∀ z ∈ inside, z.1 ∈ A) → wordEval x inside ≠ 1

noncomputable def rowInjective {n : ℕ} (c : Fin n → Fin 100 → Fin n) (A : Finset (Fin n)) : Prop :=
  ∀ t : Fin n, ¬ (Finset.univ.image (c t)) ⊆ A → Function.Injective (c t)

noncomputable def rowLarge {n : ℕ} (c : Fin n → Fin 100 → Fin n) (A : Finset (Fin n)) : Prop :=
  ∀ t : Fin n, ¬ (Finset.univ.image (c t)) ⊆ A → Function.Injective (c t) ∧ 91 ≤ ((Finset.univ.image (c t)) \ A).card

noncomputable def rowOverlap {n : ℕ} (c : Fin n → Fin 100 → Fin n) (A : Finset (Fin n)) : Prop :=
  ∀ t u : Fin n, t ≠ u → ¬ (Finset.univ.image (c t)) ⊆ A → ¬ (Finset.univ.image (c u)) ⊆ A → ((Finset.univ.image (c t)) ∩ (Finset.univ.image (c u))).card ≤ 1

def valueBoundary {N d : ℕ} {L : Type} [Group L]
    (p : Option (Fin N) → List (Fin d)) (z b : Fin d → L) (v : Option (Fin N)) : L :=
  ((p v).map (fun i => z i * b i)).prod

def groupFaces {d : ℕ} {L : Type} [Group L]
    (b : Fin d → L) (φ : Equiv.Perm (Fin d)) : Prop :=
  ∀ i : Fin d, ((List.range (Function.minimalPeriod φ i)).map (fun j => b ((φ ^ j) i))).prod = 1

def ComponentFactorization : Prop :=
  ∀ (N d E : ℕ) (L : Type) (_ : Group L)
    (q : Fin d → Option (Fin N)) (p : Option (Fin N) → List (Fin d))
    (z b : Fin d → L) (ρ α φ : Equiv.Perm (Fin d)),
    portSystem q p ρ → (∀ i, α (α i) = i) → (∀ i, α i ≠ i) →
    (∀ i, z (α i) = (z i)⁻¹) → sphericalFin N d E ρ α φ → groupFaces b φ →
    ∀ o : Fin d, q o = none → ∃ T : List (L × Fin N),
      (T.map (fun e => e.2)).Nodup ∧
      (∀ e ∈ T, ∀ i : Fin d, q i = some e.2 →
        Relation.EqvGen (fun i j : Fin d => j = α i ∨ j = ρ i) o i) ∧
      (T.map (fun e => e.1 * (valueBoundary p z b (some e.2))⁻¹ * e.1⁻¹)).prod =
        valueBoundary p z b none

def DipoleShortening : Prop :=
  ∀ (n : ℕ) (c : Fin n → Fin 100 → Fin n) (A : Finset (Fin n))
    (L : Type) (_ : Group L) (y : Fin n → L) (W : List (Fin n × Bool))
    (N d E : ℕ) (r : Fin N → Fin n) (s : Fin N → Bool)
    (h : Option (Fin N) → ℕ) (q : Fin d → Option (Fin N))
    (p : Option (Fin N) → List (Fin d)) (l : Fin d → Fin n × Bool)
    (g : Fin d → List (Fin n × Bool)) (ρ α φ : Equiv.Perm (Fin d)),
    (∀ v, Function.Injective (c (r v))) → portRealize c A W r s h q p l g ρ →
    pairingFin l α → sphericalFin N d E ρ α φ → faceEquationsFin y g φ →
    connectedFin ρ α → ∀ (i : Fin d) (v w : Fin N),
    q i = some v → q (α i) = some w → v ≠ w → r v = r w →
    ∃ T : List (L × (Fin n × Bool)), T.length < N ∧
      (T.map (fun e => e.1 * wordEval y (signedRow c e.2.1 e.2.2) * e.1⁻¹)).prod =
        wordEval y W

def Reduction : Prop :=
  ∀ (n : ℕ) (c : Fin n → Fin 100 → Fin n) (A : Finset (Fin n))
    (G L : Type) (_ : Group G) (_ : Group L) (x : Fin n → G) (y : Fin n → L)
    (W : List (Fin n × Bool)) (N d E : ℕ) (r : Fin N → Fin n) (s : Fin N → Bool)
    (h : Option (Fin N) → ℕ) (q : Fin d → Option (Fin N))
    (p : Option (Fin N) → List (Fin d)) (l : Fin d → Fin n × Bool)
    (g : Fin d → List (Fin n × Bool)) (ρ α φ : Equiv.Perm (Fin d)),
    rowInjective c A → rowOverlap c A → cyclicReduced x A W → coefficientLift A x y →
    minimumRows c y W N → portRealize c A W r s h q p l g ρ → pairingFin l α →
    sphericalFin N d E ρ α φ → faceEquationsFin x g φ →
    connectedFin ρ α ∧ innerSimpleFin q α ∧ (∀ i, φ i ≠ i) ∧ N + faceCount φ = E + 1

end Submission.Obl.RankDiagramReduction.Encoding
