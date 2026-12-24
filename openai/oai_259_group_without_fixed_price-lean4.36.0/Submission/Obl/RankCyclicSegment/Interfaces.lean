import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.List.Rotate
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Submission.Obl.RankCyclicSegment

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

noncomputable def cornerCost {D : Type} [DecidableEq D] {N : ℕ} (src : D → Option (Fin N)) (φ : Equiv.Perm D) (i : D) : ℝ :=
  if src i = none then 0 else if φ (φ i) = i then 0 else if src (φ.symm i) = none then (if src (φ i) = none then 1 else 1 / 2) else if src (φ i) = none then 1 / 2 else 1 / 3

noncomputable def curvatureFin {N d : ℕ} (src : Fin d → Option (Fin N)) (φ : Equiv.Perm (Fin d)) : Prop :=
  (2 : ℝ) ≤ Finset.univ.sum (fun v : Fin N => 2 - Finset.univ.sum (fun i : Fin d => if src i = some v then cornerCost src φ i else 0))

noncomputable def fullMatchFin {n N d : ℕ} {G : Type} [Group G] (x : Fin n → G) (src : Fin d → Option (Fin N)) (ports : Option (Fin N) → List (Fin d)) (letter : Fin d → Fin n × Bool) (gap : Fin d → List (Fin n × Bool)) (ρ : Equiv.Perm (Fin d)) (v : Fin N) (a b : Fin d) : Prop :=
  src a = none ∧ src b = some v ∧ (ports none).length = (ports (some v)).length ∧ ∀ j : ℕ, j < (ports none).length → letter ((ρ ^ j) a) = ((letter ((ρ⁻¹ ^ j) b)).1, !(letter ((ρ⁻¹ ^ j) b)).2) ∧ wordEval x (gap ((ρ ^ j) a)) = (wordEval x (gap ((ρ⁻¹ ^ (j + 1)) b)))⁻¹

noncomputable def longMatchFin {n N d : ℕ} {G : Type} [Group G] (x : Fin n → G) (src : Fin d → Option (Fin N)) (ports : Option (Fin N) → List (Fin d)) (letter : Fin d → Fin n × Bool) (gap : Fin d → List (Fin n × Bool)) (ρ : Equiv.Perm (Fin d)) (v : Fin N) (a b : Fin d) (k : ℕ) : Prop :=
  src a = none ∧ src b = some v ∧ 0 < k ∧ k ≤ (ports none).length ∧ k ≤ (ports (some v)).length ∧ (ports (some v)).length ≤ k + 3 ∧ (∀ j : ℕ, j < k → letter ((ρ ^ j) a) = ((letter ((ρ⁻¹ ^ j) b)).1, !(letter ((ρ⁻¹ ^ j) b)).2)) ∧ ∀ j : ℕ, j + 1 < k → wordEval x (gap ((ρ ^ j) a)) = (wordEval x (gap ((ρ⁻¹ ^ (j + 1)) b)))⁻¹

noncomputable def matchAlternativeFin {n N d : ℕ} {G : Type} [Group G] (x : Fin n → G) (src : Fin d → Option (Fin N)) (ports : Option (Fin N) → List (Fin d)) (letter : Fin d → Fin n × Bool) (gap : Fin d → List (Fin n × Bool)) (ρ : Equiv.Perm (Fin d)) : Prop :=
  (∃ (v : Fin N) (a b : Fin d), fullMatchFin x src ports letter gap ρ v a b) ∨ ∃ (v w : Fin N) (a b a₂ b₂ : Fin d) (k l : ℕ), v ≠ w ∧ longMatchFin x src ports letter gap ρ v a b k ∧ longMatchFin x src ports letter gap ρ w a₂ b₂ l ∧ ∀ i j : ℕ, i < k → j < l → (ρ ^ i) a ≠ (ρ ^ j) a₂

noncomputable def shortSegment {n : ℕ} {G : Type} [Group G] (x : Fin n → G) (A : Finset (Fin n)) (P : List (Fin n × Bool)) : Prop :=
  ∃ pre Q post z : List (Fin n × Bool), P = pre ++ Q ++ post ∧ 88 ≤ (Q.filter (fun u => decide (u.1 ∉ A))).length ∧ ((Q.filter (fun u => decide (u.1 ∉ A))).map (fun u => u.1)).Nodup ∧ (∀ u, Q.head? = some u → u.1 ∉ A) ∧ (∀ u, Q.getLast? = some u → u.1 ∉ A) ∧ 1 ≤ z.length ∧ z.length ≤ 12 ∧ wordEval x z = wordEval x Q

noncomputable def fillingWitness {n : ℕ} (c : Fin n → Fin 100 → Fin n) (A : Finset (Fin n)) (x : Fin n → PresentedGroup (Set.range (fun v : Fin n => (List.ofFn (fun i : Fin 100 => FreeGroup.of (c v i))).prod))) (W : List (Fin n × Bool)) : Prop :=
  ∃ (L : Type) (_ : Group L) (y : Fin n → L), coefficientLift A x y ∧ ∃ (N d E : ℕ) (r : Fin N → Fin n) (s : Fin N → Bool) (shift : Option (Fin N) → ℕ) (src : Fin d → Option (Fin N)) (ports : Option (Fin N) → List (Fin d)) (letter : Fin d → Fin n × Bool) (gap : Fin d → List (Fin n × Bool)) (ρ α φ : Equiv.Perm (Fin d)), minimumRows c y W N ∧ portRealize c A W r s shift src ports letter gap ρ ∧ pairingFin letter α ∧ sphericalFin N d E ρ α φ ∧ faceEquationsFin x gap φ

def Filling : Prop :=
  ∀ (n : ℕ) (c : Fin n → Fin 100 → Fin n) (A : Finset (Fin n)) (x : Fin n → PresentedGroup (Set.range (fun v : Fin n => (List.ofFn (fun i : Fin 100 => FreeGroup.of (c v i))).prod))), x = PresentedGroup.of → ∀ W : List (Fin n × Bool), wordEval x W = 1 → 0 < (W.filter (fun u => decide (u.1 ∉ A))).length → fillingWitness c A x W

def Reduction : Prop :=
  ∀ (n : ℕ) (c : Fin n → Fin 100 → Fin n) (A : Finset (Fin n)) (G L : Type) (_ : Group G) (_ : Group L) (x : Fin n → G) (y : Fin n → L) (W : List (Fin n × Bool)) (N d E : ℕ) (r : Fin N → Fin n) (s : Fin N → Bool) (shift : Option (Fin N) → ℕ) (src : Fin d → Option (Fin N)) (ports : Option (Fin N) → List (Fin d)) (letter : Fin d → Fin n × Bool) (gap : Fin d → List (Fin n × Bool)) (ρ α φ : Equiv.Perm (Fin d)), rowInjective c A → rowOverlap c A → cyclicReduced x A W → coefficientLift A x y → minimumRows c y W N → portRealize c A W r s shift src ports letter gap ρ → pairingFin letter α → sphericalFin N d E ρ α φ → faceEquationsFin x gap φ → connectedFin ρ α ∧ innerSimpleFin src α ∧ (∀ i, φ i ≠ i) ∧ N + faceCount φ = E + 1

def FaceCount : Prop :=
  ∀ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (N : ℕ) (src : D → Option (Fin N)) (φ : Equiv.Perm D) (E : ℕ), Fintype.card D = 2 * E → N + faceCount φ = E + 1 → (∀ i, φ i ≠ i) → (2 : ℝ) ≤ Finset.univ.sum (fun v : Fin N => 2 - Finset.univ.sum (fun i : D => if src i = some v then cornerCost src φ i else 0))

def BigonMatching : Prop :=
  ∀ (n : ℕ) (G : Type) (_ : Group G) (x : Fin n → G) (A : Finset (Fin n)) (N d : ℕ) (src : Fin d → Option (Fin N)) (ports : Option (Fin N) → List (Fin d)) (letter : Fin d → Fin n × Bool) (gap : Fin d → List (Fin n × Bool)) (ρ α φ : Equiv.Perm (Fin d)), portSystem src ports ρ → properGaps A letter gap → pairingFin letter α → φ = α * ρ → faceEquationsFin x gap φ → connectedFin ρ α → innerSimpleFin src α → (∀ i, φ i ≠ i) → (∀ v : Fin N, 7 ≤ (ports (some v)).length) → curvatureFin src φ → matchAlternativeFin x src ports letter gap ρ

def CutExtraction : Prop :=
  ∀ (n : ℕ) (c : Fin n → Fin 100 → Fin n) (A : Finset (Fin n)) (G : Type) (_ : Group G) (x : Fin n → G) (P tail : List (Fin n × Bool)) (N d : ℕ) (r : Fin N → Fin n) (s : Fin N → Bool) (shift : Option (Fin N) → ℕ) (src : Fin d → Option (Fin N)) (ports : Option (Fin N) → List (Fin d)) (letter : Fin d → Fin n × Bool) (gap : Fin d → List (Fin n × Bool)) (ρ : Equiv.Perm (Fin d)), (∀ t, wordEval x (positiveRowWord c t) = 1) → rowLarge c A → portRealize c A (P ++ tail) r s shift src ports letter gap ρ → matchAlternativeFin x src ports letter gap ρ → (tail.filter (fun u => decide (u.1 ∉ A))).length ≤ 1 → shortSegment x A P

end Submission.Obl.RankCyclicSegment
