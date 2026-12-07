import Submission.Lib.FiniteMorseApproximation.Family
import Submission.Lib.ModTwoRectangleHomology.RelativeBox

/-! Local critical groups and finite filtrations for the circle action on a
real trivial representation plus a complex scalar representation. -/

noncomputable section

namespace Submission.Lib.FiniteBorelFiltration

open Set FiniteMorseApproximation
open IsolatedRampIndex.FiniteIsolation IsolatedRampIndex.ExitQuotient
open ModTwoRectangleHomology.BoxShell ModTwoRectangleHomology.ReducedChains
attribute [local instance] chainGroup chainModule

abbrev Sphere (N : ℕ) := ↥(Metric.sphere (0 : Fin N → ℂ) 1)

/-- The finite Borel quotient specified by its projection and fibers. -/
structure Presentation (b c N : ℕ) (Y : Type*) [TopologicalSpace Y] where
  project : State b c × Sphere N → Y
  quotient : IsOpenQuotientMap project
  fiber : ∀ u v, project u = project v ↔
    ∃ z : ℂ, ‖z‖ = 1 ∧ rotate z v.1 = u.1 ∧ z • v.2.val = u.2.val

variable {b c N : ℕ} {Y : Type*} [TopologicalSpace Y]

def Presentation.liftSet (B : Presentation b c N Y) (K : Set (State b c)) : Set Y :=
  B.project '' (K ×ˢ univ)

def orbit (x : State b c) : Set (State b c) := {y | ∃ z : ℂ, ‖z‖ = 1 ∧ rotate z x = y}

def Exact {X : Type*} [TopologicalSpace X] (U A : Set X) (n : ℕ) : Prop :=
  pairCycles U A n ≤ pairBounds U A n

/-- Over the two-element field any two nonzero classes agree if the dimension
is at most one. Both the cycles and the possible fillings carry the upper bound. -/
def RankAtMostOne {X : Type*} [TopologicalSpace X] (U A : Set X) (n : ℕ) : Prop :=
  ∀ ⦃z w⦄, z ∈ pairCycles U A n → w ∈ pairCycles U A n →
    z ∉ pairBounds U A n → w ∉ pairBounds U A n → z-w ∈ pairBounds U A n

variable (B : Presentation b c N Y) (f : State b c → ℝ)

def Presentation.criticalSublevel (x : State b c) : Set Y := B.liftSet {y | f y ≤ f x}

def Presentation.punctured (x : State b c) : Set Y :=
  B.criticalSublevel f x \ B.liftSet (orbit x)

def Presentation.localExact (x : State b c) (n : ℕ) : Prop :=
  Exact (B.criticalSublevel f x) (B.punctured f x) n

def Presentation.localRankAtMostOne (x : State b c) (n : ℕ) : Prop :=
  RankAtMostOne (B.criticalSublevel f x) (B.punctured f x) n

/-- Absence of a lower level means the exit alone. -/
def stoppedSublevel (ψ : Flow ℝ Y) (K : Set Y) (T : ℝ) (a : Y → ℝ)
    (level : Option ℝ) : Set (PointedIndex ψ K T) :=
  match level with
  | none => {point _}
  | some r => {z | z ∉ ({point _} : Set _) → action ψ K T a z ≤ r}

def inBand (lo : Option ℝ) (v r : ℝ) : Prop := (∀ u, lo = some u → u < r) ∧ r ≤ v

/-- Stages between the two stated closed sublevels. Unmarked steps have zero
positive-degree homology. A mark represents precisely one physical critical
orbit, whose actual local pair gives the group's vanishing and rank tests. -/
structure Filtration (K : Set (State b c)) (ψ : Flow ℝ Y) (T : ℝ)
    (a : Y → ℝ) (lo : Option ℝ) (v : ℝ) where
  length : ℕ
  stage : ℕ → Set (PointedIndex ψ (B.liftSet K) T)
  mono : Monotone stage
  first : stage 0 = stoppedSublevel ψ (B.liftSet K) T a lo
  last : stage length = stoppedSublevel ψ (B.liftSet K) T a (some v)
  mark : ℕ → Option (State b c)
  eligible : ∀ j < length, ∀ x, mark j = some x → x ∈ K ∧ critical f x ∧ inBand lo v (f x)
  covers : ∀ x ∈ K, critical f x → inBand lo v (f x) →
    ∃! j : Fin length, ∃ y, mark j.val = some y ∧ y ∈ orbit x
  exact_step : ∀ j < length, ∀ n, 0 < n → (Exact (stage (j+1)) (stage j) n ↔
    ∀ x, mark j = some x → B.localExact f x n)
  rank_step : ∀ j < length, ∀ n, 0 < n →
    (∀ x, mark j = some x → B.localRankAtMostOne f x n) →
      RankAtMostOne (stage (j+1)) (stage j) n

end Submission.Lib.FiniteBorelFiltration
