import Mathlib
import Submission.Lib.IsolatedRampIndex

/-! Finite circle-invariant Morse families with capped comparison paths. -/

noncomputable section

namespace Submission.Lib.FiniteMorseApproximation

open Set MeasureTheory
open scoped ContDiff
open Submission.Lib.IsolatedRampIndex.FiniteIsolation

abbrev State (b c : ℕ) := (Fin b → ℝ) × (Fin c → ℂ)

def rotate {b c : ℕ} (z : ℂ) (x : State b c) : State b c := (x.1, z • x.2)

def phase {b c : ℕ} (x : State b c) : State b c := (0, Complex.I • x.2)

def critical {b c : ℕ} (f : State b c → ℝ) (x : State b c) : Prop :=
  fderiv ℝ f x = 0

/-- Nondegeneracy transverse to the circle orbit, including the fixed case. -/
def regularOrbit {b c : ℕ} (f : State b c → ℝ) (x : State b c) : Prop :=
  ∀ v, fderiv ℝ (fderiv ℝ f) x v = 0 ↔ v ∈ Submodule.span ℝ {phase x}

/-- The ordinary negative index. A phase direction in the radical contributes zero. -/
def index {b c : ℕ} (f : State b c → ℝ) (x : State b c) : ℕ :=
  sSup {n | ∃ W : Submodule ℝ (State b c), Module.finrank ℝ W = n ∧
    ∀ v ∈ W, v ≠ 0 → fderiv ℝ (fderiv ℝ f) x v v < 0}

def shift (e : ℤ) : ℤ := if e = 1 then 0 else -1

def grading (e i : ℤ) : ℤ := shift e - e * (2*i)

abbrev Parameter := unitInterval × unitInterval

/-- The first interval varies the penalty. The second connects the unit reference
at zero to the sampled fibers. All paths act on the same ordinary representation. -/
structure Family (Q : Type*) where
  realDim : ℕ
  complexDim : ℕ
  referenceIndex : ℕ
  sample : Q → unitInterval
  base : unitInterval → State realDim complexDim → ℝ
  height : State realDim complexDim → ℝ
  block : Set (State realDim complexDim)
  flow : Parameter → Flow ℝ (State realDim complexDim)
  ramps : RampFamily flow 1
  good : Set unitInterval

namespace Family

variable {Q : Type*} (P : Family Q)

abbrev Space := State P.realDim P.complexDim

def penalty (L : ℝ) (s : unitInterval) (x : P.Space) : ℝ :=
  Real.exp (L*((s:ℝ)-1)) * P.height x

def action (L : ℝ) (p : Parameter) (x : P.Space) : ℝ :=
  P.base p.2 x + P.penalty L p.1 x

/-- The cost of any surviving single leg, after attaching arbitrary long collars. -/
def LegBound (L T : ℝ) (p q : Parameter) (C : ℝ) : Prop :=
  ∀ t u : ℝ, t ≤ -T → 1+T ≤ u → ∀ x : P.Space,
    (∀ v ∈ Icc t u, (P.ramps.ramp p q).evolve () t v x ∈ P.block) →
    P.action L q ((P.ramps.ramp p q).evolve () t u x) ≤ P.action L p x + C

/-- Uniformity of the collar time is only within the current finite family.
The cost bound also covers slides of a middle parameter between nearby penalty fibers. -/
structure Isolated (L C : ℝ) : Prop where
  compact : IsCompact P.block
  invariant : ∀ z : ℂ, ‖z‖ = 1 → ∀ x ∈ P.block, rotate z x ∈ P.block
  base_cont : Continuous (Function.uncurry P.base)
  base_smooth : ∀ p, ContDiff ℝ ∞ (P.base p)
  base_invariant : ∀ p (z : ℂ), ‖z‖ = 1 → ∀ x, P.base p (rotate z x) = P.base p x
  height_nonneg : ∀ x, 0 ≤ P.height x
  height_smooth : ContDiff ℝ ∞ P.height
  height_invariant : ∀ z : ℂ, ‖z‖ = 1 → ∀ x, P.height (rotate z x) = P.height x
  equivariant : ∀ p q t u (z : ℂ), ‖z‖ = 1 → ∀ x,
    (P.ramps.ramp p q).evolve () t u (rotate z x) =
      rotate z ((P.ramps.ramp p q).evolve () t u x)
  resting : ∀ p x, x ∈ P.block → critical (P.action L p) x → ∀ t, P.flow p t x = x
  descent : ∀ p x t, 0 < t → (∀ u ∈ Icc 0 t, P.flow p u x ∈ P.block) →
    P.action L p (P.flow p t x) ≤ P.action L p x ∧
    (P.action L p (P.flow p t x) = P.action L p x → critical (P.action L p) x)
  collars : ∃ T ≥ (0:ℝ), P.ramps.Window P.block T ∧ ∃ κ > (0:ℝ),
    ∀ p q : Parameter, |(p.1:ℝ) - (q.1:ℝ)| < κ →
      P.LegBound L T p q C ∧ (p.2 = q.2 → q.1 ≤ p.1 → P.LegBound L T p q 0)

def LowCritical (L V : ℝ) (p : Parameter) (x : P.Space) : Prop :=
  x ∈ P.block ∧ critical (P.action L p) x ∧ P.action L p x ≤ V

/-- Only the critical orbits below the requested reserve are classified. -/
structure IndexTests (L V H : ℝ) (e i : ℤ) : Prop where
  full_measure : ∀ᵐ t : ℝ, ∀ ht : t ∈ Icc (0:ℝ) 1, (⟨t,ht⟩ : unitInterval) ∈ P.good
  reference : ∀ t ∈ P.good,
    let p : Parameter := (t,0)
    ∃ x : P.Space, P.LowCritical L V p x ∧ x.2 = 0 ∧ |P.action L p x| ≤ H ∧
      (∀ y, P.LowCritical L V p y → y.2 = 0 → y = x) ∧
      ((P.referenceIndex:ℤ) - index (P.action L p) x) % 2 = 0 ∧
      |(P.referenceIndex:ℤ) - index (P.action L p) x| + 1 < e * grading e i
  unit_free : ∀ t ∈ P.good, ∀ x, P.LowCritical L V (t,0) x → x.2 ≠ 0 →
    |(P.referenceIndex:ℤ) - 1 - index (P.action L (t,0)) x| + 1 < e * grading e i
  sample_fixed : ∀ t ∈ P.good, ∀ q x, P.LowCritical L V (t,P.sample q) x → x.2 = 0 →
    e * grading e i < e * ((P.referenceIndex:ℤ) - index (P.action L (t,P.sample q)) x)
  regular : ∀ t ∈ P.good, ∀ p : unitInterval, p = 0 ∨ p ∈ range P.sample →
    ∀ x, P.LowCritical L V (t,p) x → regularOrbit (P.action L (t,p)) x

def FreePoint (L : ℝ) (d : ℤ) (t : unitInterval) (q : Q) (x : P.Space) : Prop :=
  x ∈ P.block ∧ x.2 ≠ 0 ∧ critical (P.action L (t,P.sample q)) x ∧
    (P.referenceIndex:ℤ) - 1 - index (P.action L (t,P.sample q)) x = d

/-- One initial state of the specified ramp satisfies all three tests for all times. -/
def Crosses (L : ℝ) (t : unitInterval) (p q : Q) (u v : ℝ) (x : P.Space) : Prop :=
  let a : Parameter := (t,P.sample p)
  let b : Parameter := (t,P.sample q)
  let path := fun s => (P.ramps.ramp a b).evolve () 0 s x
  (∀ s, path s ∈ P.block) ∧ (∀ s ≤ 0, P.action L a (path s) ≤ u) ∧
    ∀ s ≥ 1, v ≤ P.action L b (path s)

/-- Critical points, their small confining terms and the pairwise orbit crossings. -/
def Selected (L H C : ℝ) (d : ℤ) (τ : ℝ) : Prop :=
  ∃ t ∈ P.good, ∃ x : Q → P.Space,
    let v := fun q => P.action L (t,P.sample q) (x q)
    (∀ q, P.FreePoint L d t q (x q) ∧ |v q| ≤ H+C+1 ∧ P.penalty L t (x q) ≤ τ) ∧
    ∀ p q, ∃ y, P.Crosses L t p q (v p) (v q-τ) y

/-- Measurements required on the individual finite orbits. This can be checked
before constructing a reference cycle or choosing any minimax levels. -/
structure Measured (L H C : ℝ) (d : ℤ) (τ : ℝ) (S : Q → Set ℝ)
    (G : Q → Q → Set ℝ) : Prop where
  endpoint : ∀ t ∈ P.good, ∀ q x, P.FreePoint L d t q x →
    |P.action L (t,P.sample q) x| ≤ H+C+1 →
    ∃ a ∈ S q, |P.base (P.sample q) x - a| ≤ τ
  cylinder : ∀ t ∈ P.good, ∀ p q u v y, |u| ≤ H+C+2 → |v| ≤ H+C+2 →
    P.Crosses L t p q u v y → ∃ b ∈ G p q, v ≤ u+b+τ

end Family
end Submission.Lib.FiniteMorseApproximation
