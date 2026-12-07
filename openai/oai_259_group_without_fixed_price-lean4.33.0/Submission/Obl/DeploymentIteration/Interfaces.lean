/-
Adapted from: here:o002
Alternating compression developed in o002 by x0012.
The readable interface definitions originate with x0023, commit 4155461.
-/

import ChallengeDeps
import Mathlib.Data.Setoid.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Real.ENatENNReal
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

set_option autoImplicit false

namespace Submission.Obl.DeploymentIteration

open MeasureTheory

variable {Z : Type} [MeasurableSpace Z]

def Borel (U : Setoid Z) : Prop := MeasurableSet {p : Z × Z | (U).r p.1 p.2}

noncomputable def InvSize (U : Setoid Z) : Z → ENNReal := (fun z : Z => (ENat.toENNReal (Set.encard {w : Z | (U).r z w}))⁻¹)

noncomputable def IntegralSize (ν : Measure Z) (U : Setoid Z) : ENNReal := (MeasureTheory.lintegral ν (fun z : Z => (ENat.toENNReal (Set.encard {w : Z | (U).r z w}))⁻¹))

def Direct (ν : Measure Z) (R : Setoid Z) (ψ : FixedPrice.Graphing ν) : Prop := (∀ z w : Z, R.r z w ↔ FixedPrice.Graphing.Step ψ z w)

def Edges (ν : Measure Z) (E : FixedPrice.Graphing ν) (R : Setoid Z) : Prop := (∀ (i : ℕ) (z : Z), z ∈ (E i).dom → (R).r z ((E i).toFun z))

def Generated (ν : Measure Z) (E : FixedPrice.Graphing ν) : Setoid Z := (Relation.EqvGen.setoid (FixedPrice.Graphing.Step E))

def Compressor (ν : Measure Z) (R : Setoid Z) : Prop := ∀ (S T Q : Setoid Z) (E : FixedPrice.Graphing ν) (e : ENNReal), S ≤ T → T ≤ Q → Q ≤ R → MeasurableSet {p : Z × Z | (S).r p.1 p.2} → MeasurableSet {p : Z × Z | (T).r p.1 p.2} → MeasurableSet {p : Z × Z | (Q).r p.1 p.2} → (∀ (i : ℕ) (z : Z), z ∈ (E i).dom → (Q).r z ((E i).toFun z)) → Q = S ⊔ (Relation.EqvGen.setoid (FixedPrice.Graphing.Step E)) → FixedPrice.Graphing.cost E ≠ ⊤ → 0 < e → ∃ F : FixedPrice.Graphing ν, (∀ (i : ℕ) (z : Z), z ∈ (F i).dom → (Q).r z ((F i).toFun z)) ∧ Q = T ⊔ (Relation.EqvGen.setoid (FixedPrice.Graphing.Step F)) ∧ FixedPrice.Graphing.cost F + (MeasureTheory.lintegral ν (fun z : Z => (ENat.toENNReal (Set.encard {w : Z | (S).r z w}))⁻¹)) ≤ FixedPrice.Graphing.cost E + (MeasureTheory.lintegral ν (fun z : Z => (ENat.toENNReal (Set.encard {w : Z | (T).r z w}))⁻¹)) + e

def Stages (ν : Measure Z) (R RL RB RH : Setoid Z) (EA0 EB0 : FixedPrice.Graphing ν) (e : ENNReal) (S QA QB : ℕ → Setoid Z) (EA EB : ℕ → FixedPrice.Graphing ν) : Prop := S 0 = ⊥ ∧ Monotone S ∧ Monotone QA ∧ Monotone QB ∧ (∀ n : ℕ, MeasurableSet {p : Z × Z | (S n).r p.1 p.2} ∧ MeasurableSet {p : Z × Z | (QA n).r p.1 p.2} ∧ MeasurableSet {p : Z × Z | (QB n).r p.1 p.2}) ∧ (∀ n : ℕ, S n ≤ RH ∧ S n ≤ QA n ∧ S n ≤ QB n ∧ QA n ≤ RL ∧ QB n ≤ RB) ∧ (∀ n : ℕ, QA n = S n ⊔ (Relation.EqvGen.setoid (FixedPrice.Graphing.Step (EA n))) ∧ QB n = S n ⊔ (Relation.EqvGen.setoid (FixedPrice.Graphing.Step (EB n))) ∧ QA n ⊔ QB n = R) ∧ (∀ k : ℕ, QA (2*k) ⊓ RH ≤ S (2*k+1) ∧ QB (2*k+1) ⊓ RH ≤ S (2*k+2)) ∧ (∀ n : ℕ, FixedPrice.Graphing.cost (EA n) + FixedPrice.Graphing.cost (EB n) + ν Set.univ ≤ FixedPrice.Graphing.cost EA0 + FixedPrice.Graphing.cost EB0 + (MeasureTheory.lintegral ν (fun z : Z => (ENat.toENNReal (Set.encard {w : Z | (S n).r z w}))⁻¹)) + e)

end Submission.Obl.DeploymentIteration
