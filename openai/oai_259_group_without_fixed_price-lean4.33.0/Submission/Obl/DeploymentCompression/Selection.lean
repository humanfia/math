import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.Data.Set.Finite.Lemmas
import ChallengeDeps
import Submission.Lib.GraphingTools
import Submission.Lib.DeploymentCore

set_option autoImplicit false

namespace Submission.Obl.DeploymentCompression

open MeasureTheory Set
open Submission.Lib.GraphingTools

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}

/-- Saturation, with the point being tested in the first argument. -/
def sat (U : Setoid Z) (B : Set Z) : Set Z := {x | ∃ y ∈ B, U.r x y}

theorem subset_sat (U : Setoid Z) (B : Set Z) : B ⊆ sat U B :=
  fun x hx => ⟨x, hx, U.refl x⟩

theorem sat_congr (U : Setoid Z) (B : Set Z) {x y : Z} (hxy : U.r x y) :
    x ∈ sat U B ↔ y ∈ sat U B := by
  constructor
  · rintro ⟨z, hz, hxz⟩
    exact ⟨z, hz, U.trans (U.symm hxy) hxz⟩
  · rintro ⟨z, hz, hyz⟩
    exact ⟨z, hz, U.trans hxy hyz⟩

theorem measurableSet_sat (A : FixedPrice.Graphing ν) (U : Setoid Z)
    (hA : ∀ x y, FixedPrice.Graphing.Step A x y ↔ U.r x y)
    {B : Set Z} (hB : MeasurableSet B) : MeasurableSet (sat U B) := by
  have he : sat U B = {y | ∃ x ∈ B, U.r x y} := by
    ext x
    exact ⟨fun ⟨y, hy, hxy⟩ => ⟨y, hy, U.symm hxy⟩,
      fun ⟨y, hy, hyx⟩ => ⟨y, hy, U.symm hyx⟩⟩
  rw [he]
  exact GraphingOps.measurableSet_saturation_of_enumerated A U.r hA hB

/-- A Borel set containing at most one point in each class. -/
def IsPartialTransversal (U : Setoid Z) (B : Set Z) : Prop :=
  ∀ ⦃x⦄, x ∈ B → ∀ ⦃y⦄, y ∈ B → U.r x y → x = y

section Least

variable [StandardBorelSpace Z]

/-- Choose the least point of the indicated portion of each finite class. -/
def leastSet (U : Setoid Z) (B : Set Z) : Set Z :=
  {x | x ∈ B ∧ ∀ y, U.r x y → y ∈ B → embeddingReal Z x ≤ embeddingReal Z y}

theorem measurableSet_leastSet (A : FixedPrice.Graphing ν) (U : Setoid Z)
    (hA : ∀ x y, FixedPrice.Graphing.Step A x y ↔ U.r x y)
    {B : Set Z} (hB : MeasurableSet B) : MeasurableSet (leastSet U B) := by
  have he : leastSet U B = B ∩ ⋂ j : ℕ,
      {x | x ∈ (A j).dom → (A j).toFun x ∈ B →
        embeddingReal Z x ≤ embeddingReal Z ((A j).toFun x)} := by
    ext x
    simp only [leastSet, mem_setOf_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx, fun j hj hB' => h _ ((hA _ _).mp ⟨j, hj, rfl⟩) hB'⟩
    · rintro ⟨hx, h⟩
      refine ⟨hx, fun y hxy hy => ?_⟩
      obtain ⟨j, hj, rfl⟩ := (hA _ _).mpr hxy
      exact h j hj hy
  rw [he]
  refine hB.inter (MeasurableSet.iInter fun j => ?_)
  exact MeasurableSet.imp (A j).measurableSet_dom
    (MeasurableSet.imp ((Partial.measurable (A j)) hB)
      (measurableSet_le (measurable_embeddingReal Z)
        ((measurable_embeddingReal Z).comp (Partial.measurable (A j)))))

theorem leastSet_subset (U : Setoid Z) (B : Set Z) : leastSet U B ⊆ B :=
  fun _ h => h.1

theorem leastSet_partialTransversal (U : Setoid Z) (B : Set Z) :
    IsPartialTransversal U (leastSet U B) := by
  intro x hx y hy hxy
  apply (measurableEmbedding_embeddingReal Z).injective
  exact le_antisymm (hx.2 y hxy hy.1) (hy.2 x (U.symm hxy) hx.1)

theorem exists_leastSet (U : Setoid Z) (B : Set Z) (x : Z)
    (hfin : {y | U.r x y ∧ y ∈ B}.Finite)
    (hne : ∃ y ∈ B, U.r x y) : ∃ y ∈ leastSet U B, U.r x y := by
  obtain ⟨y, hy, hmin⟩ := Set.exists_min_image {y | U.r x y ∧ y ∈ B}
    (embeddingReal Z) hfin (by obtain ⟨y, hy, hxy⟩ := hne; exact ⟨y, hxy, hy⟩)
  refine ⟨y, ⟨hy.2, ?_⟩, hy.1⟩
  intro z hyz hz
  exact hmin z ⟨U.trans hy.1 hyz, hz⟩

theorem sat_leastSet (U : Setoid Z) (B : Set Z)
    (hfin : ∀ x ∈ sat U B, {y | U.r x y ∧ y ∈ B}.Finite) :
    sat U (leastSet U B) = sat U B := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact ⟨y, hy.1, hxy⟩
  · intro hx
    exact exists_leastSet U B x (hfin x hx) hx

end Least

/-- A countable measurable choice between total measurable functions. -/
noncomputable def firstChoice (f : ℕ → Z → Z) (p : ℕ → Z → Prop)
    (hp : ∀ x, ∃ n, p n x) : Z → Z := by
  classical
  exact fun x => f (Nat.find (hp x)) x

theorem measurable_firstChoice {f : ℕ → Z → Z} {p : ℕ → Z → Prop}
    (hp : ∀ x, ∃ n, p n x) (hf : ∀ n, Measurable (f n))
    (hpm : ∀ n, MeasurableSet {x | p n x}) : Measurable (firstChoice f p hp) := by
  classical
  exact Measurable.find hf hpm hp

end Submission.Obl.DeploymentCompression
