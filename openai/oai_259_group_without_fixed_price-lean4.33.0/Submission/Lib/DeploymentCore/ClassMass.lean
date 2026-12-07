/-
Adapted from: here:o002
Deployment helpers written in this workspace for obligation o002.
-/

import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Topology.Instances.ENNReal.ENatENNReal
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

set_option autoImplicit false

namespace Submission.Lib.DeploymentCore

open MeasureTheory Filter
open scoped ENNReal Topology

/-- Reciprocal class size, with infinite classes contributing zero. -/
noncomputable def classMass {Z : Type*} (R : Z → Z → Prop) (z : Z) : ℝ≥0∞ :=
  (({w | R z w}.encard : ℝ≥0∞))⁻¹

/-- The integral of reciprocal class size, using the original measure. -/
noncomputable def kappa {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (R : Z → Z → Prop) : ℝ≥0∞ := ∫⁻ z, classMass R z ∂μ

/-- The first defined occurrence of each enumerated value. -/
def firstIndexSet {Y Z : Type*} (D : ℕ → Set Y) (f : ℕ → Y → Z) (y : Y) : Set ℕ :=
  {j | y ∈ D j ∧ ∀ i < j, y ∈ D i → f i y ≠ f j y}

/-- Choosing first occurrences makes an enumeration injective. -/
theorem firstIndexSet_injOn {Y Z : Type*} (D : ℕ → Set Y) (f : ℕ → Y → Z) (y : Y) :
    Set.InjOn (fun j => f j y) (firstIndexSet D f y) := by
  intro i hi j hj he
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hj.2 i hlt hi.1 he
  · exact hi.2 j hlt hj.1 he.symm

/-- The first occurrences have the same image as the entire partial enumeration. -/
theorem firstIndexSet_image {Y Z : Type*} (D : ℕ → Set Y) (f : ℕ → Y → Z) (y : Y) :
    (fun j => f j y) '' firstIndexSet D f y = {z | ∃ j, y ∈ D j ∧ f j y = z} := by
  classical
  ext z
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj.1, rfl⟩
  · intro hz
    let p : ℕ → Prop := fun j => y ∈ D j ∧ f j y = z
    have hp : ∃ j, p j := hz
    refine ⟨Nat.find hp, ⟨(Nat.find_spec hp).1, ?_⟩, (Nat.find_spec hp).2⟩
    intro i hi hD he
    exact Nat.find_min hp hi ⟨hD, he.trans (Nat.find_spec hp).2⟩

/-- First-occurrence indices depend measurably on the input. -/
theorem measurable_firstIndexSet {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableEq Z] {D : ℕ → Set Y} {f : ℕ → Y → Z}
    (hD : ∀ j, MeasurableSet (D j)) (hf : ∀ j, Measurable (f j)) :
    Measurable (firstIndexSet D f) := by
  apply measurable_set_iff.mpr
  intro j
  exact (hD j).mem.and (Measurable.forall (fun i =>
    measurable_const.imp ((hD i).mem.imp ((hf i).eq (hf j)).not)))

/-- The cardinality of a relation with a countable measurable partial enumeration is
measurable. Counting first occurrences reduces this to cardinality of subsets of ℕ. -/
theorem measurable_encard_of_enumeration {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableEq Z] {D : ℕ → Set Y} {f : ℕ → Y → Z} {R : Y → Z → Prop}
    (hD : ∀ j, MeasurableSet (D j)) (hf : ∀ j, Measurable (f j))
    (hEnum : ∀ y z, R y z ↔ ∃ j, y ∈ D j ∧ f j y = z) :
    Measurable (fun y => {z | R y z}.encard) := by
  have heq : (fun y => {z | R y z}.encard) = fun y => (firstIndexSet D f y).encard := by
    funext y
    have himg : (fun j => f j y) '' firstIndexSet D f y = {z | R y z} := by
      ext z
      rw [firstIndexSet_image]
      exact (hEnum y z).symm
    rw [← himg, (firstIndexSet_injOn D f y).encard_image]
  rw [heq]
  exact measurable_encard.comp (measurable_firstIndexSet hD hf)

/-- In particular reciprocal class sizes are measurable for such enumerations. -/
theorem measurable_classMass_of_enumeration {Z : Type*} [MeasurableSpace Z] [MeasurableEq Z]
    {D : ℕ → Set Z} {f : ℕ → Z → Z} {R : Z → Z → Prop}
    (hD : ∀ j, MeasurableSet (D j)) (hf : ∀ j, Measurable (f j))
    (hEnum : ∀ y z, R y z ↔ ∃ j, y ∈ D j ∧ f j y = z) :
    Measurable (classMass R) := by
  have hcoe : Measurable ((↑) : ℕ∞ → ℝ≥0∞) := Measurable.of_discrete
  exact (hcoe.comp (measurable_encard_of_enumeration hD hf hEnum)).inv

/-- Cardinalities in an increasing family with infinite union tend to infinity. -/
theorem tendsto_encard_of_infinite_iUnion {Z : Type*} {s : ℕ → Set Z}
    (hmono : Monotone s) (hinf : (⋃ n, s n).Infinite) :
    Tendsto (fun n => (s n).encard) atTop (𝓝 ⊤) := by
  classical
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro k
  obtain ⟨t, hts, ht⟩ := Set.exists_subset_encard_eq
    (s := ⋃ n, s n) (k := ((k + 1 : ℕ) : ℕ∞)) (by rw [hinf.encard_eq]; exact le_top)
  have htfin : t.Finite := Set.finite_of_encard_le_coe ht.le
  obtain ⟨n, hn⟩ := hmono.directed_le.exists_mem_subset_of_finset_subset_biUnion
    (s := htfin.toFinset) (by simpa only [htfin.coe_toFinset] using hts)
  filter_upwards [eventually_ge_atTop n] with m hm
  have htn : t ⊆ s n := by simpa only [htfin.coe_toFinset] using hn
  have hc : ((k + 1 : ℕ) : ℕ∞) ≤ (s m).encard := by
    rw [← ht]
    exact Set.encard_mono (htn.trans (hmono hm))
  have hlt : (k : ℕ∞) < ((k + 1 : ℕ) : ℕ∞) := WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k)
  exact hlt.trans_le hc

/-- On an increasing sequence of relations with infinite union classes, reciprocal class
sizes converge pointwise to zero. -/
theorem tendsto_classMass_zero {Z : Type*} {R : ℕ → Z → Z → Prop}
    (hmono : Monotone R) (z : Z) (hinf : {w | ∃ n, R n z w}.Infinite) :
    Tendsto (fun n => classMass (R n) z) atTop (𝓝 0) := by
  have hmono' : Monotone (fun n => {w | R n z w}) := fun _ _ h _ hw => hmono h z _ hw
  have hinf' : (⋃ n, {w | R n z w}).Infinite := by simpa only [Set.iUnion_ofPred] using hinf
  have hc := (ENat.continuous_toENNReal.tendsto ⊤).comp (tendsto_encard_of_infinite_iUnion hmono' hinf')
  simpa only [classMass, Function.comp_apply, ENat.toENNReal_top, ENNReal.inv_top] using (tendsto_inv_iff.mpr hc)

/-- Every nonempty class has reciprocal size at most one. -/
theorem classMass_le_one {Z : Type*} {R : Z → Z → Prop} {z : Z} (hrefl : R z z) :
    classMass R z ≤ 1 := by
  have hc : (1 : ℕ∞) ≤ {w | R z w}.encard :=
    Set.one_le_encard_iff_nonempty.mpr ⟨z, hrefl⟩
  have hc' : (1 : ℝ≥0∞) ≤ ({w | R z w}.encard : ℝ≥0∞) := by
    simpa only [ENat.toENNReal_one] using ENat.toENNReal_mono hc
  exact ENNReal.inv_le_one.mpr hc'

/-- Enlarging a relation decreases reciprocal class sizes. -/
theorem classMass_antitone {Z : Type*} {R S : Z → Z → Prop}
    (hRS : ∀ x y, R x y → S x y) (z : Z) : classMass S z ≤ classMass R z := by
  exact ENNReal.inv_le_inv.mpr (ENat.toENNReal_mono (Set.encard_mono (hRS z)))

/-- Enlarging a relation decreases its class-mass integral. -/
theorem kappa_antitone {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    {R S : Z → Z → Prop} (hRS : ∀ x y, R x y → S x y) : kappa μ S ≤ kappa μ R :=
  lintegral_mono (classMass_antitone hRS)

/-- The identity relation contributes the unnormalized total measure. -/
theorem kappa_eq {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) :
    kappa μ Eq = μ Set.univ := by
  simp [kappa, classMass]

/-- Class mass never exceeds total measure for a reflexive relation. -/
theorem kappa_le_measure {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    {R : Z → Z → Prop} (hrefl : ∀ z, R z z) : kappa μ R ≤ μ Set.univ := by
  calc
    kappa μ R ≤ ∫⁻ _ : Z, (1 : ℝ≥0∞) ∂μ := lintegral_mono (fun z => classMass_le_one (hrefl z))
    _ = μ Set.univ := by simp

/-- Class mass is finite on a finite measure space. -/
theorem kappa_ne_top {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsFiniteMeasure μ]
    {R : Z → Z → Prop} (hrefl : ∀ z, R z z) : kappa μ R ≠ ⊤ :=
  ne_top_of_le_ne_top (measure_ne_top μ Set.univ) (kappa_le_measure μ hrefl)

/-- The class-mass integrals tend to zero on the fixed finite measure space. -/
theorem tendsto_kappa_zero {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsFiniteMeasure μ]
    {R : ℕ → Z → Z → Prop} (hmono : Monotone R)
    (hrefl : ∀ n z, R n z z) (hmeas : ∀ n, Measurable (classMass (R n)))
    (hinf : ∀ᵐ z ∂μ, {w | ∃ n, R n z w}.Infinite) :
    Tendsto (fun n => kappa μ (R n)) atTop (𝓝 0) := by
  have hlim := tendsto_lintegral_of_dominated_convergence (fun _ : Z => (1 : ℝ≥0∞)) hmeas
    (fun n => Eventually.of_forall (fun z => classMass_le_one (hrefl n z)))
    (by simp)
    (hinf.mono (fun z hz => tendsto_classMass_zero hmono z hz))
  simpa only [kappa, lintegral_zero] using hlim

end Submission.Lib.DeploymentCore
