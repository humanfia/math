import Mathlib.Logic.Relation
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Dynamics.Ergodic.MeasurePreserving

namespace Submission.Obl.TransferCylinderApproximation

open MeasureTheory Set Filter
open scoped ENNReal symmDiff

variable {G I X : Type*} [Group G]

/-- The group relation in which only the listed paid edges are available. -/
def edgeRel (J : Subgroup G) (g : I → G) (s : Finset (G × I)) (h q : G) : Prop :=
  (∃ j : J, q = h * (j : G)) ∨ ∃ i, (h, i) ∈ s ∧ q = h * g i

/-- All domain tests used by a finite collection of paid edges. -/
def testDomain (r : G → X → X) (L : I → Set X) (s : Finset (G × I)) : Set X :=
  {x | ∀ t ∈ s, r t.1 x ∈ L t.2}

theorem edgeRel_mono (J : Subgroup G) (g : I → G) {s t : Finset (G × I)}
    (hst : s ⊆ t) {h q : G} (hp : edgeRel J g s h q) : edgeRel J g t h q := by
  rcases hp with hp | ⟨i, hi, hq⟩
  · exact Or.inl hp
  · exact Or.inr ⟨i, hst hi, hq⟩

/-- Every generated path uses only finitely many paid edge tests. -/
theorem exists_finite_tests (J : Subgroup G) (g : I → G) (r : G → X → X)
    (L : I → Set X) (x : X) {h q : G}
    (hp : Relation.EqvGen (fun h q : G =>
      (∃ j : J, q = h * (j : G)) ∨ ∃ i, q = h * g i ∧ r h x ∈ L i) h q) :
    ∃ s : Finset (G × I), Relation.EqvGen (edgeRel J g s) h q ∧ x ∈ testDomain r L s := by
  classical
  induction hp with
  | rel h q hp =>
    rcases hp with hp | ⟨i, hq, hi⟩
    · exact ⟨∅, .rel _ _ (Or.inl hp), by simp [testDomain]⟩
    · exact ⟨{(h, i)}, .rel _ _ (Or.inr ⟨i, by simp, hq⟩), by
        simpa [testDomain] using hi⟩
  | refl h => exact ⟨∅, .refl h, by simp [testDomain]⟩
  | symm h q hp ih =>
    obtain ⟨s, hs, hx⟩ := ih
    exact ⟨s, .symm _ _ hs, hx⟩
  | trans h q k hp hq ih₁ ih₂ =>
    obtain ⟨s, hs, hx⟩ := ih₁
    obtain ⟨t, ht, hy⟩ := ih₂
    refine ⟨s ∪ t, .trans h q k ?_ ?_, ?_⟩
    · exact hs.mono (fun _ _ he => edgeRel_mono J g Finset.subset_union_left he)
    · exact ht.mono (fun _ _ he => edgeRel_mono J g Finset.subset_union_right he)
    · intro z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · exact hx z hz
      · exact hy z hz

/-- A certificate whose tests hold gives the original group path. -/
theorem path_of_tests (J : Subgroup G) (g : I → G) (r : G → X → X)
    (L : I → Set X) (x : X) {s : Finset (G × I)} {h q : G}
    (hp : Relation.EqvGen (edgeRel J g s) h q) (hx : x ∈ testDomain r L s) :
    Relation.EqvGen (fun h q : G => (∃ j : J, q = h * (j : G)) ∨
      ∃ i, q = h * g i ∧ r h x ∈ L i) h q := by
  apply hp.mono
  intro h q he
  rcases he with he | ⟨i, hi, hq⟩
  · exact Or.inl he
  · exact Or.inr ⟨i, hq, hx (h, i) hi⟩

variable [MeasurableSpace X]

omit [Group G] in
theorem measurableSet_testDomain (r : G → X → X) (hr : ∀ h, Measurable (r h))
    (L : I → Set X) (hL : ∀ i, MeasurableSet (L i)) (s : Finset (G × I)) :
    MeasurableSet (testDomain r L s) := by
  convert MeasurableSet.biInter s.countable_toSet
    (fun t _ => (hL t.2).preimage (hr t.1)) using 1
  ext x
  simp [testDomain]

omit [Group G] [MeasurableSpace X] in
theorem testDomain_eq_biInter (r : G → X → X) (L : I → Set X)
    (s : Finset (G × I)) : testDomain r L s = ⋂ t ∈ s, r t.1 ⁻¹' L t.2 := by
  ext x
  simp [testDomain]

theorem measure_le_add_symmDiff (μ : Measure X) (s t : Set X) :
    μ s ≤ μ t + μ (s ∆ t) := by
  apply (measure_mono (show s ⊆ t ∪ (s ∆ t) from ?_)).trans (measure_union_le _ _)
  intro x hx
  by_cases ht : x ∈ t
  · exact Or.inl ht
  · exact Or.inr (Or.inl ⟨hx, ht⟩)

omit [Group G] in
/-- The failure of a finite family of tests increases only on the changed tests. -/
theorem measure_failure_le {C : Type*} (μ : Measure X)
    (r : G → X → X) (hr : ∀ h, MeasurePreserving (r h) μ μ)
    (L M : I → Set X) (K : Finset C) (S : C → Finset (G × I))
    (T : Finset (G × I)) (hT : ∀ c ∈ K, S c ⊆ T) :
    μ (⋃ c ∈ K, testDomain r M (S c))ᶜ ≤
      μ (⋃ c ∈ K, testDomain r L (S c))ᶜ +
        ∑ t ∈ T, μ (M t.2 ∆ L t.2) := by
  classical
  let B := ⋃ t ∈ T, r t.1 ⁻¹' (M t.2 ∆ L t.2)
  have hsub : (⋃ c ∈ K, testDomain r M (S c))ᶜ ⊆
      (⋃ c ∈ K, testDomain r L (S c))ᶜ ∪ B := by
    intro x hx
    by_cases hL : x ∈ ⋃ c ∈ K, testDomain r L (S c)
    · apply Or.inr
      by_contra hn
      apply hx
      obtain ⟨c, hc, hcL⟩ := mem_iUnion₂.mp hL
      apply mem_iUnion₂.mpr ⟨c, hc, ?_⟩
      intro t ht
      by_contra htM
      apply hn
      exact mem_iUnion₂.mpr ⟨t, hT c hc ht,
        Or.inr ⟨hcL t ht, htM⟩⟩
    · exact Or.inl hL
  calc
    _ ≤ μ (⋃ c ∈ K, testDomain r L (S c))ᶜ + μ B :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ _ := by
      apply add_le_add le_rfl
      exact (measure_biUnion_finset_le T _).trans
        (Finset.sum_le_sum fun t _ => (hr t.1).measure_preimage_le _)

/-- A finite selection from a countable measurable cover loses arbitrarily little measure. -/
theorem exists_finset_cover [Countable I] (μ : Measure X) [IsFiniteMeasure μ]
    (D : I → Set X) (hD : ∀ i, MeasurableSet (D i))
    (hcover : ∀ᵐ x ∂μ, ∃ i, x ∈ D i) {ε : ENNReal} (hε : 0 < ε) :
    ∃ K : Finset I, μ (⋃ i ∈ K, D i)ᶜ < ε := by
  classical
  let A : Finset I → Set X := fun K => (⋃ i ∈ K, D i)ᶜ
  have hm : Antitone A := by
    intro K H hKH
    apply compl_subset_compl.mpr
    exact biUnion_mono hKH (fun _ _ => Subset.rfl)
  have hA : ∀ K, MeasurableSet (A K) := fun K =>
    (MeasurableSet.biUnion K.countable_toSet (fun i _ => hD i)).compl
  have hz : μ (⋂ K, A K) = 0 := by
    apply measure_mono_null (t := (⋃ i, D i)ᶜ) _
      (ae_iff.mp (hcover.mono (by simp)))
    intro x hx hxD
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxD
    exact (mem_iInter.mp hx {i}) (by simp only [mem_iUnion]; exact ⟨i, by simp, hi⟩)
  have ht := tendsto_measure_iInter_atTop (μ := μ)
    (fun K => (hA K).nullMeasurableSet) hm ⟨∅, measure_ne_top _ _⟩
  rw [hz] at ht
  exact ((tendsto_order.mp ht).2 ε hε).exists

end Submission.Obl.TransferCylinderApproximation
