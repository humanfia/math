import Mathlib

namespace Submission.Obl.k4_critical_switching_state_preparation

open Set MeasureTheory

noncomputable section

/-- The positive side of an unsigned Hahn decomposition maximizes the mass
minus its original reference charge among all measurable trajectory sets. -/
theorem hahn_objective_max {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {A : Set α} (hA : IsHahnDecomposition ν μ A)
    {B : Set α} (hB : MeasurableSet B) :
    μ.real B - ν.real B ≤ μ.real A - ν.real A := by
  have hpos : ν (A \ B) ≤ μ (A \ B) := by
    have hh := hA.le_on (A \ B)
    simpa only [Measure.restrict_apply (hA.measurableSet.diff hB),
      inter_eq_left.mpr sdiff_subset] using hh
  have hneg : μ (B \ A) ≤ ν (B \ A) := by
    have hh := hA.ge_on_compl (B \ A)
    simpa only [Measure.restrict_apply (hB.diff hA.measurableSet),
      inter_eq_left.mpr (sdiff_subset_compl B A)] using hh
  have hp := ENNReal.toReal_mono (measure_ne_top μ _) hpos
  have hn := ENNReal.toReal_mono (measure_ne_top ν _) hneg
  have hμA := measureReal_inter_add_sdiff (μ := μ) (s := A) hB
  have hμB := measureReal_inter_add_sdiff (μ := μ) (s := B) hA.measurableSet
  have hνA := measureReal_inter_add_sdiff (μ := ν) (s := A) hB
  have hνB := measureReal_inter_add_sdiff (μ := ν) (s := B) hA.measurableSet
  rw [inter_comm B A] at hμB hνB
  change ν.real (A \ B) ≤ μ.real (A \ B) at hp
  change μ.real (B \ A) ≤ ν.real (B \ A) at hn
  linarith

open scoped BigOperators ENNReal

/-- A finite state table and an arbitrary measurable trajectory space have
simultaneous floors against their original reference weights. The total mass
loss is charged once to each original reference, without iteration. -/
theorem exists_joint_core {Ω α Q : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [DecidableEq Q] (μ : Measure Ω) (cost : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure cost]
    (obs : Ω → α) (hobs : Measurable obs) (key : Ω → Q)
    (hkey : ∀ q, MeasurableSet {p | key p = q}) (F : Finset Q)
    (hsupp : ∀ᵐ p ∂μ, key p ∈ F) (w : Q → ℝ) (hw : ∀ q ∈ F, 0 ≤ w q) :
    ∃ (S : Finset Q) (A : Set α), S ⊆ F ∧ MeasurableSet A ∧
      cost.restrict A ≤ (μ.restrict {p | key p ∈ S ∧ obs p ∈ A}).map obs ∧
      (∀ q ∈ S, w q ≤ (μ.restrict {p | key p ∈ S ∧ obs p ∈ A}).real {p | key p = q}) ∧
      μ.real univ ≤ (μ.restrict {p | key p ∈ S ∧ obs p ∈ A}).real univ +
        cost.real univ + ∑ q ∈ F, w q := by
  classical
  let K (S : Finset Q) : Set Ω := {p | key p ∈ S}
  let E (S : Finset Q) (A : Set α) : Set Ω := {p | key p ∈ S ∧ obs p ∈ A}
  have hK (S : Finset Q) : MeasurableSet (K S) := by
    have heq : K S = ⋃ q ∈ S, {p | key p = q} := by
      ext p
      simp [K, eq_comm]
    rw [heq]
    exact MeasurableSet.biUnion S.countable_toSet (fun q _ => hkey q)
  have hE (S : Finset Q) {A : Set α} (hA : MeasurableSet A) : MeasurableSet (E S A) :=
    (hK S).inter (hobs hA)
  let marg (S : Finset Q) : Measure α := (μ.restrict (K S)).map obs
  have hmarg (S : Finset Q) : IsFiniteMeasure (marg S) := by
    dsimp [marg]
    infer_instance
  have hdecomp (S : Finset Q) : ∃ A : Set α, IsHahnDecomposition cost (marg S) A := by
    letI := hmarg S
    exact exists_isHahnDecomposition cost (marg S)
  choose A hA using hdecomp
  have hmass (S : Finset Q) {B : Set α} (hB : MeasurableSet B) :
      (marg S).real B = μ.real (E S B) := by
    simp only [marg, measureReal_def, Measure.map_apply hobs hB,
      Measure.restrict_apply (hobs hB)]
    congr 1
    congr 1
    ext p
    simp [K, E, and_comm]
  have hopt (S : Finset Q) {B : Set α} (hB : MeasurableSet B) :
      μ.real (E S B) - cost.real B ≤ μ.real (E S (A S)) - cost.real (A S) := by
    letI := hmarg S
    have hh := hahn_objective_max (marg S) cost (hA S) hB
    simpa only [hmass S hB, hmass S (hA S).measurableSet] using hh
  let Φ (S : Finset Q) : ℝ := μ.real (E S (A S)) - cost.real (A S) - ∑ q ∈ S, w q
  obtain ⟨S, hSF, hmax⟩ := Finset.exists_max_image F.powerset Φ
    ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset F)⟩
  have hSF' : S ⊆ F := Finset.mem_powerset.mp hSF
  have hmap : (μ.restrict (E S (A S))).map obs = (marg S).restrict (A S) := by
    dsimp [marg]
    rw [Measure.restrict_map hobs (hA S).measurableSet,
      Measure.restrict_restrict (hobs (hA S).measurableSet)]
    congr 1
    congr 1
    ext p
    simp [K, E, and_comm]
  refine ⟨S, A S, hSF', (hA S).measurableSet, (hA S).le_on.trans_eq hmap.symm, ?_, ?_⟩
  · intro q hq
    have hT : S.erase q ∈ F.powerset :=
      Finset.mem_powerset.mpr ((Finset.erase_subset q S).trans hSF')
    have hmaxT := hmax (S.erase q) hT
    have hoptT := hopt (S.erase q) (hA S).measurableSet
    have hsum := Finset.sum_erase_add S w hq
    let B : Set Ω := {p | key p = q ∧ obs p ∈ A S}
    have hB : MeasurableSet B := (hkey q).inter (hobs (hA S).measurableSet)
    have hpart : E S (A S) = E (S.erase q) (A S) ∪ B := by
      ext p
      simp only [E, B, mem_setOf_eq, mem_union, Finset.mem_erase]
      by_cases hp : key p = q
      · simp [hp, hq]
      · simp [hp]
    have hdisj : Disjoint (E (S.erase q) (A S)) B := by
      apply disjoint_left.mpr
      intro p hp hq'
      exact (Finset.mem_erase.mp hp.1).1 hq'.1
    have hpartreal : μ.real (E S (A S)) = μ.real (E (S.erase q) (A S)) + μ.real B := by
      rw [hpart, measureReal_union hdisj hB]
    have hstate : (μ.restrict (E S (A S))).real {p | key p = q} = μ.real B := by
      rw [measureReal_def, Measure.restrict_apply (hkey q)]
      congr 1
      congr 1
      ext p
      simp only [E, B, mem_inter_iff, mem_setOf_eq]
      constructor
      · exact fun hp => ⟨hp.1, hp.2.2⟩
      · rintro ⟨hp, ht⟩
        exact ⟨hp, hp ▸ hq, ht⟩
    rw [hstate]
    dsimp [Φ] at hmaxT
    linarith
  · have hmaxF := hmax F (by simp)
    have hoptF := hopt F MeasurableSet.univ
    have hfull : μ.real (E F univ) = μ.real univ := by
      apply measureReal_congr
      filter_upwards [hsupp] with p hp
      simp [E, hp]
    rw [hfull] at hoptF
    have hcost : 0 ≤ cost.real (A S) := measureReal_nonneg
    have hsum : 0 ≤ ∑ q ∈ S, w q := Finset.sum_nonneg (fun q hq => hw q (hSF' hq))
    have hret : (μ.restrict (E S (A S))).real univ = μ.real (E S (A S)) := by
      simp [measureReal_def]
    rw [hret]
    dsimp [Φ] at hmaxF
    linarith

end

end Submission.Obl.k4_critical_switching_state_preparation
