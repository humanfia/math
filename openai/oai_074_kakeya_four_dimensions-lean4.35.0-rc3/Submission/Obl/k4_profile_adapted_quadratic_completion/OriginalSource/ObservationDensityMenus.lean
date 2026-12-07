import Submission.Obl.k4_native_calibrated_homogeneous_remainder.ListDensity

/-!
# Lists from locally heavy original chart densities

The densities below are manufactured by conditional restriction of one unchanged original
law.  A geometric support-volume budget pays for deleting the small densities.  Disjoint
original chart events then give a short list at each observation.  In particular, no lower
bound on the mass of an individual chart is used as a pointwise density assertion.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

noncomputable section

section

variable {Ω O ι : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  [MeasurableSpace O] [MeasurableEq O] [Fintype ι]

/-- The actual observation density of an original incidence restriction. -/
def chartObservationDensity (μ : Measure Ω) [IsFiniteMeasure μ]
    (obs : Ω → O) (g : O → ENNReal) (E : ι → Set Ω) (i : ι) (o : O) : ENNReal :=
  g o * condDistrib id obs μ o (E i)

theorem measurable_chartObservationDensity (μ : Measure Ω) [IsFiniteMeasure μ]
    (obs : Ω → O) (g : O → ENNReal) (E : ι → Set Ω)
    (hg : Measurable g) (hE : ∀ i, MeasurableSet (E i)) (i : ι) :
    Measurable (chartObservationDensity μ obs g E i) :=
  hg.mul (Kernel.measurable_coe _ (hE i))

/-- This is an identity for the unchanged original law, rather than a selected prior. -/
theorem chartObservationDensity_map (μ : Measure Ω) [IsFiniteMeasure μ]
    (ξ : Measure O) (obs : Ω → O) (hobs : Measurable obs)
    (g : O → ENNReal) (hg : Measurable g) (hmap : μ.map obs = ξ.withDensity g)
    (E : ι → Set Ω) (hE : ∀ i, MeasurableSet (E i)) (i : ι) :
    (μ.restrict (E i)).map obs = ξ.withDensity (chartObservationDensity μ obs g E i) :=
  Submission.Obl.k4_native_calibrated_homogeneous_remainder.conditional_restriction_density
    μ obs hobs ξ g hg hmap (E i) (hE i)

/-- Disjoint original incidence events have conditional densities with total at most `g`,
pointwise for these concrete conditional-law versions. -/
theorem sum_chartObservationDensity_le (μ : Measure Ω) [IsFiniteMeasure μ]
    (obs : Ω → O) (g : O → ENNReal) (E : ι → Set Ω)
    (hE : ∀ i, MeasurableSet (E i)) (hdisj : Pairwise (fun i j => Disjoint (E i) (E j))) (o : O) :
    ∑ i, chartObservationDensity μ obs g E i o ≤ g o := by
  classical
  have hsum : (∑ i, condDistrib id obs μ o (E i)) ≤ 1 := by
    calc
      _ = condDistrib id obs μ o (⋃ i, E i) := by
        simpa using
          (measure_biUnion_finset (μ := condDistrib id obs μ o)
            (s := Finset.univ) (fun i _ j _ hij => hdisj hij)
            (fun i _ => hE i)).symm
      _ ≤ condDistrib id obs μ o univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
  calc
    _ = g o * ∑ i, condDistrib id obs μ o (E i) := by
      simp only [chartObservationDensity, Finset.mul_sum]
    _ ≤ g o * 1 := mul_le_mul' le_rfl hsum
    _ = _ := mul_one _

open Classical in
/-- A chart is listed only where its actual density is at least `floor` and the original
observation density is below `ceiling`. -/
def originalDensityMenu (μ : Measure Ω) [IsFiniteMeasure μ]
    (obs : Ω → O) (g : O → ENNReal) (E : ι → Set Ω)
    (floor ceiling : ENNReal) (o : O) : Finset ι :=
  Finset.univ.filter (fun i => g o ≤ ceiling ∧ floor ≤ chartObservationDensity μ obs g E i o)

theorem measurable_originalDensityMenu (μ : Measure Ω) [IsFiniteMeasure μ]
    (obs : Ω → O) (g : O → ENNReal) (E : ι → Set Ω)
    (hg : Measurable g) (hE : ∀ i, MeasurableSet (E i)) (floor ceiling : ENNReal) (i : ι) :
    MeasurableSet {o | i ∈ originalDensityMenu μ obs g E floor ceiling o} := by
  classical
  simp only [originalDensityMenu, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (measurableSet_le hg measurable_const).inter
    (measurableSet_le measurable_const (measurable_chartObservationDensity μ obs g E hg hE i))

/-- The list size depends on the ratio of the density ceiling and floor, independently of the
number or total mass of the charts. -/
theorem originalDensityMenu_card (μ : Measure Ω) [IsFiniteMeasure μ]
    (obs : Ω → O) (g : O → ENNReal) (E : ι → Set Ω)
    (hE : ∀ i, MeasurableSet (E i)) (hdisj : Pairwise (fun i j => Disjoint (E i) (E j)))
    {floor ceiling : ENNReal} (hfloor : floor ≠ 0) (hfloorTop : floor ≠ ∞) (o : O) :
    ((originalDensityMenu μ obs g E floor ceiling o).card : ENNReal) ≤ ceiling / floor := by
  classical
  let S := originalDensityMenu μ obs g E floor ceiling o
  by_cases hS : S.Nonempty
  · obtain ⟨i, hi⟩ := hS
    have hcap : g o ≤ ceiling := (Finset.mem_filter.mp hi).2.1
    change (S.card : ENNReal) ≤ ceiling / floor
    apply (ENNReal.le_div_iff_mul_le (Or.inl hfloor) (Or.inl hfloorTop)).mpr
    calc
      _ = ∑ _i ∈ S, floor := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, chartObservationDensity μ obs g E i o :=
        Finset.sum_le_sum (fun j hj => (Finset.mem_filter.mp hj).2.2)
      _ ≤ ∑ i, chartObservationDensity μ obs g E i o :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ g o := sum_chartObservationDensity_le μ obs g E hE hdisj o
      _ ≤ ceiling := hcap
  · have hz : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    change (S.card : ENNReal) ≤ _
    simp only [hz, Finset.card_empty, Nat.cast_zero, zero_le]

/-- A chart's entire low-density loss is charged to the volume of its ACTUAL observation
support.  A global chart mass floor alone would not justify a local density floor. -/
theorem chartObservationDensity_low_loss (μ : Measure Ω) [IsFiniteMeasure μ]
    (ξ : Measure O) (obs : Ω → O) (hobs : Measurable obs)
    (g : O → ENNReal) (hg : Measurable g) (hmap : μ.map obs = ξ.withDensity g)
    (E : ι → Set Ω) (hE : ∀ i, MeasurableSet (E i))
    (S : ι → Set O) (hS : ∀ i, MeasurableSet (S i))
    (hsupport : ∀ i p, p ∈ E i → obs p ∈ S i) (floor : ENNReal) (i : ι) :
    μ.restrict (E i) {p | chartObservationDensity μ obs g E i (obs p) < floor} ≤
      floor * ξ (S i) := by
  let B : Set O := {o | chartObservationDensity μ obs g E i o < floor}
  have hB : MeasurableSet B := measurableSet_lt
    (measurable_chartObservationDensity μ obs g E hg hE i) measurable_const
  have heq : μ.restrict (E i) (obs ⁻¹' B) =
      μ.restrict (E i) (obs ⁻¹' (B ∩ S i)) := by
    rw [Measure.restrict_apply (hB.preimage hobs),
      Measure.restrict_apply ((hB.inter (hS i)).preimage hobs)]
    congr 1
    ext p
    exact ⟨fun hp => ⟨⟨hp.1, hsupport i p hp.2⟩, hp.2⟩, fun hp => ⟨hp.1.1, hp.2⟩⟩
  change μ.restrict (E i) (obs ⁻¹' B) ≤ _
  rw [heq, ← Measure.map_apply hobs (hB.inter (hS i)),
    chartObservationDensity_map μ ξ obs hobs g hg hmap E hE i,
    withDensity_apply _ (hB.inter (hS i))]
  calc
    _ ≤ ∫⁻ _o in B ∩ S i, floor ∂ξ := by
      apply setLIntegral_mono measurable_const
      intro o ho
      exact ho.1.le
    _ = floor * ξ (B ∩ S i) := setLIntegral_const _ _
    _ ≤ floor * ξ (S i) := mul_le_mul' le_rfl (measure_mono inter_subset_right)

/-- Short measurable lists retain the original chart masses except for the original
ceiling exceptions and the explicit support-volume bill. -/
theorem originalDensityMenu_mass (μ : Measure Ω) [IsFiniteMeasure μ]
    (ξ : Measure O) (obs : Ω → O) (hobs : Measurable obs)
    (g : O → ENNReal) (hg : Measurable g) (hmap : μ.map obs = ξ.withDensity g)
    (E : ι → Set Ω) (hE : ∀ i, MeasurableSet (E i))
    (S : ι → Set O) (hS : ∀ i, MeasurableSet (S i))
    (hsupport : ∀ i p, p ∈ E i → obs p ∈ S i) (floor ceiling : ENNReal) :
    (∑ i, μ (E i)) ≤
      (∑ i, μ {p | p ∈ E i ∧ i ∈ originalDensityMenu μ obs g E floor ceiling (obs p)}) +
      (∑ i, μ.restrict (E i) {p | ceiling < g (obs p)}) + floor * ∑ i, ξ (S i) := by
  classical
  have hentry (i : ι) : μ (E i) ≤
      μ {p | p ∈ E i ∧ i ∈ originalDensityMenu μ obs g E floor ceiling (obs p)} +
        μ.restrict (E i) {p | ceiling < g (obs p)} + floor * ξ (S i) := by
    let Good := {p | i ∈ originalDensityMenu μ obs g E floor ceiling (obs p)}
    let High := {p | ceiling < g (obs p)}
    let Low := {p | chartObservationDensity μ obs g E i (obs p) < floor}
    have hHigh : MeasurableSet High := measurableSet_lt measurable_const (hg.comp hobs)
    have hLow : MeasurableSet Low := measurableSet_lt
      ((measurable_chartObservationDensity μ obs g E hg hE i).comp hobs) measurable_const
    have hsub : E i ⊆ (E i ∩ Good) ∪ (E i ∩ High) ∪ (E i ∩ Low) := by
      intro p hp
      by_cases hcap : g (obs p) ≤ ceiling
      · by_cases hfloor : floor ≤ chartObservationDensity μ obs g E i (obs p)
        · exact Or.inl (Or.inl ⟨hp, by simp [Good, originalDensityMenu, hcap, hfloor]⟩)
        · exact Or.inr ⟨hp, not_le.mp hfloor⟩
      · exact Or.inl (Or.inr ⟨hp, not_le.mp hcap⟩)
    calc
      _ ≤ μ (E i ∩ Good) + μ (E i ∩ High) + μ (E i ∩ Low) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) le_rfl))
      _ = μ {p | p ∈ E i ∧ i ∈ originalDensityMenu μ obs g E floor ceiling (obs p)} +
          μ.restrict (E i) High + μ.restrict (E i) Low := by
        rw [Measure.restrict_apply hHigh, Measure.restrict_apply hLow]
        simp only [inter_comm]
        rfl
      _ ≤ _ := add_le_add le_rfl (chartObservationDensity_low_loss μ ξ obs hobs g hg hmap
        E hE S hS hsupport floor i)
  calc
    _ ≤ ∑ i, (μ {p | p ∈ E i ∧ i ∈ originalDensityMenu μ obs g E floor ceiling (obs p)} +
        μ.restrict (E i) {p | ceiling < g (obs p)} + floor * ξ (S i)) :=
      Finset.sum_le_sum (fun i _ => hentry i)
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]

/-- Original incidence floors and actual support volumes give the low-density deletion bill.
The floor is an average over a geometric support, and the conclusion retains that distinction. -/
theorem originalDensityMenu_mass_of_support_floors (μ : Measure Ω) [IsFiniteMeasure μ]
    (ξ : Measure O) (obs : Ω → O) (hobs : Measurable obs)
    (g : O → ENNReal) (hg : Measurable g) (hmap : μ.map obs = ξ.withDensity g)
    (E : ι → Set Ω) (hE : ∀ i, MeasurableSet (E i))
    (S : ι → Set O) (hS : ∀ i, MeasurableSet (S i))
    (hsupport : ∀ i p, p ∈ E i → obs p ∈ S i)
    (floor ceiling C ρ ε : ENNReal) (V : ι → ENNReal)
    (hvolume : ∀ i, ξ (S i) ≤ C * V i) (hmass : ∀ i, ρ * V i ≤ μ (E i))
    (hscale : floor * C ≤ ε * ρ)
    (hcap : ∀ i p, p ∈ E i → g (obs p) ≤ ceiling) :
    (∑ i, μ (E i)) ≤
      (∑ i, μ {p | p ∈ E i ∧ i ∈ originalDensityMenu μ obs g E floor ceiling (obs p)}) +
        ε * ∑ i, μ (E i) := by
  have hbad (i : ι) : μ.restrict (E i) {p | ceiling < g (obs p)} = 0 := by
    have hHigh : MeasurableSet {p | ceiling < g (obs p)} :=
      measurableSet_lt measurable_const (hg.comp hobs)
    rw [Measure.restrict_apply hHigh]
    have he : {p | ceiling < g (obs p)} ∩ E i = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact (not_lt_of_ge (hcap i p hp.2)) hp.1
    rw [he, measure_empty]
  have hbill : floor * ∑ i, ξ (S i) ≤ ε * ∑ i, μ (E i) := by
    calc
      _ = ∑ i, floor * ξ (S i) := Finset.mul_sum _ _ _
      _ ≤ ∑ i, floor * (C * V i) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul' le_rfl (hvolume i))
      _ = ∑ i, (floor * C) * V i := by simp only [mul_assoc]
      _ ≤ ∑ i, (ε * ρ) * V i :=
        Finset.sum_le_sum (fun i _ => mul_le_mul' hscale le_rfl)
      _ = ∑ i, ε * (ρ * V i) := by simp only [mul_assoc]
      _ ≤ ∑ i, ε * μ (E i) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul' le_rfl (hmass i))
      _ = _ := (Finset.mul_sum _ _ _).symm
  have h := originalDensityMenu_mass μ ξ obs hobs g hg hmap E hE S hS hsupport floor ceiling
  simp_rw [hbad, Finset.sum_const_zero, add_zero] at h
  exact h.trans (add_le_add le_rfl hbill)

end

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
