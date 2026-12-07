-- Adapted from: here:o009
import Submission.Lib.SectionRankStability.AngularLevels

namespace Submission.Lib.ExclusiveFibreRanks

open Filter MeasureTheory Set
open scoped ENNReal

/-- A field visible on a positive set of layers at each site has countable
essential range if each individual layer sees only countably many of its values.
The layer-dependent countable sets require no measurable choice. -/
theorem countable_rank_of_positive_sections {X Y R : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace R] [MeasurableSingletonClass R]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {f : Y → R} (hf : Measurable f)
    {S : Set (X × Y)} (hS : MeasurableSet S) (hhit : ∀ᵐ y ∂ν, 0 < μ {x | (x,y) ∈ S})
    (hsections : ∀ᵐ x ∂μ, ∃ C : Set R, C.Countable ∧ ∀ᵐ y ∂ν, (x,y) ∈ S → f y ∈ C) :
    ∃ D : Set R, D.Countable ∧ ∀ᵐ y ∂ν, f y ∈ D := by
  let D := {r : R | 0 < ν {y | f y = r}}
  have hD : D.Countable := Measure.countable_meas_level_set_pos hf
  have hc : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, (x,y) ∈ S → f y ∈ D := by
    filter_upwards [hsections] with x hx
    obtain ⟨C, hC, hval⟩ := hx
    have hd : ∀ᵐ y ∂ν, ∀ r ∈ C \ D, f y ≠ r := by
      refine (ae_ball_iff (hC.mono sdiff_subset)).mpr fun r hr ↦ ?_
      exact measure_eq_zero_iff_ae_notMem.mp (nonpos_iff_eq_zero.mp (not_lt.mp hr.2))
    filter_upwards [hval, hd] with y hy hnot hxy
    by_contra hyD
    exact hnot (f y) ⟨hy hxy, hyD⟩ rfl
  have hswap := (Measure.ae_ae_comm (p := fun x y ↦ (x,y) ∈ S → f y ∈ D)
    (hS.imp ((hf.comp measurable_snd) hD.measurableSet))).mp hc
  refine ⟨D, hD, ?_⟩
  filter_upwards [hswap, hhit] with y hy hpos
  by_contra hyD
  exact hpos.ne' (measure_eq_zero_iff_ae_notMem.mpr (hy.mono fun _ hz hxy ↦ hyD (hz hxy)))

/-- A measurable field constant along almost every translate of a dense real
flow is constant on the whole Haar fibre. -/
theorem constant_of_dense_angular_lines {K R : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [SecondCountableTopology K] [T2Space K] [MeasurableSpace K]
    [BorelSpace K] [MeasurableSpace R] [MeasurableSpace.CountablySeparated R] [Nonempty R]
    {ν : Measure K} [IsFiniteMeasure ν] [ν.InnerRegular] [ν.IsAddLeftInvariant]
    {u : ℝ →+ K} (hu : Continuous u) (hdense : DenseRange u) {f : K → R} (hf : Measurable f)
    (hlines : ∀ᵐ k ∂ν, ∃ r, ∀ᵐ t ∂(volume : Measure ℝ), f (u t + k) = r) :
    ∃ r, ∀ᵐ k ∂ν, f k = r := by
  apply exists_eventuallyEq_const_of_forall_separating MeasurableSet
  intro U hU
  apply (eventuallyEmptyOrUniv_iff (s := f ⁻¹' U)).mp
  apply aeconst_of_dense_setOfPred_preimage_vadd_ae (M := K) (hf hU).nullMeasurableSet
  apply hdense.mono
  rintro _ ⟨s, rfl⟩
  have hg : ∀ᵐ k ∂ν, ∀ᵐ t ∂(volume : Measure ℝ), f (u s + (u t + k)) ∈ U ↔ f (u t + k) ∈ U := by
    filter_upwards [hlines] with k hk
    obtain ⟨r, hr⟩ := hk
    filter_upwards [hr, (measurePreserving_add_left volume s).quasiMeasurePreserving.ae hr]
      with t ht hst
    change f (u (s+t) + k) = r at hst
    rw [map_add, add_assoc] at hst
    rw [hst, ht]
  have hmeas : Measurable (fun z : K × ℝ ↦ u z.2 + z.1) :=
    (hu.measurable.comp measurable_snd).add measurable_fst
  obtain ⟨t, ht⟩ := ((Measure.ae_ae_comm (p := fun k t ↦
    f (u s + (u t + k)) ∈ U ↔ f (u t + k) ∈ U)
    (((hf.comp (hmeas.const_add (u s))) hU).iff ((hf.comp hmeas) hU))).mp hg).exists
  change (fun k ↦ u s + k) ⁻¹' (f ⁻¹' U) =ᵐ[ν] f ⁻¹' U
  apply Filter.Eventually.set_eq
  filter_upwards [(measurePreserving_add_left ν (-u t)).quasiMeasurePreserving.ae ht] with k hk
  change (f (u s + k) ∈ U ↔ f k ∈ U)
  simpa only [add_neg_cancel_left] using hk

/-- A colour and rank label is constant on a Haar fibre when each angular
line satisfies the adjacent-tie rule, its visible levels are countable at
almost every real layer, and almost every angular site has positive real support. -/
theorem fibre_constant_of_angular_reflections {K R X : Type*} [AddCommGroup K]
    [TopologicalSpace K] [IsTopologicalAddGroup K] [SecondCountableTopology K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] [MeasurableSpace R] [MeasurableSpace.CountablySeparated R]
    [MeasurableSingletonClass R] [Nonempty R] [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {ν : Measure K} [IsFiniteMeasure ν] [ν.InnerRegular] [ν.IsAddLeftInvariant]
    {u : ℝ →+ K} (hu : Continuous u) (hdense : DenseRange u) {f : K → R} (hf : Measurable f)
    (hsections : ∀ᵐ k ∂ν, ∃ S : Set (X × ℝ), MeasurableSet S ∧
      (∀ᵐ t ∂(volume : Measure ℝ), 0 < μ {x | (x,t) ∈ S}) ∧
      ∀ᵐ x ∂μ, ∃ C : Set R, C.Countable ∧ ∀ᵐ t ∂(volume : Measure ℝ),
        (x,t) ∈ S → f (u t + k) ∈ C)
    (hreflect : ∀ᵐ k ∂ν, ∀ᵐ z ∂(volume : Measure ℝ).prod (volume : Measure ℝ),
      f (u z.1 + k) = f (u z.2 + k) → f (u (2*z.2-z.1) + k) = f (u z.1 + k)) :
    ∃ r, ∀ᵐ k ∂ν, f k = r := by
  apply constant_of_dense_angular_lines hu hdense hf
  filter_upwards [hsections, hreflect] with k hk hr
  obtain ⟨S, hS, hhits, hlevels⟩ := hk
  have hfk := hf.comp (hu.measurable.add_const k)
  obtain ⟨D, hD, hcov⟩ := countable_rank_of_positive_sections hfk hS hhits hlevels
  obtain ⟨r, _, h⟩ :=
    Submission.Lib.SectionRankStability.ae_constant_of_countable_reflected_levels hfk hD hcov hr
  exact ⟨r, h⟩

end Submission.Lib.ExclusiveFibreRanks
