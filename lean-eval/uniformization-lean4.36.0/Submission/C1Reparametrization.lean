import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UnitInterval

open scoped ContDiff Topology

namespace Submission

open Set

noncomputable section

/-- The cubic endpoint-flattening reparametrization of the unit interval. -/
def smoothStep (t : ℝ) : ℝ := 3 * t ^ 2 - 2 * t ^ 3

@[simp]
theorem smoothStep_zero : smoothStep 0 = 0 := by
  simp [smoothStep]

@[simp]
theorem smoothStep_one : smoothStep 1 = 1 := by
  norm_num [smoothStep]

theorem hasDerivAt_smoothStep (t : ℝ) :
    HasDerivAt smoothStep (6 * t * (1 - t)) t := by
  change HasDerivAt (fun s : ℝ => 3 * s ^ 2 - 2 * s ^ 3)
    (6 * t * (1 - t)) t
  have h := ((hasDerivAt_pow 2 t).const_mul 3).sub
    ((hasDerivAt_pow 3 t).const_mul 2)
  exact h.congr_deriv (by ring)

theorem contDiff_smoothStep : ContDiff ℝ ∞ smoothStep := by
  unfold smoothStep
  fun_prop

@[simp]
theorem deriv_smoothStep (t : ℝ) : deriv smoothStep t = 6 * t * (1 - t) :=
  (hasDerivAt_smoothStep t).deriv

theorem strictMonoOn_smoothStep : StrictMonoOn smoothStep (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
  · exact contDiff_smoothStep.continuous.continuousOn
  · intro t ht
    rw [interior_Icc] at ht
    rw [deriv_smoothStep]
    exact mul_pos (mul_pos (by norm_num) ht.1) (sub_pos.mpr ht.2)

theorem mapsTo_smoothStep_unitInterval : MapsTo smoothStep (Icc 0 1) (Icc 0 1) := by
  simpa only [smoothStep_zero, smoothStep_one] using
    strictMonoOn_smoothStep.monotoneOn.mapsTo_Icc

theorem surjOn_smoothStep_unitInterval : SurjOn smoothStep (Icc 0 1) (Icc 0 1) := by
  simpa only [smoothStep_zero, smoothStep_one] using
    contDiff_smoothStep.continuous.continuousOn.surjOn_Icc
      (s := Icc (0 : ℝ) 1) (a := 0) (b := 1)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)

/-- The cubic smoothstep as a self-homeomorphism of the unit interval. -/
noncomputable def smoothStepHomeomorph : unitInterval ≃ₜ unitInterval :=
  (Equiv.ofBijective
    (fun t : unitInterval =>
      ⟨smoothStep t, mapsTo_smoothStep_unitInterval t.2⟩)
    ⟨by
      intro s t h
      exact Subtype.ext (strictMonoOn_smoothStep.injOn s.2 t.2
        (congrArg Subtype.val h)),
    by
      intro t
      obtain ⟨s, hs, hst⟩ := surjOn_smoothStep_unitInterval t.2
      exact ⟨⟨s, hs⟩, Subtype.ext hst⟩⟩).toHomeomorphOfContinuousClosed
    (by
      exact (contDiff_smoothStep.continuous.comp continuous_subtype_val).subtype_mk
        (fun t => mapsTo_smoothStep_unitInterval t.2))
    (by
      exact ((contDiff_smoothStep.continuous.comp continuous_subtype_val).subtype_mk
        (fun t => mapsTo_smoothStep_unitInterval t.2)).isClosedMap)

@[simp]
theorem smoothStepHomeomorph_apply (t : unitInterval) :
    (smoothStepHomeomorph t : ℝ) = smoothStep t := rfl

@[simp]
theorem smoothStepHomeomorph_zero : smoothStepHomeomorph 0 = 0 := by
  apply Subtype.ext
  simp

@[simp]
theorem smoothStepHomeomorph_one : smoothStepHomeomorph 1 = 1 := by
  apply Subtype.ext
  simp

/-- A normed-space `C¹` gluing lemma at one real cut.  Equality of values and derivatives at the
cut is exactly what is needed for the two one-sided Fréchet derivatives to combine. -/
theorem contDiff_one_if_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → F} {a : ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hvalue : f a = g a) (hderiv : fderiv ℝ f a = fderiv ℝ g a) :
    ContDiff ℝ 1 (fun t => if t ≤ a then f t else g t) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_trichotomy x a with hxa | hxa | hax
  · apply (hf.contDiffAt).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hxa] with y hy
    rw [if_pos hy.le]
  · subst x
    rw [contDiffAt_one_iff]
    let D : ℝ → ℝ →L[ℝ] F := fun x =>
      if x ≤ a then fderiv ℝ f x else fderiv ℝ g x
    refine ⟨D, univ, Filter.univ_mem, ?_, ?_⟩
    · exact (hf.continuous_fderiv one_ne_zero).if_le
        (hg.continuous_fderiv one_ne_zero) continuous_id continuous_const
        (fun x hx => by
          change x = a at hx
          subst x
          exact hderiv)
        |>.continuousOn
    · intro x _hx
      rcases lt_trichotomy x a with hxa | hxa | hax
      · have hlocal : Filter.EventuallyEq (nhds x)
            (fun t => if t ≤ a then f t else g t) f := by
          filter_upwards [Iio_mem_nhds hxa] with y hy
          rw [if_pos hy.le]
        have hD : D x = fderiv ℝ f x := if_pos hxa.le
        rw [hD]
        exact hf.contDiffAt.differentiableAt_one.hasFDerivAt.congr_of_eventuallyEq hlocal
      · subst x
        have hleft : HasFDerivWithinAt
            (fun t => if t ≤ a then f t else g t) (fderiv ℝ f a) (Iic a) a := by
          exact hf.contDiffAt.differentiableAt_one.hasFDerivAt.hasFDerivWithinAt.congr
            (fun y hy => by
              change y ≤ a at hy
              exact if_pos hy) (if_pos le_rfl)
        have hright : HasFDerivWithinAt
            (fun t => if t ≤ a then f t else g t) (fderiv ℝ f a) (Ici a) a := by
          refine (hg.contDiffAt.differentiableAt_one.hasFDerivAt.hasFDerivWithinAt.congr
            (fun y hy => ?_) ?_).congr_fderiv hderiv.symm
          · change a ≤ y at hy
            rcases eq_or_lt_of_le hy with hay | hay
            · subst y
              simp only [if_pos le_rfl, hvalue]
            · simp only [if_neg (not_le.mpr hay)]
          · simp only [if_pos le_rfl, hvalue]
        have hall := hleft.union hright
        rw [Iic_union_Ici, hasFDerivWithinAt_univ] at hall
        simpa only [D, if_pos le_rfl] using hall
      · have hlocal : Filter.EventuallyEq (nhds x)
            (fun t => if t ≤ a then f t else g t) g := by
          filter_upwards [Ioi_mem_nhds hax] with y hy
          rw [if_neg (not_le.mpr hy)]
        have hD : D x = fderiv ℝ g x := if_neg (not_le.mpr hax)
        rw [hD]
        exact hg.contDiffAt.differentiableAt_one.hasFDerivAt.congr_of_eventuallyEq hlocal
  · apply (hg.contDiffAt).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hax] with y hy
    rw [if_neg (not_le.mpr hy)]

/-- Local version of `contDiff_one_if_le` at the gluing point.  This is useful after passing to
a target manifold chart, where the two branches are only known to be `C¹` near the common
endpoint. -/
theorem contDiffAt_one_if_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → F} {a : ℝ}
    (hf : ContDiffAt ℝ 1 f a) (hg : ContDiffAt ℝ 1 g a)
    (hvalue : f a = g a) (hderiv : fderiv ℝ f a = fderiv ℝ g a) :
    ContDiffAt ℝ 1 (fun t => if t ≤ a then f t else g t) a := by
  rw [contDiffAt_one_iff] at hf hg ⊢
  obtain ⟨f', uf, huf, hcf, hff'⟩ := hf
  obtain ⟨g', ug, hug, hcg, hgg'⟩ := hg
  have haUf : a ∈ uf := mem_of_mem_nhds huf
  have haUg : a ∈ ug := mem_of_mem_nhds hug
  have hf'a : f' a = fderiv ℝ f a := (hff' a haUf).fderiv.symm
  have hg'a : g' a = fderiv ℝ g a := (hgg' a haUg).fderiv.symm
  have hfg'a : f' a = g' a := hf'a.trans (hderiv.trans hg'a.symm)
  let u := uf ∩ ug
  let D : ℝ → ℝ →L[ℝ] F := fun x => if x ≤ a then f' x else g' x
  refine ⟨D, u, Filter.inter_mem huf hug, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hfc : Continuous (u.domRestrict f') :=
      (hcf.mono inter_subset_left).domRestrict
    have hgc : Continuous (u.domRestrict g') :=
      (hcg.mono inter_subset_right).domRestrict
    exact hfc.if_le hgc continuous_subtype_val continuous_const (fun x hx => by
      have hxa : (x : ℝ) = a := hx
      change f' (x : ℝ) = g' (x : ℝ)
      simpa only [hxa] using hfg'a)
  · intro x hx
    rcases lt_trichotomy x a with hxa | hxa | hax
    · have hlocal : Filter.EventuallyEq (nhds x)
          (fun t => if t ≤ a then f t else g t) f := by
        filter_upwards [Iio_mem_nhds hxa] with y hy
        rw [if_pos hy.le]
      have hDx : D x = f' x := if_pos hxa.le
      rw [hDx]
      exact (hff' x hx.1).congr_of_eventuallyEq hlocal
    · subst x
      have hleft : HasFDerivWithinAt
          (fun t => if t ≤ a then f t else g t) (f' a) (Iic a) a := by
        exact (hff' a haUf).hasFDerivWithinAt.congr
          (fun y hy => by
            change y ≤ a at hy
            exact if_pos hy) (if_pos le_rfl)
      have hright : HasFDerivWithinAt
          (fun t => if t ≤ a then f t else g t) (f' a) (Ici a) a := by
        refine ((hgg' a haUg).hasFDerivWithinAt.congr
          (fun y hy => ?_) ?_).congr_fderiv hfg'a.symm
        · change a ≤ y at hy
          rcases eq_or_lt_of_le hy with hay | hay
          · subst y
            simp only [if_pos le_rfl, hvalue]
          · simp only [if_neg (not_le.mpr hay)]
        · simp only [if_pos le_rfl, hvalue]
      have hall := hleft.union hright
      rw [Iic_union_Ici, hasFDerivWithinAt_univ] at hall
      simpa only [D, if_pos le_rfl] using hall
    · have hlocal : Filter.EventuallyEq (nhds x)
          (fun t => if t ≤ a then f t else g t) g := by
        filter_upwards [Ioi_mem_nhds hax] with y hy
        rw [if_neg (not_le.mpr hy)]
      have hDx : D x = g' x := if_neg (not_le.mpr hax)
      rw [hDx]
      exact (hgg' x hx.2).congr_of_eventuallyEq hlocal

/-- Smoothstep extended constantly to the left of the unit interval. -/
def smoothStepLeft (t : ℝ) : ℝ := if t ≤ 0 then 0 else smoothStep t

theorem contDiff_one_smoothStepLeft : ContDiff ℝ 1 smoothStepLeft := by
  apply contDiff_one_if_le contDiff_const (contDiff_smoothStep.of_le (by norm_num))
  · simp
  · rw [(hasDerivAt_smoothStep 0).hasFDerivAt.fderiv]
    simp

theorem smoothStepLeft_eq_smoothStep_eventually_at_one :
    Filter.EventuallyEq (nhds (1 : ℝ)) smoothStepLeft smoothStep := by
  filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
  rw [smoothStepLeft, if_neg (not_le.mpr ht)]

theorem fderiv_smoothStepLeft_one : fderiv ℝ smoothStepLeft 1 = 0 := by
  rw [smoothStepLeft_eq_smoothStep_eventually_at_one.fderiv_eq,
    (hasDerivAt_smoothStep 1).hasFDerivAt.fderiv]
  norm_num

/-- The cubic smoothstep, extended by the endpoint constants outside `[0,1]`. -/
def smoothStepClamped (t : ℝ) : ℝ :=
  if t ≤ 1 then smoothStepLeft t else 1

theorem contDiff_one_smoothStepClamped : ContDiff ℝ 1 smoothStepClamped := by
  apply contDiff_one_if_le contDiff_one_smoothStepLeft contDiff_const
  · simp [smoothStepLeft]
  · rw [fderiv_smoothStepLeft_one]
    simp

theorem smoothStepClamped_eq_smoothStep_projIcc (t : ℝ) :
    smoothStepClamped t = smoothStep (Set.projIcc 0 1 zero_le_one t) := by
  by_cases ht0 : t ≤ 0
  · rw [smoothStepClamped, if_pos (ht0.trans zero_le_one), smoothStepLeft,
      if_pos ht0, Set.projIcc_of_le_left zero_le_one ht0]
    simp
  by_cases ht1 : 1 ≤ t
  · rw [smoothStepClamped]
    by_cases hteq : t = 1
    · subst t
      simp [smoothStepLeft]
    · rw [if_neg (not_le.mpr (lt_of_le_of_ne ht1 (Ne.symm hteq))),
        Set.projIcc_of_right_le zero_le_one ht1]
      simp
  · have htmem : t ∈ Icc (0 : ℝ) 1 :=
      ⟨le_of_not_ge ht0, le_of_not_ge ht1⟩
    rw [smoothStepClamped, if_pos htmem.2, smoothStepLeft,
      if_neg (not_le.mpr (lt_of_not_ge ht0)), Set.projIcc_of_mem zero_le_one htmem]

theorem smoothStepClamped_mem_unitInterval (t : ℝ) :
    smoothStepClamped t ∈ Icc (0 : ℝ) 1 := by
  rw [smoothStepClamped_eq_smoothStep_projIcc]
  exact mapsTo_smoothStep_unitInterval (Set.projIcc 0 1 zero_le_one t).2

theorem smoothStepClamped_eq_zero_of_le {t : ℝ} (ht : t ≤ 0) :
    smoothStepClamped t = 0 := by
  rw [smoothStepClamped_eq_smoothStep_projIcc,
    Set.projIcc_of_le_left zero_le_one ht]
  exact smoothStep_zero

theorem smoothStepClamped_eq_one_of_le {t : ℝ} (ht : 1 ≤ t) :
    smoothStepClamped t = 1 := by
  rw [smoothStepClamped_eq_smoothStep_projIcc,
    Set.projIcc_of_right_le zero_le_one ht]
  exact smoothStep_one

@[simp]
theorem smoothStepClamped_zero : smoothStepClamped 0 = 0 := by
  simp [smoothStepClamped, smoothStepLeft]

@[simp]
theorem smoothStepClamped_one : smoothStepClamped 1 = 1 := by
  simp [smoothStepClamped, smoothStepLeft]

theorem fderiv_smoothStepClamped_zero : fderiv ℝ smoothStepClamped 0 = 0 := by
  apply IsLocalMin.fderiv_eq_zero
  exact Filter.Eventually.of_forall fun t => by
    simpa only [smoothStepClamped_zero] using (smoothStepClamped_mem_unitInterval t).1

theorem fderiv_smoothStepClamped_one : fderiv ℝ smoothStepClamped 1 = 0 := by
  apply IsLocalMax.fderiv_eq_zero
  exact Filter.Eventually.of_forall fun t => by
    simpa only [smoothStepClamped_one] using (smoothStepClamped_mem_unitInterval t).2

end

end Submission
