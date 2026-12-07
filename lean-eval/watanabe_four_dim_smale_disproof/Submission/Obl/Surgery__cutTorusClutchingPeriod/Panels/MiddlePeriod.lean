import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PanelCancellation

/- Adapted from this LOT tree, o003, x0014 at dbe9e41, MiddlePeriod.lean. -/

/-! # The signed change of variables on the torus strip of the radial cylinder -/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.MiddlePeriod

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Set Filter Topology MeasureTheory
open Submission.Lib Submission.Lib.TetrahedronIntegral Submission.Lib.TetrahedronTorus
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PanelCoordinates
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PanelCancellation
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutPanels
open Submission.Obl.Configuration__existsClutchingPropagator (pull_eq_of_value)
open scoped ContDiff Manifold

noncomputable section

theorem transition_strict : StrictMonoOn Real.smoothTransition (Icc (0:ℝ) 1) := by
  intro x hx y hy hxy
  rcases hx.1.eq_or_lt with hx | hx
  · subst x
    simpa only [Real.smoothTransition.zero] using Real.smoothTransition.pos_of_pos hxy
  rcases hy.2.eq_or_lt with hy | hy
  · subst y
    simpa only [Real.smoothTransition.one] using Real.smoothTransition.lt_one_of_lt_one hxy
  have hcy := hx.trans hxy
  have hc : expNegInvGlue x < expNegInvGlue y := by
    simp only [expNegInvGlue,ite_eq_right hx.not_ge,ite_eq_right hcy.not_ge,Real.exp_lt_exp,neg_lt_neg_iff]
    exact (inv_lt_inv₀ hcy hx).mpr hxy
  have hpos : 0 < expNegInvGlue (1-y) := expNegInvGlue.pos_of_pos (by linarith)
  have hle : expNegInvGlue (1-y) ≤ expNegInvGlue (1-x) := expNegInvGlue.monotone (by linarith)
  change expNegInvGlue x / _ < expNegInvGlue y / _
  rw [div_lt_div_iff₀ (Real.smoothTransition.pos_denom _) (Real.smoothTransition.pos_denom _)]
  have hh := (mul_lt_mul_of_pos_right hc hpos).trans_le (mul_le_mul_of_nonneg_left hle (expNegInvGlue.nonneg _))
  linarith only [hh,mul_add (expNegInvGlue x) (expNegInvGlue y) (expNegInvGlue (1-y)),
    mul_add (expNegInvGlue y) (expNegInvGlue x) (expNegInvGlue (1-x))]

theorem clock_mono : Monotone middleClock := by
  intro x y h
  apply Real.smoothTransition.monotone
  linarith

theorem clock_strict : StrictMonoOn middleClock (Icc (4/9:ℝ) (5/9)) := by
  intro x hx y hy h
  exact transition_strict ⟨by linarith [hx.1],by linarith [hx.2]⟩
    ⟨by linarith [hy.1],by linarith [hy.2]⟩ (by change 9*x-4 < 9*y-4; linarith)

theorem clock_image : middleClock '' Icc (4/9:ℝ) (5/9) = Icc 0 1 := by
  rw [smooth_middleClock.continuous.continuousOn.image_Icc_of_monotoneOn (by norm_num : (4/9:ℝ) ≤ 5/9) (clock_mono.monotoneOn _)]
  norm_num [middleClock]

theorem radial_image : radial middleClock '' slab (4/9) (5/9) = configurations := by
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    rw [radial_formula]
    exact ⟨⟨middle_mem _,hz.1.1.2⟩,by rw [vertices_pack]; exact hz.1.2⟩
  · intro w hw
    have hx := hw.1.1
    rw [← clock_image] at hx
    obtain ⟨r,hr,he⟩ := hx
    let z := packConfiguration (r,(parameter w).2) (vertex w)
    have hy : Function.Injective (vertex z) := by rw [show vertex z = _ from vertices_pack _ _]; exact hw.2
    refine ⟨z,⟨⟨⟨⟨by change 0 ≤ r; linarith [hr.1],by change r ≤ 1; linarith [hr.2]⟩,hw.1.2⟩,hy⟩,hr⟩,?_⟩
    rw [radial_formula]
    simp only [z,parameter_packConfiguration,vertices_pack,CutPanelMaps.base,he,Prod.mk.eta,packConfiguration_eta]

theorem radial_inj : InjOn (radial middleClock) (slab (4/9) (5/9)) := by
  intro z hz w hw he
  have hb := congrArg Prod.fst (pack.injective he)
  have hs := congrArg Prod.fst hb
  have ht := congrArg Prod.snd hb
  have hv := congrArg Prod.snd (pack.injective he)
  exact pack.symm.injective (Prod.ext (Prod.ext (clock_strict.injOn hz.2 hw.2 hs) ht) hv)

theorem smooth_edge (i : Fin 6) : ContDiff ℝ ∞ (edgeProjection i) := by
  delta edgeProjection parameter vertex
  fun_prop

theorem density_radial {a b : ThreeForm PolarChart} {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {z : Total}
    (hp : ∀ i, interior a (edgeProjection i z) = pull (CutPanelMaps.pair h) (interior b) (edgeProjection i z)) :
    density a z = deriv h (parameter z).1 * density b (radial h z) := by
  rw [← radial_det (hh.differentiable (by simp) _)]
  apply CapCancellation.density_change
  intro i
  change pull (edgeProjection i) (interior a) z = pull (radial h) (pull (edgeProjection i) (interior b)) z
  rw [pull_eq_of_value (edgeProjection i) (x := z) (hp i)]
  exact CylinderExchange.pull_commute _ (radial_projection h i) (smooth_edge i).contDiffAt
    (CutPanelMaps.smooth_pair hh).contDiffAt (smooth_radial hh).contDiffAt (smooth_edge i).contDiffAt

variable {T : CutTorus}

theorem density_middle (H : CutCap.Filling T) {z : Total} (hz : z ∈ slab (1/3) (2/3)) :
    density (CutPanels.form H) z = deriv middleClock (parameter z).1 * density T.form (radial middleClock z) := by
  apply density_radial smooth_middleClock
  intro i
  have hd := edge_distinct hz.1 i
  exact (on_middle H (z := edgeProjection i z) hz.1.1.2 hz.2.1 hz.2.2 hd).trans (middle_pair T hd)

theorem active_subset : slab (4/9) (5/9) ⊆ slab (1/3) (2/3) := by
  intro z hz
  exact ⟨hz.1,by constructor <;> linarith [hz.2.1,hz.2.2]⟩

theorem active_integral (H : CutCap.Filling T) :
    (∫ z in slab (4/9) (5/9), density (CutPanels.form H) z) = period T := by
  unfold period
  rw [← radial_image,integral_image_eq_integral_abs_det_fderiv_smul volume (measurable_slab _ _)
    (fun z _ ↦ ((smooth_radial smooth_middleClock).differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)
    radial_inj]
  apply setIntegral_congr_fun (measurable_slab _ _)
  intro z hz
  have hh := density_middle H (active_subset hz)
  change density (CutPanels.form H) z = |(fderiv ℝ (radial middleClock) z).det| • density T.form (radial middleClock z)
  rw [radial_det (smooth_middleClock.differentiable (by simp) _),abs_of_nonneg clock_mono.deriv_nonneg,smul_eq_mul]
  exact hh

theorem outside_active (H : CutCap.Filling T) {z : Total} (hz : z ∈ slab (1/3) (2/3))
    (hi : z ∉ slab (4/9) (5/9)) : density (CutPanels.form H) z = 0 := by
  rw [density_middle H hz]
  have hs : (parameter z).1 < 4/9 ∨ 5/9 < (parameter z).1 := by
    by_contra! h
    exact hi ⟨hz.1,h⟩
  have hd : deriv middleClock (parameter z).1 = 0 := by
    rcases hs with hs | hs
    · have he : middleClock =ᶠ[𝓝 (parameter z).1] fun _ ↦ 0 := by
        filter_upwards [continuousAt_id.eventually_lt_const hs] with s hh
        simp only [id_eq] at hh
        exact Real.smoothTransition.zero_of_nonpos (by linarith : 9*s-4 ≤ 0)
      exact he.deriv_eq.trans (deriv_const _ _)
    · have he : middleClock =ᶠ[𝓝 (parameter z).1] fun _ ↦ 1 := by
        filter_upwards [continuousAt_id.eventually_const_lt hs] with s hh
        simp only [id_eq] at hh
        exact Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 9*s-4)
      exact he.deriv_eq.trans (deriv_const _ _)
  rw [hd,zero_mul]


private theorem separated {a b c d : ℝ} (h : b < c) : Disjoint (slab a b) (slab c d) :=
  disjoint_left.mpr fun _ hx hy ↦ (hx.2.2.trans_lt h).not_ge hy.2.1

/-- The resulting period is the torus period as soon as the cap densities
are integrable. The middle term may be an undefined Bochner integral. -/
theorem period_eq_of_cap_integrable (H : CutCap.Filling T)
    (hL : IntegrableOn (density (CutPanels.form H)) (slab 0 (1/3)))
    (hR : IntegrableOn (density (CutPanels.form H)) (slab (2/3) 1)) :
    (∫ z in configurations, density (CutPanels.form H) z) = period T := by
  let L := slab 0 (1/3)
  let R := slab (2/3) 1
  let M := slab (4/9) (5/9)
  let f := density (CutPanels.form H)
  have hs : (R ∪ L) ∪ M ⊆ configurations :=
    union_subset (union_subset inter_subset_left inter_subset_left) inter_subset_left
  have hzc (z) (hz : z ∈ configurations \ ((R ∪ L) ∪ M)) : f z = 0 := by
    have h₁ : z ∉ L := fun h ↦ hz.2 (Or.inl (Or.inr h))
    have h₂ : z ∉ R := fun h ↦ hz.2 (Or.inl (Or.inl h))
    have hlo : 1/3 ≤ (parameter z).1 := by
      by_contra! hj
      exact h₁ ⟨hz.1,hz.1.1.1.1,hj.le⟩
    have hup : (parameter z).1 ≤ 2/3 := by
      by_contra! hj
      exact h₂ ⟨hz.1,hj.le,hz.1.1.1.2⟩
    exact outside_active H ⟨hz.1,hlo,hup⟩ (fun h ↦ hz.2 (Or.inr h))
  have htotal : (∫ z in configurations, f z) = ∫ z in (R ∪ L) ∪ M, f z :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero TetrahedronLocalization.measurableSet_configurations hs hzc
  change (∫ z in configurations, f z) = _
  rw [htotal]
  by_cases hM : IntegrableOn f M
  · have hRL : Disjoint R L := (separated (a := 0) (d := 1) (by norm_num : (1/3:ℝ) < 2/3)).symm
    have hRM : Disjoint R M := (separated (a := 4/9) (d := 1) (by norm_num : (5/9:ℝ) < 2/3)).symm
    have hLM : Disjoint L M := separated (by norm_num : (1/3:ℝ) < 4/9)
    rw [setIntegral_union (disjoint_union_left.mpr ⟨hRM,hLM⟩) (measurable_slab _ _) (hR.union hL) hM,
      setIntegral_union hRL (measurable_slab _ _) hR hL]
    change (_ + _) + (∫ z in slab (4/9) (5/9), density (CutPanels.form H) z) = _
    rw [show (∫ z in R, f z) + (∫ z in L, f z) = 0 from PanelCancellation.opposite_integrals H,zero_add]
    exact active_integral H
  · have htotal' : ¬IntegrableOn f ((R ∪ L) ∪ M) := fun h ↦ hM (h.mono_set subset_union_right)
    rw [integral_undef htotal',← active_integral H]
    exact (integral_undef hM).symm

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.MiddlePeriod
