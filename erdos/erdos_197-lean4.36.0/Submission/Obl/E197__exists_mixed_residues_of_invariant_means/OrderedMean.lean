import Submission.Lib.OrdinaryRankSections
import Submission.Obl.E197__exists_mixed_residues_of_invariant_means.Covariance
import Submission.Obl.E197__exists_mixed_residues_of_invariant_means.Order
import Submission.Obl.E197__exists_mixed_residues_of_invariant_means.Selection

namespace Submission.Obl.E197__exists_mixed_residues_of_invariant_means

open Filter MeasureTheory ProbabilityTheory Set Submission.Lib.RankedDilation Submission.Lib.ResidueMeans
open Submission.Lib.OrdinaryRankSections
open scoped ENNReal
noncomputable section

theorem logBand_probability : IsProbabilityMeasure logBand := by
  constructor
  rw [logBand, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, Real.volume_Ioo]
  norm_num

private theorem logBand_ac_exp : logBand ≪ expMeasure 1 := by
  apply Measure.AbsolutelyContinuous.mk
  intro S hS hnull
  have hs := measure_eq_zero_iff_ae_notMem.mp hnull
  change ∀ᵐ x ∂volume.withDensity (exponentialPDF 1), x ∉ S at hs
  rw [ae_withDensity_iff (f := exponentialPDF 1) (measurable_exponentialPDFReal 1).ennreal_ofReal] at hs
  have hpos : volume (S ∩ Ioi (0 : ℝ)) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hs] with x h hx
    exact h (ENNReal.ofReal_pos.mpr (exponentialPDFReal_pos zero_lt_one hx.2)).ne' hx.1
  have hd : DifferentiableOn ℝ (Real.logb 2) (S ∩ Ioi 0) := fun x hx ↦
    ((Real.differentiableAt_log (ne_of_gt hx.2)).div_const _).differentiableWithinAt
  have hn := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd hpos
  rw [logBand, Measure.map_apply (by fun_prop) hS]
  apply Measure.restrict_le_self.absolutelyContinuous
  apply measure_mono_null _ hn
  intro t ht
  exact ⟨(2:ℝ)^t, ⟨ht, Real.rpow_pos_of_pos (by norm_num) _⟩, Real.logb_rpow (by norm_num) (by norm_num)⟩

/-- Integrate the oriented comparison on a fixed measurable relation of residue pairs. -/
theorem bandMean_pair_bound {X : System} {H : Measure Phase} [IsFiniteMeasure H]
    {w : X.states × ℝ × Phase → ℝ} (hw : Measurable w) (hwI : ∀ v, w v ∈ Icc 0 1)
    (hstep : MeasurePreserving X.step (X.invariant : Measure X.states) X.invariant)
    {B : Set (Phase × Phase)} (hB : MeasurableSet B)
    (horder : ∀ᵐ s ∂H, ∀ᵐ t ∂H, (s,t) ∈ B ∨ (t,s) ∈ B)
    (hpair : ∀ᵐ P ∂(X.invariant : Measure X.states), ∀ᵐ s ∂H, ∀ᵐ t ∂H, (s,t) ∈ B →
      ∀ᵐ x ∂expMeasure 1, w (P,x,s) + w (X.step P,x,t) ≤ 1) :
    ∀ᵐ s ∂H, bandMean X w s ≤ 1/2 := by
  let : IsProbabilityMeasure logBand := logBand_probability
  let ν : Measure X.states := X.invariant
  let L (v : X.states × Phase) := ∫ x, w (v.1,x,v.2) ∂logBand
  have hL : Measurable L := by
    have h : Measurable (fun z : (X.states × Phase) × ℝ ↦ w (z.1.1,z.2,z.1.2)) :=
      hw.comp (by fun_prop)
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  have intW {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
      (g : α → X.states × ℝ × Phase) (hg : Measurable g) :
      Integrable (fun z ↦ w (g z)) μ :=
    memLp_one_iff_integrable.mp (MemLp.of_bound (hw.comp hg).aestronglyMeasurable 1
      (.of_forall fun z ↦ abs_le.mpr ⟨(by norm_num : (-1:ℝ) ≤ 0).trans (hwI _).1, (hwI _).2⟩))
  have intSamples (s : Phase) : Integrable (fun z : X.states × ℝ ↦ w (z.1,z.2,s)) (ν.prod logBand) :=
    intW (fun z : X.states × ℝ ↦ (z.1,z.2,s)) (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have intLayer (P : X.states) (s : Phase) : Integrable (fun x : ℝ ↦ w (P,x,s)) logBand :=
    intW (fun x : ℝ ↦ (P,x,s)) (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  have intL (s : Phase) : Integrable (fun P ↦ L (P,s)) ν :=
    (intSamples s).integral_prod_left
  have hmean (s : Phase) : bandMean X w s = ∫ P, L (P,s) ∂ν :=
    integral_prod _ (intSamples s)
  let test (P : X.states) (z : Phase × Phase) :=
    z ∈ B → L (P,z.1) + L (X.step P,z.2) ≤ 1
  have htest : MeasurableSet {u : X.states × Phase × Phase | test u.1 u.2} :=
    (hB.preimage measurable_snd).imp (measurableSet_le
      ((hL.comp (measurable_fst.prodMk measurable_snd.fst)).add
        (hL.comp ((hstep.measurable.comp measurable_fst).prodMk measurable_snd.snd))) measurable_const)
  have pairs : ∀ᵐ P ∂ν, ∀ᵐ z ∂H.prod H, test P z := by
    filter_upwards [hpair] with P hP
    apply (Measure.ae_prod_iff_ae_ae (htest.preimage measurable_prodMk_left)).mpr
    filter_upwards [hP] with s hs
    filter_upwards [hs] with t ht hst
    have h := logBand_ac_exp.ae_le (ht hst)
    change (∫ x, w (P,x,s) ∂logBand) + (∫ x, w (X.step P,x,t) ∂logBand) ≤ 1
    rw [← integral_add (intLayer _ _) (intLayer _ _)]
    exact (integral_mono_ae ((intLayer _ _).add (intLayer _ _)) (integrable_const 1) h).trans_eq (by simp)
  have hswap := (Measure.ae_ae_comm htest).mp pairs
  have stepL (s : Phase) : (∫ P, L (X.step P,s) ∂ν) = ∫ P, L (P,s) ∂ν := by
    have h := (integral_map (μ := ν) hstep.measurable.aemeasurable
      (hL.comp (measurable_id.prodMk (measurable_const (a := s)))).aestronglyMeasurable).symm
    exact h.trans (congrArg (fun μ : Measure X.states ↦ ∫ P, L (P,s) ∂μ) hstep.map_eq)
  have hM : ∀ᵐ z ∂H.prod H, z ∈ B → bandMean X w z.1 + bandMean X w z.2 ≤ 1 := by
    filter_upwards [hswap] with z hz hmem
    rw [hmean, hmean, ← stepL z.2]
    have hint : Integrable (fun P ↦ L (X.step P,z.2)) ν := hstep.integrable_comp_of_integrable (intL z.2)
    rw [← integral_add (intL z.1) hint]
    exact (integral_mono_ae ((intL _).add hint) (integrable_const 1) (hz.mono fun _ h ↦ h hmem)).trans_eq (by simp [ν])
  have hrev := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hM
  apply ae_le_half_of_pair_sum
  filter_upwards [horder, Measure.ae_ae_of_ae_prod hM, Measure.ae_ae_of_ae_prod hrev] with s ho hf hr
  filter_upwards [ho, hf, hr] with t hsort hst hts
  rcases hsort with h | h
  · exact hst h
  · exact (add_comm _ _).le.trans (hts h)

/-- A stationary order of the positive common-rank residues orients the independent
anchor comparison before averaging. -/
theorem bandMean_le_on_common {e : Bool → ℕ → ℕ} {m : Model} {X : System}
    (hm : m.Realizes e) (hr : X.Retained m e) {c : Bool} {A : Set Phase} (hA : MeasurableSet A)
    {w : X.states × ℝ × Phase → ℝ} (hw : IsOrdinaryWeight X m c w)
    (hcommon : ∀ᵐ P ∂(X.invariant : Measure X.states), ∀ᵐ s ∂m.ordinaryHaar,
      s ∈ A → s ∈ common (projectLaw m.ordinaryCoordinate P.1) m.ordinaryHaar c (Ioi 0))
    (hordered : ∀ P : X.states, OrderedWeights (projectLaw m.ordinaryCoordinate P.1) m.ordinaryHaar c) :
    ∀ᵐ s ∂m.ordinaryHaar.restrict A, bandMean X w s ≤ 1/2 := by
  let : IsProbabilityMeasure m.ordinaryHaar := ordinaryHaar_probability hm
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let Q (P : X.states) := projectLaw m.ordinaryCoordinate P.1
  obtain ⟨D, hD, hdir⟩ := exists_common_order hm hr c
  apply bandMean_pair_bound hw.1 hw.2.1 hr.2.1.toMeasurePreserving hD
  · obtain ⟨P,hP,hC⟩ := (hdir.and hcommon).exists
    have hswap := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hP
    apply (ae_restrict_iff' hA).mpr
    filter_upwards [hC, Measure.ae_ae_of_ae_prod hP, Measure.ae_ae_of_ae_prod hswap,
      Measure.ae_ae_of_ae_prod (ae_ne_common_ranks hm hr P c)] with s hsc hst hts hne hs
    apply (ae_restrict_iff' hA).mpr
    filter_upwards [hC, hst, hts, hne] with t htc hf hb h ht
    rcases (h (htc ht)).lt_or_gt with hlt | hgt
    · exact Or.inl (hf.mpr ⟨hsc hs, htc ht, hlt⟩)
    · exact Or.inr (hb.mpr ⟨htc ht, hsc hs, hgt⟩)
  · filter_upwards [hdir] with P hP
    have hnow : ∀ᵐ s ∂m.ordinaryHaar, ∀ᵐ x ∂expMeasure 1, w (P,x,s) = weight (Q P) m.ordinaryHaar c (x,s) :=
      Measure.ae_ae_of_ae_prod (p := fun z : Phase × ℝ ↦ w (P,z.2,z.1) = weight (Q P) m.ordinaryHaar c (z.2,z.1))
        (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (hw.2.2 P))
    have hnext : ∀ᵐ s ∂m.ordinaryHaar, ∀ᵐ x ∂expMeasure 1,
        w (X.step P,x,s) = weight (Q P) m.ordinaryHaar c (2*x,s) := by
      apply Measure.ae_ae_of_ae_prod (p := fun z : Phase × ℝ ↦
        w (X.step P,z.2,z.1) = weight (Q P) m.ordinaryHaar c (2*z.2,z.1))
      apply Measure.measurePreserving_swap.quasiMeasurePreserving.ae (p := fun u : ℝ × Phase ↦
        w (X.step P,u) = weight (Q P) m.ordinaryHaar c (2*u.1,u.2))
      filter_upwards [hw.2.2 (X.step P), ae_weight_dilate (by norm_num : (0:ℝ) < 2) (hr.2.2 P).1
        m.ordinaryCoordinate (state_ordinary_base hm hr P) (state_ordinary_base hm hr (X.step P)) c]
        with u hu hd using hu.trans hd
    apply ae_restrict_of_ae
    filter_upwards [hnow, Measure.ae_ae_of_ae_prod hP, hordered P] with s hs hdirP hp
    apply ae_restrict_of_ae
    filter_upwards [hnext, hdirP, hp] with t ht hd hst hmem
    obtain ⟨h1, h2, hlt⟩ := hd.mp hmem
    filter_upwards [hs, ht, hst h1 h2 hlt] with x h1 h2 hx
    rwa [h1, h2]

end
end Submission.Obl.E197__exists_mixed_residues_of_invariant_means
