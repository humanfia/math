import Mathlib
import ChallengeDeps
import Submission.Lib.RankedDilation
import Submission.Obl.E197__exists_mixed_residues_of_invariant_means.OrderedMean
import Submission.Obl.E197__ordinary_rank_sections_reflection
import Submission.Obl.E197__common_rank_intervals_of_ordinary_section
import Submission.Obl.E197__ordinary_weights_outside_common_rank_intervals
import Submission.Obl.E197__exists_mixed_residues_of_invariant_means.Endpoints
import Submission.Obl.E197__dyadic_component_averaging_rigidity
import Submission.Obl.E197__uniform_density_for_slices_and_anchors
import Submission.Obl.E197__ordinary_weight_add_le_of_global_rank_lt

set_option linter.unusedVariables false

/-!
# `Submission.E197.exists_mixed_residues_of_invariant_means`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.E197__exists_mixed_residues_of_invariant_means`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/E197__exists_mixed_residues_of_invariant_means/`
belong to this obligation.
-/

namespace Submission.Obl.E197__exists_mixed_residues_of_invariant_means

open Filter MeasureTheory ProbabilityTheory Set
open Submission.Lib.RankedDilation Submission.Lib.ResidueMeans
open Submission.Lib.RankComponents Submission.Lib.OrdinaryRankSections
open scoped ENNReal
noncomputable section

local instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one

private theorem exists_band_family (X : System) (m : Model) [IsFiniteMeasure m.ordinaryHaar]
    (c : Bool) :
    ∃ F : BandFamily X, ∀ P : X.states, ∀ᵐ s ∂m.ordinaryHaar,
      F.region P s = commonOpen (projectLaw m.ordinaryCoordinate P.1) m.ordinaryHaar c s := by
  classical
  have bands (a b : ℚ) : ∃ B : Set (X.states × Phase), MeasurableSet B ∧
      ∀ P : X.states, ∀ᵐ s ∂m.ordinaryHaar, (P,s) ∈ B ↔
        s ∈ common (projectLaw m.ordinaryCoordinate P.1) m.ordinaryHaar c (Ioo (a : ℝ) b) := by
    obtain ⟨B, _, hB, _, hrep⟩ :=
      exists_measurable_common_event X m c (I := Ioo (a : ℝ) b) measurableSet_Ioo
    exact ⟨B, hB, fun P ↦ (hrep P).mono fun _ hs ↦ hs.1⟩
  choose B hB hrep using bands
  refine ⟨⟨B, hB⟩, fun P ↦ ?_⟩
  have hall := ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦ hrep a b P
  filter_upwards [hall] with s hs
  ext x
  change (∃ a b : ℚ, 0 < a ∧ x ∈ Ioo (a : ℝ) b ∧ (P,s) ∈ B a b) ↔ _
  simp only [hs, commonOpen, mem_ofPred_eq]

private def SectionEstimates (Q : Law) (H : Measure Phase) (c : Bool) (s : Phase) : Prop :=
  let O := commonOpen Q H c s
  let w := fun x : ℝ ↦ weight Q H c (x,s)
  (O = Ioi 0 → s ∈ common Q H c (Ioi 0)) ∧ StrictComponentMeans O w ∧
    ∀ᵐ x ∂expMeasure 1, x ∉ O → w x ≤ 1/2 ∧ (w x = 1/2 → ¬ LayerCommon Q H c (x,s))

private theorem strictMeans_congr {O : Set ℝ} {f g : ℝ → ℝ}
    (he : f =ᵐ[expMeasure 1] g) (hg : StrictComponentMeans O g) :
    StrictComponentMeans O f := by
  change ∀ᵐ x ∂volume.withDensity (exponentialPDF 1), f x = g x at he
  rw [ae_withDensity_iff (f := exponentialPDF 1) (measurable_exponentialPDFReal 1).ennreal_ofReal] at he
  intro x hx a b ha hab hI
  have eqI : f =ᵐ[volume.restrict (Ioo a b)] g := by
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [he] with y hy hmem
    exact hy (ENNReal.ofReal_pos.mpr (exponentialPDFReal_pos zero_lt_one (ha.trans hmem.1))).ne'
  calc
    (∫ y in Ioo a b, (f y - 1/2) / y) = ∫ y in Ioo a b, (g y - 1/2) / y :=
      integral_congr_ae (eqI.mono fun y h ↦ congrArg (fun v : ℝ ↦ (v - 1/2) / y) h)
    _ < 0 := hg x hx a b ha hab hI

private theorem lift_estimates {e : Bool → ℕ → ℕ} {d : Model}
    (hav : AvoidingPartition e) (hd : d.Full e) (hmax : d.Maximal e)
    (hreg : d.Regular) (hwide : d.WideBandExclusion) (c : Bool) :
    (∀ᵐ s ∂d.ordinaryHaar, SectionEstimates (projectLaw d.ordinaryCoordinate d.law) d.ordinaryHaar c s) ∧
      OrderedWeights (projectLaw d.ordinaryCoordinate d.law) d.ordinaryHaar c := by
  let Q := projectLaw d.ordinaryCoordinate d.law
  let H := d.ordinaryHaar
  have hslices (L U : ℝ) (hL : 0 < L) (hU : 2 * L < U) :
      ∃ δ : ℝ, 0 < δ ∧ Submission.Lib.WideBandCells.LowerProportions e L U δ := by
    obtain ⟨δ, hδ, hp, _⟩ := E197.uniform_density_for_slices_and_anchors e hav L U hL hU
    exact ⟨δ, hδ, hp⟩
  obtain ⟨δ, hδ, _, ha⟩ := E197.uniform_density_for_slices_and_anchors e hav 1 3 (by norm_num) (by norm_num)
  have hanchor := E197.ordinary_weight_add_le_of_global_rank_lt e d hav hd ⟨δ, hδ, ha⟩
  refine ⟨?_, hanchor c⟩
  filter_upwards [E197.ordinary_rank_sections_reflection e d hav hd,
    E197.common_rank_intervals_of_ordinary_section e d hav hd hmax hreg hwide hslices hanchor,
    E197.ordinary_weights_outside_common_rank_intervals e d hav hd] with s hp hi hl
  obtain ⟨p, hrep, hsum, href, hstrict⟩ := hp
  obtain ⟨haxis, hmaximal⟩ := hi p hrep hsum href c
  refine ⟨haxis, ?_, hl p hrep hsum href hstrict c⟩
  have heq : p.weight c =ᵐ[expMeasure 1] fun x ↦ weight Q H c (x,s) := by
    filter_upwards [hrep c] with x hx
    change (p c x univ).toReal = _
    rw [hx, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.toReal_ofReal (show 0 ≤ weight Q H c (x,s) from ENNReal.toReal_nonneg)
  apply strictMeans_congr heq.symm
  intro x hx a b ha hab hI
  obtain ⟨hconstant, hm⟩ := hmaximal x hx a b ha hab hI
  exact RankSection.integral_weight_sub_half_div_neg_of_maximal_constantRankOn
    hsum href hstrict c ha hab hconstant hm

/-- Transfer the one-model estimates to a measurable representative and apply stationarity
on the complement of the fixed common domain. -/
private theorem bounds_off_common {X : System} {m : Model} [IsFiniteMeasure m.ordinaryHaar]
    {c : Bool} {A : Set Phase} (hA : MeasurableSet A)
    {w : X.states × ℝ × Phase → ℝ} (hw : IsOrdinaryWeight X m c w)
    (hstep : MeasurePreserving X.step (X.invariant : Measure X.states) X.invariant)
    (hcw : WeightCovariant X m.ordinaryHaar w)
    (F : BandFamily X) (hcF : F.Covariant m.ordinaryHaar)
    (hF : ∀ P : X.states, ∀ᵐ s ∂m.ordinaryHaar,
      F.region P s = commonOpen (projectLaw m.ordinaryCoordinate P.1) m.ordinaryHaar c s)
    (hcommon : ∀ᵐ P ∂(X.invariant : Measure X.states), ∀ᵐ s ∂m.ordinaryHaar,
      s ∈ A ↔ s ∈ common (projectLaw m.ordinaryCoordinate P.1) m.ordinaryHaar c (Ioi 0))
    (hlocal : ∀ P : X.states, ∀ᵐ s ∂m.ordinaryHaar,
      SectionEstimates (projectLaw m.ordinaryCoordinate P.1) m.ordinaryHaar c s) :
    (∀ᵐ s ∂m.ordinaryHaar.restrict Aᶜ, bandMean X w s ≤ 1/2) ∧
      ∀ᵐ P ∂(X.invariant : Measure X.states), ∀ᵐ s ∂m.ordinaryHaar, s ∉ A → bandMean X w s = 1/2 →
        ∀ᵐ x ∂expMeasure 1, weight (projectLaw m.ordinaryCoordinate P.1) m.ordinaryHaar c (x,s) = 1/2 ∧
          ¬ LayerCommon (projectLaw m.ordinaryCoordinate P.1) m.ordinaryHaar c (x,s) := by
  let H := m.ordinaryHaar.restrict Aᶜ
  have hwEq (P : X.states) : ∀ᵐ s ∂m.ordinaryHaar, ∀ᵐ x ∂expMeasure 1,
      w (P,x,s) = weight (projectLaw m.ordinaryCoordinate P.1) m.ordinaryHaar c (x,s) :=
    Measure.ae_ae_of_ae_prod (p := fun z : Phase × ℝ ↦ w (P,z.2,z.1) =
      weight (projectLaw m.ordinaryCoordinate P.1) m.ordinaryHaar c (z.2,z.1))
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (hw.2.2 P))
  have hbounded := ae_bounded_components m.ordinaryHaar F hstep hcF
  have hFc : F.Covariant H := hcF.mono fun _ ↦ ae_restrict_of_ae
  have hwc : WeightCovariant X H w := hcw.mono fun _ ↦ ae_restrict_of_ae
  obtain ⟨hle, heq⟩ := E197.dyadic_component_averaging_rigidity X H F w inferInstance hstep
    hFc hwc hw.1 hw.2.1 (by
      filter_upwards [hcommon, hbounded] with P hG hb
      apply (ae_restrict_iff' hA.compl).mpr
      filter_upwards [hG, hb, hF P, hlocal P, hwEq P] with s hs hbound hO hgeo hW hn
      have hproper : F.region P s ≠ Ioi 0 := fun h ↦ hn (hs.mpr (hgeo.1 (hO.symm.trans h)))
      refine ⟨hbound hproper, ?_, ?_⟩
      · rw [hO]
        exact strictMeans_congr hW hgeo.2.1
      · filter_upwards [hgeo.2.2, hW] with x hx he hnot
        exact he ▸ (hx (hO ▸ hnot)).1)
  refine ⟨hle, ?_⟩
  filter_upwards [heq] with P hP
  filter_upwards [(ae_restrict_iff' hA.compl).mp hP, hlocal P, hF P, hwEq P]
    with s hs hgeo hO hW hn he
  filter_upwards [hs hn he, hgeo.2.2, hW] with x hx htest hweight
  have hhalf := hweight.symm.trans hx.2
  exact ⟨hhalf, (htest (hO ▸ hx.1)).2 hhalf⟩

end
end Submission.Obl.E197__exists_mixed_residues_of_invariant_means

open Filter MeasureTheory ProbabilityTheory Set
open Submission.Lib.RankedDilation Submission.Lib.ResidueMeans Submission.Lib.OrdinaryRankSections
open Submission.Obl.E197__exists_mixed_residues_of_invariant_means

theorem Submission.E197.exists_mixed_residues_of_invariant_means : ∀ (e : Bool → ℕ → ℕ) (m : Submission.Lib.RankedDilation.Model) (X : Submission.Lib.RankedDilation.System), Submission.Lib.RankedDilation.AvoidingPartition e → Submission.Lib.RankedDilation.Model.Full m e → Submission.Lib.RankedDilation.Model.Maximal m e → Submission.Lib.RankedDilation.System.Retained X m e → (∀ P : X.states, ∃ (d : Submission.Lib.RankedDilation.Model) (i : ℕ → ℕ), Submission.Lib.RankedDilation.Model.Full d e ∧ Submission.Lib.RankedDilation.Model.Maximal d e ∧ Submission.Lib.RankedDilation.IsFactor d m i ∧ Submission.Lib.RankedDilation.projectLaw i d.law = P.1 ∧ Submission.Lib.RankedDilation.Model.Regular d ∧ Submission.Lib.RankedDilation.Model.WideBandExclusion d ∧ Submission.Lib.RankedDilation.Model.LayerExclusion d) → ∃ (c : Bool) (A : Set Submission.Lib.RankedDilation.Phase), Submission.Lib.RankedDilation.System.Mixed X m c A := by
  intro e m X hav hm _ hret hlift
  let : IsProbabilityMeasure m.ordinaryHaar := ordinaryHaar_probability hm.1
  let : IsProbabilityMeasure logBand := logBand_probability
  let W := jointWeight X m
  have hw (c : Bool) : IsOrdinaryWeight X m c (W c) := jointWeight_isOrdinaryWeight hm.1 hret c
  have hcw (c : Bool) := weightCovariant_of_isOrdinaryWeight hm.1 hret (hw c)
  choose A hA hcommon using exists_common_residues hm.1 hret
  have state (c : Bool) (P : X.states) :
      (∀ᵐ s ∂m.ordinaryHaar, SectionEstimates (projectLaw m.ordinaryCoordinate P.1) m.ordinaryHaar c s) ∧
      OrderedWeights (projectLaw m.ordinaryCoordinate P.1) m.ordinaryHaar c := by
    obtain ⟨d, i, hd, hmax, hi, he, hreg, hwide, _⟩ := hlift P
    rw [← he, ← ordinaryLaw_eq_of_factor hd.1 hi, ← ordinaryHaar_eq_of_factor hd.1 hm.1 hi]
    exact lift_estimates hav hd hmax hreg hwide c
  choose F hF using exists_band_family X m
  have hcF (c : Bool) : (F c).Covariant m.ordinaryHaar := by
    apply Eventually.of_forall
    intro P
    have hd := commonOpen_covariant hm.1 hret P c
    filter_upwards [hF c P, hF c (X.step P), hd] with s hs ht h
    rw [ht, hs, h]
  have hoff (c : Bool) := bounds_off_common (hA c) (hw c) hret.2.1.toMeasurePreserving
    (hcw c) (F c) (hcF c) (hF c) (hcommon c) (fun P ↦ (state c P).1)
  have hmem (c : Bool) := (hcommon c).mono fun _ hP ↦ hP.mono fun _ hs ↦ hs.mp
  apply mixed_of_mean_bounds hm.1 hlift A hA (fun c ↦ bandMean X (W c))
  · exact Eventually.of_forall (averagedWeight_add X m logBand)
  · intro c
    exact bandMean_le_on_common hm.1 hret (hA c) (hw c) (hmem c) (fun P ↦ (state c P).2)
  · exact fun c ↦ (hoff c).1
  · exact hmem
  · exact fun c ↦ (hoff c).2
