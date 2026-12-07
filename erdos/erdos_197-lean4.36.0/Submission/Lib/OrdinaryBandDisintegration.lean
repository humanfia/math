-- Adapted from: here:o032
import Submission.Lib.OrdinaryRankSections
import Submission.Lib.DyadicSections

/-! Disintegration of band rank laws through real sections and a characterization of common rank on positive bands. -/

namespace Submission.Lib.OrdinaryBandDisintegration

open Submission.Lib.RankedDilation Submission.Lib.OrdinaryRankSections
open Submission.Lib.RankComponents Submission.Lib.RankInheritance
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

noncomputable section

local instance (P : Law) (c : Bool) : IsFiniteMeasure (layerRanks P c) :=
  ((P : Measure Entry).restrict _).isFiniteMeasure_map _

local instance (P : Law) (c : Bool) (I : Set ℝ) : IsFiniteMeasure (bandRanks P c I) :=
  ((P : Measure Entry).restrict _).isFiniteMeasure_map _

local instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

/-- Band and layer disintegrations give the same mass on a rectangle. -/
private theorem band_eval_ae {Q : Law} {H : Measure Phase} [IsFiniteMeasure H]
    (hbase : Measure.map Prod.fst (Q : Measure Entry) = (expMeasure 1).prod H)
    (c : Bool) {I B : Set ℝ} (hI : MeasurableSet I) (hB : MeasurableSet B) :
    let b := bandRanks Q c I
    let k := layerRanks Q c
    ∀ᵐ s ∂H, b.fst.rnDeriv H s * b.condKernel s B =
      ∫⁻ x in I, k.fst.rnDeriv ((expMeasure 1).prod H) (x,s) * k.condKernel (x,s) B
        ∂expMeasure 1 := by
  let b := bandRanks Q c I
  let k := layerRanks Q c
  let base := (expMeasure 1).prod H
  have hble : b.fst ≤ H := bandRanks_fst_le (phase_marginal_of_base hbase)
  have hkle : k.fst ≤ base := by
    change Measure.map Prod.fst (Measure.map _ _) ≤ _
    rw [Measure.map_map measurable_fst (measurable_fst.prodMk measurable_snd.snd)]
    exact (Measure.map_mono Measure.restrict_le_self measurable_fst).trans_eq hbase
  let f (z : ℝ × Phase) := k.fst.rnDeriv base z * k.condKernel z B
  have hf : Measurable f := (Measure.measurable_rnDeriv _ _).mul (k.condKernel.measurable_coe hB)
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
    ((Measure.measurable_rnDeriv _ _).mul (b.condKernel.measurable_coe hB))
    (hf.lintegral_prod_left' (μ := (expMeasure 1).restrict I))
  intro S hS _
  change (∫⁻ s in S, b.fst.rnDeriv H s * b.condKernel s B ∂H) =
    ∫⁻ s in S, ∫⁻ x in I, f (x,s) ∂expMeasure 1 ∂H
  rw [setLIntegral_rnDeriv_mul hble.absolutelyContinuous (b.condKernel.measurable_coe hB).aemeasurable hS,
    ← setLIntegral_prod_symm f hf.aemeasurable]
  unfold f
  rw [setLIntegral_rnDeriv_mul hkle.absolutelyContinuous (k.condKernel.measurable_coe hB).aemeasurable
    (hI.prod hS), ← Measure.compProd_apply_prod hS hB, ← Measure.compProd_apply_prod (hI.prod hS) hB,
    Measure.disintegrate, Measure.disintegrate]
  change (bandRanks Q c I) (S ×ˢ B) = layerRanks Q c ((I ×ˢ S) ×ˢ B)
  rw [bandRanks, layerRanks, Measure.map_apply (measurable_fst.snd.prodMk measurable_snd.snd) (hS.prod hB),
    Measure.map_apply (measurable_fst.prodMk measurable_snd.snd) ((hI.prod hS).prod hB),
    Measure.restrict_apply ((measurable_fst.snd.prodMk measurable_snd.snd) (hS.prod hB)),
    Measure.restrict_apply ((measurable_fst.prodMk measurable_snd.snd) ((hI.prod hS).prod hB))]
  congr 1
  ext u
  change (_ ∧ _) ∧ _ ∧ _ ↔ ((_ ∧ _) ∧ _) ∧ _
  tauto

/-- For almost every phase, averaging any represented section over a band recovers its
conditional rank measure including its colour mass. The exceptional set is uniform in
the choice of section and in rank tests. -/
theorem band_eq_bind {Q : Law} {H : Measure Phase} [IsFiniteMeasure H]
    (hbase : Measure.map Prod.fst (Q : Measure Entry) = (expMeasure 1).prod H)
    (c : Bool) {I : Set ℝ} (hI : MeasurableSet I) :
    let b := bandRanks Q c I
    ∀ᵐ s ∂H, ∀ p : RankSection, Represents p Q H s →
      b.fst.rnDeriv H s • b.condKernel s = ((expMeasure 1).restrict I).bind (p c) := by
  let b := bandRanks Q c I
  let k := layerRanks Q c
  let base := (expMeasure 1).prod H
  have hfin : ∀ᵐ s ∂H, ∀ᵐ x ∂expMeasure 1, k.fst.rnDeriv base (x,s) < ⊤ :=
    Measure.ae_ae_of_ae_prod (p := fun z : Phase × ℝ ↦ k.fst.rnDeriv base z.swap < ⊤)
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (Measure.rnDeriv_lt_top k.fst base))
  filter_upwards [Measure.rnDeriv_lt_top b.fst H, hfin,
    band_eval_ae hbase c hI MeasurableSet.univ,
    ae_all_iff.mpr fun q : ℚ ↦ band_eval_ae hbase c hI (measurableSet_Iio (a := (q:ℝ)))]
    with s hs hfinite hmass hcuts p hrep
  have hreplace : ∀ᵐ x ∂expMeasure 1,
      p c x = k.fst.rnDeriv base (x,s) • k.condKernel (x,s) := by
    filter_upwards [hrep c, hfinite] with x hx hfin
    change p c x = ENNReal.ofReal (k.fst.rnDeriv base (x,s)).toReal • k.condKernel (x,s) at hx
    rwa [ENNReal.ofReal_toReal hfin.ne] at hx
  have apply_bind (B : Set ℝ) (hm : MeasurableSet B) :
      ((expMeasure 1).restrict I).bind (p c) B =
        ∫⁻ x in I, k.fst.rnDeriv base (x,s) * k.condKernel (x,s) B ∂expMeasure 1 := by
    rw [Measure.bind_apply hm (p c).measurable.aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hreplace] with x hx
    simp only [hx, smul_apply, smul_eq_mul]
  have : IsFiniteMeasure (b.fst.rnDeriv H s • b.condKernel s) := ⟨by
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact hs⟩
  apply ext_of_generate_finite _ Real.borel_eq_generateFrom_Iio_rat Real.isPiSystem_Iio_rat
  · intro B hB
    obtain ⟨q, rfl⟩ := mem_iUnion.mp hB
    rw [apply_bind _ measurableSet_Iio]
    exact hcuts q
  · rw [apply_bind _ MeasurableSet.univ]
    exact hmass

/-- The colour is present if its real section has positive mass somewhere up to
null sets on the band. -/
def Present (p : RankSection) (c : Bool) (I : Set ℝ) : Prop :=
  ¬ ∀ᵐ x ∂volume.restrict I, p c x univ = 0

theorem band_characterization {Q : Law} {H : Measure Phase} [IsFiniteMeasure H]
    (hbase : Measure.map Prod.fst (Q : Measure Entry) = (expMeasure 1).prod H)
    (c : Bool) {I : Set ℝ} (hI : MeasurableSet I) (hpos : I ⊆ Ioi 0) :
    ∀ᵐ s ∂H, ∀ p : RankSection, Represents p Q H s →
      (s ∉ absent Q H c I ↔ Present p c I) ∧
      (s ∈ common Q H c I ↔ Present p c I ∧ p.IsConstantRankOn c I) := by
  let b := bandRanks Q c I
  filter_upwards [band_eq_bind hbase c hI] with s hs p hrep
  have hsame (P : ℝ → Prop) :
      (∀ᵐ x ∂(expMeasure 1).restrict I, P x) ↔ ∀ᵐ x ∂volume.restrict I, P x := by
    rw [ae_restrict_iff' hI, ae_restrict_iff' hI]
    constructor
    · intro h
      have h' := Submission.Lib.DyadicSections.positiveVolume_ac_exp.ae_le h
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp h'] with x hx hmem
      exact hx (hpos hmem) hmem
    · intro h
      exact (withDensity_absolutelyContinuous (volume : Measure ℝ) (exponentialPDF 1)).ae_le h
  have hzero (B : Set ℝ) (hB : MeasurableSet B) :
      b.fst.rnDeriv H s * b.condKernel s B = 0 ↔ ∀ᵐ x ∂volume.restrict I, p c x B = 0 := by
    have he := congrArg (fun ν : Measure ℝ ↦ ν B) (hs p hrep)
    change b.fst.rnDeriv H s * b.condKernel s B = _ at he
    rw [he, Measure.bind_apply hB (p c).measurable.aemeasurable,
      lintegral_eq_zero_iff ((p c).measurable_coe hB)]
    exact hsame _
  have hmass : b.fst.rnDeriv H s ≠ 0 ↔ Present p c I := by
    simpa only [measure_univ, mul_one, Present, ne_eq] using not_congr (hzero univ .univ)
  refine ⟨hmass, ?_⟩
  constructor
  · rintro ⟨hpos, v, hv⟩
    refine ⟨hmass.mp hpos.ne', v, (hzero _ (measurableSet_singleton v).compl).mp ?_⟩
    have hnull : b.condKernel s {v}ᶜ = 0 := hv
    rw [hnull, mul_zero]
  · rintro ⟨hp, v, hv⟩
    have hd := hmass.mpr hp
    exact ⟨pos_iff_ne_zero.mpr hd, v,
      (mul_eq_zero.mp ((hzero _ (measurableSet_singleton v).compl).mpr hv)).resolve_left hd⟩

end
end Submission.Lib.OrdinaryBandDisintegration
