import Submission.Lib.OrdinaryBandDisintegration
import Submission.Lib.SectionRankStability.RealSupports
import Submission.Lib.ResidueMeans
import Submission.Obl.E197__half_arc_at_two_varying_ranks.Packing.ProgressionReflection
import Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.Labels

namespace Submission.Obl.E197__ordinary_weights_outside_common_rank_intervals

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal Pointwise
open Submission.Lib SectionRankStability RankedDilation RankComponents OrdinaryRankSections ResidueMeans
noncomputable section

private abbrev plane : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
private abbrev μ := expMeasure 1
local instance : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure one_pos
local instance (P : Law) (c : Bool) : IsFiniteMeasure (layerRanks P c) :=
  ((P : Measure Entry).restrict _).isFiniteMeasure_map _
local instance (P : Law) (c : Bool) (I : Set ℝ) : IsFiniteMeasure (bandRanks P c I) :=
  ((P : Measure Entry).restrict _).isFiniteMeasure_map _

theorem exp_ac_pos : μ ≪ volume.restrict (Ioi (0 : ℝ)) := by
  rw [show μ = _ from
    Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.expMeasure_eq_withDensity 1]
  exact withDensity_absolutelyContinuous _ _

private theorem exp_ac : μ ≪ volume :=
  exp_ac_pos.trans Measure.restrict_le_self.absolutelyContinuous

private theorem positive_triples {E : Set ℝ} (hm : MeasurableSet E) (hE : 0 < volume E) :
    0 < plane {q | q.1 ∈ E ∧ q.2 ∈ E ∧ 2*q.2-q.1 ∈ E} := by
  apply (Submission.Obl.E197__half_arc_at_two_varying_ranks.measure_pos_prod_progressionReflection
    volume hm hE).trans_le
  apply measure_mono
  intro q hq
  exact ⟨hq.1, hq.2.1, by simpa only [two_mul, Submission.Obl.E197__half_arc_at_two_varying_ranks.progressionReflection] using hq.2.2.1⟩

private theorem level_avoids_competing_support {T B : Set ℝ} (hT : MeasurableSet T)
    (hB : MeasurableSet B)
    (href : ∀ᵐ q ∂plane, q.1 ∈ T → q.2 ∈ T → 2*q.2-q.1 ∉ B) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ T → x ∉ realSupport B := by
  have hzero := overlap_null_on_support hT hT hB href
  let E := T ∩ realSupport B
  have hE : MeasurableSet E := hT.inter Measure.isClosed_support.measurableSet
  suffices h : volume E = 0 from (measure_eq_zero_iff_ae_notMem.mp h).mono
    fun x hx h₁ h₂ ↦ hx ⟨h₁,h₂⟩
  by_contra h
  apply (positive_triples hE (pos_iff_ne_zero.mpr h)).ne'
  apply measure_eq_zero_iff_ae_notMem.mpr
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr
  · refine Eventually.of_forall fun x ↦ ?_
    by_cases hx : x ∈ E
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hzero x hx.2)] with y hy hmem
      exact hy ⟨hmem.2.1.1,hmem.2.2.1⟩
    · exact .of_forall fun _ hh ↦ hx hh.1
  · exact ((measurable_fst hE).inter ((measurable_snd hE).inter
      (hE.preimage (by fun_prop : Measurable fun q : ℝ × ℝ ↦ 2*q.2-q.1)))).compl

private def heavyLevel (p : RankSection) (c : Bool) (r : ℝ) :=
  {x : ℝ | 0 < x ∧ (1:ℝ≥0∞)/2 ≤ p c x univ ∧ p c x {r}ᶜ = 0}

private def otherRanks (p : RankSection) (c : Bool) (r : ℝ) :=
  {x : ℝ | 0 < x ∧ p c x {r}ᶜ ≠ 0}

private theorem heavy_closed {p : RankSection} (h : p.HasReflectionInequality)
    (hs : p.HasStrictReflectionInequality) (c : Bool) (r : ℝ) :
    ∀ᵐ q ∂plane, q.1 ∈ heavyLevel p c r → q.2 ∈ heavyLevel p c r →
      2*q.2-q.1 ∉ otherRanks p c r := by
  filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae (h c r),
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae (hs c r)] with q hq hqs h₁ h₂ h₃
  have hle := hq h₂.1 h₁.1 h₃.1 h₂.2.2 h₁.2.2 h₃.2
  let a := p c q.2 univ
  let b := p c q.1 univ
  have hab : a + b ≤ 1 := hle
  have ha : 1/2 ≤ a := h₂.2.1
  have hb : 1/2 ≤ b := h₁.2.1
  have hh : (1:ℝ≥0∞)/2 + 1/2 = 1 := ENNReal.add_halves _
  have fin : (1:ℝ≥0∞)/2 ≠ ⊤ := by norm_num
  have ha' : a = 1/2 := le_antisymm (le_of_not_gt fun hh' ↦
    (hh ▸ ((ENNReal.add_lt_add_right fin hh').trans_le (add_le_add_right hb a))).not_ge hab) ha
  have hb' : b = 1/2 := by
    apply le_antisymm _ hb
    by_contra! hh'
    rw [add_comm] at hab
    exact (hh ▸ ((ENNReal.add_lt_add_right fin hh').trans_le (add_le_add_right ha b))).not_ge hab
  have hsmall : (1:ℝ≥0∞)/2 ∈ Ioo 0 1 := by constructor <;> norm_num
  have hlt : a+b < 1 := hqs h₂.1 h₁.1 h₃.1 h₂.2.2 h₁.2.2 h₃.2
    (show a ∈ Ioo 0 1 from ha' ▸ hsmall) (show b ∈ Ioo 0 1 from hb' ▸ hsmall)
  rw [ha',hb',hh] at hlt
  exact lt_irrefl _ hlt

/-- On a fixed heavy rank level, almost every site has a positive rational band
carrying that rank, whenever the kernel band formula holds. -/
theorem heavy_mem_commonOpen {P : Law} {H : Measure Phase} {s : Phase} {p : RankSection}
    {c : Bool} (h : p.HasReflectionInequality) (hs : p.HasStrictReflectionInequality)
    (hbands : ∀ a b : ℚ, ∀ B : Set ℝ, MeasurableSet B →
      let ρ := bandRanks P c (Ioo (a : ℝ) b)
      ρ.fst.rnDeriv H s * ρ.condKernel s B =
        ∫⁻ x in Ioo (a : ℝ) b, p c x B ∂μ)
    (r : ℝ) :
    ∀ᵐ x ∂μ, x ∈ heavyLevel p c r → x ∈ commonOpen P H c s := by
  let T := heavyLevel p c r
  let B := otherRanks p c r
  have hm := (p c).measurable_coe (measurableSet_singleton r).compl
  have hT : MeasurableSet T := (measurableSet_Ioi (a := (0:ℝ))).inter
    ((measurableSet_le (measurable_const (a := (1:ℝ≥0∞)/2)) ((p c).measurable_coe .univ)).inter
      (hm (measurableSet_singleton 0)))
  have hB : MeasurableSet B := (measurableSet_Ioi (a := (0:ℝ))).inter (hm (measurableSet_singleton 0)).compl
  have hout := exp_ac.ae_le (level_avoids_competing_support hT hB (heavy_closed h hs c r))
  have hin : ∀ᵐ x ∂μ, x ∈ T → x ∈ (μ.restrict T).support :=
    (ae_restrict_iff' hT).mp Measure.support_mem_ae
  filter_upwards [hout, hin] with x hx hx' hxt
  have hopen : IsOpen (Ioi (0:ℝ) ∩ (realSupport B)ᶜ) :=
    isOpen_Ioi.inter Measure.isClosed_support.isOpen_compl
  obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hopen.mem_nhds (show x ∈ _ from ⟨hxt.1,hx hxt⟩))
  obtain ⟨a, ha, hax⟩ := exists_rat_btwn (max_lt hlu.1 hxt.1)
  obtain ⟨b, hxb, hb⟩ := exists_rat_btwn hlu.2
  let I := Ioo (a:ℝ) (b:ℝ)
  have hI : x ∈ I := ⟨hax,hxb⟩
  have hband : I ⊆ Ioi (0:ℝ) ∩ (realSupport B)ᶜ :=
    (Ioo_subset_Ioo ((le_max_left ..).trans ha.le) hb.le).trans hsub
  have hpos := (Measure.mem_support_iff_forall _).mp (hx' hxt) I (isOpen_Ioo.mem_nhds hI)
  rw [Measure.restrict_apply measurableSet_Ioo] at hpos
  have nonzero : (∫⁻ x in I, p c x univ ∂μ) ≠ 0 := by
    intro hz
    have hall := (ae_restrict_iff' measurableSet_Ioo).mp
      ((lintegral_eq_zero_iff ((p c).measurable_coe .univ)).mp hz)
    apply hpos.ne'
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hall] with y hy hh
    have hle := hh.2.2.1
    rw [hy hh.1] at hle
    norm_num at hle
  let ρ := bandRanks P c I
  have mass : ρ.fst.rnDeriv H s ≠ 0 := by
    simpa [← hbands a b univ .univ, ρ, I] using nonzero
  refine ⟨a,b,by exact_mod_cast (le_max_right ..).trans_lt ha,hI,mass.pos,r,?_⟩
  have hBs : ∀ᵐ y ∂μ, y ∈ B → y ∈ realSupport B :=
    exp_ac.ae_le ((ae_restrict_iff' hB).mp Measure.support_mem_ae)
  have hzero : (∫⁻ x in I, p c x {r}ᶜ ∂μ) = 0 := by
    apply (lintegral_eq_zero_iff hm).mpr
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [hBs] with y hy hyI
    by_contra hdiff
    exact (hband hyI).2 (hy ⟨(hband hyI).1,hdiff⟩)
  simpa using measure_eq_zero_iff_ae_notMem.mp <|
    (mul_eq_zero.mp ((hbands a b _ (measurableSet_singleton _).compl).trans hzero)).resolve_left mass

/-- Reduction to the two single-layer assertions. The exceptional set for the
rational bands is chosen before quantifying over represented rank sections. -/
theorem section_estimate {P : Law} {H : Measure Phase} [IsFiniteMeasure H]
    (hb : Measure.map Prod.fst (P : Measure Entry) = μ.prod H)
    (hmodels : ∀ᵐ s ∂H, ∀ c : Bool, ∃ D : Set ℝ, D.Countable ∧
      ∀ᵐ x ∂μ, (1/2 < weight P H c (x,s) → LayerCommon P H c (x,s)) ∧
        (0 < weight P H c (x,s) → LayerCommon P H c (x,s) →
          ∃ r ∈ D, ∀ᵐ y ∂(layerRanks P c).condKernel (x,s), y = r)) :
    ∀ᵐ s ∂H, ∀ p : RankSection, Represents p P H s → p.HasReflectionInequality →
      p.HasStrictReflectionInequality → ∀ c : Bool, ∀ᵐ x ∂μ, x ∉ commonOpen P H c s →
        weight P H c (x,s) ≤ 1/2 ∧ (weight P H c (x,s) = 1/2 → ¬ LayerCommon P H c (x,s)) := by
  filter_upwards [hmodels, ae_all_iff.mpr fun c ↦ ae_all_iff.mpr fun a : ℚ ↦
    ae_all_iff.mpr fun b : ℚ ↦ OrdinaryBandDisintegration.band_eq_bind hb c
      (measurableSet_Ioo (a := (a:ℝ)) (b := (b:ℝ)))] with s hD hband p hp hr hs c
  obtain ⟨D,hcount,hcov⟩ := hD c
  have good (v : ℝ) := heavy_mem_commonOpen (P := P) (H := H) (s := s) (c := c) hr hs
    (fun a b B hB ↦ by
      have he := congrArg (fun ν : Measure ℝ ↦ ν B) (hband c a b p hp)
      simpa only [smul_apply, smul_eq_mul, Measure.bind_apply hB (p c).measurable.aemeasurable]
        using he) v
  filter_upwards [hcov, hp c, (ae_ball_iff hcount).mpr (fun v _ ↦ good v),
    exp_ac_pos.ae_le (ae_restrict_mem measurableSet_Ioi)] with x hmodels hrepr hv hx hn
  have no (hw : 1/2 ≤ weight P H c (x,s)) (hl : LayerCommon P H c (x,s)) : False := by
    obtain ⟨v,hvD,hpure⟩ := hmodels.2 (lt_of_lt_of_le (by norm_num) hw) hl
    apply hn (hv v hvD ?_)
    refine ⟨hx, ?_, ?_⟩
    · rw [hrepr, smul_apply, measure_univ, smul_eq_mul, mul_one]
      exact (show (1:ℝ≥0∞)/2 = ENNReal.ofReal (1/2) by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num) ▸ ENNReal.ofReal_le_ofReal hw
    · have hzero : (layerRanks P c).condKernel (x,s) {v}ᶜ = 0 := hpure
      rw [hrepr, smul_apply, hzero, smul_zero]
  exact ⟨le_of_not_gt fun hw ↦ no hw.le (hmodels.1 hw), fun he ↦ no he.ge⟩

end
end Submission.Obl.E197__ordinary_weights_outside_common_rank_intervals
