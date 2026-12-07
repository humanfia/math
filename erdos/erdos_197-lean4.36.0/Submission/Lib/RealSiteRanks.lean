-- Adapted from: here:o015
import Submission.Lib.FullRankSections
import Submission.Lib.SectionRankStability
import Submission.Lib.DyadicSections

/-! Real sections of a measured colour graph detect absent phases and stable ranks.
Ranks identified on initial bands survive origin promotion. -/

namespace Submission.Lib.RealSiteRanks

open Filter Set MeasureTheory ProbabilityTheory
open Submission.Lib.RankedDilation Submission.Lib.RankInheritance
open Submission.Lib.SectionRankStability Submission.Lib.FullRankSections
open scoped ENNReal
noncomputable section

private theorem measurable_weight {P : Law} {H : Measure Phase} {c : Bool} :
    Measurable (weight P H c) := (Measure.measurable_rnDeriv _ _).ennreal_toReal

/-- Tests on the base of the measured colour entries are equivalent to tests at
positive-weight sites on almost every real section. -/
theorem ae_colour_sites_iff {P : Law} {H : Measure Phase} [IsFiniteMeasure H]
    (hbase : Measure.map Prod.fst (P : Measure Entry) = (expMeasure 1).prod H)
    {c : Bool} {Q : ℝ × Phase → Prop} (hQ : MeasurableSet {z | Q z}) :
    (∀ᵐ w ∂(P : Measure Entry), w.2.1 = c → Q w.1) ↔
      ∀ᵐ p ∂H, ∀ᵐ x ∂expMeasure 1, 0 < weight P H c (x,p) → Q (x,p) := by
  let μ := (expMeasure 1).prod H
  let ν := (P : Measure Entry).restrict {w | w.2.1 = c}
  let ρ := Measure.map Prod.fst ν
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let : IsFiniteMeasure ρ := ν.isFiniteMeasure_map _
  have hac : ρ ≪ μ := by
    apply Measure.absolutelyContinuous_of_le
    change Measure.map Prod.fst _ ≤ _
    rw [← show (P : Measure Entry).map Prod.fst = μ from hbase]
    exact Measure.map_mono Measure.restrict_le_self measurable_fst
  have hw (z : ℝ × Phase) : weight P H c z = (ρ.rnDeriv μ z).toReal := by
    change (((layerRanks P c).map Prod.fst).rnDeriv μ z).toReal = _
    rw [layerRanks, Measure.map_map measurable_fst (measurable_fst.prodMk measurable_snd.snd)]
    rfl
  have he : (∀ᵐ w ∂(P : Measure Entry), w.2.1 = c → Q w.1) ↔ ∀ᵐ z ∂ρ, Q z :=
    (ae_restrict_iff' (measurable_snd.fst (measurableSet_singleton c))).symm.trans
      (ae_map_iff measurable_fst.aemeasurable hQ).symm
  have ht : MeasurableSet {z : ℝ × Phase | 0 < weight P H c z → Q z} :=
    (measurableSet_lt measurable_const measurable_weight).imp hQ
  have hswap : (∀ᵐ z ∂μ, 0 < weight P H c z → Q z) ↔
      ∀ᵐ p ∂H, ∀ᵐ x ∂expMeasure 1, 0 < weight P H c (x,p) → Q (x,p) :=
    (Measure.ae_prod_iff_ae_ae ht).trans (Measure.ae_ae_comm (p := fun x p ↦
      0 < weight P H c (x,p) → Q (x,p)) ht)
  refine he.trans (Iff.trans ?_ hswap)
  constructor
  · intro h
    filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae μ h] with z hz hpos
    exact hz (fun hzero ↦ by simp [hw, hzero] at hpos)
  · intro h
    filter_upwards [hac.ae_le h, Measure.rnDeriv_pos hac, hac.ae_le (Measure.rnDeriv_lt_top ρ μ)]
      with z hz hp ht
    apply hz
    rw [hw]
    exact ENNReal.toReal_pos hp.ne' ht.ne

private local instance (P : Law) (c : Bool) (I : Set ℝ) : IsFiniteMeasure (bandRanks P c I) :=
  ((P : Measure Entry).restrict _).isFiniteMeasure_map _

/-- At almost every phase the conditional rank law and the positive-weight
sites in a band satisfy the same measurable rank test. -/
theorem ae_band_test_on_sites {P : Law} {H : Measure Phase} [IsFiniteMeasure H]
    (hbase : Measure.map Prod.fst (P : Measure Entry) = (expMeasure 1).prod H)
    {c : Bool} {L : ℝ × Phase → ℝ} (hL : Measurable L) (hg : OnGraph P c L)
    {I B : Set ℝ} (hI : MeasurableSet I) (hB : MeasurableSet B) :
    ∀ᵐ p ∂H, (∀ᵐ x ∂expMeasure 1, x ∈ I → 0 < weight P H c (x,p) → L (x,p) ∈ B) ↔
      (p ∉ absent P H c I → ∀ᵐ v ∂(bandRanks P c I).condKernel p, v ∈ B) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let ρ := bandRanks P c I
  have hac : ρ.fst ≪ H := (bandRanks_fst_le (phase_marginal_of_base hbase)).absolutelyContinuous
  let left := {p : Phase | ∀ᵐ x ∂expMeasure 1,
    x ∈ I → 0 < weight P H c (x,p) → L (x,p) ∈ B}
  let right := {p : Phase | p ∉ absent P H c I → ∀ᵐ v ∂ρ.condKernel p, v ∈ B}
  have hleft : MeasurableSet left := by
    simp only [left, ae_iff]
    exact (measurable_measure_prodMk_right (((measurable_fst hI).imp
      ((measurableSet_lt measurable_const measurable_weight).imp (hL hB))).compl))
      (measurableSet_singleton 0)
  have hright : MeasurableSet right := by
    simp only [right, ae_iff]
    exact measurableSet_absent.compl.imp
      ((ρ.condKernel.measurable_coe hB.compl) (measurableSet_singleton 0))
  have test (S : Set Phase) (hS : MeasurableSet S) : S ≤ᵐ[H] left ↔ S ≤ᵐ[H] right := by
    have hsites := ae_colour_sites_iff (c := c) hbase (Q := fun z ↦
      z.1 ∈ I → z.2 ∈ S → L z ∈ B) ((measurable_fst hI).imp ((measurable_snd hS).imp (hL hB)))
    have hband := ae_band_iff (P := P) (c := c) (Q := fun pr ↦ pr.1 ∈ S → pr.2 ∈ B)
      ((measurable_fst hS).imp (measurable_snd hB)) hI
    constructor
    · intro h
      have hs : ∀ᵐ p ∂H, ∀ᵐ x ∂expMeasure 1, 0 < weight P H c (x,p) →
          x ∈ I → p ∈ S → L (x,p) ∈ B := by
        filter_upwards [h] with p hp
        by_cases hmem : p ∈ S
        · exact (hp hmem).mono fun x hx hw hi _ ↦ hx hi hw
        · exact .of_forall fun _ _ _ hs ↦ (hmem hs).elim
      have he := hsites.mpr hs
      have hb : ∀ᵐ p ∂ρ.fst, ∀ᵐ v ∂ρ.condKernel p, p ∈ S → v ∈ B := by
        apply hband.mp
        filter_upwards [he,hg] with w hw hw' ⟨hI',hc⟩ hs
        rw [hw' hc]
        exact hw hc hI' hs
      filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae H hb] with p hp hs hne
      exact (hp hne).mono fun _ hv ↦ hv hs
    · intro h
      have hb : ∀ᵐ p ∂ρ.fst, ∀ᵐ v ∂ρ.condKernel p, p ∈ S → v ∈ B := by
        filter_upwards [hac.ae_le h,Measure.rnDeriv_pos hac] with p hp hpos
        by_cases hs : p ∈ S
        · exact ((hp hs) hpos.ne').mono fun _ hv _ ↦ hv
        · exact .of_forall fun _ hmem ↦ (hs hmem).elim
      have he := hband.mpr hb
      have hs : ∀ᵐ w ∂(P : Measure Entry), w.2.1 = c → w.1.1 ∈ I → w.1.2 ∈ S → L w.1 ∈ B := by
        filter_upwards [he,hg] with w hw hw' hc hi hs
        rw [← hw' hc]
        exact hw ⟨hi,hc⟩ hs
      filter_upwards [hsites.mp hs] with p hp hmem
      exact hp.mono fun x hx hi hw ↦ hx hw hi hmem
  exact ((test left hleft).mp (by rfl)).and ((test right hright).mpr (by rfl)) |>.mono
    fun p hp ↦ ⟨hp.1,hp.2⟩

private theorem ae_exp_one_iff_positive {Q : ℝ → Prop} :
    (∀ᵐ x ∂expMeasure 1, Q x) ↔ ∀ᵐ x ∂(volume : Measure ℝ), 0 < x → Q x := by
  refine ⟨fun h ↦ (ae_restrict_iff' measurableSet_Ioi).mp
    (Submission.Lib.DyadicSections.positiveVolume_ac_exp.ae_le h), ?_⟩
  intro h
  change ∀ᵐ x ∂volume.withDensity (exponentialPDF 1), Q x
  rw [ae_withDensity_iff (f := exponentialPDF 1) (measurable_exponentialPDFReal 1).ennreal_ofReal]
  filter_upwards [h,(volume : Measure ℝ).ae_ne 0] with x hx hx0 hd
  exact hx (lt_of_le_of_ne (le_of_not_gt (fun hn ↦ hd (exponentialPDF_of_neg hn))) hx0.symm)

/-- The support of a real section detects absence and tests its conditional
rank against every real value at once. -/
theorem ae_sites_characterize_band {P : Law} {H : Measure Phase} [IsFiniteMeasure H]
    (hbase : Measure.map Prod.fst (P : Measure Entry) = (expMeasure 1).prod H)
    {c : Bool} {L : ℝ × Phase → ℝ} (hL : Measurable L) (hg : OnGraph P c L)
    {I : Set ℝ} (hI : MeasurableSet I) :
    ∀ᵐ p ∂H, (p ∈ absent P H c I ↔ volume (I ∩ sites P H c p) = 0) ∧
      ∀ r : ℝ, (∀ᵐ x ∂(volume : Measure ℝ), x ∈ I → x ∈ sites P H c p → L (x,p) = r) ↔
        (p ∉ absent P H c I → ∀ᵐ v ∂(bandRanks P c I).condKernel p, v = r) := by
  classical
  let B (q : ℚ) (b : Bool) := {x : ℝ | (q : ℝ) < x ↔ b = true}
  have hm (q : ℚ) (b : Bool) : MeasurableSet (B q b) :=
    (measurableSet_lt measurable_const measurable_id).iff (MeasurableSet.const _)
  have test (D : Set ℝ) (hD : MeasurableSet D) :
      ∀ᵐ p ∂H, (∀ᵐ x ∂(volume : Measure ℝ), x ∈ I → x ∈ sites P H c p → L (x,p) ∈ D) ↔
        (p ∉ absent P H c I → ∀ᵐ v ∂(bandRanks P c I).condKernel p, v ∈ D) := by
    filter_upwards [ae_band_test_on_sites hbase hL hg hI hD] with p hp
    rw [ae_exp_one_iff_positive] at hp
    refine Iff.trans ?_ hp
    exact ⟨fun h ↦ h.mono fun x hx hpos hi hw ↦ hx hi ⟨hpos,hw⟩,
      fun h ↦ h.mono fun x hx hi hs ↦ hx hs.1 hi hs.2⟩
  filter_upwards [test ∅ MeasurableSet.empty,
    ae_all_iff.mpr fun q : ℚ ↦ ae_all_iff.mpr fun b : Bool ↦ test (B q b) (hm q b)] with p hzero hcut
  constructor
  · constructor
    · intro hab
      apply measure_eq_zero_iff_ae_notMem.mpr
      exact (hzero.mpr fun hn ↦ (hn hab).elim).mono fun x hx hxI ↦ hx hxI.1 hxI.2
    · intro hz
      by_contra hn
      have he := hzero.mp ((measure_eq_zero_iff_ae_notMem.mp hz).mono
        fun x hx hi hs ↦ (hx ⟨hi,hs⟩).elim) hn
      obtain ⟨_,hv⟩ := he.exists
      exact hv
  · intro r
    constructor
    · intro h hn
      have hc (q : ℚ) : ∀ᵐ v ∂(bandRanks P c I).condKernel p, (q:ℝ) < v ↔ (q:ℝ) < r := by
        have hw := (hcut q (decide ((q:ℝ) < r))).mp (h.mono fun x hx hi hs ↦ by
          simp [B, hx hi hs]) hn
        simpa [B] using hw
      exact (ae_all_iff.mpr hc).mono fun v hv ↦ eq_of_forall_rat_lt_iff_lt hv
    · intro h
      have hc (q : ℚ) : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ I → x ∈ sites P H c p →
          ((q:ℝ) < L (x,p) ↔ (q:ℝ) < r) := by
        have hw := (hcut q (decide ((q:ℝ) < r))).mpr (fun hn ↦ (h hn).mono fun v hv ↦ by
          simp [B,hv])
        simpa [B] using hw
      exact (ae_all_iff.mpr hc).mono fun x hx hi hs ↦ eq_of_forall_rat_lt_iff_lt
        (fun q ↦ hx q hi hs)

/-- Stable phases have the canonical band rank at almost every supported
site. A constant supported section in the band is stable. -/
theorem ae_stable_site_rank {P : Law} {H : Measure Phase} [IsFiniteMeasure H]
    (hbase : Measure.map Prod.fst (P : Measure Entry) = (expMeasure 1).prod H)
    {c : Bool} {L : ℝ × Phase → ℝ} (hL : Measurable L) (hg : OnGraph P c L)
    {I : Set ℝ} (hI : MeasurableSet I) :
    ∀ᵐ p ∂H, (p ∈ stable P H c I → ∀ᵐ x ∂(volume : Measure ℝ),
      x ∈ I → x ∈ sites P H c p → L (x,p) = bandRankField P c I p) ∧
      (∀ r : ℝ, (∀ᵐ x ∂(volume : Measure ℝ), x ∈ I → x ∈ sites P H c p → L (x,p) = r) →
        p ∈ stable P H c I) := by
  filter_upwards [ae_sites_characterize_band hbase hL hg hI] with p hp
  refine ⟨fun hs ↦ (hp.2 _).mpr fun hn ↦ ae_eq_bandRankField ((hs.resolve_left hn).2), ?_⟩
  intro r hr
  by_cases hn : p ∈ absent P H c I
  · exact Or.inl hn
  · exact Or.inr ⟨pos_iff_ne_zero.mpr hn,r,(hp.2 r).mp hr hn⟩

/-- Promotion from a rational initial interval retains the rank seen there
whenever the colour has positive mass on the full axis. -/
theorem ae_promote_site_rank {P : Law} {H : Measure Phase} [IsFiniteMeasure H]
    (hbase : Measure.map Prod.fst (P : Measure Entry) = (expMeasure 1).prod H)
    (hprom : ∀ b : ℚ, 0 < b → Inherits P P H (Ioo 0 (b : ℝ)))
    {c : Bool} {L : ℝ × Phase → ℝ} (hL : Measurable L) (hg : OnGraph P c L) :
    ∀ᵐ p ∂H, ∀ (b : ℚ), 0 < b → ∀ r : ℝ,
      (∀ᵐ x ∂(volume : Measure ℝ).restrict (Ioo 0 (b:ℝ)), x ∈ sites P H c p → L (x,p) = r) →
      p ∈ stable P H c univ ∧ (p ∉ absent P H c univ → bandRankField P c univ p = r) := by
  apply ae_all_iff.mpr
  intro b
  by_cases hb : 0 < b
  · let I := Ioo 0 (b:ℝ)
    filter_upwards [ae_stable_site_rank hbase hL hg (I := I) measurableSet_Ioo,
      ae_sites_characterize_band hbase hL hg (I := I) measurableSet_Ioo, hprom b hb c,
      ae_stable_site_rank hbase hL hg MeasurableSet.univ] with p hstab hband hpromote hall _ r hr
    have he := (ae_restrict_iff' measurableSet_Ioo).mp hr
    have hs := hpromote.2 (hstab.2 r he)
    refine ⟨hs,fun hseen ↦ ?_⟩
    have hn : volume (I ∩ sites P H c p) ≠ 0 := fun h ↦ hseen (hpromote.1 (hband.1.mpr h))
    by_contra hne
    apply hn
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [he,hall.1 hs] with x hx hy ⟨hi,hw⟩
    exact hne ((hy (mem_univ x) hw).symm.trans (hx hi hw))
  · exact .of_forall fun _ h ↦ (hb h).elim

private local instance (P : Law) (c : Bool) : IsFiniteMeasure (layerRanks P c) :=
  ((P : Measure Entry).restrict _).isFiniteMeasure_map _

/-- A measured rank graph determines the full conditional rank kernel
at positive-weight sites. -/
theorem ae_layer_dirac_of_graph {P : Law} {H : Measure Phase} [IsFiniteMeasure H]
    {c : Bool} {L : ℝ × Phase → ℝ} (hL : Measurable L) (hg : OnGraph P c L) :
    ∀ᵐ z ∂(expMeasure 1).prod H, 0 < weight P H c z →
      (layerRanks P c).condKernel z = Measure.dirac (L z) := by
  let ρ := layerRanks P c
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hset : MeasurableSet {v : (ℝ × Phase) × ℝ | v.2 = L v.1} :=
    measurableSet_eq_fun measurable_snd (hL.comp measurable_fst)
  have h : ∀ᵐ z ∂ρ.fst, ∀ᵐ r ∂ρ.condKernel z, r = L z := by
    apply (Measure.ae_compProd_iff hset).mp
    rw [Measure.disintegrate]
    exact (ae_map_iff (measurable_fst.prodMk measurable_snd.snd).aemeasurable hset).mpr
      ((ae_restrict_iff' (measurable_snd.fst (measurableSet_singleton c))).mpr hg)
  filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae ((expMeasure 1).prod H) h] with z hz hw
  have hne : ρ.fst.rnDeriv ((expMeasure 1).prod H) z ≠ 0 := by
    intro he
    change 0 < (ρ.fst.rnDeriv ((expMeasure 1).prod H) z).toReal at hw
    simp [he] at hw
  have hmap := Measure.map_congr (mβ := borel ℝ) (show id =ᵐ[ρ.condKernel z] fun _ ↦ L z from hz hne)
  simpa using hmap

end
end Submission.Lib.RealSiteRanks
