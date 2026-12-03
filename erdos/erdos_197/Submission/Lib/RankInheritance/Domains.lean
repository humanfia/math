-- Adapted from: here:o009
import Submission.Lib.RankedDilation

namespace Submission.Lib.RankInheritance

open Submission.Lib.RankedDilation
open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
noncomputable section

variable {P : Law} {haar : Measure Phase} {c : Bool} {I : Set ℝ}

local instance (P : Law) (c : Bool) (I : Set ℝ) : IsFiniteMeasure (bandRanks P c I) :=
  ((P : Measure Entry).restrict _).isFiniteMeasure_map _

def bandRankField (P : Law) (c : Bool) (I : Set ℝ) (p : Phase) : ℝ :=
  ∫ r, r ∂(bandRanks P c I).condKernel p

theorem measurable_bandRankField : Measurable (bandRankField P c I) :=
  (stronglyMeasurable_id.integral_kernel (κ := (bandRanks P c I).condKernel)).measurable

theorem ae_eq_bandRankField {p : Phase} (h : ∃ t : ℝ, ∀ᵐ r ∂(bandRanks P c I).condKernel p, r = t) :
    ∀ᵐ r ∂(bandRanks P c I).condKernel p, r = bandRankField P c I p := by
  obtain ⟨t, ht⟩ := h
  have hmean : bandRankField P c I p = t := by
    change (∫ r, r ∂_) = t
    rw [integral_congr_ae (show (fun r : ℝ ↦ r) =ᵐ[(bandRanks P c I).condKernel p] fun _ ↦ t from ht)]
    simp
  rwa [hmean]

theorem measurableSet_absent : MeasurableSet (absent P haar c I) :=
  (Measure.measurable_rnDeriv _ _) (measurableSet_singleton 0)

theorem measurableSet_common : MeasurableSet (common P haar c I) := by
  let ρ := bandRanks P c I
  let R := bandRankField P c I
  have hg : MeasurableSet {u : Phase × ℝ | u.2 = R u.1} :=
    measurableSet_eq_fun measurable_snd (measurable_bandRankField.comp measurable_fst)
  have hmass : Measurable fun p ↦ ρ.condKernel p {R p} :=
    ρ.condKernel.measurable_kernel_prodMk_left hg
  suffices {p | ∃ t : ℝ, ∀ᵐ r ∂ρ.condKernel p, r = t} = {p | ρ.condKernel p {R p} = 1} by
    exact (measurableSet_lt measurable_const (Measure.measurable_rnDeriv _ _)).inter
      (this.symm ▸ (show MeasurableSet {p | ρ.condKernel p {R p} = 1} from
        hmass (measurableSet_singleton 1)))
  ext p
  exact ⟨fun h ↦ (mem_ae_iff_prob_eq_one (measurableSet_singleton _)).mp
      (ae_eq_bandRankField h), fun h ↦ ⟨R p,
      (mem_ae_iff_prob_eq_one (measurableSet_singleton _)).mpr h⟩⟩

theorem measurableSet_stable : MeasurableSet (stable P haar c I) :=
  measurableSet_absent.union measurableSet_common

/-- The phase marginal of every colour and band is dominated by the original phase law. -/
theorem bandRanks_fst_le (hphase : Measure.map (fun u : Entry ↦ u.1.2) P = haar) :
    (bandRanks P c I).fst ≤ haar := by
  change Measure.map Prod.fst (Measure.map _ _) ≤ _
  rw [Measure.map_map measurable_fst (measurable_fst.snd.prodMk measurable_snd.snd), ← hphase]
  exact Measure.map_mono Measure.restrict_le_self measurable_fst.snd

theorem ae_band_iff {Q : Phase × ℝ → Prop} (hQ : MeasurableSet {pr | Q pr})
    (hI : MeasurableSet I) :
    (∀ᵐ u ∂(P : Measure Entry), u.1.1 ∈ I ∧ u.2.1 = c → Q (u.1.2, u.2.2)) ↔
    ∀ᵐ p ∂(bandRanks P c I).fst, ∀ᵐ r ∂(bandRanks P c I).condKernel p, Q (p, r) := by
  let ρ := bandRanks P c I
  change _ ↔ ∀ᵐ p ∂ρ.fst, ∀ᵐ r ∂ρ.condKernel p, Q (p, r)
  rw [← Measure.ae_compProd_iff hQ, Measure.disintegrate]
  exact (ae_restrict_iff' ((measurable_fst.fst hI).inter
    (measurable_snd.fst (measurableSet_singleton c)))).symm.trans
    (ae_map_iff (measurable_fst.snd.prodMk measurable_snd.snd).aemeasurable hQ).symm

theorem absent_on_iff [IsFiniteMeasure haar] {S : Set Phase} (hS : MeasurableSet S)
    (hI : MeasurableSet I) (hphase : Measure.map (fun u : Entry ↦ u.1.2) P = haar) :
    (S ≤ᵐ[haar] absent P haar c I) ↔
      ∀ᵐ u ∂(P : Measure Entry), u.1.1 ∈ I ∧ u.2.1 = c → u.1.2 ∉ S := by
  let ρ := bandRanks P c I
  have hac : ρ.fst ≪ haar := (bandRanks_fst_le hphase).absolutelyContinuous
  rw [ae_band_iff (Q := fun pr ↦ pr.1 ∉ S) (measurable_fst hS.compl) hI]
  simp only [eventually_const]
  constructor
  · intro h
    filter_upwards [hac.ae_le h, Measure.rnDeriv_pos hac] with p hp hd hmem
    exact hd.ne' (hp hmem)
  · intro h
    filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae haar h] with p hp hmem
    exact not_not.mp (fun hne ↦ hp hne hmem)

theorem stable_on_iff [IsFiniteMeasure haar] {S : Set Phase} (hS : MeasurableSet S)
    (hI : MeasurableSet I) (hphase : Measure.map (fun u : Entry ↦ u.1.2) P = haar) :
    (S ≤ᵐ[haar] stable P haar c I) ↔ ∃ R : Phase → ℝ, Measurable R ∧
      ∀ᵐ u ∂(P : Measure Entry), u.1.1 ∈ I ∧ u.2.1 = c → u.1.2 ∈ S → u.2.2 = R u.1.2 := by
  let ρ := bandRanks P c I
  have hac : ρ.fst ≪ haar := (bandRanks_fst_le hphase).absolutelyContinuous
  have hg (R : Phase → ℝ) (hR : Measurable R) :
      MeasurableSet {pr : Phase × ℝ | pr.1 ∈ S → pr.2 = R pr.1} :=
    (measurable_fst hS).imp (measurableSet_eq_fun measurable_snd (hR.comp measurable_fst))
  constructor
  · intro h
    refine ⟨bandRankField P c I, measurable_bandRankField, (ae_band_iff (hg _ measurable_bandRankField) hI).mpr ?_⟩
    filter_upwards [hac.ae_le h, Measure.rnDeriv_pos hac] with p hp hd
    by_cases hs : p ∈ S
    · rcases hp hs with hz | hr
      · exact (hd.ne' hz).elim
      · exact (ae_eq_bandRankField hr.2).mono fun r he _ ↦ he
    · exact Eventually.of_forall fun _ hmem ↦ (hs hmem).elim
  · rintro ⟨R, hR, h⟩
    have hcond := (ae_band_iff (hg R hR) hI).mp h
    filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae haar hcond] with p hp hs
    by_cases hz : p ∈ absent P haar c I
    · exact Or.inl hz
    · exact Or.inr ⟨pos_iff_ne_zero.mpr hz, R p, (hp hz).mono fun _ he ↦ he hs⟩

theorem phase_marginal_of_base (hbase : Measure.map Prod.fst (P : Measure Entry) =
    (expMeasure 1).prod haar) [IsFiniteMeasure haar] :
    Measure.map (fun u : Entry ↦ u.1.2) P = haar := by
  change Measure.map (Prod.snd ∘ Prod.fst) _ = _
  rw [← Measure.map_map measurable_snd measurable_fst, hbase]
  let := isProbabilityMeasure_expMeasure (zero_lt_one : (0 : ℝ) < 1)
  exact Measure.snd_prod

theorem domains_antitone [IsFiniteMeasure haar] {J : Set ℝ} (hIJ : I ⊆ J)
    (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (hphase : Measure.map (fun u : Entry ↦ u.1.2) P = haar) :
    absent P haar c J ≤ᵐ[haar] absent P haar c I ∧
      stable P haar c J ≤ᵐ[haar] stable P haar c I := by
  constructor
  · apply (absent_on_iff measurableSet_absent hI hphase).mpr
    have h := (absent_on_iff measurableSet_absent hJ (c := c) hphase).mp
      (Eventually.of_forall (fun _ h ↦ h) : absent P haar c J ≤ᵐ[haar] absent P haar c J)
    exact h.mono fun _ he hm ↦ he ⟨hIJ hm.1, hm.2⟩
  · apply (stable_on_iff measurableSet_stable hI hphase).mpr
    obtain ⟨R, hR, h⟩ := (stable_on_iff measurableSet_stable hJ (c := c) hphase).mp
      (Eventually.of_forall (fun _ h ↦ h) : stable P haar c J ≤ᵐ[haar] stable P haar c J)
    exact ⟨R, hR, h.mono fun _ he hm ↦ he ⟨hIJ hm.1, hm.2⟩⟩

end
end Submission.Lib.RankInheritance
