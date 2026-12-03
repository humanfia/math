import Mathlib
import ChallengeDeps
import Submission.Lib.OrdinaryRankSections
import Submission.Lib.RankComponents
import Submission.Lib.RankedDilation
import Submission.Lib.ResidueMeans
import Submission.Lib.WideBandCells
import Submission.Obl.E197__ordinary_rank_sections_reflection
import Submission.Obl.E197__ordinary_weights_outside_common_rank_intervals
import Submission.Obl.E197__common_rank_intervals_of_ordinary_section.Gaps
import Submission.Obl.E197__common_rank_intervals_of_ordinary_section.Pure
import Submission.Obl.E197__common_rank_intervals_of_ordinary_section.LinkedKernels
set_option linter.unusedVariables false

/-! Ordinary rank intervals via the two linked real sections at gap residues. -/

namespace Submission.Obl.E197__common_rank_intervals_of_ordinary_section

open Submission.Lib.RankedDilation Submission.Lib.OrdinaryProjectionModel
open Submission.Lib.OrdinaryBandDisintegration Submission.Lib.LinkedPhaseSections
open Submission.Lib.RankComponents Submission.Lib.OrdinaryRankSections
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

noncomputable section

/-- A representative with the reflection tests and the rational band identifications
used when passing between a real kernel and the ordinary residue law. -/
private structure SectionAt (Q : Law) (H : Measure Phase) (s : Phase) (p : RankSection) : Prop where
  represents : Represents p Q H s
  tests : SectionTests p
  gap : Gap Q H s → ∃ (k : Bool) (a b : ℝ), 0 < a ∧ a < b ∧
    ∀ᵐ x ∂volume.restrict (Ioo a b), p k x univ = 0
  initial : ∀ (k : Bool) (a : ℚ), 0 < a → p.IsConstantRankOn k (Ioo 0 (a:ℝ)) →
    s ∈ stable Q H k (Ioo 0 (a:ℝ))

private theorem SectionAt.weight_eq {Q : Law} {H : Measure Phase} {s : Phase} {p : RankSection}
    (h : SectionAt Q H s p) (c : Bool) :
    ∀ᵐ x ∂(volume : Measure ℝ), 0 < x → p.weight c x = weight Q H c (x,s) := by
  apply (ae_restrict_iff' (measurableSet_Ioi (a := (0:ℝ)))).mp
  apply Submission.Lib.DyadicSections.positiveVolume_ac_exp.ae_le
  filter_upwards [h.represents c] with x hx
  simp [RankSection.weight, hx, ENNReal.toReal_ofReal
    (show 0 ≤ weight Q H c (x,s) from ENNReal.toReal_nonneg)]

private theorem SectionAt.rational_initial {Q : Law} {H : Measure Phase} {s : Phase} {p : RankSection}
    (h : SectionAt Q H s p) {k : Bool} {b : ℝ} (hb : 0 < b)
    (hc : p.IsConstantRankOn k (Ioo 0 b)) :
    ∃ a : ℚ, 0 < a ∧ s ∈ stable Q H k (Ioo 0 (a:ℝ)) := by
  obtain ⟨a,ha,hab⟩ := exists_rat_btwn hb
  have ha' : 0 < a := by exact_mod_cast ha
  obtain ⟨v,hv⟩ := hc
  exact ⟨a,ha',h.initial k a ha' ⟨v,ae_restrict_of_ae_restrict_of_subset
    (Ioo_subset_Ioo le_rfl hab.le) hv⟩⟩

private theorem link_of_representatives {m : Model} {s u : Phase} {p q : RankSection}
    (hp : SectionAt m.law m.haar s p) (hq : SectionAt m.law m.haar u q)
    (hg : Gap m.law m.haar s) : LinkedAtOrigin m s u := by
  intro c d t ht hle
  have hf : QuasiMeasurePreserving (fun x : ℝ ↦ t*x) volume volume :=
    (volume : Measure ℝ).quasiMeasurePreserving_smul ht.ne'
  have hsum : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)),
      p.weight c x + (scaledSection q t).weight d x ≤ 1 := by
    filter_upwards [Submission.Lib.DyadicSections.positiveVolume_ac_exp.ae_le hle,
      ae_restrict_of_ae (hp.weight_eq c), ae_restrict_of_ae (hf.ae (hq.weight_eq d)),
      ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx hx₁ hx₂ hpos
    change p.weight c x + q.weight d (t*x) ≤ 1
    rwa [hx₁ hpos, hx₂ (mul_pos ht hpos)]
  obtain ⟨b,hb,h | h⟩ := initial_rank_of_weight_bound hp.tests (hq.tests.scale ht) c d hsum (hp.gap hg)
  · obtain ⟨a,ha,hs⟩ := hp.rational_initial hb h
    exact ⟨a,ha,Or.inl hs⟩
  · obtain ⟨v,hv⟩ := h
    have h' := (ae_scaled_interval (a := 0) (b := b) ht (fun x ↦ q (!d) x {v}ᶜ = 0)).mp hv
    rw [mul_zero] at h'
    obtain ⟨a,ha,hu⟩ := hq.rational_initial (mul_pos ht hb) ⟨v,h'⟩
    exact ⟨a,ha,Or.inr hu⟩

private theorem ordinary_link {e : Bool → ℕ → ℕ} {d : Model} (he : AvoidingPartition e) (hd : d.Full e) :
    ∃ G : Set Phase, (∀ᵐ s ∂d.ordinaryHaar, s ∈ G) ∧
      ∀ s ∈ G, ∀ u ∈ G, Gap (ordinaryModel d).law d.ordinaryHaar s →
        Gap (ordinaryModel d).law d.ordinaryHaar u → LinkedAtOrigin (ordinaryModel d) s u := by
  let Q := (ordinaryModel d).law
  let H := d.ordinaryHaar
  have hd' := realizes_ordinaryModel hd.1
  let : IsProbabilityMeasure H := ⟨hd'.2.2.2.2.1⟩
  have hbase : Measure.map Prod.fst (Q : Measure Entry) = (expMeasure 1).prod H :=
    hd'.2.2.2.2.2.2.2.2.2.2.1
  have bands (c : Bool) (a b : ℚ) : ∀ᵐ s ∂H, 0 ≤ a → ∀ p : RankSection, Represents p Q H s →
      (s ∉ absent Q H c (Ioo (a:ℝ) b) ↔ Present p c (Ioo (a:ℝ) b)) ∧
      (s ∈ common Q H c (Ioo (a:ℝ) b) ↔ Present p c (Ioo (a:ℝ) b) ∧
        p.IsConstantRankOn c (Ioo (a:ℝ) b)) := by
    by_cases ha : 0 ≤ a
    · exact (band_characterization hbase c measurableSet_Ioo
        (fun _ h ↦ lt_of_le_of_lt (by exact_mod_cast ha : (0:ℝ) ≤ a) h.1)).mono fun _ hs _ ↦ hs
    · exact .of_forall fun _ h ↦ (ha h).elim
  refine ⟨{s | ∃ p, SectionAt Q H s p}, ?_, ?_⟩
  · filter_upwards [Submission.E197.ordinary_rank_sections_reflection e d he hd,
      Submission.E197.ordinary_weights_outside_common_rank_intervals e d he hd,
      ae_pure_interval_rank_of_outside_bound hbase,
      ae_all_iff.mpr fun c ↦ ae_all_iff.mpr fun a ↦ ae_all_iff.mpr (bands c a)]
      with s hrep hout hpure hband
    obtain ⟨p,hp,hw,hr,hstrict⟩ := hrep
    refine ⟨p, hp, ⟨hw, hr, ?_⟩, ?_, ?_⟩
    · intro c
      exact hpure p hp hr c ((hout p hp hw hr hstrict c).mono fun _ h hx ↦ (h hx).1)
    · rintro ⟨k,a,b,ha,hab,hz⟩
      have hnull : ¬ Present p k (Ioo (a:ℝ) b) := fun h ↦
        ((hband k a b ha.le p hp).1.mpr h) hz
      exact ⟨k,a,b,by exact_mod_cast ha,by exact_mod_cast hab,not_not.mp hnull⟩
    · intro k a ha hconst
      have h := hband k 0 a le_rfl p hp
      simp only [Rat.cast_zero] at h
      by_cases hz : s ∈ absent Q H k (Ioo 0 (a:ℝ))
      · exact Or.inl hz
      · exact Or.inr (h.2.mpr ⟨h.1.mp hz,hconst⟩)
  · rintro s ⟨p,hp⟩ u ⟨q,hq⟩ hs _
    exact link_of_representatives (m := ordinaryModel d) hp hq hs

end
end Submission.Obl.E197__common_rank_intervals_of_ordinary_section

open Submission.Obl.E197__common_rank_intervals_of_ordinary_section in
theorem Submission.E197.common_rank_intervals_of_ordinary_section : ∀ (e : Bool → ℕ → ℕ) (d : Submission.Lib.RankedDilation.Model), Submission.Lib.RankedDilation.AvoidingPartition e → Submission.Lib.RankedDilation.Model.Full d e → Submission.Lib.RankedDilation.Model.Maximal d e → Submission.Lib.RankedDilation.Model.Regular d → Submission.Lib.RankedDilation.Model.WideBandExclusion d → (∀ L U : ℝ, 0 < L → 2 * L < U → ∃ δ : ℝ, 0 < δ ∧ Submission.Lib.WideBandCells.LowerProportions e L U δ) → (∀ c : Bool, Submission.Lib.OrdinaryRankSections.OrderedWeights (Submission.Lib.RankedDilation.projectLaw d.ordinaryCoordinate d.law) d.ordinaryHaar c) → ∀ᵐ s ∂d.ordinaryHaar, ∀ p : Submission.Lib.RankComponents.RankSection, Submission.Lib.OrdinaryRankSections.Represents p (Submission.Lib.RankedDilation.projectLaw d.ordinaryCoordinate d.law) d.ordinaryHaar s → Submission.Lib.RankComponents.RankSection.HasComplementaryWeights p → Submission.Lib.RankComponents.RankSection.HasReflectionInequality p → ∀ c : Bool, (Submission.Lib.ResidueMeans.commonOpen (Submission.Lib.RankedDilation.projectLaw d.ordinaryCoordinate d.law) d.ordinaryHaar c s = Set.Ioi 0 → s ∈ Submission.Lib.RankedDilation.common (Submission.Lib.RankedDilation.projectLaw d.ordinaryCoordinate d.law) d.ordinaryHaar c (Set.Ioi 0)) ∧ Submission.Lib.OrdinaryRankSections.MaximalOnComponents p c (Submission.Lib.ResidueMeans.commonOpen (Submission.Lib.RankedDilation.projectLaw d.ordinaryCoordinate d.law) d.ordinaryHaar c s) := by
  intro e d he hd _ hreg hex _ hord
  exact rank_intervals_of_ordinary_link hd hreg hex hord (ordinary_link he hd)
