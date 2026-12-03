import Mathlib
import ChallengeDeps
import Submission.Lib.OrdinaryRankSections
import Submission.Lib.RankComponents
import Submission.Lib.RankedDilation
import Submission.Obl.E197__ordinary_rank_sections_reflection.Bounds
import Submission.Obl.E197__ordinary_rank_sections_reflection.OrbitAtoms
import Submission.Obl.E197__ordinary_rank_sections_reflection.TranslatedTests

open MeasureTheory ProbabilityTheory Filter Set
open Submission.Lib.RankedDilation Submission.Lib.RankComponents
open Submission.Lib.PhaseFibreGeometry Submission.Lib.OrdinaryResidueCells

namespace Submission.Obl.E197__ordinary_rank_sections_reflection

open Submission.Obl.E197__half_arc_at_two_varying_ranks (phaseRank)
open scoped ENNReal

noncomputable section

local instance : SecondCountableTopology (AddCircle (1:ℝ)) := EMetric.secondCountable_of_sigmaCompact _
local instance (m : Model) : SecondCountableTopology m.group :=
  TopologicalSpace.Subtype.secondCountableTopology _
local instance (m : Model) : SecondCountableTopology (ordinaryKernel m) :=
  TopologicalSpace.Subtype.secondCountableTopology _

/-- A tie at two occupied sites excludes a discordant atom at the reflected site. -/
theorem atom_exclusion {m : Model} {c : Bool} {a b d : Base}
    (rule : tieRule m c a b d) (ha : 0 < a.1) (hb : 0 < b.1) (hd : 0 < d.1)
    (r : ℝ) (hdiff : 0 < rankAtom m c d {r}ᶜ) (hmid : 0 < rankAtom m c b {r}) :
    rankAtom m c a {r} = 0 := by
  rw [rankAtom_off] at hdiff
  split_ifs at hdiff with hD
  · exact (lt_irrefl _ hdiff).elim
  rw [rankAtom_singleton] at hmid
  split_ifs at hmid with hB
  · rw [rankAtom_singleton]
    split_ifs with hA
    · by_contra hn
      have h := rule ⟨ha,(atomWeight_pos ..).mp (pos_iff_ne_zero.mpr hn)⟩
        ⟨hb,(atomWeight_pos ..).mp hmid⟩ ⟨hd,(atomWeight_pos ..).mp hdiff⟩
        (hA.trans hB.symm)
      exact hD (h.trans hB)
    · rfl
  · exact (lt_irrefl _ hmid).elim

/-- Both rank comparisons hold for the same ordinary section. -/
theorem ae_profile_tests {e : Bool → ℕ → ℕ} {m : Model} (he : AvoidingPartition e)
    (hm : m.Full e) :
    ∀ᵐ s ∂m.ordinaryHaar, let p := profile (projectLaw m.ordinaryCoordinate m.law) s
      p.HasReflectionInequality ∧ p.HasStrictReflectionInequality := by
  let : CompactSpace (ordinaryKernel m) := isCompact_iff_compactSpace.mp (isClosed_ordinaryKernel hm.1).isCompact
  obtain ⟨f,hf,hdense⟩ := exists_dense_flow hm.1
  let : PreconnectedSpace (ordinaryKernel m) := hdense.preconnectedSpace hf
  obtain ⟨ν,hhaar,hprob,hdbl⟩ := exists_kernel_haar hm.1
  let : ν.IsAddHaarMeasure := hhaar
  let : IsProbabilityMeasure ν := hprob
  let Q := projectLaw m.ordinaryCoordinate m.law
  let π (v : m.group) := ordinaryProjection m (v : Phase)
  have hgood : ∀ᵐ v ∂groupMeasure m, (profile Q (π v)).HasReflectionInequality ∧
      (profile Q (π v)).HasStrictReflectionInequality := by
    filter_upwards [orbit_rankAtoms he hm ν, ae_all_iff.mpr (fun c ↦ ae_fibreRule he hm c ν)]
      with v hQ hT
    apply profile_tests_of_coset_exclusion hdbl (profile Q (π v)) (orbitAtom m v) _ hQ
    · intro c
      filter_upwards [hT c] with xy ht hx hy hz
      filter_upwards [ht] with t ht
      filter_upwards [ht] with k hk r
      exact atom_exclusion hk hy hx hz r
    · intro c x k
      change rankAtom m c (orbitSite m v x k) univ ≤ 1
      rw [rankAtom_univ]
      exact min_le_right _ _
  let : IsProbabilityMeasure (groupMeasure m) := isProbabilityMeasure_comap_haar hm.1
  let : PolishSpace m.group := hm.1.2.2.1.polishSpace
  have hπ : Measurable π := (continuous_ordinaryProjection m).measurable.comp measurable_subtype_coe
  have h := ae_lift_good hπ hgood
  rw [show (groupMeasure m).map π = m.ordinaryHaar from map_ordinaryProjection_comap_haar hm.1] at h
  filter_upwards [h] with s hs
  obtain ⟨v,rfl,hv⟩ := hs
  exact hv

end
end Submission.Obl.E197__ordinary_rank_sections_reflection

open Submission.Obl.E197__ordinary_rank_sections_reflection

theorem Submission.E197.ordinary_rank_sections_reflection : ∀ (e : Bool → ℕ → ℕ) (d : Submission.Lib.RankedDilation.Model), Submission.Lib.RankedDilation.AvoidingPartition e → Submission.Lib.RankedDilation.Model.Full d e → ∀ᵐ s ∂d.ordinaryHaar, ∃ p : Submission.Lib.RankComponents.RankSection, Submission.Lib.OrdinaryRankSections.Represents p (Submission.Lib.RankedDilation.projectLaw d.ordinaryCoordinate d.law) d.ordinaryHaar s ∧ Submission.Lib.RankComponents.RankSection.HasComplementaryWeights p ∧ Submission.Lib.RankComponents.RankSection.HasReflectionInequality p ∧ Submission.Lib.RankComponents.RankSection.HasStrictReflectionInequality p := by
  intro e m he hm
  let : IsProbabilityMeasure m.haar := ⟨hm.1.2.2.2.2.1⟩
  let : IsFiniteMeasure m.ordinaryHaar := m.haar.isFiniteMeasure_map _
  let Q := projectLaw m.ordinaryCoordinate m.law
  have hb : (m.law : Measure Entry).fst = baseLaw m.haar := hm.1.2.2.2.2.2.2.2.2.2.2.1
  have hQ : (Q : Measure Entry).fst = baseLaw m.ordinaryHaar :=
    Submission.Lib.RetainedColourWeights.project_base hb m.ordinaryCoordinate
  filter_upwards [profile_represents hQ, ae_profile_tests he hm] with s hrep htests
  exact ⟨profile Q s, hrep,
    Eventually.of_forall (fun x ↦ rankKernel_complementary Q (x,s)), htests⟩
