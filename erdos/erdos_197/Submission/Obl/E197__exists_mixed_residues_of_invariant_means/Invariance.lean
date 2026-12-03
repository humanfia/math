import Submission.Lib.RankInheritance.Dilation
import Submission.Lib.RankInheritance.Domains
import Submission.Obl.E197__exists_mixed_residues_of_invariant_means.Common

namespace Submission.Obl.E197__exists_mixed_residues_of_invariant_means

open Filter MeasureTheory ProbabilityTheory Set Submission.Lib.RankedDilation
open Submission.Lib.RankInheritance
open scoped ENNReal Topology
noncomputable section

/-- Reweighting by a finite positive dilation has the same null sets. A phase
projection therefore commutes with transport of a measurable entry predicate. -/
theorem ae_project_dilate_iff {t : ℝ} (ht : 0 < t) {P Q : Law}
    (hQ : (Q : Measure Entry) = dilate t P) (i : ℕ → ℕ)
    {F : Entry → Prop} (hF : MeasurableSet {u | F u}) :
    (∀ᵐ u ∂(projectLaw i Q : Measure Entry), F u) ↔
      ∀ᵐ u ∂(projectLaw i P : Measure Entry), F (dilatedEntry t P u) := by
  change (∀ᵐ u ∂(Q : Measure Entry).map (projectEntry i), F u) ↔
    ∀ᵐ u ∂(P : Measure Entry).map (projectEntry i), F (dilatedEntry t P u)
  have hd := measurable_dilatedEntry t P
  rw [ae_map_iff (measurable_projectEntry i).aemeasurable hF, hQ, ← map_dilatedEntry,
    ae_map_iff (p := fun u ↦ F (projectEntry i u)) hd.aemeasurable ((measurable_projectEntry i) hF),
    ae_map_iff (p := fun u ↦ F (dilatedEntry t P u)) (measurable_projectEntry i).aemeasurable (hd hF)]
  change (∀ᵐ u ∂(P : Measure Entry).withDensity (fun u ↦ dilationDensity t u.1.1), _) ↔ _
  rw [ae_withDensity_iff (f := fun u : Entry ↦ dilationDensity t u.1.1) ((measurable_dilationDensity t).comp measurable_fst.fst)]
  exact eventually_congr (Eventually.of_forall fun u ↦
    imp_iff_right (show dilationDensity t u.1.1 ≠ 0 from
      (ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) ht)).ne'))

/-- A common rank on the whole axis remains common after dilation. Only forward
transport is needed for ergodicity, so the rank map need only be measurable. -/
theorem common_forward {t : ℝ} (ht : 0 < t) {P Q : Law} (hQ : (Q : Measure Entry) = dilate t P)
    (i : ℕ → ℕ) {μ : Measure Phase} [IsFiniteMeasure μ] (c : Bool)
    (hold : (projectLaw i P : Measure Entry).map (fun u ↦ u.1.2) = μ)
    (hnew : (projectLaw i Q : Measure Entry).map (fun u ↦ u.1.2) = μ) :
    common (projectLaw i P) μ c (Ioi 0) ≤ᵐ[μ] common (projectLaw i Q) μ c (Ioi 0) := by
  let O := projectLaw i P
  let N := projectLaw i Q
  let G := common O μ c (Ioi 0)
  let Z := absent N μ c (Ioi 0)
  let f := rankMap (reweighted t P) c
  have hG : MeasurableSet G := measurableSet_common
  have hZ : MeasurableSet Z := measurableSet_absent
  have hocc : MeasurableSet {u : Entry | u.1.1 ∈ Ioi 0 ∧ u.2.1 = c} :=
    (measurable_fst.fst (measurableSet_Ioi (a := (0 : ℝ)))).inter (measurable_snd.fst (measurableSet_singleton c))
  have habs : Z ≤ᵐ[μ] absent O μ c (Ioi 0) := by
    apply (absent_on_iff hZ measurableSet_Ioi hold).mpr
    have h := (absent_on_iff hZ measurableSet_Ioi (c := c) hnew).mp
      (Eventually.of_forall fun _ hz ↦ hz : Z ≤ᵐ[μ] Z)
    have ha := (ae_project_dilate_iff ht hQ i (hocc.imp (measurable_fst.snd hZ.compl))).mp h
    filter_upwards [ha] with u hu hoc
    exact hu ⟨div_pos hoc.1 ht, hoc.2⟩
  have hs : G ≤ᵐ[μ] stable N μ c (Ioi 0) := by
    apply (stable_on_iff hG measurableSet_Ioi hnew).mpr
    obtain ⟨R, hR, hgraph⟩ := (stable_on_iff hG measurableSet_Ioi hold).mp
      (Eventually.of_forall fun _ h ↦ Or.inr h : G ≤ᵐ[μ] stable O μ c (Ioi 0))
    refine ⟨f ∘ R, (measurable_rankMap _ _).comp hR, ?_⟩
    have hg : MeasurableSet {u : Entry | u.2.2 = f (R u.1.2)} :=
      measurableSet_eq_fun measurable_snd.snd (((measurable_rankMap _ _).comp hR).comp measurable_fst.snd)
    apply (ae_project_dilate_iff ht hQ i (hocc.imp ((measurable_fst.snd hG).imp hg))).mpr
    filter_upwards [hgraph] with u hu ⟨hx,hc⟩ hmem
    change 0 < u.1.1 / t at hx
    change u.2.1 = c at hc
    change rankMap (reweighted t P) u.2.1 u.2.2 = f (R u.1.2)
    rw [hc, hu ⟨(div_pos_iff_of_pos_right ht).mp hx,hc⟩ hmem]
  filter_upwards [hs, habs] with s hstab hab hmem
  exact (hstab hmem).resolve_left fun hz ↦ (ne_of_gt hmem.1) (hab hz)

theorem state_ordinary_base {e : Bool → ℕ → ℕ} {m : Model} {X : System}
    (hm : m.Realizes e) (hr : X.Retained m e) (P : X.states) :
    (projectLaw m.ordinaryCoordinate P.1 : Measure Entry).map Prod.fst =
      (expMeasure 1).prod m.ordinaryHaar := by
  obtain ⟨_, _, _, _, d, i, hd, _, hi, hP⟩ := hr.2.2 P
  rw [← hP, ← ordinaryLaw_eq_of_factor hd.1 hi, ← ordinaryHaar_eq_of_factor hd.1 hm hi]
  exact ordinary_base hd.1

/-- Ergodicity gives a fixed measurable subset of ordinary residues for each
global common-rank event, with the state dependent rank retained separately. -/
theorem exists_common_residues {e : Bool → ℕ → ℕ} {m : Model} {X : System}
    (hm : m.Realizes e) (hr : X.Retained m e) (c : Bool) :
    ∃ A : Set Phase, MeasurableSet A ∧ ∀ᵐ P ∂(X.invariant : Measure X.states),
      ∀ᵐ s ∂m.ordinaryHaar, s ∈ A ↔
        s ∈ common (projectLaw m.ordinaryCoordinate P.1) m.ordinaryHaar c (Ioi 0) := by
  let : IsProbabilityMeasure m.ordinaryHaar := ordinaryHaar_probability hm
  obtain ⟨B, _, hB, _, hsec⟩ := exists_measurable_common_event X m c (I := Ioi 0) measurableSet_Ioi
  have hmarg (P : X.states) := phase_marginal_of_base (state_ordinary_base hm hr P)
  have hforward (P : X.states) := common_forward (by norm_num : (0:ℝ) < 2)
    (hr.2.2 P).1 m.ordinaryCoordinate c (hmarg P) (hmarg (X.step P))
  obtain ⟨A, hA, h⟩ := exists_fixed_section (ν := m.ordinaryHaar) hr.2.1 hB
    (Eventually.of_forall fun P ↦ ((hsec P).and ((hsec (X.step P)).and (hforward P))).mono
      fun s ⟨hp, hq, hf⟩ hmem ↦ hq.1.mpr (hf (hp.1.mp hmem)))
  refine ⟨A,hA,?_⟩
  filter_upwards [h] with P hP
  filter_upwards [hP, hsec P] with s hs hz using hs.symm.trans hz.1

end
end Submission.Obl.E197__exists_mixed_residues_of_invariant_means
