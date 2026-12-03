import Submission.Obl.E197__exists_mixed_residues_of_invariant_means.Weights

namespace Submission.Obl.E197__exists_mixed_residues_of_invariant_means

open Filter MeasureTheory ProbabilityTheory Set Submission.Lib.RankedDilation
open scoped ENNReal Topology ProbabilityTheory
noncomputable section

private local instance (P : Law) (c : Bool) (I : Set ℝ) : IsFiniteMeasure (bandRanks P c I) :=
  ((P : Measure Entry).restrict _).isFiniteMeasure_map _

private theorem occupied_measurable (c : Bool) {I : Set ℝ} (hI : MeasurableSet I) :
    MeasurableSet {u : Entry | u.1.1 ∈ I ∧ u.2.1 = c} :=
  (measurable_fst.fst hI).inter (measurable_snd.fst (measurableSet_singleton _))

private def bandLaws (X : System) (m : Model) (c : Bool) {I : Set ℝ} (hI : MeasurableSet I) :
    Kernel X.states (Phase × ℝ) :=
  ((ordinaryLaws X m).restrict (occupied_measurable c hI)).map (fun u ↦ (u.1.2,u.2.2))

private local instance (X : System) (m : Model) (c : Bool) {I : Set ℝ} (hI : MeasurableSet I) :
    IsFiniteKernel (bandLaws X m c hI) := by
  let : IsMarkovKernel (ordinaryLaws X m) :=
    ⟨fun P ↦ inferInstanceAs (IsProbabilityMeasure (projectLaw m.ordinaryCoordinate P.1 : Measure Entry))⟩
  delta bandLaws
  infer_instance

private theorem bandLaws_apply (X : System) (m : Model) (c : Bool) {I : Set ℝ} (hI : MeasurableSet I)
    (P : X.states) :
    bandLaws X m c hI P = bandRanks (projectLaw m.ordinaryCoordinate P.1) c I := by
  rw [bandLaws, Kernel.map_apply _ (measurable_fst.snd.prodMk measurable_snd.snd), Kernel.restrict_apply]
  rfl

/-- A measurable common-rank event and field on the product of states and residues.
The ordinary conditional kernels in the frozen vocabulary are only fixed up to
null sets at each state. The disintegration of a kernel supplies joint versions. -/
theorem exists_measurable_common_event (X : System) (m : Model) [IsFiniteMeasure m.ordinaryHaar]
    (c : Bool) {I : Set ℝ} (hI : MeasurableSet I) :
    ∃ (B : Set (X.states × Phase)) (r : X.states × Phase → ℝ),
      MeasurableSet B ∧ Measurable r ∧ ∀ P : X.states, ∀ᵐ s ∂m.ordinaryHaar,
        let Q := projectLaw m.ordinaryCoordinate P.1
        ((P,s) ∈ B ↔ s ∈ common Q m.ordinaryHaar c I) ∧
        ((P,s) ∈ B → ∀ᵐ v ∂(bandRanks Q c I).condKernel s, v = r (P,s)) := by
  let κ := bandLaws X m c hI
  let η := Kernel.const X.states m.ordinaryHaar
  let density (v : X.states × Phase) := κ.fst.rnDeriv η v.1 v.2
  let r (v : X.states × Phase) := ∫ z, z ∂κ.condKernel v
  have hr : Measurable r := (stronglyMeasurable_id.integral_kernel (κ := κ.condKernel)).measurable
  let B := {v | 0 < density v ∧ κ.condKernel v {r v} = 1}
  have hB : MeasurableSet B := by
    change MeasurableSet ({v | 0 < density v} ∩ {v | κ.condKernel v {r v} = 1})
    apply (measurableSet_lt measurable_const (Kernel.measurable_rnDeriv κ.fst η)).inter
    have hg : MeasurableSet {u : (X.states × Phase) × ℝ | u.2 = r u.1} :=
      measurableSet_eq_fun measurable_snd (hr.comp measurable_fst)
    exact (κ.condKernel.measurable_kernel_prodMk_left hg) (measurableSet_singleton 1)
  refine ⟨B, r, hB, hr, fun P ↦ ?_⟩
  have hρ := Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ.fst) (η := η) (a := P)
  have hcond := Kernel.condKernel_apply_eq_condKernel κ P
  rw [Kernel.fst_apply] at hcond
  have hlaw : κ P = bandRanks (projectLaw m.ordinaryCoordinate P.1) c I := bandLaws_apply _ _ _ _ _
  filter_upwards [hρ, Measure.ae_rnDeriv_ne_zero_imp_of_ae m.ordinaryHaar hcond] with s hs hc
  change density (P,s) = ((κ P).fst.rnDeriv m.ordinaryHaar) s at hs
  change ((κ P).fst.rnDeriv m.ordinaryHaar) s ≠ 0 → κ.condKernel (P,s) = (κ P).condKernel s at hc
  change ( (P,s) ∈ B ↔ 0 < _ ∧ ∃ z : ℝ, ∀ᵐ v ∂_, v = z) ∧ _
  simp only [B, Set.mem_ofPred_eq, hs, ← hlaw]
  constructor
  · constructor
    · rintro ⟨hp, hz⟩
      refine ⟨hp, r (P,s), ?_⟩
      rw [← hc hp.ne']
      exact (mem_ae_iff_prob_eq_one (measurableSet_singleton _)).mpr hz
    · rintro ⟨hp, z, hz⟩
      rw [← hc hp.ne'] at hz
      have hrz : r (P,s) = z := by
        change (∫ t, t ∂κ.condKernel (P,s)) = z
        rw [integral_congr_ae (show (fun t : ℝ ↦ t) =ᵐ[κ.condKernel (P,s)] fun _ ↦ z from hz)]
        simp
      exact ⟨hp, hrz ▸ (mem_ae_iff_prob_eq_one (measurableSet_singleton z)).mp hz⟩
  · rintro ⟨hp, h⟩
    rw [← hc hp.ne']
    exact (mem_ae_iff_prob_eq_one (measurableSet_singleton _)).mpr h

/-- Forward invariance of a measurable event suffices to remove its state dependence
in an ergodic probability system. -/
theorem exists_fixed_section {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {ν : Measure β} [SFinite ν] {T : α → α}
    (hT : Ergodic T μ) {B : Set (α × β)} (hB : MeasurableSet B)
    (hinv : ∀ᵐ p ∂μ, ∀ᵐ s ∂ν, (p,s) ∈ B → (T p,s) ∈ B) :
    ∃ A : Set β, MeasurableSet A ∧ ∀ᵐ p ∂μ, ∀ᵐ s ∂ν, (p,s) ∈ B ↔ s ∈ A := by
  let fibre (s : β) := (fun p ↦ (p,s)) ⁻¹' B
  let A := {s | μ (fibre s) = 1}
  have hA : MeasurableSet A := (measurable_measure_prodMk_right hB) (measurableSet_singleton 1)
  refine ⟨A, hA, ?_⟩
  have hiff : MeasurableSet {v : α × β | v ∈ B ↔ v.2 ∈ A} := hB.iff (hA.preimage measurable_snd)
  apply (Measure.ae_ae_comm (p := fun p s ↦ (p,s) ∈ B ↔ s ∈ A) hiff).mpr
  have hm : MeasurableSet {u : α × β | u ∈ B → (T u.1,u.2) ∈ B} :=
    MeasurableSet.imp hB (hB.preimage ((hT.measurable.comp measurable_fst).prodMk measurable_snd))
  filter_upwards [(Measure.ae_ae_comm hm).mp hinv] with s hs
  have hsec : MeasurableSet (fibre s) := hB.preimage measurable_prodMk_right
  rcases hT.ae_empty_or_univ_of_ae_le_preimage hsec.nullMeasurableSet hs with h | h
  · have hz : μ (fibre s) = 0 := (measure_congr h).trans measure_empty
    filter_upwards [h] with p hp
    exact iff_of_false (fun hm ↦ hp.mp hm) (fun hm ↦ zero_ne_one (hz.symm.trans hm))
  · have hu : μ (fibre s) = 1 := (measure_congr h).trans (measure_univ)
    filter_upwards [h] with p hp
    exact iff_of_true (hp.mpr (mem_univ p)) hu

end
end Submission.Obl.E197__exists_mixed_residues_of_invariant_means
