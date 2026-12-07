import Submission.Lib.RankedDilation
import Submission.Lib.ResidueArcs
import Submission.Lib.PhaseFlows
import Submission.Lib.RankInheritance

namespace Submission.Obl.E197__exists_flow_detecting_residue_arcs

open Submission.Lib.PhaseFlows
open Submission.Lib.RankedDilation Submission.Lib.ResidueArcs Submission.Lib.RankInheritance
open MeasureTheory ProbabilityTheory Filter Set Function

noncomputable section

private abbrev Angle := AddCircle (1 : ℝ)

private def graph (m : Model) (z : Phase) : Phase × Phase := (project m.ordinaryCoordinate z, z)

private theorem measurable_graph (m : Model) : Measurable (graph m) :=
  (measurable_project _).prodMk measurable_id

private def joint (m : Model) : Measure (Phase × Phase) :=
  (m.law : Measure Entry).map (fun u ↦ graph m u.1.2)

private local instance (m : Model) : IsFiniteMeasure (joint m) :=
  (m.law : Measure Entry).isFiniteMeasure_map _

private theorem joint_eq {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Full e) :
    joint m = m.haar.map (graph m) := by
  obtain ⟨-, -, -, -, hmass, -, -, -, -, -, hbase, -⟩ := hm.1
  let : IsProbabilityMeasure m.haar := ⟨hmass⟩
  rw [← phase_marginal_of_base hbase, Measure.map_map (measurable_graph _) measurable_fst.snd]
  rfl

private theorem joint_fst {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Full e) :
    (joint m).fst = m.ordinaryHaar := by
  change Measure.map Prod.fst (joint m) = _
  rw [joint_eq hm, Measure.map_map measurable_fst (measurable_graph _)]
  rfl

theorem ordinary_fibre_disintegration {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Full e) :
    m.ordinaryHaar ⊗ₘ fibre m = m.haar.map (fun z ↦ (project m.ordinaryCoordinate z, z)) := by
  change _ = m.haar.map (graph m)
  rw [← joint_fst hm, ← joint_eq hm]
  exact (joint m).disintegrate (joint m).condKernel

private theorem fibre_support {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Full e) :
    ∀ᵐ s ∂m.ordinaryHaar, ∀ᵐ z ∂fibre m s, z ∈ m.group := by
  obtain ⟨-, -, hclosed, -, hmass, hsupport, -⟩ := hm.1
  let : IsProbabilityMeasure m.haar := ⟨hmass⟩
  let : IsFiniteMeasure m.ordinaryHaar := m.haar.isFiniteMeasure_map _
  let : IsMarkovKernel (fibre m) := fibre_markov m
  apply (Measure.ae_compProd_iff (p := fun sz : Phase × Phase ↦ sz.2 ∈ m.group)
    (measurable_snd hclosed.measurableSet)).mp
  rw [ordinary_fibre_disintegration hm]
  exact (ae_map_iff (measurable_graph m).aemeasurable
    (measurable_snd hclosed.measurableSet)).mpr hsupport

private theorem fibre_translation {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Full e)
    {a : Phase} (ha : project m.ordinaryCoordinate a = 0)
    (hpres : MeasurePreserving (fun z ↦ z + a) m.haar m.haar) :
    ∀ᵐ s ∂m.ordinaryHaar, MeasurePreserving (fun z ↦ z + a) (fibre m s) (fibre m s) := by
  let F (z : Phase) := z + a
  have hF : Measurable F := measurable_add_const _
  have hpair : Measurable (Prod.map (id : Phase → Phase) F) := measurable_id.prodMap hF
  have commute : Prod.map (id : Phase → Phase) F ∘ graph m = graph m ∘ F := by
    funext z
    apply Prod.ext
    · funext d
      change z (m.ordinaryCoordinate d) = z (m.ordinaryCoordinate d) + a (m.ordinaryCoordinate d)
      rw [show a (m.ordinaryCoordinate d) = 0 from congrFun ha d, add_zero]
    · rfl
  let ρ := joint m
  let κ := ρ.condKernel
  have hinv : ρ.map (Prod.map id F) = ρ := by
    change (joint m).map _ = joint m
    rw [joint_eq hm, Measure.map_map hpair (measurable_graph _), commute,
      ← Measure.map_map (measurable_graph _) hF, hpres.map_eq]
  have heq : ρ = ρ.fst ⊗ₘ (κ.map F) := by
    rw [Measure.compProd_map hF, show ρ.fst ⊗ₘ κ = ρ from ρ.disintegrate κ, hinv]
  have h := eq_condKernel_of_measure_eq_compProd (κ.map F) heq
  rw [← joint_fst hm]
  filter_upwards [h] with s hs
  exact ⟨hF, (Kernel.map_apply κ hF s).symm.trans hs⟩

private theorem flow_ordinary_zero {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Full e)
    (u : ℝ →+ Phase)
    (hann : ∀ γ : ℕ →₀ ℤ, (∀ z ∈ m.group, characterValue γ z = 0) →
      ∀ t, characterValue γ (u t) = 0) (t : ℝ) : project m.ordinaryCoordinate (u t) = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, hfreq, hrates, -⟩ := hm.1
  funext d
  let n := d + 1
  let i := m.ordinaryCoordinate d
  let γ : ℕ →₀ ℤ := Finsupp.single i (n : ℤ)
  have hsingle (z : Phase) : characterValue γ z = n • z i := by
    simp [γ, characterValue]
  have hrow (j : ℕ) : characterValue γ (m.frequency j) = 0 := by
    rw [hsingle]
    change n • m.frequency j (m.ordinaryCoordinate d) = 0
    rw [hfreq, ← AddCircle.coe_nsmul]
    have h : n • (1 / ((d : ℝ)+1)) = (1 : ℝ) := by
      simp only [n, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, one_div]
      exact mul_inv_cancel₀ (by positivity)
    rw [h, AddCircle.coe_period]
  have hrel : ∀ z ∈ m.group, characterValue γ z = 0 := by
    intro z hz
    by_contra hne
    have htop := (hrates γ).2 ⟨z, hz, hne⟩
    exact not_tendsto_const_atTop (0 : ℝ) atTop (by simpa only [hrow, norm_zero, mul_zero] using htop)
  have h := hann γ hrel (t / n)
  rw [hsingle] at h
  change u t i = 0
  have ht : n • (t / n) = t := by
    rw [nsmul_eq_mul, mul_comm]
    exact div_mul_cancel₀ _ (by dsimp [n]; positivity)
  rw [← ht, map_nsmul, Pi.smul_apply]
  exact h

private theorem moved_by_half_turn {ν : Measure Phase} (u : ℝ →+ Phase)
    (hpres : ∀ t, MeasurePreserving (fun z ↦ z + u t) ν ν)
    (hdet : ∀ γ : ℕ →₀ ℤ, ν.map (characterValue γ) = volume →
      ∃ t, characterValue γ (u t) = ((1 / 2 : ℝ) : Angle))
    (f : Phase → ℝ) (hf : IsHalfArc ν f) :
    ∃ t : ℝ, ¬ (fun z ↦ z + u t) ⁻¹' {z | (1 / 2 : ℝ) < f z} =ᵐ[ν] {z | (1 / 2 : ℝ) < f z} := by
  classical
  obtain ⟨γ, cut, hdist, heq⟩ := hf
  obtain ⟨t, ht⟩ := hdet γ hdist
  refine ⟨t, fun hinv ↦ ?_⟩
  let arc := ((↑) : ℝ → Angle) '' Ioo cut (cut + 1 / 2)
  have hopen : IsOpen arc := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have flip (z : Angle) (hz : z ∈ arc) : z + ((1 / 2 : ℝ) : Angle) ∉ arc := by
    obtain ⟨y, hy, rfl⟩ := hz
    rintro ⟨y', hy', hyy⟩
    rw [← AddCircle.coe_add] at hyy
    have h₁ : y' ∈ Ioc cut (cut + 1) := ⟨hy'.1, by linarith [hy'.2]⟩
    have h₂ : y + 1 / 2 ∈ Ioc cut (cut + 1) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h := (AddCircle.coe_eq_coe_iff_of_mem_Ioc h₁ h₂).mp hyy
    linarith [hy.1, hy'.2]
  have hnull : ∀ᵐ z ∂ν, characterValue γ z ∉ arc := by
    filter_upwards [heq, (hpres t).quasiMeasurePreserving.ae heq, hinv] with z hz hz' hperiod hin
    have hout : characterValue γ (z + u t) ∉ arc := by
      rw [characterValue_add_phase, ht]
      exact flip _ hin
    change f z = arc.indicator _ _ at hz
    change f (z + u t) = arc.indicator _ _ at hz'
    change (1/2 < f (z + u t)) ↔ (1/2 < f z) at hperiod
    rw [hz, hz', indicator_of_mem hin, indicator_of_notMem hout] at hperiod
    norm_num at hperiod
  have hzvol : ∀ᵐ z ∂(volume : Measure Angle), z ∉ arc := by
    rw [← hdist, ae_map_iff (continuous_characterValue _).measurable.aemeasurable hopen.measurableSet.compl]
    exact hnull
  rw [ae_iff] at hzvol
  have hp : 0 < (volume : Measure Angle) arc := hopen.measure_pos _ <|
    (nonempty_Ioo.mpr (by linarith)).image _
  exact hp.ne' (by simpa only [not_not, ofPred_mem_eq] using hzvol)

/-- A single continuous flow detects every half-arc on almost every ordinary residue fibre. -/
theorem exists_flow_detecting_arcs (e : Bool → ℕ → ℕ) (m : Model) (hm : m.Full e) :
    ∃ u : ℝ →+ Phase, Continuous u ∧ ∀ᵐ s ∂m.ordinaryHaar,
      (∀ t : ℝ, MeasurePreserving (fun z ↦ z + u t) (fibre m s) (fibre m s)) ∧
      ∀ f : Phase → ℝ, IsHalfArc (fibre m s) f →
        ∃ t : ℝ, ¬ (fun z ↦ z + u t) ⁻¹' {z | (1 / 2 : ℝ) < f z} =ᵐ[fibre m s]
          {z | (1 / 2 : ℝ) < f z} := by
  obtain ⟨-, -, -, -, hmass, -, hHaar, -⟩ := hm.1
  let : IsProbabilityMeasure m.haar := ⟨hmass⟩
  let : IsMarkovKernel (fibre m) := fibre_markov m
  obtain ⟨u, hu, hann, hdet⟩ := exists_phase_flow m.group
  refine ⟨u, hu, ?_⟩
  have hpres (q : ℚ) := fibre_translation hm (flow_ordinary_zero hm u hann q)
    (preserving_of_annihilators _ _ hHaar (u q) fun γ hγ ↦ hann γ hγ q)
  filter_upwards [ae_all_iff.mpr hpres, fibre_support hm] with s hs hmem
  have hflow := preserving_flow_of_rat (fibre m s) u hu hs
  exact ⟨hflow, moved_by_half_turn u hflow (hdet _ hmem)⟩

end
end Submission.Obl.E197__exists_flow_detecting_residue_arcs

open MeasureTheory Submission.Lib.RankedDilation Submission.Lib.ResidueArcs

theorem Submission.E197.exists_flow_detecting_residue_arcs :
    ∀ (e : Bool → ℕ → ℕ) (m : Model), m.Full e →
    ∃ u : ℝ →+ Phase, Continuous u ∧ ∀ᵐ s ∂m.ordinaryHaar,
      (∀ t : ℝ, MeasurePreserving (fun z ↦ z + u t) (fibre m s) (fibre m s)) ∧
      ∀ f : Phase → ℝ, IsHalfArc (fibre m s) f →
        ∃ t : ℝ, ¬ (fun z ↦ z + u t) ⁻¹' {z | (1 / 2 : ℝ) < f z} =ᵐ[fibre m s]
          {z | (1 / 2 : ℝ) < f z} :=
  Submission.Obl.E197__exists_flow_detecting_residue_arcs.exists_flow_detecting_arcs
