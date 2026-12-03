import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.CountableCharacterGroup
import Submission.Lib.NormalizedDilation.Projection
import Submission.Lib.PhaseFlows

namespace Submission.Obl.E197__full_extension_of_dyadic_samples

open Submission.Lib Submission.Lib.RankedDilation Submission.Lib.NormalizedDilation
open Limit.Erdos197 Filter MeasureTheory Set
open scoped Topology

private theorem phaseRates_of_realizes {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Realizes e) :
    HasPhaseRates m.scale m.frequency (phaseRelations m.group) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hrates, _⟩ := hm
  intro γ
  exact ⟨(hrates γ).1, fun h ↦ (hrates γ).2 (not_mem_phaseRelations_iff.mp h)⟩

/-- The projected and original groups have the same annihilator, as the rates of
every projected character agree on the selected rows. -/
private theorem project_group_eq {e : Bool → ℕ → ℕ} {d b : Model} {s i : ℕ → ℕ}
    (hd : d.Realizes e) (hb : b.Realizes e) (hs : StrictMono s)
    (hscale : d.scale = b.scale ∘ s) (hf : ∀ j, project i (d.frequency j) = b.frequency (s j)) :
    project i '' (d.group : Set Phase) = b.group := by
  let π : Phase →+ Phase := {
    toFun := project i
    map_zero' := rfl
    map_add' := fun _ _ ↦ rfl }
  let G := d.group.map π
  have hπ : Continuous (project i) := continuous_pi fun j ↦ continuous_apply (i j)
  have hG : IsClosed (G : Set Phase) := (hd.2.2.1.isCompact.image hπ).isClosed
  have hrel : Finsupp.mapDomain i ⁻¹' phaseRelations d.group = phaseRelations G :=
    Set.ext fun γ ↦ mapDomain_mem_phaseRelations_iff
      (show projectPhase i '' (d.group : Set Phase) = (G : Set Phase) from rfl) γ
  have hdRates := (phaseRates_of_realizes hd).projectPhase i
  have hf' : (fun j ↦ projectPhase i (d.frequency j)) = b.frequency ∘ s := funext hf
  rw [hrel, hscale, hf'] at hdRates
  have heq := hdRates.relations_eq ((phaseRates_of_realizes hb).comp_tendsto_atTop hs.tendsto_atTop)
  have hmem (K : AddSubgroup Phase) (hK : IsClosed (K : Set Phase)) (x : Phase) :
      x ∈ K ↔ ∀ γ ∈ phaseRelations K, phaseCharacter γ x = 0 :=
    ⟨fun hx _ hγ ↦ hγ x hx, PhaseFlows.mem_of_annihilator K hK x⟩
  ext x
  change x ∈ G ↔ x ∈ b.group
  rw [hmem G hG, heq, ← hmem b.group hb.2.2.1]

private theorem coordinates_eq_on_group {e : Bool → ℕ → ℕ} {m : Model}
    (hm : m.Realizes e) {a b : ℕ} (h : ∀ j, m.frequency j a = m.frequency j b) :
    ∀ p ∈ m.group, p a = p b := by
  let γ := Finsupp.single a (1 : ℤ) + Finsupp.single b (-1 : ℤ)
  have hγ (p : Phase) : phaseCharacter γ p = p a - p b := by
    simp only [γ, phaseCharacter_add, phaseCharacter_single, one_zsmul, neg_one_zsmul, sub_eq_add_neg]
  have hrel : γ ∈ phaseRelations m.group := by
    by_contra hn
    have hinf := ((phaseRates_of_realizes hm) γ).2 hn
    apply not_tendsto_nhds_of_tendsto_atTop hinf 0
    simpa only [hγ, h, sub_self, norm_zero, mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))
  intro p hp
  exact sub_eq_zero.mp ((hγ p).symm.trans (hrel p hp))

theorem isFactor_of_projected_samples {e : Bool → ℕ → ℕ} {d b : Model} {s i : ℕ → ℕ}
    (hd : d.Realizes e) (hb : b.Realizes e) (hs : StrictMono s)
    (hscale : d.scale = b.scale ∘ s) (hf : ∀ j, project i (d.frequency j) = b.frequency (s j)) :
    IsFactor d b i := by
  refine ⟨project_group_eq hd hb hs hscale hf, ?_, ?_⟩
  · have hπ : Continuous (project i) := continuous_pi fun j ↦ continuous_apply (i j)
    obtain ⟨_, _, _, _, _, _, _, hdlim, _⟩ := hd
    obtain ⟨_, _, _, _, _, _, _, hblim, _⟩ := hb
    apply tendsto_nhds_unique ((hπ.tendsto _).comp hdlim)
    simpa only [Function.comp_def, hf] using hblim.comp hs.tendsto_atTop
  · have hordD := hd.2.2.2.2.2.2.2.2.1
    obtain ⟨_, _, _, _, _, _, _, _, hordB, _⟩ := hb
    intro p hp k
    apply coordinates_eq_on_group hd (b := i (b.ordinaryCoordinate k)) _ p hp
    intro j
    exact (hordD j k).trans ((hordB (s j) k).symm.trans (congrFun (hf j).symm _))

/-- Pulling a bounded continuous test back to the full model gives exactly the
old empirical integral on each selected row. -/
theorem projectLaw_eq_of_projected_samples {e : Bool → ℕ → ℕ} {d b : Model} {s i : ℕ → ℕ}
    (hd : d.Realizes e) (hb : b.Realizes e) (hs : StrictMono s)
    (hscale : d.scale = b.scale ∘ s) (hf : ∀ j, project i (d.frequency j) = b.frequency (s j)) :
    projectLaw i d.law = b.law := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hdlim⟩ := hd
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hblim⟩ := hb
  have hpoint (n j : ℕ) : project i (n • d.frequency j) = n • b.frequency (s j) := by
    rw [← hf]
    rfl
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  change (∫ x, f x ∂(d.law : Measure Entry).map (projectEntry i)) = _
  rw [integral_map (continuous_projectEntry i).measurable.aemeasurable
    f.continuous.aestronglyMeasurable]
  apply tendsto_nhds_unique (hdlim (f.compContinuous ⟨_, continuous_projectEntry i⟩))
  simpa only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
    projectEntry, hscale, Function.comp_apply, Function.comp_def, hpoint] using
      (hblim f).comp hs.tendsto_atTop

end Submission.Obl.E197__full_extension_of_dyadic_samples
