import Submission.Obl.E197__balanced_arcs_of_stable_factor.Lifting
import Submission.Obl.E197__exists_flow_detecting_residue_arcs

namespace Submission.Obl.E197__balanced_arcs_of_stable_factor

open Submission.Lib.RankedDilation Submission.Lib.ResidueArcs Submission.Lib.RankInheritance
open Submission.Lib.PhaseFibreGeometry
open Submission.Obl.E197__exists_flow_detecting_residue_arcs (ordinary_fibre_disintegration)
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal Topology
noncomputable section

abbrev expo := expMeasure (1 : ℝ)
scoped instance : IsProbabilityMeasure expo := isProbabilityMeasure_expMeasure one_pos
scoped instance (m : Model) : IsMarkovKernel (fibre m) := fibre_markov m

theorem haarProb {m : Model} {e : Bool → ℕ → ℕ} (h : m.Full e) : IsProbabilityMeasure m.haar :=
  ⟨h.1.2.2.2.2.1⟩

theorem base_eq {m : Model} {e : Bool → ℕ → ℕ} (h : m.Full e) :
    (m.law : Measure Entry).map Prod.fst = expo.prod m.haar :=
  h.1.2.2.2.2.2.2.2.2.2.2.1

theorem group_support {m : Model} {e : Bool → ℕ → ℕ} (h : m.Full e) :
    ∀ᵐ z ∂m.haar, z ∈ m.group := h.1.2.2.2.2.2.1

theorem group_translate {m : Model} {e : Bool → ℕ → ℕ} (h : m.Full e) {a : Phase} (ha : a ∈ m.group) :
    MeasurePreserving (fun z ↦ z + a) m.haar m.haar :=
  ⟨measurable_add_const _, by simpa only [add_comm] using h.1.2.2.2.2.2.2.1 a ha⟩

scoped instance (m : Model) [IsFiniteMeasure m.haar] : IsFiniteMeasure m.ordinaryHaar :=
  m.haar.isFiniteMeasure_map _

theorem factor_haar {e : Bool → ℕ → ℕ} {d m : Model} {i : ℕ → ℕ}
    (hd : d.Full e) (hm : m.Full e) (hf : IsFactor d m i) :
    MeasurePreserving (project i) d.haar m.haar := by
  let := haarProb hd
  let := haarProb hm
  let μ := d.haar.map (project i)
  have hπ := measurable_project i
  let : IsProbabilityMeasure μ := ⟨by change d.haar.map _ univ = 1; rw [Measure.map_apply hπ .univ, preimage_univ, measure_univ]⟩
  have hs (z : Phase) (hz : z ∈ d.group) : project i z ∈ (m.group : Set Phase) := by
    rw [← hf.1]; exact mem_image_of_mem _ hz
  have hinv (a : Phase) (ha : a ∈ m.group) : MeasurePreserving (fun z ↦ z + a) μ μ := by
    change a ∈ (m.group : Set Phase) at ha
    rw [← hf.1] at ha
    obtain ⟨b,hb,rfl⟩ := ha
    refine ⟨measurable_add_const _, ?_⟩
    change (d.haar.map _).map _ = _
    rw [Measure.map_map (measurable_add_const _) hπ]
    exact ((Measure.map_map hπ (measurable_add_const b)).symm.trans
      (congrArg (Measure.map (project i)) (group_translate hd hb).map_eq))
  have hmem : ∀ᵐ p ∂μ, p ∈ m.group :=
    (ae_map_iff hπ.aemeasurable hm.1.2.2.1.measurableSet).mpr ((group_support hd).mono hs)
  refine ⟨hπ, ?_⟩
  change μ = _
  ext S hS
  let A := (fun z : Phase × Phase ↦ z.1 + z.2) ⁻¹' S
  have hA : MeasurableSet A := (measurable_fst.add measurable_snd) hS
  have h₁ : (μ.prod m.haar) A = μ S := by
    rw [Measure.prod_apply_symm hA]
    calc _ = ∫⁻ _ : Phase, μ S ∂m.haar := lintegral_congr_ae ((group_support hm).mono
          fun a ha ↦ (hinv a ha).measure_preimage hS.nullMeasurableSet)
      _ = _ := by simp
  have h₂ : (μ.prod m.haar) A = m.haar S := by
    rw [Measure.prod_apply hA]
    calc _ = ∫⁻ _ : Phase, m.haar S ∂μ := lintegral_congr_ae (hmem.mono fun a ha ↦
          (show MeasurePreserving (fun z : Phase ↦ a + z) m.haar m.haar by
            simpa only [add_comm] using group_translate hm ha).measure_preimage hS.nullMeasurableSet)
      _ = _ := by simp
  exact h₁.symm.trans h₂

theorem ordinary_map {e : Bool → ℕ → ℕ} {d m : Model} {i : ℕ → ℕ}
    (hd : d.Full e) (hm : m.Full e) (hf : IsFactor d m i) :
    d.ordinaryHaar = m.ordinaryHaar ∧
      projectLaw d.ordinaryCoordinate d.law = projectLaw m.ordinaryCoordinate (projectLaw i d.law) := by
  let := haarProb hd
  have hπ := factor_haar hd hm hf
  have ho (p : Phase) (hp : p ∈ d.group) : project d.ordinaryCoordinate p =
      project m.ordinaryCoordinate (project i p) := funext (hf.2.2 p hp)
  constructor
  · change d.haar.map _ = m.haar.map _
    rw [← hπ.map_eq, Measure.map_map (measurable_project _) hπ.measurable]
    exact Measure.map_congr ((group_support hd).mono ho)
  · apply ProbabilityMeasure.toMeasure_injective
    change (d.law : Measure Entry).map (projectEntry _) =
      ((d.law : Measure Entry).map (projectEntry i)).map (projectEntry _)
    rw [Measure.map_map (measurable_projectEntry _) (measurable_projectEntry i)]
    apply Measure.map_congr
    have hs := group_support hd
    rw [← phase_marginal_of_base (base_eq hd)] at hs
    filter_upwards [ae_of_ae_map measurable_fst.snd.aemeasurable hs] with u hu
    exact congrArg (fun z ↦ ((u.1.1,z),u.2)) (ho _ hu)

theorem fibre_map {e : Bool → ℕ → ℕ} {d m : Model} (hd : d.Full e) (hm : m.Full e)
    {f : Phase → Phase} (hf : MeasurePreserving f d.haar m.haar)
    (ho : ∀ᵐ p ∂d.haar, project d.ordinaryCoordinate p = project m.ordinaryCoordinate (f p))
    (hH : d.ordinaryHaar = m.ordinaryHaar) :
    ∀ᵐ s ∂d.ordinaryHaar, MeasurePreserving f (fibre d s) (fibre m s) := by
  let := haarProb hd
  let := haarProb hm
  have hg (m : Model) : Measurable (fun z : Phase ↦ (project m.ordinaryCoordinate z,z)) :=
    (measurable_project _).prodMk measurable_id
  have h : (fibre d).map f =ᵐ[d.ordinaryHaar] fibre m := by
    apply Kernel.ae_eq_of_compProd_eq
    rw [Measure.compProd_map hf.measurable, ordinary_fibre_disintegration hd, hH,
      ordinary_fibre_disintegration hm, ← hf.map_eq, Measure.map_map (hg _) hf.measurable,
      Measure.map_map (measurable_id.prodMap hf.measurable) (hg _)]
    exact Measure.map_congr (ho.mono fun z hz ↦ Prod.ext hz rfl)
  filter_upwards [h] with s hs
  exact ⟨hf.measurable, (Kernel.map_apply _ hf.measurable _).symm.trans hs⟩

theorem fibre_sites {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Full e) :
    ∀ᵐ s ∂m.ordinaryHaar, ∀ᵐ z ∂fibre m s, z ∈ m.group ∧ project m.ordinaryCoordinate z = s := by
  let := haarProb hm
  let E := {sz : Phase × Phase | sz.2 ∈ m.group ∧ project m.ordinaryCoordinate sz.2 = sz.1}
  have hE : MeasurableSet E := (measurable_snd hm.1.2.2.1.measurableSet).inter
    (measurableSet_eq_fun ((measurable_project _).comp measurable_snd) measurable_fst)
  apply Measure.ae_ae_of_ae_compProd (p := fun sz ↦ sz ∈ E)
  rw [ordinary_fibre_disintegration hm]
  apply (ae_map_iff (p := fun x ↦ x ∈ E) ((measurable_project _).prodMk measurable_id).aemeasurable hE).mpr
  exact (group_support hm).mono fun _ h ↦ ⟨h,rfl⟩

/-- Invariance of a finite law under a continuously parameterized family of maps is a closed test. -/
theorem closed_preserving {Y Z : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] [HasOuterApproxClosed Z]
    (F : Y → Z → Z) (hF : Continuous (uncurry F)) (ν : Measure Z) [IsFiniteMeasure ν] :
    IsClosed {a | MeasurePreserving (F a) ν ν} := by
  let I (g : BoundedContinuousFunction Z ℝ) (a : Y) := ∫ z, g (F a z) ∂ν
  have hf (a : Y) : Continuous (F a) := hF.comp (continuous_const.prodMk continuous_id)
  have hI (g : BoundedContinuousFunction Z ℝ) : Continuous (I g) :=
    continuous_of_dominated (fun a ↦ (g.continuous.comp (hf a)).aestronglyMeasurable)
      (fun a ↦ Eventually.of_forall fun z ↦ g.norm_coe_le_norm (F a z)) (integrable_const _)
      (Eventually.of_forall fun z ↦ g.continuous.comp (hF.comp (continuous_id.prodMk continuous_const)))
  convert isClosed_iInter (fun g : BoundedContinuousFunction Z ℝ ↦ isClosed_eq (hI g)
    (continuous_const (y := ∫ z, g z ∂ν))) using 1
  ext a
  simp only [mem_ofPred_eq, mem_iInter]
  constructor
  · intro h g
    exact (integral_map (μ := ν) (hf a).measurable.aemeasurable g.continuous.aestronglyMeasurable).symm.trans
      (congrArg (fun μ ↦ ∫ z, g z ∂μ) h.map_eq)
  · intro h
    refine ⟨(hf a).measurable, ext_of_forall_integral_eq_of_IsFiniteMeasure (fun g ↦ ?_)⟩
    rw [integral_map (hf a).measurable.aemeasurable g.continuous.aestronglyMeasurable]
    exact h g

theorem fibre_invariant {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Full e) :
    ∀ᵐ s ∂m.ordinaryHaar, ∀ a ∈ ordinaryKernel m,
      MeasurePreserving (fun z ↦ z+a) (fibre m s) (fibre m s) := by
  let : SecondCountableTopology Angle := EMetric.secondCountable_of_sigmaCompact _
  let : SecondCountableTopology Phase := inferInstanceAs (SecondCountableTopology (ℕ → Angle))
  let : SecondCountableTopology (ordinaryKernel m) := TopologicalSpace.Subtype.secondCountableTopology _
  obtain ⟨u,hu,hd⟩ := exists_dense_flow hm.1
  have hq (q : ℚ) := fibre_map hm hm (group_translate hm (u (q:ℝ)).property.1)
    (Eventually.of_forall (fun z ↦ by
      change ordinaryProjection m z = ordinaryProjection m (z + (u (q:ℝ) : Phase))
      rw [map_add, AddMonoidHom.mem_ker.mp (u (q:ℝ)).property.2, add_zero])) rfl
  filter_upwards [ae_all_iff.mpr hq] with s hs a ha
  let F (h : ordinaryKernel m) (p : Phase) := p + (h : Phase)
  have hc := closed_preserving F (continuous_snd.add (continuous_subtype_val.comp continuous_fst)) (fibre m s)
  exact (hd.comp Rat.denseRange_cast hu).induction_on (p := fun a ↦ MeasurePreserving (F a) (fibre m s) (fibre m s)) (⟨a,ha⟩ : ordinaryKernel m) hc hs

end
end Submission.Obl.E197__balanced_arcs_of_stable_factor
