import Submission.Obl.E197__balanced_arcs_of_stable_factor.Transport
import Submission.Obl.E197__half_arc_at_two_varying_ranks.FlowSections
import Submission.Obl.E197__half_arc_at_two_varying_ranks.Packing.IntervalRank

namespace Submission.Obl.E197__balanced_arcs_of_stable_factor

open Submission.Lib.RankedDilation Submission.Lib.ResidueArcs Submission.Lib.RankInheritance
open Submission.Lib.PhaseFibreGeometry
open Submission.Obl.E197__half_arc_at_two_varying_ranks (phaseRank measurable_phaseRank
  ae_isExtremalOrConstant_on_flow_of_isFull ae_condKernel_eq_dirac_and_not_mem_uIoo_of_isFull
  IsExtremalOrConstant ae_eq_const_of_ae_reflection_rank
  exists_ae_restrict_eq_const_of_locally_ae_restrict_eq_const)
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal Topology
noncomputable section

abbrev rank (d : Model) (c : Bool) : Base → ℝ := phaseRank d c

theorem measurable_rank (d : Model) (c : Bool) : Measurable (rank d c) :=
  measurable_phaseRank _ _

def flowTest (u : ℝ →+ Phase) (w R : Phase → ℝ) (z : Phase) : Prop :=
  ∀ᵐ st ∂(volume : Measure ℝ).prod volume,
    let a := z + u st.1
    let b := z + u st.2
    let c := z + u (2*st.2-st.1)
    0 < w a → 0 < w b → 0 < w c → IsExtremalOrConstant (R a) (R b) (R c)

theorem flowTest_at_layers {e : Bool → ℕ → ℕ} {d : Model} (he : AvoidingPartition e)
    (hd : d.Full e) (c : Bool) (u : ℝ →+ Phase) (hu : Continuous u)
    (hG : ∀ t, u t ∈ ordinaryKernel d) :
    ∀ᵐ v ∂expo.prod d.ordinaryHaar, ∀ᵐ z ∂fibre d v.2,
      flowTest u (fun p ↦ weight d.law d.haar c (v.1,p)) (fun p ↦ rank d c (v.1,p)) z := by
  apply ae_fibre hd (p := fun xz ↦ flowTest u (fun p ↦ weight d.law d.haar c (xz.1,p))
    (fun p ↦ rank d c (xz.1,p)) xz.2)
  exact ae_isExtremalOrConstant_on_flow_of_isFull he.2 hd c u hu (fun t ↦ (hG t).1)

theorem rank_dirac_layer {e : Bool → ℕ → ℕ} {d : Model} (he : AvoidingPartition e)
    (hd : d.Full e) (c : Bool) :
    ∀ᵐ v ∂expo.prod d.ordinaryHaar, ∀ᵐ z ∂fibre d v.2, 0 < weight d.law d.haar c (v.1,z) →
      (layerRanks d.law c).condKernel (v.1,z) = Measure.dirac (rank d c (v.1,z)) :=
  ae_fibre hd (p := fun a ↦ 0 < weight d.law d.haar c a →
    (layerRanks d.law c).condKernel a = Measure.dirac (rank d c a))
    (ae_condKernel_eq_dirac_and_not_mem_uIoo_of_isFull he.2 hd c).1

private theorem line_constant {r : ℝ → ℝ} (hr : Measurable r)
    (h : ∀ᵐ p ∂(volume : Measure ℝ).prod volume,
      IsExtremalOrConstant (r p.1) (r p.2) (r (2*p.2-p.1))) :
    ∃ b : ℝ, ∀ᵐ t ∂volume, r t = b := by
  rw [← Measure.restrict_univ (μ := (volume : Measure ℝ))]
  apply exists_ae_restrict_eq_const_of_locally_ae_restrict_eq_const isPreconnected_univ univ_nonempty
  intro a _
  refine ⟨Ioo (a-1) (a+1),isOpen_Ioo,⟨by linarith,by linarith⟩,subset_univ _,?_⟩
  exact ae_eq_const_of_ae_reflection_rank (by linarith) hr (h.mono fun _ hp _ _ _ ↦ hp)

/-- On a flow-invariant pure set, interval rank constancy makes every fixed
translation along the flow preserve the rank almost everywhere. -/
theorem rank_translation {ν : Measure Phase} [IsFiniteMeasure ν] {w R : Phase → ℝ}
    (hw : Measurable w) (hR : Measurable R) (u : ℝ →+ Phase) (hu : Continuous u)
    (hp : ∀ t, MeasurePreserving (fun z ↦ z + u t) ν ν)
    (hpos : ∀ᵐ z ∂ν, 0 < w z) (htest : ∀ᵐ z ∂ν, flowTest u w R z) (k : ℝ) :
    ∀ᵐ z ∂ν, R (z + u k) = R z := by
  let good (st : ℝ × ℝ) (z : Phase) :=
    0 < w (z+u st.1) ∧ 0 < w (z+u st.2) ∧ 0 < w (z+u (2*st.2-st.1))
  have hgood : ∀ᵐ z ∂ν, ∀ᵐ st ∂(volume : Measure ℝ).prod volume, good st z := by
    apply (Measure.ae_ae_comm (p := good) ?_).mp
    · exact Eventually.of_forall fun st ↦ ((hp _).quasiMeasurePreserving.ae hpos).and
        (((hp _).quasiMeasurePreserving.ae hpos).and ((hp _).quasiMeasurePreserving.ae hpos))
    · dsimp only [good]
      have meas (g : (ℝ × ℝ) × Phase → ℝ) (hg : Measurable g) :
          MeasurableSet {x | 0 < w (x.2 + u (g x))} :=
        measurableSet_lt measurable_const (hw.comp (measurable_snd.add (hu.measurable.comp hg)))
      exact (meas _ measurable_fst.fst).inter ((meas _ measurable_fst.snd).inter
        (meas _ ((measurable_fst.snd.const_mul 2).sub measurable_fst.fst)))
  have heq : ∀ᵐ z ∂ν, ∀ᵐ t ∂(volume : Measure ℝ), R ((z+u t)+u k) = R (z+u t) := by
    filter_upwards [htest,hgood] with z hz hg
    obtain ⟨b,hb⟩ := line_constant (r := fun t ↦ R (z + u t))
      (hR.comp (measurable_const.add hu.measurable))
      ((hz.and hg).mono fun st hs ↦ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2)
    filter_upwards [hb,(measurePreserving_add_right volume k).quasiMeasurePreserving.ae hb] with t ht htk
    exact (by simpa only [map_add, add_assoc] using htk.trans ht.symm)
  obtain ⟨t,ht⟩ := ((Measure.ae_ae_comm (p := fun z t ↦ R (z+u t+u k) = R (z+u t))
    (measurableSet_eq_fun (by fun_prop) (by fun_prop))).mp heq).exists
  have hback := (hp (-t)).quasiMeasurePreserving.ae ht
  simpa only [map_neg, neg_add_cancel_right] using hback

def shiftRank (a : Phase) (zr : Phase × ℝ) : Phase × ℝ := (zr.1+a,zr.2)

theorem translate_projected_graph {i : ℕ → ℕ} {ν : Measure Phase} [IsFiniteMeasure ν]
    {M : Measure (Phase × ℝ)} {R : Phase → ℝ} (hR : Measurable R)
    (hmap : ν.map (fun z ↦ (project i z,R z)) = M) {u : ℝ →+ Phase}
    (hp : ∀ t, MeasurePreserving (fun z ↦ z+u t) ν ν)
    (hRinv : ∀ t, ∀ᵐ z ∂ν, R (z+u t) = R z) :
    ∀ a ∈ closure (range (project i ∘ u)), MeasurePreserving (shiftRank a) M M := by
  let : IsFiniteMeasure M := hmap ▸ (ν.isFiniteMeasure_map (fun z ↦ (project i z,R z)))
  have hF : Continuous (uncurry shiftRank) :=
    (continuous_snd.fst.add continuous_fst).prodMk continuous_snd.snd
  let : SecondCountableTopology Angle := EMetric.secondCountable_of_sigmaCompact _
  let : SecondCountableTopology Phase := inferInstanceAs (SecondCountableTopology (ℕ → Angle))
  have hc := closed_preserving shiftRank hF M
  apply closure_minimal _ hc
  rintro _ ⟨t,rfl⟩
  let f (z : Phase) := (project i z,R z)
  have hf : Measurable f := (measurable_project _).prodMk hR
  have hp' : MeasurePreserving f ν M := ⟨hf,hmap⟩
  have hg := (hp'.comp (hp t)).congr (f' := fun z ↦ shiftRank (project i (u t)) (f z))
    (by exact ((measurable_fst.add_const _).prodMk measurable_snd).comp hf)
    ((hRinv t).mono fun z hz ↦ Prod.ext rfl hz)
  have ht : Measurable (shiftRank ((project i ∘ u) t)) :=
    (measurable_fst.add_const _).prodMk measurable_snd
  exact ⟨ht, by rw [← hp'.map_eq, Measure.map_map ht hf]; exact hg.map_eq.trans hmap.symm⟩

/-- A translation-invariant law on a residue fibre times the ranks that lies
on a rank graph above a positive part of that fibre has a single rank. -/
theorem common_of_invariant_graph {m : Model} {s : Phase} {M : Measure (Phase × ℝ)} [IsFiniteMeasure M]
    {J : Set Phase} (hJ : MeasurableSet J) (hpos : 0 < fibre m s J)
    (hs : ∀ᵐ z ∂fibre m s, z ∈ m.group ∧ project m.ordinaryCoordinate z = s)
    (hsM : ∀ᵐ zr ∂M, zr.1 ∈ m.group ∧ project m.ordinaryCoordinate zr.1 = s)
    (hν : ∀ a ∈ ordinaryKernel m, MeasurePreserving (fun z ↦ z+a) (fibre m s) (fibre m s))
    (hM : ∀ a ∈ ordinaryKernel m, MeasurePreserving (shiftRank a) M M)
    {R : Phase → ℝ} (hR : Measurable R) (hg : ∀ᵐ zr ∂M, zr.1 ∈ J → zr.2 = R zr.1) :
    ∃ b : ℝ, ∀ᵐ r ∂M.snd, r = b := by
  obtain ⟨z₀,hz₀⟩ := hs.exists
  have hdiff (z : Phase) (hz : z ∈ m.group ∧ project m.ordinaryCoordinate z = s) :
      z-z₀ ∈ ordinaryKernel m :=
    ⟨m.group.sub_mem hz.1 hz₀.1, (ordinaryProjection m).map_sub z z₀ |>.trans (sub_eq_zero.mpr (hz.2.trans hz₀.2.symm))⟩
  have htranslate : ∀ᵐ z ∂fibre m s, ∀ᵐ zr ∂M, zr.1 + (z-z₀) ∈ J → zr.2 = R (zr.1 + (z-z₀)) :=
    hs.mono fun z hz ↦ (hM _ (hdiff z hz)).quasiMeasurePreserving.ae hg
  have heach : ∀ᵐ zr ∂M, ∀ᵐ z ∂fibre m s, z ∈ J → zr.2 = R z := by
    have hx := (Measure.ae_ae_comm (p := fun (z : Phase) (zr : Phase × ℝ) ↦
      zr.1 + (z-z₀) ∈ J → zr.2 = R (zr.1 + (z-z₀))) (by
        exact ((show Measurable (fun x : Phase × (Phase × ℝ) ↦ x.2.1 + (x.1-z₀)) by fun_prop) hJ).imp
          (measurableSet_eq_fun measurable_snd.snd (by fun_prop)))).mp htranslate
    filter_upwards [hx,hsM] with zr hzr hz
    let a := zr.1-z₀
    have h' := (hν (-a) ((ordinaryKernel m).neg_mem (hdiff _ hz))).quasiMeasurePreserving.ae hzr
    filter_upwards [h'] with z h
    simpa only [show zr.1 + (z + -a - z₀) = z by dsimp [a]; abel] using h
  have hfinal := (Measure.ae_ae_comm (p := fun (zr : Phase × ℝ) (z : Phase) ↦ z ∈ J → zr.2 = R z)
    ((measurable_snd hJ).imp (measurableSet_eq_fun measurable_fst.snd (hR.comp measurable_snd)))).mp heach
  let : (ae ((fibre m s).restrict J)).NeBot := ae_neBot.mpr (mt Measure.restrict_eq_zero.mp hpos.ne')
  obtain ⟨z,hj,hz⟩ := ((ae_restrict_mem (μ := fibre m s) hJ).and (ae_restrict_of_ae hfinal)).exists
  exact ⟨R z,(ae_map_iff measurable_snd.aemeasurable (measurableSet_singleton _)).mpr
    (hz.mono fun _ h ↦ h hj)⟩

end
end Submission.Obl.E197__balanced_arcs_of_stable_factor
