import Submission.Obl.E197__balanced_arcs_of_stable_factor.Hidden

namespace Submission.Obl.E197__balanced_arcs_of_stable_factor

open Submission.Lib.RankedDilation Submission.Lib.ResidueArcs Submission.Lib.PhaseFibreGeometry
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal Topology
noncomputable section

/-- Countability of the finite characters lets us fix an ordinary layer before
choosing the character and cut witnessing its half-arc. -/
theorem typical_characters {e : Bool → ℕ → ℕ} {d m : Model} {i : ℕ → ℕ}
    (he : AvoidingPartition e) (hd : d.Full e) (hm : m.Full e) (hf : IsFactor d m i) (c : Bool) :
    ∀ᵐ v ∂expo.prod d.ordinaryHaar, ∀ γ : Freq,
      (∃ η : Freq, ∀ z ∈ d.group, characterValue γ z = characterValue η (project i z)) ∨
      ∃ u : ℝ →+ Phase, Continuous u ∧ (∀ t, u t ∈ ordinaryKernel d) ∧
        (∀ t, characterValue γ (u t) = 0) ∧
        (ordinaryKernel m : Set Phase) ⊆ closure (range (project i ∘ u)) ∧
        ∀ᵐ z ∂fibre d v.2, flowTest u (fun p ↦ weight d.law d.haar c (v.1,p))
          (fun p ↦ rank d c (v.1,p)) z := by
  apply ae_all_iff.mpr
  intro γ
  rcases character_or_flow hd hm hf γ with h | ⟨u,hu,hG,hγ,hcl⟩
  · exact Eventually.of_forall fun _ ↦ Or.inl h
  · exact (flowTest_at_layers he hd c u hu hG).mono fun v ht ↦ Or.inr ⟨u,hu,hG,hγ,hcl,ht⟩

theorem descent_at_layers {e : Bool → ℕ → ℕ} {d m : Model} {i : ℕ → ℕ}
    (he : AvoidingPartition e) (hd : d.Full e) (hm : m.Full e) (hf : IsFactor d m i) (hreg : m.Regular)
    (hi : Inherits m.law (projectLaw i d.law) m.haar univ) (c : Bool) :
    ∀ᵐ v ∂expo.prod m.ordinaryHaar,
      ¬ LayerCommon (projectLaw m.ordinaryCoordinate (projectLaw i d.law)) m.ordinaryHaar c v →
      IsHalfArc (fibre d v.2) (fun z ↦ sectionWeight d d.law c (v.1,z)) →
      IsHalfArc (fibre m v.2) (fun z ↦ sectionWeight m (projectLaw i d.law) c (v.1,z)) := by
  let := haarProb hd
  let := haarProb hm
  obtain ⟨hH,_⟩ := ordinary_map hd hm hf
  let P := projectLaw i d.law
  have hb := factor_base hd hm hf
  obtain ⟨T,hT,hgraph⟩ := layer_stable_graph hm hb hi c
  have hπ := fibre_map hd hm (factor_haar hd hm hf)
    ((group_support hd).mono fun z hz ↦ funext (hf.2.2 z hz)) hH
  have hsource := ae_fibre hd (p := fun a ↦ sectionWeight d d.law c a = weight d.law d.haar c a ∧
    sectionWeight d d.law c a = (density d.law d.haar c a).toReal)
    ((sectionWeight_eq_weight d d.law c).and (section_eq_density (base_eq hd) c))
  have htarget := ae_fibre hm (p := fun a ↦ sectionWeight m P c a = (density P m.haar c a).toReal)
    (section_eq_density hb c)
  have hres := (hπ.and (fibre_sites hd)).and (fibre_invariant hd)
  have hres' := ((fibre_sites hm).and (fibre_invariant hm)).and (positive_stable_fibres hm hreg)
  have hfull := ((typical_characters he hd hm hf c).and (rank_dirac_layer he hd c)).and
    ((layer_transport hd hm hf c).and hsource)
  rw [hH] at hres hfull
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hres, Measure.quasiMeasurePreserving_snd.ae hres',
    hfull, htarget, hgraph, colourLayer_snd hm hb c] with v hres hres' hfull htarget hgraph hsnd
  intro hnon harc
  obtain ⟨γ,cut,hu,ha⟩ := (halfArc_iff _ _).mp harc
  obtain ⟨⟨hπ,hs⟩,hinv⟩ := hres
  obtain ⟨⟨hs',hinv'⟩,hpos⟩ := hres'
  obtain ⟨⟨hchar,hdir⟩,hp,hsource⟩ := hfull
  have hρ := density_indicator (hsource.mono fun _ h ↦ h.2) ha
  rcases hchar γ with ⟨η,hη⟩ | ⟨u,hu',hG,hγ,hcl,ht⟩
  · exact descend_visible hη (hs.mono fun _ h ↦ h.1) hπ hp hu hρ htarget
  · have hw : (fun z ↦ weight d.law d.haar c (v.1,z)) =ᵐ[fibre d v.2] (arcSet γ cut).indicator 1 :=
      (hsource.and ha).mono fun z h ↦ h.1.1.symm.trans h.2
    have hinvariant := invariant_hidden hu' hG hγ hinv ht hp hρ hw hdir
    exact (hnon (retained_common hpos hs' hinv' (fun a ha ↦ hinvariant _ (hcl ha)) hT hgraph hsnd)).elim

theorem descent {e : Bool → ℕ → ℕ} {d m : Model} {i : ℕ → ℕ} (he : AvoidingPartition e)
    (hd : d.Full e) (hm : m.Full e) (hf : IsFactor d m i) (hreg : m.Regular)
    (hi : Inherits m.law (projectLaw i d.law) m.haar univ) (c : Bool) (ha : BalancedArcs d d.law c) :
    BalancedArcs m (projectLaw i d.law) c := by
  let := haarProb hm
  obtain ⟨hH,hO⟩ := ordinary_map hd hm hf
  let p (v : Base) := ¬ LayerCommon (projectLaw m.ordinaryCoordinate (projectLaw i d.law)) m.ordinaryHaar c v →
    IsHalfArc (fibre d v.2) (fun z ↦ sectionWeight d d.law c (v.1,z)) →
    IsHalfArc (fibre m v.2) (fun z ↦ sectionWeight m (projectLaw i d.law) c (v.1,z))
  have h : ∀ᵐ v ∂expo.prod m.ordinaryHaar, p v := descent_at_layers he hd hm hf hreg hi c
  have h' := Measure.ae_ae_of_ae_prod (p := fun sx : Phase × ℝ ↦ p sx.swap)
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)
  unfold BalancedArcs at ha ⊢
  rw [hH,hO] at ha
  filter_upwards [ha,h'] with s hs ht
  filter_upwards [hs,ht] with x hx htx
  dsimp only
  intro hw
  exact htx hw.2 (hx hw)

end
end Submission.Obl.E197__balanced_arcs_of_stable_factor
