import Submission.Lib.LayerHalfArcs
import Submission.Lib.RankInheritance
import Submission.Obl.E197__two_varying_layer_ranks_null.ArcIntervals
import Submission.Obl.E197__two_varying_layer_ranks_null.Origin

namespace Submission.Obl.E197__two_varying_layer_ranks_null

open MeasureTheory Filter Set ProbabilityTheory
open Submission.Lib.RankedDilation Submission.Lib.LayerHalfArcs
open scoped ENNReal

private theorem ae_exp_iff {p : ℝ → Prop} :
    (∀ᵐ x ∂expMeasure 1, p x) ↔ ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), p x := by
  have hm : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  rw [show expMeasure 1 = volume.withDensity (exponentialPDF 1) from rfl,
    ae_withDensity_iff hm, ae_restrict_iff' measurableSet_Ioi]
  apply eventually_congr
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) (0 : ℝ)] with x hx
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · simp [exponentialPDF_of_neg hneg, mem_Ioi, not_lt_of_gt hneg]
  · have hpdf : exponentialPDF 1 x ≠ 0 := (ENNReal.ofReal_pos.mpr (exponentialPDFReal_pos one_pos hpos)).ne'
    simp [hpdf, hpos]

-- The marginal identity follows the argument for phaseWeight in the workspace
-- module Erdos197/Analysis/Combinatorics/ArithmeticProgression/ConditionalRanks.
private theorem ae_complementary_weights {P : Law} {H : Measure Phase} [IsFiniteMeasure H]
    (hbase : Measure.map Prod.fst (P : Measure Entry) = (expMeasure 1).prod H) :
    ∀ᵐ p ∂H, ∀ᵐ x ∂expMeasure 1, weight P H false (x,p) + weight P H true (x,p) = 1 := by
  let := isProbabilityMeasure_expMeasure (zero_lt_one : (0 : ℝ)<1)
  let μ := (expMeasure 1).prod H
  let Q (c : Bool) := Measure.map Prod.fst (layerRanks P c)
  have hQ (c : Bool) : Q c = Measure.map Prod.fst
      ((P : Measure Entry).restrict {u | u.2.1 = c}) := by
    dsimp only [Q]
    rw [layerRanks, Measure.map_map measurable_fst (by fun_prop)]
    rfl
  have hfin (c : Bool) : IsFiniteMeasure (Q c) := by rw [hQ]; infer_instance
  have hsum : Q false + Q true = μ := by
    rw [hQ, hQ, ← Measure.map_add _ _ measurable_fst, ← Measure.restrict_union]
    · have hu : {u : Entry | u.2.1 = false} ∪ {u : Entry | u.2.1 = true} = univ :=
        eq_univ_of_forall fun u => (Bool.eq_false_or_eq_true _).symm
      rwa [hu, Measure.restrict_univ]
    · exact disjoint_left.mpr fun u hx hy => Bool.false_ne_true (hx.symm.trans hy)
    · exact (measurable_snd.fst) (measurableSet_singleton true)
  have h := Measure.rnDeriv_add' (Q false) (Q true) μ
  rw [hsum] at h
  apply Measure.ae_ae_of_ae_prod (p := fun p : Phase × ℝ =>
    weight P H false (p.2,p.1) + weight P H true (p.2,p.1) = 1)
  apply Measure.measurePreserving_swap.quasiMeasurePreserving.ae (p := fun z =>
    weight P H false z + weight P H true z = 1)
  filter_upwards [h, Measure.rnDeriv_self μ] with z hz hself
  have hone : (Q false).rnDeriv μ z + (Q true).rnDeriv μ z = 1 := hz.symm.trans hself
  have hft := ENNReal.add_ne_top.mp (hone.trans_ne ENNReal.one_ne_top)
  change ((Q false).rnDeriv μ z).toReal + ((Q true).rnDeriv μ z).toReal = 1
  rw [← ENNReal.toReal_add hft.1 hft.2, hone, ENNReal.toReal_one]

/-- Disintegrate an almost-everywhere statement on full phases over the
ordinary phase. This direction does not require measurability of the predicate. -/
private theorem ae_fibre_of_ae_phase {m : Model} [IsFiniteMeasure m.haar]
    (hbase : Measure.map Prod.fst (m.law : Measure Entry) = (expMeasure 1).prod m.haar)
    {good : Phase → Prop} (hgood : ∀ᵐ p ∂m.haar, good p) :
    ∀ᵐ s ∂m.ordinaryHaar, ∀ᵐ p ∂fibreLaw m s, good p := by
  let g (u : Entry) := (project m.ordinaryCoordinate u.1.2, u.1.2)
  let J := Measure.map g (m.law : Measure Entry)
  have hf : Measurable (project m.ordinaryCoordinate) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hg : Measurable g := (hf.comp measurable_fst.snd).prodMk measurable_fst.snd
  have : IsFiniteMeasure J := (m.law : Measure Entry).isFiniteMeasure_map g
  have hphase := Submission.Lib.RankInheritance.phase_marginal_of_base hbase
  have hfst : J.fst = m.ordinaryHaar := by
    change Measure.map Prod.fst (Measure.map g _) = Measure.map _ m.haar
    rw [Measure.map_map measurable_fst hg, ← hphase, Measure.map_map hf measurable_fst.snd]
    rfl
  have hsnd : J.snd = m.haar := by
    change Measure.map Prod.snd (Measure.map g _) = m.haar
    rw [Measure.map_map measurable_snd hg]; exact hphase
  rw [← hfst]
  change ∀ᵐ s ∂J.fst, ∀ᵐ p ∂J.condKernel s, good p
  apply Measure.ae_ae_of_ae_compProd (p := fun pr => good pr.2)
  rw [Measure.disintegrate]
  apply ae_of_ae_map measurable_snd.aemeasurable
  rwa [← hsnd] at hgood

private theorem slope_zero {w : Bool → ℝ → ℝ}
    (horigin : ∀ c, (∃ b : ℚ, 0 < b ∧ ∀ᵐ x ∂(expMeasure 1).restrict (Ioo 0 (b : ℝ)),
      w c x = 0) → ∀ᵐ x ∂expMeasure 1, w c x = 0)
    (hsum : ∀ᵐ x ∂expMeasure 1, w false x + w true x = 1)
    (z : AddCircle (1 : ℝ)) {a b : ℝ}
    (harc : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), w false x =
      openHalf.indicator (fun _ ↦ (1 : ℝ)) (z - ((a*x+b : ℝ) : AddCircle (1 : ℝ)))) :
    a = 0 := by
  by_contra ha
  obtain ⟨q,s,v,hq,hs,hv,hinit,hnext⟩ := half_indicator_intervals z ha b
  have haexp := ae_exp_iff.mpr harc
  have hnear : ∀ᵐ x ∂(expMeasure 1).restrict (Ioo 0 (q : ℝ)), w false x = v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae haexp] with x hx h
    exact h.trans (hinit x hx)
  have hglobal : ∀ᵐ x ∂expMeasure 1, w false x = v := by
    rcases hv with rfl | rfl
    · exact horigin false ⟨q,hq,hnear⟩
    · have hd : ∀ᵐ x ∂(expMeasure 1).restrict (Ioo 0 (q : ℝ)), w true x = 0 := by
        filter_upwards [hnear, ae_restrict_of_ae hsum] with x hx hsumx
        linarith
      filter_upwards [horigin true ⟨q,hq,hd⟩, hsum] with x h ht
      linarith
  have he := (ae_restrict_iff' measurableSet_Ioi).mp ((ae_exp_iff.mp hglobal).and harc)
  have hpos : volume (Ioo s (s+(q : ℝ))) ≠ 0 := by
    have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
    simp [Real.volume_Ioo, ENNReal.ofReal_eq_zero, hqr.not_ge]
  obtain ⟨x,hx,hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos (ae_restrict_of_ae he)
  have hh := hgood (hs.trans hx.1)
  have hv' := hh.1.symm.trans (hh.2.trans (hnext x hx))
  rcases hv with rfl | rfl <;> norm_num at hv'

/-- An affine half-arc profile in a model with persistence of initial absence
has zero slope at almost every ordinary residue. -/
theorem ae_affine_arc_stationary {m : Model} {e : Bool → ℕ → ℕ} (hreal : m.Realizes e)
    (hinitial : ∀ q : ℚ, 0 < q → Inherits m.law m.law m.haar (Ioo 0 (q : ℝ))) :
    ∀ᵐ s ∂m.ordinaryHaar, ∀ (γ : ℕ →₀ ℤ) (a b : ℝ),
      (∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), ArcAt m s x γ ((a*x+b : ℝ) : AddCircle (1 : ℝ))) →
      a = 0 := by
  have hpersist := ae_weight_zero_of_origin hreal hinitial
  obtain ⟨_, _, _, _, hmass, _, _, _, _, _, hbase, _⟩ := hreal
  let : IsProbabilityMeasure m.haar := ⟨hmass⟩
  have hp := ae_fibre_of_ae_phase hbase
    (hpersist.and (ae_complementary_weights hbase))
  filter_upwards [hp] with s hs
  intro γ a b hprofile
  have : IsProbabilityMeasure (fibreLaw m s) := by unfold fibreLaw; infer_instance
  let eqn (x : ℝ) (p : Phase) := weight m.law m.haar false (x,p) =
    openHalf.indicator (fun _ ↦ (1 : ℝ)) (characterValue γ p - ((a*x+b : ℝ) : AddCircle (1 : ℝ)))
  have hcv : Measurable (characterValue γ) := by
    change Measurable fun p : Phase => ∑ i ∈ γ.support, γ i • p i
    exact Finset.measurable_fun_sum _ fun i _ => ((continuous_apply i).zsmul (γ i)).measurable
  have hm : MeasurableSet {p : ℝ × Phase | eqn p.1 p.2} := by
    exact measurableSet_eq_fun (Measure.measurable_rnDeriv _ _).ennreal_toReal
      ((measurable_const.indicator isOpen_openHalf.measurableSet).comp
        ((hcv.comp measurable_snd).sub (by fun_prop)))
  have hsections : ∀ᵐ p ∂fibreLaw m s, ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), eqn x p :=
    (Measure.ae_ae_comm hm).mp hprofile
  obtain ⟨p, ⟨hnear, hsum⟩, heq⟩ := (hs.and hsections).exists
  exact slope_zero (w := fun c x => weight m.law m.haar c (x,p)) hnear hsum _ heq

end Submission.Obl.E197__two_varying_layer_ranks_null
