import Submission.Obl.E197__carry_order_at_sublinear_anchor.Rows
import Submission.Lib.SublinearAnchors

namespace Submission.Obl.E197__carry_order_at_sublinear_anchor

open MeasureTheory Filter Set Function ProbabilityTheory TopologicalSpace
open Submission.Lib.RankedDilation Submission.Lib.SublinearAnchors
open Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues
open scoped ENNReal NNReal Topology BoundedContinuousFunction
set_option backward.isDefEq.respectTransparency false
noncomputable section

private theorem anchor_sequence {e : Bool → ℕ → ℕ} {m : Model} {c : Bool} {α : Phase} {ρ : ℝ}
    (h : Attainable e m c α ρ) :
    ∃ s a : ℕ → ℕ, Tendsto s atTop atTop ∧
      Tendsto (fun j ↦ (e c (a j) : ℝ)/m.scale (s j)) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ e c (a j) • m.frequency (s j)) atTop (𝓝 α) ∧
      Tendsto (fun j ↦ rankAt (e c) (m.scale (s j)) (a j)) atTop (𝓝 ρ) := by
  let z : ℕ → ℕ → (ℝ × Phase) × ℝ := fun j i ↦
    (((e c i : ℝ)/m.scale j, e c i • m.frequency j), rankAt (e c) (m.scale j) i)
  obtain ⟨U, hU⟩ := (𝓝 (((0 : ℝ),α),ρ)).exists_antitone_basis
  have hchoice (n : ℕ) : ∃ j i, n ≤ j ∧ z j i ∈ U n := by
    obtain ⟨p,hp,j,hj,i,rfl⟩ := mem_closure_iff_nhds.mp (h n) (U n) (hU.mem n)
    exact ⟨j,i,hj,hp⟩
  choose s a hs ha using hchoice
  have hz := hU.tendsto ha
  exact ⟨s, a, tendsto_atTop_mono hs tendsto_id,
    hz.fst_nhds.fst_nhds, hz.fst_nhds.snd_nhds, hz.snd_nhds⟩

/-- At the limit the reflected source law is absolutely continuous with
respect to the part of the target law outside its forbidden window. -/
theorem reflected_window_ac {e : Bool → ℕ → ℕ} {m : Model} (he : AvoidingPartition e)
    (hm : m.Realizes e) {α : Phase} {ρ : ℝ} {c : Bool} (h : Attainable e m c α ρ)
    {l q : Label} (hl : l.colour = c) (hq : q.colour = c) (hpos : 0 < l.realLower)
    (hord : orderedWindows ρ l q) :
    (Measure.map (anchorAffine α) (Measure.map Prod.fst ((m.law : Measure Entry).restrict l.window)))
      ≪ Measure.map Prod.fst ((m.law : Measure Entry).restrict q.windowᶜ) := by
  obtain ⟨s, a, hs, hsmall, hphase, hrank⟩ := anchor_sequence h
  let row (j : ℕ) := rankedFiniteMeasure he.1 (hm.1 (s j)) (fun n ↦ n • m.frequency (s j))
  let A (j : ℕ) := e c (a j)
  let f (j : ℕ) := rowReflection (m.scale (s j)) (m.frequency (s j)) (A j)
  let law := m.law.toFiniteMeasure
  let marginal (μ : FiniteMeasure Entry) (S : Set Entry) := (μ.restrict S).map Prod.fst
  let K : ℝ≥0 := (Real.exp l.realUpper).toNNReal
  have hrows : Tendsto row atTop (𝓝 law) := (rows_tendsto he.1 hm).comp hs
  have hrest (S : Set Entry) (hS : MeasurableSet S) (hnull : (m.law : Measure Entry) (frontier S) = 0) :
      Tendsto (fun j ↦ marginal (row j) S) atTop (𝓝 (marginal law S)) := by
    apply FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ _ continuous_fst
    exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
      (tendsto_setIntegral_of_null_frontier hrows hS hnull)
  have hnull (w : Label) : (m.law : Measure Entry) (frontier w.window) = 0 := by
    obtain ⟨_,_,_,_,hmass,_,_,_,_,_,hb,hr,_⟩ := hm
    let : IsProbabilityMeasure m.haar := ⟨hmass⟩
    obtain ⟨_,_,hc⟩ := hr w.colour
    exact measure_frontier_set_eq_zero_of_marginals hb w hc
  have hshift := hsmall.neg.prodMk_nhds hphase.neg
  have hsrc : Tendsto (fun j ↦ (marginal (row j) l.window).map (f j)) atTop
      (𝓝 ((marginal law l.window).map (anchorAffine α))) := by
    change Tendsto (fun j ↦ (marginal (row j) l.window).map (fun p ↦ f j p)) atTop
      (𝓝 ((marginal law l.window).map (fun p ↦ anchorAffine α p)))
    simpa only [f, rowReflection, anchorAffine, doublePoint, A, Prod.mk_add_mk,
      neg_zero, add_zero, sub_eq_add_neg] using
      finiteMeasure_map_add (hrest _ (measurableSet_window _) (hnull l)) hshift continuous_doublePoint
  have hdst : Tendsto (fun j ↦ K • marginal (row j) q.windowᶜ) atTop
      (𝓝 (K • marginal law q.windowᶜ)) :=
    (hrest _ (measurableSet_window q).compl (by rw [frontier_compl]; exact hnull q)).const_smul K
  have horder : ∀ᶠ j in atTop, orderedWindows (rankAt (e c) (m.scale (s j)) (a j)) l q := by
    rcases hord with ⟨hr, hq'⟩ | ⟨hr, hq'⟩
    · exact (hrank.eventually_lt_const hr).mono fun j hj ↦ Or.inl ⟨hj,hq'⟩
    · exact (hrank.eventually_const_lt hr).mono fun j hj ↦ Or.inr ⟨hj,hq'⟩
  have hrow : ∀ᶠ j in atTop, ((marginal (row j) l.window).map (f j)).toMeasure ≤
      (K • marginal (row j) q.windowᶜ).toMeasure := by
    filter_upwards [hsmall.eventually_lt_const (show (0 : ℝ) < l.realLower by exact_mod_cast hpos),
      horder] with j hj hj'
    simp only [marginal, FiniteMeasure.toMeasure_map, FiniteMeasure.restrict_measure_eq,
      FiniteMeasure.toMeasure_smul, Measure.map_map (continuous_rowReflection ..).measurable measurable_fst,
      f]
    exact reflected_row_le he (hm.1 _) _ hl hq (a j) hj.le hj'
  have hle : ((marginal law l.window).map (anchorAffine α)).toMeasure ≤
      (K • marginal law q.windowᶜ).toMeasure := by
    apply measure_le_of_integral_le_of_hasCompactSupport
    intro g hg hcompact hnonneg
    let probe : (ℝ × Phase) →ᵇ ℝ := ofCompactSupport g hg hcompact
    apply le_of_tendsto_of_tendsto
      (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hsrc probe)
      (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hdst probe)
    exact hrow.mono fun j hj ↦ integral_mono_measure hj (.of_forall hnonneg) (probe.integrable _)
  apply (Measure.absolutelyContinuous_of_le hle).trans
  exact Measure.smul_absolutelyContinuous (c := (K : ℝ≥0∞))

/-- On a site of full source-window density the reflected point cannot also
have full target-window density. -/
theorem incompatible_full_windows {e : Bool → ℕ → ℕ} {m : Model} (he : AvoidingPartition e)
    (hm : m.Realizes e) {α : Phase} {ρ : ℝ} {c : Bool} (h : Attainable e m c α ρ)
    {l q : Label} (hl : l.colour = c) (hq : q.colour = c) (hpos : 0 < l.realLower)
    (hord : orderedWindows ρ l q) :
    ∀ᵐ z ∂(expMeasure 1).prod m.haar, l.density m z = 1 →
      q.density m (anchorAffine α z) ≠ 1 := by
  let base := (expMeasure 1).prod m.haar
  let μ (S : Set Entry) := Measure.map Prod.fst ((m.law : Measure Entry).restrict S)
  have ⟨_,_,_,_,hmass,_,_,_,_,_,hb,_,_⟩ := hm
  let : IsProbabilityMeasure m.haar := ⟨hmass⟩
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let (S : Set Entry) : IsFiniteMeasure (μ S) := inferInstanceAs
    (IsFiniteMeasure (Measure.map Prod.fst ((m.law : Measure Entry).restrict S)))
  have hμ (S : Set Entry) : μ S ≪ base := Measure.absolutelyContinuous_of_le
    ((Measure.map_mono Measure.restrict_le_self measurable_fst).trans_eq hb)
  have hsum : μ q.window + μ q.windowᶜ = base := by
    dsimp only [base, μ]
    rw [← hb, ← Measure.map_add _ _ measurable_fst,
      Measure.restrict_add_restrict_compl (measurableSet_window _)]
  have hcomp : ∀ᵐ z ∂μ q.windowᶜ, q.density m z ≠ 1 := by
    rw [← Measure.withDensity_rnDeriv_eq _ _ (hμ _), ae_withDensity_iff (Measure.measurable_rnDeriv _ _)]
    have hadd := Measure.rnDeriv_add' (μ q.window) (μ q.windowᶜ) base
    rw [hsum] at hadd
    filter_upwards [hadd, Measure.rnDeriv_self base] with z hz hone hc hfull
    have heq : (μ q.window).rnDeriv base z + (μ q.windowᶜ).rnDeriv base z = 1 := hz.symm.trans hone
    change ((μ q.window).rnDeriv base z).toReal = 1 at hfull
    have hf := ENNReal.add_ne_top.mp (heq.trans_ne ENNReal.one_ne_top)
    have hreal := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_add hf.1 hf.2, ENNReal.toReal_one, hfull] at hreal
    have := ENNReal.toReal_pos hc hf.2
    linarith
  have ha := reflected_window_ac he (m := m) (c := c) hm h hl hq hpos hord
  have hs := ae_of_ae_map (continuous_anchorAffine α).measurable.aemeasurable (ha.ae_le hcomp)
  change ∀ᵐ z ∂μ l.window, q.density m (anchorAffine α z) ≠ 1 at hs
  rw [← Measure.withDensity_rnDeriv_eq _ _ (hμ _), ae_withDensity_iff (Measure.measurable_rnDeriv _ _)] at hs
  filter_upwards [hs] with z hz hfull
  apply hz
  intro hn
  change ((μ l.window).rnDeriv base z).toReal = 1 at hfull
  simp [hn] at hfull

end
end Submission.Obl.E197__carry_order_at_sublinear_anchor
