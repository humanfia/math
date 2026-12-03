import Submission.Lib.NormalizedDilation

open Filter Set Function MeasureTheory TopologicalSpace
open scoped Topology ENNReal OnePoint

namespace Submission.Obl.E197__realizes_backward_limit_on_retained_phases

open Submission.Lib.RankedDilation Submission.Lib.NormalizedDilation

/-- A measurable map preserves weak convergence when its discontinuities
have zero mass for the limiting probability. -/
private theorem tendsto_map_ae_continuousAt {A B : Type*}
    [MeasurableSpace A] [TopologicalSpace A] [OpensMeasurableSpace A] [HasOuterApproxClosed A]
    [MeasurableSpace B] [TopologicalSpace B] [BorelSpace B]
    {μ : ProbabilityMeasure A} {μs : ℕ → ProbabilityMeasure A} (h : Tendsto μs atTop (𝓝 μ))
    {f : A → B} (hm : Measurable f) (hf : ∀ᵐ x ∂(μ : Measure A), ContinuousAt f x) :
    Tendsto (fun n ↦ (μs n).map f) atTop (𝓝 (μ.map f)) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro F hF
  simp only [ProbabilityMeasure.map_apply' _ hm.aemeasurable hF.measurableSet]
  refine (limsup_le_limsup (.of_forall (fun n ↦
    measure_mono (μ := (μs n : Measure A)) (subset_closure (s := f ⁻¹' F))))).trans ?_
  apply (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h isClosed_closure).trans
  apply measure_mono_ae
  filter_upwards [hf] with x hx
  intro hclosure
  by_contra hn
  exact (mem_closure_iff_frequently.mp hclosure) (hx (hF.isOpen_compl.mem_nhds hn))

private theorem tendsto_rank_cut {ι : Type*} {L : Filter ι} {P : Law} {W : ι → Law}
    (hW : Tendsto W L (𝓝 P)) (c : Bool) {r : ℝ} {rs : ι → ℝ} (hrs : Tendsto rs L (𝓝 r))
    (hnull : rankMarginal P c {r} = 0) :
    Tendsto (fun i ↦ cumulative (rankMarginal (W i) c) (rs i)) L
      (𝓝 (cumulative (rankMarginal P c) r)) := by
  let : MetricSpace (Entry × ℝ) := metrizableSpaceMetric _
  let C := {z : Entry × ℝ | z.1.2.1 = c}
  let U := {z : Entry × ℝ | z.1.2.2 < z.2}
  let D := {z : Entry × ℝ | z.1.2.2 = z.2}
  have hc : IsClopen C := (isClopen_discrete ({c} : Set Bool)).preimage continuous_fst.snd.fst
  have hu : IsOpen U := isOpen_lt continuous_fst.snd.snd continuous_snd
  have hval (Q : Law) (v : ℝ) (G : Set (Entry × ℝ)) (hG : MeasurableSet G) :
      (Q.prod (diracProba v) : Measure (Entry × ℝ)) G = (Q : Measure Entry) ((fun u ↦ (u,v)) ⁻¹' G) := by
    change ((Q : Measure Entry).prod (Measure.dirac v)) G = _
    rw [Measure.prod_dirac, Measure.map_apply measurable_prodMk_right hG]
  have hcut (Q : Law) (v : ℝ) :
      (Q.prod (diracProba v) : Measure (Entry × ℝ)) (C ∩ U) = rankMarginal Q c (Iio v) := by
    rw [hval _ _ _ (hc.isClosed.measurableSet.inter hu.measurableSet)]
    delta rankMarginal
    rw [Measure.map_apply (f := fun u : Entry ↦ u.2.2) measurable_snd.snd measurableSet_Iio,
      Measure.restrict_apply (measurable_snd.snd measurableSet_Iio), inter_comm]
    rfl
  have hbd : (P.prod (diracProba r) : Measure (Entry × ℝ)) (frontier (C ∩ U)) = 0 := by
    have hsub : frontier (C ∩ U) ⊆ C ∩ D := by
      have := frontier_inter_subset C U
      rw [hc.frontier_eq, empty_inter, empty_union, hc.isClosed.closure_eq] at this
      exact this.trans (inter_subset_inter_right _ (frontier_lt_subset_eq
        continuous_fst.snd.snd continuous_snd))
    apply measure_mono_null hsub
    rw [hval _ _ _ (hc.isClosed.measurableSet.inter (measurableSet_eq_fun measurable_fst.snd.snd measurable_snd))]
    change (((P : Measure Entry).restrict {u | u.2.1 = c}).map (fun u : Entry ↦ u.2.2)) {r} = 0 at hnull
    rw [Measure.map_apply (f := fun u : Entry ↦ u.2.2) measurable_snd.snd (measurableSet_singleton _),
      Measure.restrict_apply (measurable_snd.snd (measurableSet_singleton _)), inter_comm] at hnull
    exact hnull
  have hp : Tendsto (fun i ↦ (W i).prod (diracProba (rs i))) L (𝓝 (P.prod (diracProba r))) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      (hW.prodMk_nhds (continuous_diracProba.continuousAt.tendsto.comp hrs))
  have hh := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hp hbd
  simp_rw [hcut] at hh
  have : IsFiniteMeasure (rankMarginal P c) := ((P : Measure Entry).restrict _).isFiniteMeasure_map _
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hh

private theorem finite_cut_eq_mass_mul (μ : FiniteMeasure Entry) (c : Bool) (r : ℝ) :
    cumulative (rankMarginal μ c) r =
      (μ.mass : ℝ) * cumulative (rankMarginal μ.normalize c) r := by
  have H := congrArg FiniteMeasure.toMeasure μ.self_eq_mass_smul_normalize
  change (μ : Measure Entry) = μ.mass • (μ.normalize : Measure Entry) at H
  rw [H]
  delta cumulative rankMarginal
  rw [Measure.restrict_smul, Measure.map_smul _ measurable_snd.snd.aemeasurable]
  simp [ENNReal.toReal_mul, -FiniteMeasure.ennreal_mass]

private theorem tendsto_finite_cut {ι : Type*} {L : Filter ι} {W : ι → FiniteMeasure Entry}
    {P : Law} (hW : Tendsto W L (𝓝 P.toFiniteMeasure)) (c : Bool) {r : ℝ} {rs : ι → ℝ}
    (hrs : Tendsto rs L (𝓝 r)) (hnull : rankMarginal P c {r} = 0) :
    Tendsto (fun i ↦ cumulative (rankMarginal (W i) c) (rs i)) L (𝓝 (cumulative (rankMarginal P c) r)) := by
  have hn : Tendsto (fun n ↦ (W n).normalize) L (𝓝 P) := by
    simpa using FiniteMeasure.tendsto_normalize_of_tendsto hW P.toFiniteMeasure_ne_zero
  have hm : Tendsto (fun i ↦ ((W i).mass : ℝ)) L (𝓝 1) := by
    simpa only [ProbabilityMeasure.mass_toFiniteMeasure, NNReal.coe_one, Function.comp_def] using
      NNReal.continuous_coe.continuousAt.tendsto.comp hW.mass
  have h := hm.mul (tendsto_rank_cut hn c hrs hnull)
  rw [one_mul] at h
  exact h.congr' (.of_forall fun i ↦ (finite_cut_eq_mass_mul (W i) c (rs i)).symm)

private theorem tendsto_rankChange {ι : Type*} {L : Filter ι} {W : ι → FiniteMeasure Entry}
    {P : Law} (hW : Tendsto W L (𝓝 P.toFiniteMeasure)) (t : ℝ) {v : ι → Entry} {u : Entry}
    (hv : Tendsto v L (𝓝 u)) (hnull : ∀ c r, rankMarginal P c {r} = 0) :
    Tendsto (fun i ↦ rankChange t (W i) (v i)) L (𝓝 (rankChange t P u)) := by
  let c := u.2.1
  have hcol : Tendsto (fun i ↦ (v i).2.1) L (𝓝 c) := hv.snd_nhds.fst_nhds
  have he : ∀ᶠ i in L, (v i).2.1 = c := hcol ((isOpen_discrete _).mem_nhds (mem_singleton c))
  have hcut := tendsto_finite_cut hW c hv.snd_nhds.snd_nhds (hnull c _)
  have hr : Tendsto (fun i ↦ cumulative (rankMarginal (W i) (v i).2.1) (v i).2.2) L
      (𝓝 (cumulative (rankMarginal P c) u.2.2)) := hcut.congr' (he.mono fun i hi ↦ congrArg (fun d ↦ cumulative (rankMarginal (W i) d) (v i).2.2) hi.symm)
  exact ((hv.fst_nhds.fst_nhds.div_const t).prodMk_nhds hv.fst_nhds.snd_nhds).prodMk_nhds (hcol.prodMk_nhds hr)

/-- Reranking commutes with weak limits of finite atomic approximations when
the limiting rank marginals have no atoms. The approximations may have jumps. -/
theorem tendsto_finite_rankChange {W : ℕ → FiniteMeasure Entry} {P : Law}
    (hW : Tendsto W atTop (𝓝 P.toFiniteMeasure)) (t : ℝ)
    (hnull : ∀ c r, rankMarginal P c {r} = 0) :
    Tendsto (fun n ↦ (W n).map (rankChange t (W n))) atTop
      (𝓝 (P.toFiniteMeasure.map (rankChange t P))) := by
  let J := OnePoint ℕ
  let : MeasurableSpace J := borel _
  have : BorelSpace J := ⟨rfl⟩
  let : MetricSpace (J × Entry) := metrizableSpaceMetric _
  have : OpensMeasurableSpace J := inferInstance
  have : OpensMeasurableSpace (J × Entry) := inferInstance
  let : TopologicalSpace (ProbabilityMeasure J) := ProbabilityMeasure.instTopologicalSpace
  let : TopologicalSpace (ProbabilityMeasure J × Law) := inferInstance
  let : TopologicalSpace (ProbabilityMeasure (J × Entry)) := ProbabilityMeasure.instTopologicalSpace
  let V : C(J, FiniteMeasure Entry) := OnePoint.continuousMapMkNat W P.toFiniteMeasure hW
  have hn : Tendsto (fun n ↦ (W n).normalize) atTop (𝓝 P) := by
    simpa using FiniteMeasure.tendsto_normalize_of_tendsto hW P.toFiniteMeasure_ne_zero
  let N : C(J, Law) := OnePoint.continuousMapMkNat (fun n ↦ (W n).normalize) P hn
  let F (z : J × Entry) := rankChange t (V z.1) z.2
  have hm : Measurable F :=
    measurable_from_prod_countable_right (f := F) fun j : J ↦ measurable_rankChange t (V j)
  have hc (u : Entry) : ContinuousAt F ((∞ : J),u) :=
    tendsto_rankChange ((V.continuous.comp continuous_fst).tendsto ((∞ : J),u)) t
      continuous_snd.continuousAt hnull
  let μ (j : J) := (diracProba j).prod (N j)
  have hμ : Continuous μ := (ProbabilityMeasure.continuous_prod (α := J) (β := Entry)).comp
    ((continuous_diracProba (X := J)).prodMk N.continuous)
  have hae : ∀ᵐ z ∂(μ (∞ : J) : Measure (J × Entry)), ContinuousAt F z := by
    have hfst : ∀ᵐ z ∂(μ (∞ : J) : Measure (J × Entry)), z.1 = (∞ : J) := by
      change ∀ᵐ z ∂(Measure.dirac (∞ : J)).prod (P : Measure Entry), z.1 = _
      rw [Measure.dirac_prod, ae_map_iff measurable_prodMk_left.aemeasurable (measurableSet_eq_fun measurable_fst measurable_const)]
      exact .of_forall fun _ ↦ rfl
    filter_upwards [hfst] with z hz
    rcases z with ⟨j,u⟩
    change j = (∞ : J) at hz
    exact hz ▸ hc u
  have hh := tendsto_map_ae_continuousAt ((OnePoint.continuous_iff_from_nat μ).mp hμ) hm hae
  have hmap (j : J) : (μ j).map F = (N j).map (rankChange t (V j)) := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((Measure.dirac j).prod (N j : Measure Entry)).map F = _
    rw [Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left]
    rfl
  simp_rw [hmap] at hh
  have hresult := hW.mass.smul (ProbabilityMeasure.toFiniteMeasure_continuous.continuousAt.tendsto.comp hh)
  have hid (q : FiniteMeasure Entry) : q.mass • (q.normalize.map (rankChange t q)).toFiniteMeasure =
      q.map (rankChange t q) := by
    calc
      _ = (q.mass • q.normalize.toFiniteMeasure).map (rankChange t q) :=
        (FiniteMeasure.map_smul _ (measurable_rankChange _ _).aemeasurable).symm
      _ = _ := by rw [← q.self_eq_mass_smul_normalize]
  change Tendsto _ _ (𝓝 (P.toFiniteMeasure.mass • (P.map (rankChange t P)).toFiniteMeasure)) at hresult
  rw [ProbabilityMeasure.mass_toFiniteMeasure, one_smul] at hresult
  exact hresult.congr' (.of_forall fun n ↦ hid (W n))

end Submission.Obl.E197__realizes_backward_limit_on_retained_phases
