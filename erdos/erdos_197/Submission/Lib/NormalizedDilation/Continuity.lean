-- Adapted from: here:o007
import Submission.Lib.NormalizedDilation.Compact
import Submission.Lib.NormalizedDilation.LawBorel
import Submission.Lib.RankInheritance.Dilation

open Filter Set MeasureTheory ProbabilityTheory Function TopologicalSpace
open scoped ENNReal Topology BoundedContinuousFunction

namespace Submission.Lib.NormalizedDilation

open Submission.Lib.RankedDilation

noncomputable def weightedLaw {h : Measure Phase} [IsProbabilityMeasure h] {t : ℝ} (ht : 0 < t)
    (P : normalized h) : Law :=
  ⟨(P.val : Measure Entry).withDensity (densityChange t), probability_reweighted P.property.1 ht⟩

noncomputable def scaledLaw {h : Measure Phase} [IsProbabilityMeasure h] {t : ℝ} (ht : 0 < t)
    (P : normalized h) : normalized h :=
  ⟨⟨rescale t P.val, probability_rescale P.property.1 ht⟩, base_rescale P.property.1 ht, by
    have := probability_reweighted P.property.1 ht
    exact normalRanks_rescale P.property.2 t⟩

theorem continuous_weightedLaw {h : Measure Phase} [IsProbabilityMeasure h] {t : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1) : Continuous (weightedLaw (h := h) ht) := by
  let w (u : Entry) := Real.exp ((min 0 (1 - 1/t)) * max 0 u.1.1) / t
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hwle (u : Entry) : ‖w u‖ ≤ 1/t := by
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) ht)]
    exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (min_le_left _ _) (le_max_left _ _))) ht.le
  let W := BoundedContinuousFunction.ofNormedAddCommGroup w hw (1/t) hwle
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro g
  apply ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction (W*g)).comp
    (continuous_subtype_val (p := (· ∈ normalized h)))).congr
  intro P
  change ∫ u, w u * g u ∂(P.val : Measure Entry) = ∫ u, g u ∂(P.val : Measure Entry).withDensity _
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_densityChange _) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [Submission.Lib.RankInheritance.old_real_pos P.property.1] with u hu
  have hcoeff : 1 - 1 / t ≤ 0 := sub_nonpos.mpr ((le_div_iff₀ ht).mpr (by simpa using ht'))
  simp only [w, min_eq_right hcoeff, max_eq_right hu.le, densityChange, ENNReal.toReal_ofReal
    (div_nonneg (Real.exp_pos _).le ht.le), smul_eq_mul]
  ring_nf

/-- Test strict rank cuts in the product of the evolving law and a point mass
at the moving threshold. Only mass on the equality boundary could obstruct continuity. -/
theorem continuous_rank_cut {X : Type*} [TopologicalSpace X] {W : X → Law} (hW : Continuous W)
    (c : Bool) (hnull : ∀ x r, rankMarginal (W x) c {r} = 0) :
    Continuous fun z : X × ℝ ↦ cumulative (rankMarginal (W z.1) c) z.2 := by
  let : MetricSpace (Entry × ℝ) := metrizableSpaceMetric _
  let C := {z : Entry × ℝ | z.1.2.1 = c}
  let U := {z : Entry × ℝ | z.1.2.2 < z.2}
  let A := C ∩ U
  have hc : IsClopen C := (isClopen_discrete ({c} : Set Bool)).preimage
    (continuous_fst.snd.fst)
  have hu : IsOpen U := isOpen_lt continuous_fst.snd.snd continuous_snd
  let prodLaw (z : X × ℝ) := (W z.1).prod (diracProba z.2)
  have hprod : Continuous prodLaw := ProbabilityMeasure.continuous_prod.comp
    ((hW.comp continuous_fst).prodMk (continuous_diracProba.comp continuous_snd))
  have hval (z : X × ℝ) (G : Set (Entry × ℝ)) (hG : MeasurableSet G) :
      (prodLaw z : Measure (Entry × ℝ)) G = (W z.1 : Measure Entry) ((fun u ↦ (u,z.2)) ⁻¹' G) := by
    change ((W z.1 : Measure Entry).prod (Measure.dirac z.2)) G = _
    rw [Measure.prod_dirac, Measure.map_apply measurable_prodMk_right hG]
  have hcut (z : X × ℝ) :
      (prodLaw z : Measure (Entry × ℝ)) A = rankMarginal (W z.1) c (Iio z.2) := by
    rw [hval _ _ (hc.isClosed.measurableSet.inter hu.measurableSet)]
    delta rankMarginal
    rw [Measure.map_apply (f := fun u : Entry ↦ u.2.2) measurable_snd.snd measurableSet_Iio,
      Measure.restrict_apply (measurable_snd.snd measurableSet_Iio), inter_comm]
    rfl
  have hbd (z : X × ℝ) : (prodLaw z : Measure (Entry × ℝ)) (frontier A) = 0 := by
    let D := {v : Entry × ℝ | v.1.2.2 = v.2}
    have hsub : frontier A ⊆ C ∩ D := by
      have := frontier_inter_subset C U
      rw [hc.frontier_eq, empty_inter, empty_union, hc.isClosed.closure_eq] at this
      exact this.trans (inter_subset_inter_right _ (frontier_lt_subset_eq
        continuous_fst.snd.snd continuous_snd))
    apply measure_mono_null hsub
    rw [hval _ _ (hc.isClosed.measurableSet.inter (measurableSet_eq_fun measurable_fst.snd.snd measurable_snd))]
    have H := hnull z.1 z.2
    change (((W z.1 : Measure Entry).restrict {u | u.2.1 = c}).map
      (fun u : Entry ↦ u.2.2)) {z.2} = 0 at H
    rw [Measure.map_apply (f := fun u : Entry ↦ u.2.2) measurable_snd.snd (measurableSet_singleton _),
      Measure.restrict_apply (measurable_snd.snd (measurableSet_singleton _)), inter_comm] at H
    exact H
  apply continuous_iff_continuousAt.mpr
  intro z
  have hlim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' (hprod.continuousAt (x := z)) (hbd z)
  simp_rw [hcut] at hlim
  exact (ENNReal.tendsto_toReal (by
    have : IsFiniteMeasure (rankMarginal (W z.1) c) := ((W z.1 : Measure Entry).restrict _).isFiniteMeasure_map _
    exact measure_ne_top _ _)).comp hlim

theorem continuous_scaledLaw {h : Measure Phase} [IsProbabilityMeasure h] {t : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1) : Continuous (scaledLaw (h := h) ht) := by
  let S := normalized h
  have hS := isCompact_normalized h
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have : MetrizableSpace Law := instMetrizableSpaceProbabilityMeasure _
  let : MetricSpace S := metrizableSpaceMetric _
  have : BorelSpace S := borelSpace_of_compact_laws hS
  have : OpensMeasurableSpace S := inferInstance
  have : SecondCountableTopology S := inferInstance
  have : OpensMeasurableSpace (S × Entry) := inferInstance
  let W : S → Law := weightedLaw ht
  have hW : Continuous W := continuous_weightedLaw ht ht'
  have hrank (c : Bool) : Continuous fun z : S × ℝ ↦ cumulative (rankMarginal (W z.1) c) z.2 := by
    apply continuous_rank_cut hW
    intro P r
    obtain ⟨b, _, heq⟩ := P.property.2 c
    have hac : rankMarginal (W P) c ≪ rankMarginal P.val c :=
      rankMarginal_ac (withDensity_absolutelyContinuous _ _) c
    exact hac (heq ▸ measure_singleton r)
  let F (z : S × Entry) := rankChange t (W z.1) z.2
  have hF : Continuous F := by
    have haux : Continuous fun z : Bool × (S × ℝ) ↦ cumulative (rankMarginal (W z.2.1) z.1) z.2.2 :=
      continuous_prod_of_discrete_left.mpr hrank
    have hidx : Continuous fun z : S × Entry ↦ (z.2.2.1, (z.1, z.2.2.2)) := by fun_prop
    have hlast := haux.comp hidx
    change Continuous fun z : S × Entry ↦
      ((z.2.1.1 / t, z.2.1.2), z.2.2.1, cumulative (rankMarginal (W z.1) z.2.2.1) z.2.2.2)
    exact ((continuous_snd.fst.fst.div_const t).prodMk continuous_snd.fst.snd).prodMk
      (continuous_snd.snd.fst.prodMk hlast)
  suffices Continuous (fun P : S ↦ ((scaledLaw ht P).val : Law)) from this.subtype_mk _
  let : TopologicalSpace (ProbabilityMeasure S) := ProbabilityMeasure.instTopologicalSpace
  let : TopologicalSpace (ProbabilityMeasure S × Law) := inferInstance
  have hD : Continuous (diracProba (X := S)) := continuous_diracProba
  have hJ : Continuous fun P : S ↦ (diracProba P).prod (W P) :=
    (ProbabilityMeasure.continuous_prod (α := S) (β := Entry)).comp (hD.prodMk hW)
  apply ((ProbabilityMeasure.continuous_map hF).comp hJ).congr
  intro P
  apply ProbabilityMeasure.toMeasure_injective
  change ((Measure.dirac P).prod (W P : Measure Entry)).map F = (W P : Measure Entry).map (rankChange t (W P))
  rw [Measure.dirac_prod, Measure.map_map hF.measurable measurable_prodMk_left]
  rfl

end Submission.Lib.NormalizedDilation
