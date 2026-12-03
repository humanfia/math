import Submission.Obl.E197__affine_complement_of_mixed_layer_ranks.Geometry
import Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.RankGraph
import Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.Orbit

namespace Submission.Obl.E197__affine_complement_of_mixed_layer_ranks

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open Submission.Lib.RankedDilation Submission.Lib.RankInheritance Submission.Lib.PhaseFibreGeometry
open scoped ENNReal

noncomputable def commonDomain (d : Model) (c : Bool) : Set Phase :=
  common (projectLaw d.ordinaryCoordinate d.law) d.ordinaryHaar c (Ioi 0)

private theorem axis_pos : ∀ᵐ x ∂axis, 0 < x := by
  change ∀ᵐ x ∂expMeasure 1, 0 < x
  rw [Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.expMeasure_eq_withDensity]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

/-- The ordinary common colour is supported on the graph of a diffuse residue rank. -/
theorem common_rank_graph {d : Model} {e : Bool → ℕ → ℕ} (hd : d.Full e) (c : Bool) :
    ∃ R : Phase → ℝ, Measurable R ∧ MeasurableSet (commonDomain d c) ∧
      (∀ t : ℝ, d.ordinaryHaar.restrict (commonDomain d c) (R ⁻¹' {t}) = 0) ∧
      ∀ᵐ u ∂(d.law : Measure Entry), u.2.1 = c →
        project d.ordinaryCoordinate u.1.2 ∈ commonDomain d c →
        u.2.2 = R (project d.ordinaryCoordinate u.1.2) := by
  obtain ⟨_, _, _, _, hmass, _, _, _, _, _, hbase, hranks, _⟩ := hd.1
  let : IsProbabilityMeasure d.haar := ⟨hmass⟩
  let : IsFiniteMeasure d.ordinaryHaar := d.haar.isFiniteMeasure_map _
  let Q := projectLaw d.ordinaryCoordinate d.law
  let D := commonDomain d c
  have hD : MeasurableSet D := measurableSet_common
  have hphase : Measure.map (fun u : Entry ↦ u.1.2) Q = d.ordinaryHaar := by
    rw [show Q = projectLaw _ _ from rfl, phase_projectLaw, phase_marginal_of_base hbase]
    rfl
  obtain ⟨R,hR,hg⟩ := (stable_on_iff (P := Q) (c := c) hD measurableSet_Ioi hphase).mp
    (Eventually.of_forall (fun p (hp : p ∈ D) ↦ Or.inr hp))
  refine ⟨R,hR,hD,fun t ↦ ?_,?_⟩
  · rw [← Measure.map_apply hR (measurableSet_singleton t)]
    apply Submission.Lib.SectionRankStability.null_rank_levels hphase measurableSet_Ioi _
      hD (Eventually.of_forall fun p (hp : p ∈ D) ↦ hp.1.ne') hR hg
    intro v
    obtain ⟨mass, _, he⟩ := hranks c
    change rankMarginal (Measure.map (Submission.Lib.NormalizedDilation.projectEntry _) _) c {v} = 0
    rw [Submission.Lib.NormalizedDilation.rankMarginal_map_projectEntry, he]
    simp
  · have hp : ∀ᵐ u ∂(d.law : Measure Entry), 0 < u.1.1 := by
      apply ae_of_ae_map (p := fun v : ℝ × Phase ↦ 0 < v.1) measurable_fst.aemeasurable
      rw [hbase]
      exact quasiMeasurePreserving_fst.ae axis_pos
    have h := ae_of_ae_map (measurable_projectEntry d.ordinaryCoordinate).aemeasurable hg
    filter_upwards [h, hp] with u hu hx hc
    exact hu ⟨hx,hc⟩

/-- Use the two rational rank windows of o016 at every strictly ordered pair on the
ordinary graph. The exceptional set may depend on the fixed shift. -/
theorem ordered_at_shift {e : Bool → ℕ → ℕ} {d : Model} (he : AvoidingPartition e)
    (hd : d.Full e) {h : Phase} (hh : h ∈ shiftGroup d) {c : Bool} {R : Phase → ℝ}
    (hR : Measurable R) (hgraph : ∀ᵐ u ∂(d.law : Measure Entry), u.2.1 = c →
      project d.ordinaryCoordinate u.1.2 ∈ commonDomain d c →
      u.2.2 = R (project d.ordinaryCoordinate u.1.2)) :
    ∀ᵐ v ∂axis.prod d.haar,
      let s := project d.ordinaryCoordinate v.2
      let t := project d.ordinaryCoordinate (v.2 + v.2 - h)
      s ∈ commonDomain d c → t ∈ commonDomain d c → R s < R t →
      weight d.law d.haar c v + weight d.law d.haar c (2*v.1, v.2+v.2-h) ≤ 1 := by
  let : IsProbabilityMeasure d.haar := (model_haar hd.1).prob
  let D := commonDomain d c
  have hD : MeasurableSet D := measurableSet_common
  let r := project d.ordinaryCoordinate
  let T := Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.anchorAffine h
  let W := weight d.law d.haar c
  obtain ⟨hnonsing, hcomp⟩ :=
    Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.compare_windows_at_shift he hd hh c
  have hb (lo hi a b k : ℚ) : ∀ᵐ v ∂axis.prod d.haar, 0 < lo →
      v.1 ∈ Ioo (lo:ℝ) hi → (T v).1 ∈ Ioo (lo:ℝ) hi →
      r v.2 ∈ D → r (T v).2 ∈ D →
      R (r v.2) ∈ Ioo (a:ℝ) b → R (r (T v).2) ∈ Ioo (b:ℝ) k →
      W v + W (T v) ≤ 1 := by
    by_cases hlo : 0 < lo
    · let l₁ : Label := ⟨c,lo,hi,a,b⟩
      let l₂ : Label := ⟨c,lo,hi,b,k⟩
      have hpos : (0:ℝ) < lo := by exact_mod_cast hlo
      have hden (l : Label) (hl : l.colour = c) :=
        Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.density_on_rank_graph
          hD hR hgraph l hl
      filter_upwards [hcomp l₁ l₂ rfl rfl hlo le_rfl, hden l₁ rfl,
        hnonsing.ae (hden l₂ rfl)] with v hv hs ht _ hx hy hsD htD hsR htR
      rwa [hs (hpos.trans hx.1) hx hsD hsR, ht (hpos.trans hy.1) hy htD htR] at hv
    · exact .of_forall fun _ hp ↦ (hlo hp).elim
  have hall := ae_all_iff.mpr fun lo ↦ ae_all_iff.mpr fun hi ↦ ae_all_iff.mpr fun a ↦
    ae_all_iff.mpr fun b ↦ ae_all_iff.mpr (hb lo hi a b)
  filter_upwards [hall, quasiMeasurePreserving_fst.ae axis_pos] with v hv hx
  change r v.2 ∈ D → r (v.2+v.2-h) ∈ D → R (r v.2) < R (r (v.2+v.2-h)) → _
  rw [← two_nsmul]
  intro hs ht hlt
  obtain ⟨lo,hlo,hlx⟩ := exists_rat_btwn hx
  obtain ⟨hi,hhi⟩ := exists_rat_gt (2*v.1)
  obtain ⟨a,ha⟩ := exists_rat_lt (R (r v.2))
  obtain ⟨b,hb₁,hb₂⟩ := exists_rat_btwn hlt
  obtain ⟨k,hk⟩ := exists_rat_gt (R (r ((2 : ℕ) • v.2-h)))
  exact hv lo hi a b k (by exact_mod_cast hlo) ⟨hlx, by linarith⟩ ⟨by change (lo:ℝ) < 2*v.1; linarith,hhi⟩
    hs ht ⟨ha,hb₁⟩ ⟨hb₂,hk⟩

end Submission.Obl.E197__affine_complement_of_mixed_layer_ranks
