import Submission.Lib.ResidueMeans
import Submission.Obl.E197__exists_mixed_residues_of_invariant_means.Invariance

namespace Submission.Obl.E197__exists_mixed_residues_of_invariant_means

open Filter MeasureTheory ProbabilityTheory Set Submission.Lib.RankedDilation
open Submission.Lib.RankInheritance Submission.Lib.ResidueMeans
open scoped ENNReal Topology
noncomputable section

theorem rankMarginal_project (i : ℕ → ℕ) (P : Law) (c : Bool) :
    rankMarginal (projectLaw i P) c = rankMarginal P c := by
  change Measure.map _ (((P : Measure Entry).map (projectEntry i)).restrict _) = _
  rw [Measure.restrict_map (s := {u : Entry | u.2.1 = c}) (measurable_projectEntry i) (measurable_snd.fst (measurableSet_singleton c)),
    Measure.map_map measurable_snd.snd (measurable_projectEntry _)]
  rfl

theorem state_rank_marginal {e : Bool → ℕ → ℕ} {m : Model} {X : System}
    (hr : X.Retained m e) (P : X.states) (c : Bool) :
    ∃ mass ∈ Icc (0:ℝ) 1, rankMarginal P.1 c = volume.restrict (Icc 0 mass) := by
  obtain ⟨_, _, _, _, d, i, hd, _, _, he⟩ := hr.2.2 P
  rw [← he, rankMarginal_project]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h,_⟩ := hd.1
  exact h c

theorem ae_rank_mem_interval {P : Law} {c : Bool} {mass : ℝ}
    (h : rankMarginal P c = volume.restrict (Icc 0 mass)) :
    ∀ᵐ u ∂(P : Measure Entry), u.2.1 = c → u.2.2 ∈ Icc 0 mass := by
  have hr : ∀ᵐ r ∂rankMarginal P c, r ∈ Icc 0 mass := h ▸ ae_restrict_mem measurableSet_Icc
  exact (ae_restrict_iff' (measurable_snd.fst (measurableSet_singleton c))).mp
    (ae_of_ae_map measurable_snd.snd.aemeasurable hr)

/-- The positive reweighting preserves positive mass between every two points of
the occupied rank interval, so its cumulative rank map is strictly increasing there. -/
theorem strictMonoOn_rankMap {P Q : Law} {t : ℝ} (ht : 0 < t)
    (hQ : (Q : Measure Entry) = dilate t P) {c : Bool} {mass : ℝ}
    (hr : rankMarginal P c = volume.restrict (Icc 0 mass)) :
    StrictMonoOn (rankMap (reweighted t P) c) (Icc 0 mass) := by
  let μ := reweighted t P
  let : IsProbabilityMeasure μ := reweighted_prob hQ
  let ν := rankMarginal μ c
  let : IsFiniteMeasure ν := (μ.restrict _).isFiniteMeasure_map _
  have hac : (P : Measure Entry) ≪ μ := withDensity_absolutelyContinuous'
    (((measurable_dilationDensity t).comp measurable_fst.fst).aemeasurable)
    (.of_forall fun u ↦ (ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) ht)).ne')
  have hν : rankMarginal P c ≪ ν := (hac.restrict _).map measurable_snd.snd
  intro a ha b hb hab
  have hl : Ico a b ⊆ Icc 0 mass := fun x hx ↦ ⟨ha.1.trans hx.1, hx.2.le.trans hb.2⟩
  have hm : 0 < ν (Ico a b) := hν.pos_mono (by
    rw [hr, Measure.restrict_apply measurableSet_Ico, inter_eq_left.mpr hl, Real.volume_Ico]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))
  have hdis : Disjoint (Iio a) (Ico a b) := disjoint_left.mpr fun _ h1 h2 ↦ (not_lt.mpr h2.1) h1
  change (ν (Iio a)).toReal < (ν (Iio b)).toReal
  apply (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr
  rw [← Iio_union_Ico_eq_Iio hab.le, measure_union hdis measurableSet_Ico]
  exact ENNReal.lt_add_right (measure_ne_top _ _) hm.ne'

theorem exists_rank_inverse {P Q : Law} {t : ℝ} (ht : 0 < t)
    (hQ : (Q : Measure Entry) = dilate t P) {c : Bool} {mass : ℝ} (hmass : 0 ≤ mass)
    (hr : rankMarginal P c = volume.restrict (Icc 0 mass)) :
    ∃ g : ℝ → ℝ, Measurable g ∧ ∀ r ∈ Icc 0 mass, g (rankMap (reweighted t P) c r) = r := by
  let D := Icc 0 mass
  let f (r : D) := rankMap (reweighted t P) c r.val
  have hf : Measurable f := (measurable_rankMap _ _).comp measurable_subtype_coe
  let : Nonempty D := ⟨⟨0,le_rfl,hmass⟩⟩
  let : StandardBorelSpace D := measurableSet_Icc.standardBorel
  have hmono := strictMonoOn_rankMap ht hQ hr
  have hfemb := hf.measurableEmbedding (fun a b he ↦ Subtype.ext (hmono.injOn a.property b.property he))
  exact ⟨fun v ↦ (hfemb.invFun v).val, measurable_subtype_coe.comp hfemb.measurable_invFun,
    fun r hr ↦ congrArg Subtype.val (hfemb.leftInverse_invFun ⟨r,hr⟩)⟩

/-- Null sets of absent residues and single-rank graphs transport in both
directions on corresponding real bands. -/
theorem common_dilate_band {t : ℝ} (ht : 0 < t) {P Q : Law}
    (hQ : (Q : Measure Entry) = dilate t P) (i : ℕ → ℕ)
    {H : Measure Phase} [IsFiniteMeasure H] (c : Bool)
    (hold : (projectLaw i P : Measure Entry).map (fun u ↦ u.1.2) = H)
    (hnew : (projectLaw i Q : Measure Entry).map (fun u ↦ u.1.2) = H)
    {I J : Set ℝ} (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (hIJ : ∀ x, x/t ∈ I ↔ x ∈ J)
    {mass : ℝ} (hmass : 0 ≤ mass) (hrank : rankMarginal P c = volume.restrict (Icc 0 mass)) :
    common (projectLaw i Q) H c I =ᵐ[H] common (projectLaw i P) H c J := by
  let O := projectLaw i P
  let N := projectLaw i Q
  let f := rankMap (reweighted t P) c
  obtain ⟨g, hg, hgf⟩ := exists_rank_inverse ht hQ hmass hrank
  have hvalid := ae_rank_mem_interval ((rankMarginal_project i P c).trans hrank)
  have hocc : MeasurableSet {u : Entry | u.1.1 ∈ I ∧ u.2.1 = c} :=
    (measurable_fst.fst hI).inter (measurable_snd.fst (measurableSet_singleton c))
  have ha (S : Set Phase) (hS : MeasurableSet S) :
      S ≤ᵐ[H] absent N H c I ↔ S ≤ᵐ[H] absent O H c J := by
    rw [absent_on_iff hS hI hnew, absent_on_iff hS hJ hold]
    rw [ae_project_dilate_iff ht hQ i (F := fun u ↦ u.1.1 ∈ I ∧ u.2.1 = c → u.1.2 ∉ S)
      (hocc.imp (measurable_fst.snd hS.compl))]
    exact eventually_congr (.of_forall fun u ↦ by change (_ / t ∈ I ∧ _ → _) ↔ _; rw [hIJ]; rfl)
  have hst (S : Set Phase) (hS : MeasurableSet S) :
      S ≤ᵐ[H] stable N H c I ↔ S ≤ᵐ[H] stable O H c J := by
    rw [stable_on_iff hS hI hnew, stable_on_iff hS hJ hold]
    have htest (R : Phase → ℝ) (hR : Measurable R) := ae_project_dilate_iff ht hQ i
      (F := fun u ↦ u.1.1 ∈ I ∧ u.2.1 = c → u.1.2 ∈ S → u.2.2 = R u.1.2)
      (hocc.imp ((measurable_fst.snd hS).imp
        (measurableSet_eq_fun measurable_snd.snd (hR.comp measurable_fst.snd))))
    constructor
    · rintro ⟨R, hR, h⟩
      refine ⟨g ∘ R,hg.comp hR,?_⟩
      filter_upwards [(htest R hR).mp h, hvalid] with u hu hv ⟨hx,hc⟩ hmem
      have he := hu ⟨(hIJ _).mpr hx,hc⟩ hmem
      change rankMap (reweighted t P) u.2.1 u.2.2 = R u.1.2 at he
      rw [hc] at he
      exact (hgf _ (hv hc)).symm.trans (congrArg g he)
    · rintro ⟨R,hR,h⟩
      refine ⟨f ∘ R,(measurable_rankMap _ _).comp hR, (htest _ ((measurable_rankMap _ _).comp hR)).mpr ?_⟩
      filter_upwards [h] with u hu ⟨hx,hc⟩ hmem
      change u.2.1 = c at hc
      change rankMap (reweighted t P) u.2.1 u.2.2 = f (R u.1.2)
      rw [hc, hu ⟨(hIJ _).mp hx,hc⟩ hmem]
  have self (S : Set Phase) : S ≤ᵐ[H] S := Eventually.of_forall fun _ hs ↦ hs
  have hZ := (ha (absent N H c I) measurableSet_absent).mp (self _)
  have hZ' := (ha (absent O H c J) measurableSet_absent).mpr (self _)
  have hS := (hst (stable N H c I) measurableSet_stable).mp (self _)
  have hS' := (hst (stable O H c J) measurableSet_stable).mpr (self _)
  filter_upwards [hZ,hZ',hS,hS'] with s hz hz' hs hs'
  exact ⟨fun h ↦ (hs (Or.inr h)).resolve_left (fun h0 ↦ h.1.ne' (hz' h0)),
    fun h ↦ (hs' (Or.inr h)).resolve_left (fun h0 ↦ h.1.ne' (hz h0))⟩

theorem commonOpen_covariant {e : Bool → ℕ → ℕ} {X : System} {m : Model}
    (hm : m.Realizes e) (hr : X.Retained m e) (P : X.states) (c : Bool) :
    ∀ᵐ s ∂m.ordinaryHaar,
      commonOpen (projectLaw m.ordinaryCoordinate (X.step P).1) m.ordinaryHaar c s =
        (fun x : ℝ ↦ 2*x) ⁻¹' commonOpen (projectLaw m.ordinaryCoordinate P.1) m.ordinaryHaar c s := by
  let : IsProbabilityMeasure m.ordinaryHaar := ordinaryHaar_probability hm
  obtain ⟨mass, hmass,hrank⟩ := state_rank_marginal hr P c
  have hmarg (R : X.states) := phase_marginal_of_base (state_ordinary_base hm hr R)
  have hb (a b : ℚ) := common_dilate_band (by norm_num : (0:ℝ) < 2)
    (hr.2.2 P).1 m.ordinaryCoordinate c (hmarg P) (hmarg (X.step P))
    (I := Ioo (a:ℝ) b) (J := Ioo ((2*a:ℚ):ℝ) ((2*b:ℚ):ℝ))
    measurableSet_Ioo measurableSet_Ioo (fun x ↦ by
      simp only [mem_Ioo, Rat.cast_mul, Rat.cast_ofNat]; constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith)
    hmass.1 hrank
  filter_upwards [ae_all_iff.mpr fun a ↦ ae_all_iff.mpr (hb a)] with s hs
  ext x
  constructor
  · rintro ⟨a,b,ha,hx,hc⟩
    refine ⟨2*a,2*b,by positivity,?_,(hs a b).mp hc⟩
    simp only [Rat.cast_mul, Rat.cast_ofNat, mem_Ioo] at *
    constructor <;> linarith [hx.1,hx.2]
  · rintro ⟨a,b,ha,hx,hc⟩
    refine ⟨a/2,b/2,by positivity,?_,(hs (a/2) (b/2)).mpr ?_⟩
    · simp only [Rat.cast_div, Rat.cast_ofNat, mem_Ioo] at *
      constructor <;> linarith [hx.1,hx.2]
    · simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℚ) ≠ 0), mul_div_cancel_left₀] using hc

end
end Submission.Obl.E197__exists_mixed_residues_of_invariant_means
