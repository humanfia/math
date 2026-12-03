import Mathlib

namespace Submission.Lib.AngularTileGeometry

open Set MeasureTheory Filter
open scoped Topology
noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  (flow : X → ℝ → X) (hf : Measurable (fun z : X × ℝ ↦ flow z.1 z.2))
  (hadd : ∀ p s t, flow (flow p s) t = flow p (s+t))
  (hpres : ∀ t, MeasurePreserving (fun p ↦ flow p t) μ μ)

include hf hadd hpres

private theorem ae_visits_near_zero {B : Set X} (hB : MeasurableSet B)
    {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    ∀ᵐ p ∂μ, p ∈ B → 0 < volume (Ioo a b ∩ (flow p) ⁻¹' B) := by
  let good := {p : X | p ∈ B → 0 < volume (Ioo a b ∩ (flow p) ⁻¹' B)}
  have hwindow : MeasurableSet {z : X × ℝ | z.2 ∈ Ioo a b ∧ flow z.1 z.2 ∈ B} :=
    (measurable_snd measurableSet_Ioo).inter (hf hB)
  have hgood : MeasurableSet good :=
    hB.imp (measurableSet_lt measurable_const (measurable_measure_prodMk_left (ν := volume) hwindow))
  have ht (p : X) : ∀ᵐ t ∂(volume : Measure ℝ), flow p t ∈ good := by
    let A := (flow p) ⁻¹' B
    let ν := (volume : Measure ℝ).restrict A
    have hA : MeasurableSet A := (hf.comp measurable_prodMk_left) hB
    have hs : ∀ᵐ t ∂volume, t ∈ A → t ∈ ν.support :=
      (ae_restrict_iff' hA).mp ν.support_mem_ae
    filter_upwards [hs] with t ht hp
    have hsupp := (ν.mem_support_iff_forall t).mp (ht hp)
    have hw := hsupp (Ioo (t+a) (t+b))
      (Ioo_mem_nhds (by linarith : t+a<t) (by linarith : t<t+b))
    change 0 < (volume.restrict A) _ at hw
    rw [Measure.restrict_apply measurableSet_Ioo] at hw
    have he : (fun s : ℝ ↦ s+t) ⁻¹' (Ioo (t+a) (t+b) ∩ A) =
        Ioo a b ∩ (flow (flow p t)) ⁻¹' B := by
      ext s
      change (t+a < s+t ∧ s+t < t+b) ∧ flow p (s+t) ∈ B ↔
        (a<s ∧ s<b) ∧ flow (flow p t) s ∈ B
      rw [hadd, add_comm t s, add_comm t a, add_comm t b]
      simp
    rw [← he, (measurePreserving_add_right volume t).measure_preimage
      (measurableSet_Ioo.inter hA).nullMeasurableSet]
    exact hw
  have hprod := (Measure.ae_prod_iff_ae_ae (μ := μ) (hf hgood)).mpr (Eventually.of_forall ht)
  obtain ⟨t, ht'⟩ := (Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod)).exists
  change ∀ᵐ p ∂μ, p ∈ good
  rw [← (hpres t).map_eq]
  exact (ae_map_iff (p := fun p ↦ p ∈ good) (hpres t).measurable.aemeasurable hgood).mpr ht'

/-- In a stationary measurable flow, a typical origin belongs to the essential
support of its own rank on every surrounding open interval. In particular the
almost-everywhere constant on a tile containing the origin is its actual rank. -/
theorem ae_rank_at_origin (rank : X → ℝ) (hr : Measurable rank) :
    ∀ᵐ p ∂μ, ∀ a b r : ℝ, a < 0 → 0 < b →
      (∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo a b → rank (flow p t) = r) → rank p = r := by
  have hits (B : Set X) (hB : MeasurableSet B) : ∀ᵐ p ∂μ, p ∈ B → ∀ a b : ℝ,
      a < 0 → 0 < b → ∃ᶠ t in ae (volume : Measure ℝ), t ∈ Ioo a b ∧ flow p t ∈ B := by
    have hq (i j : ℚ) : ∀ᵐ p ∂μ, ((i:ℝ)<0 ∧ 0<(j:ℝ)) → p ∈ B →
        0 < volume (Ioo (i:ℝ) (j:ℝ) ∩ (flow p) ⁻¹' B) := by
      by_cases h : (i:ℝ)<0 ∧ 0<(j:ℝ)
      · exact (ae_visits_near_zero flow hf hadd hpres hB h.1 h.2).mono fun _ ht _ ↦ ht
      · exact Eventually.of_forall fun _ h' ↦ (h h').elim
    filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hq i)] with p hp hx a b ha hb
    obtain ⟨i,hai,hi⟩ := exists_rat_btwn ha
    obtain ⟨j,hj,hjb⟩ := exists_rat_btwn hb
    have hm := frequently_ae_mem_iff.mpr (hp i j ⟨hi,hj⟩ hx).ne'
    exact hm.mono fun t ht ↦ ⟨⟨hai.trans ht.1.1, ht.1.2.trans hjb⟩,ht.2⟩
  have hlo (q : ℚ) := hits _ (hr (measurableSet_Iio (a := (q:ℝ))))
  have hhi (q : ℚ) := hits _ (hr (measurableSet_Ioi (a := (q:ℝ))))
  filter_upwards [ae_all_iff.mpr hlo, ae_all_iff.mpr hhi] with p hl hu a b r ha hb hconst
  rcases lt_trichotomy (rank p) r with h | he | h
  · obtain ⟨q,hq,hrq⟩ := exists_rat_btwn h
    obtain ⟨t, ⟨ht,ht'⟩, h⟩ := ((hl q hq a b ha hb).and_eventually hconst).exists
    exact False.elim (hrq.not_gt (h ht ▸ ht' : r < q))
  · exact he
  · obtain ⟨q,hrq,hq⟩ := exists_rat_btwn h
    obtain ⟨t, ⟨ht,ht'⟩, h⟩ := ((hu q hq a b ha hb).and_eventually hconst).exists
    exact False.elim (hrq.not_gt (h ht ▸ ht' : (q:ℝ) < r))

end
end Submission.Lib.AngularTileGeometry
