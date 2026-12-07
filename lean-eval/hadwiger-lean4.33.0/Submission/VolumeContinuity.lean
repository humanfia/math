import Submission.Helpers

open LeanEval.ConvexGeometry
open MeasureTheory
open Filter
open scoped NNReal Pointwise Topology

namespace Submission

noncomputable def translateBody {n : ℕ} (K : ConvexBody (E n)) (c : E n) :
    ConvexBody (E n) where
  carrier := (fun x ↦ x + c) '' (K : Set (E n))
  convex' := by simpa [add_comm] using K.convex.translate c
  isCompact' := K.isCompact.image (continuous_id.add continuous_const)
  nonempty' := K.nonempty.image _

@[simp]
theorem coe_translateBody {n : ℕ} (K : ConvexBody (E n)) (c : E n) :
    (translateBody K c : Set (E n)) = (fun x ↦ x + c) '' (K : Set (E n)) :=
  rfl

theorem dist_translateBody {n : ℕ} (K L : ConvexBody (E n)) (c : E n) :
    dist (translateBody K c) (translateBody L c) = dist K L := by
  change Metric.hausdorffDist ((fun x ↦ x + c) '' (K : Set (E n)))
    ((fun x ↦ x + c) '' (L : Set (E n))) =
      Metric.hausdorffDist (K : Set (E n)) (L : Set (E n))
  exact Metric.hausdorffDist_image (IsometryEquiv.addRight c).isometry

theorem convexBodyVolume_translateBody {n : ℕ} (K : ConvexBody (E n)) (c : E n) :
    Helpers.convexBodyVolume (translateBody K c) = Helpers.convexBodyVolume K := by
  exact (Helpers.convexBodyVolume_translation_invariant K (translateBody K c) c rfl).symm

theorem subset_cthickening_of_dist_lt {n : ℕ} (K L : ConvexBody (E n))
    {δ : ℝ} (hdist : dist K L < δ) :
    (L : Set (E n)) ⊆ Metric.cthickening δ (K : Set (E n)) := by
  intro y hy
  obtain ⟨x, hx, hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hy hdist
    ConvexBody.hausdorffEDist_ne_top
  exact Metric.mem_cthickening_of_dist_le y x δ K hx (by simpa [dist_comm] using hxy.le)

theorem tendsto_cthickening_volume {n : ℕ} (K : ConvexBody (E n)) :
    Tendsto (fun δ : ℝ ↦ (volume (Metric.cthickening δ (K : Set (E n)))).toReal)
      (𝓝 0) (𝓝 (Helpers.convexBodyVolume K)) := by
  have hmeasure : Tendsto
      (fun δ : ℝ ↦ volume (Metric.cthickening δ (K : Set (E n))))
      (𝓝 0) (𝓝 (volume (K : Set (E n)))) := by
    apply tendsto_measure_cthickening_of_isClosed
    · exact ⟨1, zero_lt_one, K.isCompact.cthickening.measure_ne_top⟩
    · exact K.isClosed
  change Tendsto
    (ENNReal.toReal ∘ fun δ : ℝ ↦ volume (Metric.cthickening δ (K : Set (E n))))
    (𝓝 0) (𝓝 (volume (K : Set (E n))).toReal)
  exact (ENNReal.tendsto_toReal (Helpers.volume_ne_top K)).comp hmeasure

theorem smul_subset_of_dist_lt_of_closedBall_subset {n : ℕ}
    (K L : ConvexBody (E n)) {r t : ℝ} (hr : 0 < r) (ht : t ∈ Set.Ioo 0 1)
    (hball : Metric.closedBall 0 r ⊆ (K : Set (E n)))
    (hdist : dist K L < t * r) :
    (⟨1 - t, sub_nonneg.mpr ht.2.le⟩ : ℝ≥0) • K ≤ L := by
  let q : ℝ≥0 := ⟨1 - t, sub_nonneg.mpr (le_of_lt ht.2)⟩
  change q • K ≤ L
  rw [← SetLike.coe_subset_coe, ConvexBody.coe_smul']
  rintro x ⟨k, hk, rfl⟩
  by_contra hx
  obtain ⟨f, u, hfu, hux⟩ :=
    geometric_hahn_banach_closed_point L.convex L.isClosed hx
  have hf_ne : f ≠ 0 := by
    intro hf
    obtain ⟨y, hy⟩ := L.nonempty
    have := hfu y hy
    simp only [hf, zero_apply] at this hux
    linarith
  let v : E n := (InnerProductSpace.toDual ℝ (E n)).symm f
  have hv_ne : v ≠ 0 := by
    intro hv
    apply hf_ne
    exact (InnerProductSpace.toDual ℝ (E n)).symm.injective (by simpa [v] using hv)
  have hv_norm : ‖v‖ = ‖f‖ :=
    (InnerProductSpace.toDual ℝ (E n)).symm.norm_map f
  let b : E n := (r / ‖v‖) • v
  have hb_norm : ‖b‖ = r := by
    simp only [b, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hr,
      abs_norm, div_mul_cancel₀ r (norm_ne_zero_iff.mpr hv_ne)]
  have hb : b ∈ K := hball (by simp [Metric.mem_closedBall, hb_norm])
  let z : E n := (1 - t) • k + t • b
  have hz : z ∈ K := by
    exact K.convex hk hb (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
  obtain ⟨y, hy, hzy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hz hdist
    ConvexBody.hausdorffEDist_ne_top
  have hf_norm_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
  have hfb : f b = r * ‖f‖ := by
    calc
      f b = inner ℝ v b := (InnerProductSpace.toDual_symm_apply (x := b) (y := f)).symm
      _ = (r / ‖v‖) * inner ℝ v v := by
        dsimp only [b]
        rw [real_inner_smul_right]
      _ = (r / ‖v‖) * ‖v‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]
      _ = r * ‖v‖ := by field_simp
      _ = r * ‖f‖ := by rw [hv_norm]
  have hfz : f z = f ((1 - t) • k) + t * r * ‖f‖ := by
    simp only [z, map_add, map_smul, hfb]
    ring
  have hnorm : |f z - f y| ≤ ‖f‖ * dist z y := by
    rw [← Real.norm_eq_abs, ← map_sub, dist_eq_norm]
    exact f.le_opNorm (z - y)
  have hgap : |f z - f y| < ‖f‖ * (t * r) :=
    hnorm.trans_lt (mul_lt_mul_of_pos_left hzy hf_norm_pos)
  have hxy : f ((1 - t) • k) < f y := by
    have hdiff : f z - f y ≤ |f z - f y| := le_abs_self _
    have hdiff' := hdiff.trans_lt hgap
    rw [hfz] at hdiff'
    nlinarith
  change u < f ((1 - t) • k) at hux
  linarith [hfu y hy]

theorem continuous_convexBodyVolume {n : ℕ} :
    Continuous (Helpers.convexBodyVolume : ConvexBody (E n) → ℝ) := by
  rw [Metric.continuous_iff]
  intro K ε hε
  have hthick := tendsto_cthickening_volume K
  have hthick_eventually : ∀ᶠ δ : ℝ in 𝓝 0,
      dist (volume (Metric.cthickening δ (K : Set (E n)))).toReal
        (Helpers.convexBodyVolume K) < ε :=
    (Metric.tendsto_nhds.mp hthick ε hε)
  obtain ⟨d, hd, hthick_close⟩ := Metric.eventually_nhds_iff.mp hthick_eventually
  by_cases hinterior : (interior (K : Set (E n))).Nonempty
  · obtain ⟨c, hc⟩ := hinterior
    obtain ⟨s, hs, hsK⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
    let r : ℝ := s / 2
    have hr : 0 < r := half_pos hs
    have hball : Metric.closedBall c r ⊆ (K : Set (E n)) :=
      (Metric.closedBall_subset_ball (half_lt_self hs)).trans (hsK.trans interior_subset)
    let volumeK := Helpers.convexBodyVolume K
    have hscale : Tendsto (fun t : ℝ => (1 - t) ^ n * volumeK)
        (𝓝 0) (𝓝 volumeK) := by
      have hcontinuous : Continuous (fun t : ℝ => (1 - t) ^ n * volumeK) :=
        ((continuous_const.sub continuous_id).pow n).mul continuous_const
      have hcontinuousAt : Tendsto (fun t : ℝ => (1 - t) ^ n * volumeK)
          (𝓝 0) (𝓝 ((1 - (0 : ℝ)) ^ n * volumeK)) := hcontinuous.continuousAt
      simpa only [sub_zero, one_pow, one_mul] using hcontinuousAt
    have hscale_eventually : ∀ᶠ t : ℝ in 𝓝 0,
        dist ((1 - t) ^ n * volumeK) volumeK < ε :=
      Metric.tendsto_nhds.mp hscale ε hε
    obtain ⟨a, ha, hscale_close⟩ := Metric.eventually_nhds_iff.mp hscale_eventually
    let t : ℝ := min (a / 2) (1 / 2)
    have ht_pos : 0 < t := lt_min (half_pos ha) (by norm_num)
    have ht_one : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have ht_a : dist t 0 < a := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self ha)
    have hscale_lower : volumeK - ε < (1 - t) ^ n * volumeK := by
      have hclose := hscale_close ht_a
      rw [Real.dist_eq, abs_lt] at hclose
      linarith
    let δ : ℝ := min (d / 2) (t * r / 2)
    have htr : 0 < t * r := mul_pos ht_pos hr
    have hδ : 0 < δ := lt_min (half_pos hd) (half_pos htr)
    refine ⟨δ, hδ, ?_⟩
    intro L hLK
    have hδd : δ < d := (min_le_left _ _).trans_lt (half_lt_self hd)
    have hδtr : δ < t * r := (min_le_right _ _).trans_lt (half_lt_self htr)
    have hthick_at_δ := hthick_close (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
      exact hδd)
    have hupper_set : (L : Set (E n)) ⊆
        Metric.cthickening δ (K : Set (E n)) := by
      apply subset_cthickening_of_dist_lt K L
      simpa only [dist_comm] using hLK
    have hupper : Helpers.convexBodyVolume L ≤
        (volume (Metric.cthickening δ (K : Set (E n)))).toReal := by
      change volume.real (L : Set (E n)) ≤
        volume.real (Metric.cthickening δ (K : Set (E n)))
      exact measureReal_mono hupper_set K.isCompact.cthickening.measure_ne_top
    let K₀ := translateBody K (-c)
    let L₀ := translateBody L (-c)
    let q : ℝ≥0 := ⟨1 - t, sub_nonneg.mpr ht_one.le⟩
    have hball₀ : Metric.closedBall 0 r ⊆ (K₀ : Set (E n)) := by
      intro y hy
      refine ⟨y + c, hball ?_, ?_⟩
      · simpa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right] using hy
      · abel_nf
    have hshrink : q • K₀ ≤ L₀ := by
      apply smul_subset_of_dist_lt_of_closedBall_subset K₀ L₀ hr ⟨ht_pos, ht_one⟩ hball₀
      rw [dist_translateBody]
      have hKL : dist K L < δ := by simpa only [dist_comm] using hLK
      exact hKL.trans hδtr
    have hlower : (1 - t) ^ n * Helpers.convexBodyVolume K ≤
        Helpers.convexBodyVolume L := by
      have hmono : Helpers.convexBodyVolume
          (q • K₀) ≤
          Helpers.convexBodyVolume L₀ := by
        exact measureReal_mono (SetLike.coe_subset_coe.mpr hshrink) (Helpers.volume_ne_top L₀)
      rw [Helpers.convexBodyVolume_smul, convexBodyVolume_translateBody,
        convexBodyVolume_translateBody] at hmono
      have hq : (q : ℝ) = 1 - t := rfl
      rw [hq] at hmono
      exact hmono
    rw [Real.dist_eq, abs_lt]
    constructor
    · change -ε < Helpers.convexBodyVolume L - volumeK
      linarith
    · change Helpers.convexBodyVolume L - volumeK < ε
      rw [Real.dist_eq, abs_lt] at hthick_at_δ
      linarith
  · have hfrontier : (K : Set (E n)) ⊆ frontier (K : Set (E n)) := by
      intro x hx
      rw [frontier, K.isClosed.closure_eq]
      exact ⟨hx, fun hxint ↦ hinterior ⟨x, hxint⟩⟩
    have hmeasure : volume (K : Set (E n)) = 0 :=
      measure_mono_null hfrontier (K.convex.addHaar_frontier volume)
    have hvolume : Helpers.convexBodyVolume K = 0 := by
      simp [Helpers.convexBodyVolume, measureReal_def, hmeasure]
    let δ : ℝ := d / 2
    have hδ : 0 < δ := half_pos hd
    refine ⟨δ, hδ, ?_⟩
    intro L hLK
    have hδd : δ < d := half_lt_self hd
    have hthick_at_δ := hthick_close (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
      exact hδd)
    have hupper_set : (L : Set (E n)) ⊆
        Metric.cthickening δ (K : Set (E n)) := by
      apply subset_cthickening_of_dist_lt K L
      simpa only [dist_comm] using hLK
    have hupper : Helpers.convexBodyVolume L ≤
        (volume (Metric.cthickening δ (K : Set (E n)))).toReal := by
      change volume.real (L : Set (E n)) ≤
        volume.real (Metric.cthickening δ (K : Set (E n)))
      exact measureReal_mono hupper_set K.isCompact.cthickening.measure_ne_top
    rw [Real.dist_eq, hvolume, sub_zero, abs_of_nonneg (Helpers.convexBodyVolume_nonneg L)]
    rw [Real.dist_eq, hvolume, abs_lt] at hthick_at_δ
    linarith

theorem dist_add_right_le_of_dist_lt {n : ℕ} (A B C : ConvexBody (E n))
    {δ : ℝ} (hδ : 0 ≤ δ) (hdist : dist A B < δ) :
    dist (A + C) (B + C) ≤ δ := by
  apply Metric.hausdorffDist_le_of_mem_dist hδ
  · rintro _ ⟨a, ha, c, hc, rfl⟩
    obtain ⟨b, hb, hab⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt ha hdist
      ConvexBody.hausdorffEDist_ne_top
    exact ⟨b + c, ⟨b, hb, c, hc, rfl⟩, by simpa only [dist_add_right] using hab.le⟩
  · rintro _ ⟨b, hb, c, hc, rfl⟩
    obtain ⟨a, ha, hab⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hb hdist
      ConvexBody.hausdorffEDist_ne_top
    exact ⟨a + c, ⟨a, ha, c, hc, rfl⟩,
      by simpa only [dist_add_right, dist_comm] using hab.le⟩

theorem continuous_add_right {n : ℕ} (C : ConvexBody (E n)) :
    Continuous (fun K : ConvexBody (E n) ↦ K + C) := by
  rw [Metric.continuous_iff]
  intro K ε hε
  refine ⟨ε / 2, half_pos hε, fun L hLK ↦ ?_⟩
  exact (dist_add_right_le_of_dist_lt L K C (half_pos hε).le hLK).trans_lt
    (half_lt_self hε)

theorem continuous_parallelBody {n : ℕ} (r : ℝ≥0) :
    Continuous (fun K : ConvexBody (E n) ↦ Helpers.parallelBody K r) := by
  simpa only [Helpers.parallelBody] using continuous_add_right (r • Helpers.unitBall n)

theorem continuous_parallelBodyVolume {n : ℕ} (r : ℝ≥0) :
    Continuous (fun K : ConvexBody (E n) ↦
      Helpers.convexBodyVolume (Helpers.parallelBody K r)) :=
  continuous_convexBodyVolume.comp (continuous_parallelBody r)

end Submission
