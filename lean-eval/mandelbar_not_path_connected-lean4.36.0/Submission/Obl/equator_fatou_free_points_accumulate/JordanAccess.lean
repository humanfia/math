import Submission.Port.RealIrreducible
import Submission.Obl.equator_fatou_free_points_accumulate.JordanModel

/-!
# Accesses of a Jordan domain at a boundary point

With a Carathéodory model `M : JordanModel V` (a homeomorphism of the closed disc onto
`closure V`), points of `V` close to a boundary point `q` are joined by paths in `V` staying
close to `q` (images of chords of the disc near the preimage of `q`), and `q` is the limit of a
connected subset of `V` (image of a radius).
-/

open Set Filter Topology Metric

namespace Submission.Obl.equator_fatou_free_points_accumulate

/-- Continuity of the model at a point `e` of the closed disc, in `ε`-`η` form. -/
private lemma ja_cont_at {V : Set ℂ} (M : JordanModel V) {e : ℂ}
    (he : e ∈ closedBall (0:ℂ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0:ℝ), ∀ u ∈ closedBall (0:ℂ) 1, ‖u - e‖ < η → ‖M.φ u - M.φ e‖ < ε := by
  obtain ⟨η, hη, h⟩ := Metric.continuousWithinAt_iff.mp (M.cont e he) ε hε
  refine ⟨η, hη, fun u hu hue => ?_⟩
  have := h hu (by rwa [dist_eq_norm])
  rwa [dist_eq_norm] at this

/-- Continuity of the inverse of the model at the image of a point `e` of the closed disc
(compactness of the disc and injectivity of the model). -/
private lemma ja_inv_cont {V : Set ℂ} (M : JordanModel V) {e : ℂ}
    (he : e ∈ closedBall (0:ℂ) 1) {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0:ℝ), ∀ u ∈ closedBall (0:ℂ) 1, ‖M.φ u - M.φ e‖ < δ → ‖u - e‖ < η := by
  set C : Set ℂ := closedBall (0:ℂ) 1 ∩ {u | η ≤ ‖u - e‖} with hC
  have hCc : IsCompact C :=
    (isCompact_closedBall (0:ℂ) 1).inter_right
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  rcases C.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun u hu _ => ?_⟩
    by_contra hcon
    have hmem : u ∈ C := ⟨hu, le_of_not_gt hcon⟩
    rw [h] at hmem
    exact hmem
  · have hcont : ContinuousOn (fun u => ‖M.φ u - M.φ e‖) C :=
      ((M.cont.mono inter_subset_left).sub continuousOn_const).norm
    obtain ⟨u₀, hu₀, hmin⟩ := hCc.exists_isMinOn h hcont
    have hpos : 0 < ‖M.φ u₀ - M.φ e‖ := by
      rw [norm_pos_iff, sub_ne_zero]
      intro heq
      have h1 := M.inj hu₀.1 he heq
      have h2 : η ≤ ‖u₀ - e‖ := hu₀.2
      rw [h1, sub_self, norm_zero] at h2
      linarith
    refine ⟨_, hpos, fun u hu hlt => ?_⟩
    by_contra hcon
    have h3 := isMinOn_iff.mp hmin u ⟨hu, le_of_not_gt hcon⟩
    exact absurd hlt (not_lt.mpr h3)

/-- Points of a radius of the disc are in the open disc. -/
private lemma ja_radius_mem {e : ℂ} (he : ‖e‖ = 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    t • e ∈ ball (0:ℂ) 1 := by
  rw [mem_ball, dist_zero_right, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg ht0]
  exact ht1

/-- Distance of a point of a radius to its end point. -/
private lemma ja_radius_dist {e : ℂ} (he : ‖e‖ = 1) {t : ℝ} (ht1 : t ≤ 1) :
    ‖t • e - e‖ = 1 - t := by
  rw [show t • e - e = (t - 1) • e by rw [sub_smul, one_smul], norm_smul, he, mul_one,
    Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  ring

/-- Points of a Jordan domain near a boundary point are joined by short paths in the domain. -/
theorem jordanModel_local_path {V : Set ℂ} (M : JordanModel V) {q : ℂ} (hq : q ∈ frontier V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ x ∈ V ∩ ball q δ, ∀ y ∈ V ∩ ball q δ, ∃ γ : ℝ → ℂ,
      ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧
      ∀ s ∈ Icc (0:ℝ) 1, γ s ∈ V ∩ ball q ε := by
  rw [← M.sphere_eq] at hq
  obtain ⟨e, he, rfl⟩ := hq
  have he' : e ∈ closedBall (0:ℂ) 1 := sphere_subset_closedBall he
  obtain ⟨η, hη, hcont⟩ := ja_cont_at M he' hε
  obtain ⟨δ, hδ, hinv⟩ := ja_inv_cont M he' hη
  refine ⟨δ, hδ, ?_⟩
  rintro x ⟨hxV, hxq⟩ y ⟨hyV, hyq⟩
  rw [← M.ball_eq] at hxV hyV
  obtain ⟨u, hu, rfl⟩ := hxV
  obtain ⟨v, hv, rfl⟩ := hyV
  have hue : u ∈ ball e η := by
    rw [mem_ball, dist_eq_norm]
    exact hinv u (ball_subset_closedBall hu) (by rwa [mem_ball, dist_eq_norm] at hxq)
  have hve : v ∈ ball e η := by
    rw [mem_ball, dist_eq_norm]
    exact hinv v (ball_subset_closedBall hv) (by rwa [mem_ball, dist_eq_norm] at hyq)
  have hseg : ∀ s ∈ Icc (0:ℝ) 1, u + s • (v - u) ∈ ball (0:ℂ) 1 ∩ ball e η := fun s hs =>
    ⟨(convex_ball (0:ℂ) 1).add_smul_sub_mem hu hv hs,
      (convex_ball e η).add_smul_sub_mem hue hve hs⟩
  refine ⟨fun s : ℝ => M.φ (u + s • (v - u)), ?_, ?_, ?_, ?_⟩
  · refine M.cont.comp (Continuous.continuousOn (by fun_prop)) ?_
    intro s hs
    exact ball_subset_closedBall (hseg s hs).1
  · simp
  · simp
  · intro s hs
    obtain ⟨h1, h2⟩ := hseg s hs
    refine ⟨M.ball_eq.subset (mem_image_of_mem M.φ h1), ?_⟩
    rw [mem_ball, dist_eq_norm]
    rw [mem_ball, dist_eq_norm] at h2
    exact hcont _ (ball_subset_closedBall h1) h2

/-- A boundary point of a Jordan domain is the limit of a connected subset of the domain. -/
theorem jordanModel_access {V : Set ℂ} (M : JordanModel V) {q : ℂ} (hq : q ∈ frontier V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Set ℂ, S ⊆ V ∩ ball q ε ∧ IsPreconnected S ∧ q ∈ closure S := by
  rw [← M.sphere_eq] at hq
  obtain ⟨e, he, rfl⟩ := hq
  have he' : e ∈ closedBall (0:ℂ) 1 := sphere_subset_closedBall he
  have he1 : ‖e‖ = 1 := by simpa using he
  obtain ⟨η, hη, hcont⟩ := ja_cont_at M he' hε
  set t₀ : ℝ := max 0 (1 - η) with ht₀
  have ht₀1 : t₀ < 1 := max_lt zero_lt_one (by linarith)
  have hrad : ∀ t ∈ Ioo t₀ 1, t • e ∈ ball (0:ℂ) 1 ∧ ‖t • e - e‖ < η := by
    intro t ht
    have h0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht.1
    have h1 : 1 - η < t := lt_of_le_of_lt (le_max_right _ _) ht.1
    refine ⟨ja_radius_mem he1 h0.le ht.2, ?_⟩
    rw [ja_radius_dist he1 ht.2.le]
    linarith
  have hsub : (fun t : ℝ => t • e) '' Ioo t₀ 1 ⊆ closedBall (0:ℂ) 1 := by
    rintro _ ⟨t, ht, rfl⟩
    exact ball_subset_closedBall (hrad t ht).1
  refine ⟨M.φ '' ((fun t : ℝ => t • e) '' Ioo t₀ 1), ?_, ?_, ?_⟩
  · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    obtain ⟨h1, h2⟩ := hrad t ht
    refine ⟨M.ball_eq.subset (mem_image_of_mem M.φ h1), ?_⟩
    rw [mem_ball, dist_eq_norm]
    exact hcont _ (ball_subset_closedBall h1) h2
  · exact (isPreconnected_Ioo.image _ (by fun_prop : Continuous fun t : ℝ => t • e).continuousOn).image
      M.φ (M.cont.mono hsub)
  · have hT1 : Tendsto (fun t : ℝ => t • e) (𝓝[<] 1) (𝓝 e) :=
      ((by fun_prop : Continuous fun t : ℝ => t • e).tendsto' 1 e (one_smul ℝ e)).mono_left
        nhdsWithin_le_nhds
    have hev : ∀ᶠ t in 𝓝[<] (1:ℝ), t ∈ Ioo t₀ 1 := Ioo_mem_nhdsLT ht₀1
    have hT2 : Tendsto (fun t : ℝ => t • e) (𝓝[<] 1) (𝓝[closedBall (0:ℂ) 1] e) :=
      tendsto_nhdsWithin_iff.mpr ⟨hT1, hev.mono fun t ht => hsub (mem_image_of_mem _ ht)⟩
    refine mem_closure_of_tendsto ((M.cont e he').tendsto.comp hT2) ?_
    exact hev.mono fun t ht => mem_image_of_mem M.φ (mem_image_of_mem _ ht)

end Submission.Obl.equator_fatou_free_points_accumulate
