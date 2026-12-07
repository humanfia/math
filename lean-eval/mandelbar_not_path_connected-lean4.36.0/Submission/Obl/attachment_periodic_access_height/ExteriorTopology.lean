import Submission.Port.RealIrreducible
import Mathlib
import Submission.Seed.MandelbrotConnected.Topology

/-! Topology of exterior maps and their ray impressions. -/

open Complex Filter Topology Set Function Metric

namespace Submission.Obl.attachment_periodic_access_height

/-- `b⁻¹` is bounded on bounded parts of the target. -/
theorem normalized_symm_bounded (b : OpenPartialHomeomorph ℂ ℂ)
    (h : Tendsto (fun w : ℂ => b w / w) (cocompact ℂ) (𝓝 (1 : ℂ))) (X : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w ∈ b.target, ‖w‖ ≤ X → ‖b.symm w‖ ≤ C := by
  have hev := h (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
  rw [mem_map, mem_cocompact] at hev
  obtain ⟨K, hK, hKs⟩ := hev
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hK.isBounded
  refine ⟨max (max r (2 * X)) 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun w hw hwX => ?_⟩
  set x := b.symm w with hx
  have hbx : b x = w := b.right_inv hw
  by_contra hbig
  push Not at hbig
  have h1 : r < ‖x‖ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hbig
  have h2 : 2 * X < ‖x‖ := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hbig
  have h3 : (1 : ℝ) < ‖x‖ := lt_of_le_of_lt (le_max_right _ _) hbig
  have hxK : x ∉ K := by
    intro hm
    have h5 : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hr hm
    exact absurd h5 (not_le.mpr h1)
  have hball := hKs hxK
  simp only [mem_preimage, Metric.mem_ball, dist_eq_norm] at hball
  rw [hbx] at hball
  have hx0 : x ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h3; linarith
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have h4 : 1 / 2 < ‖w / x‖ := by
    have e1 := norm_sub_norm_le (1 : ℂ) (1 - w / x)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at e1
    linarith
  rw [norm_div, lt_div_iff₀ hnx] at h4
  linarith


/-- The accumulation set of the left end of a curve. -/
noncomputable def tailImpression (γ : ℝ → ℂ) : Set ℂ :=
  ⋂ a : ℝ, closure (γ '' Iio a)

theorem tailImpression_eq_nat (γ : ℝ → ℂ) :
    tailImpression γ = ⋂ n : ℕ, closure (γ '' Iic (-(n : ℝ))) := by
  ext p
  constructor
  · intro hp
    refine mem_iInter.mpr fun n => ?_
    exact closure_mono (image_mono Iio_subset_Iic_self) (mem_iInter.mp hp (-(n : ℝ)))
  · intro hp
    refine mem_iInter.mpr fun a => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (-a)
    apply closure_mono (image_mono ?_) (mem_iInter.mp hp n)
    intro s hs
    change s ≤ -(n : ℝ) at hs
    change s < a
    linarith

theorem mem_tailImpression_iff_cluster {γ : ℝ → ℂ} {p : ℂ} :
    p ∈ tailImpression γ ↔ MapClusterPt p atBot γ := by
  rw [MapClusterPt, (atBot_basis.map γ).clusterPt_iff_forall_mem_closure]
  constructor
  · intro hp a _
    exact closure_mono (image_mono Iio_subset_Iic_self) (mem_iInter.mp hp a)
  · intro hp
    refine mem_iInter.mpr fun a => ?_
    exact closure_mono (image_mono (Iic_subset_Iio.mpr (by linarith : a - 1 < a)))
      (hp (a - 1) trivial)

/-- The impression of a continuous curve with a bounded left tail is a
nonempty compact connected set. -/
theorem tailImpression_compact_connected {γ : ℝ → ℂ} (hγ : Continuous γ)
    {C : ℝ} (hbound : ∀ s ≤ (0 : ℝ), ‖γ s‖ ≤ C) :
    IsCompact (tailImpression γ) ∧ IsConnected (tailImpression γ) := by
  let K : ℕ → Set ℂ := fun n => closure (γ '' Iic (-(n : ℝ)))
  have hKsub (n : ℕ) : K n ⊆ closedBall 0 C := by
    apply closure_minimal _ isClosed_closedBall
    rintro _ ⟨s, hs, rfl⟩
    rw [mem_closedBall, dist_zero_right]
    exact hbound s (le_trans hs (by simp))
  have hdecr (n : ℕ) : K (n + 1) ⊆ K n := by
    apply closure_mono (image_mono ?_)
    intro s hs
    change s ≤ -((n + 1 : ℕ) : ℝ) at hs
    change s ≤ -(n : ℝ)
    push_cast at hs
    linarith
  have hconn (n : ℕ) : IsConnected (K n) :=
    (isConnected_Iic.image _ hγ.continuousOn).closure
  have hcomp : IsCompact (K 0) :=
    (isCompact_closedBall 0 C).of_isClosed_subset isClosed_closure (hKsub 0)
  rw [tailImpression_eq_nat]
  refine ⟨hcomp.of_isClosed_subset (isClosed_iInter fun _ => isClosed_closure)
    (iInter_subset _ 0), ?_⟩
  exact Submission.Seed.MandelbrotConnected.Topology.isConnected_iInter_of_sequence
    K hdecr hconn hcomp (fun _ => isClosed_closure)

/-- A compact connected impression contained in an embedded arc pulls back
to a nonempty compact interval in its real parameter. -/
theorem tailImpression_interval {γ α : ℝ → ℂ} (hα : IsEmbedding α)
    (hI : IsCompact (tailImpression γ)) (hconn : IsConnected (tailImpression γ))
    (hsub : tailImpression γ ⊆ range α) :
    ∃ J : Set ℝ, IsCompact J ∧ IsPreconnected J ∧ J.Nonempty ∧
      tailImpression γ = α '' J := by
  let J := α ⁻¹' tailImpression γ
  have he : α '' J = tailImpression γ := image_preimage_eq_of_subset hsub
  refine ⟨J, hα.isInducing.isCompact_preimage' hI hsub, ?_, ?_, he.symm⟩
  · apply hα.isInducing.isPreconnected_image.mp
    rw [he]
    exact hconn.isPreconnected
  · exact image_nonempty.mp (he.symm ▸ hconn.nonempty)

end Submission.Obl.attachment_periodic_access_height
