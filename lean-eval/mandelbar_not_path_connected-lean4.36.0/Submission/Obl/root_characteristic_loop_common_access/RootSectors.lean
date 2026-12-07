import Submission.Port.RealIrreducible
import Submission.Obl.root_characteristic_loop_common_access.PeriodicRays

open Set Filter Topology Function Metric

namespace Submission.Obl.root_characteristic_loop_common_access

/-- The unit external direction of an escaping point. -/
noncomputable def externalDirection (b : OpenPartialHomeomorph ℂ ℂ) (w : ℂ) : Circle :=
  Circle.exp (b w).arg

lemma externalDirection_decompose (b : OpenPartialHomeomorph ℂ ℂ) (w : ℂ) :
    (‖b w‖ : ℂ) * (externalDirection b w : ℂ) = b w :=
  Complex.norm_mul_exp_arg_mul_I _

lemma BoettcherData.externalDirection_continuousOn {c : ℂ}
    {b : OpenPartialHomeomorph ℂ ℂ} (h : BoettcherData c b) :
    ContinuousOn (externalDirection b) (filledSet c)ᶜ := by
  rw [← h.source]
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply continuous_induced_rng.mpr
  change Continuous (fun w : b.source => (externalDirection b w : ℂ))
  have hn : ∀ w : b.source, (‖b w‖ : ℂ) ≠ 0 := fun w =>
    Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one (h.norm_gt_one w.property)))
  have he : (fun w : b.source => (externalDirection b w : ℂ)) =
      fun w : b.source => b w / (‖b w‖ : ℂ) := by
    funext w
    apply (eq_div_iff (hn w)).mpr
    rw [mul_comm]
    exact externalDirection_decompose b w
  rw [he]
  exact b.continuousOn.domRestrict.div
    (Complex.continuous_ofReal.comp b.continuousOn.domRestrict.norm) hn

/-- Compactness turns a neighborhood of a fiber into a uniform neighborhood
of its image point. -/
lemma circle_fiber_neighborhood {β : Circle → ℂ} (hβ : Continuous β) {z : ℂ}
    {V : Set Circle} (hV : IsOpen V) (hf : {ξ | β ξ = z} ⊆ V) :
    ∃ ε > (0 : ℝ), ∀ ξ : Circle, dist (β ξ) z < ε → ξ ∈ V := by
  have hc : IsClosed (β '' Vᶜ) := (hV.isClosed_compl.isCompact.image hβ).isClosed
  have hz : z ∉ β '' Vᶜ := by
    rintro ⟨ξ, hξ, he⟩
    exact hξ (hf he)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hc.isOpen_compl.mem_nhds hz)
  refine ⟨ε, hε, fun ξ hξ => ?_⟩
  by_contra hn
  exact hball (mem_ball.mpr hξ) (mem_image_of_mem β hn)

/-- Every sufficiently small escaping neighborhood of a boundary point has
directions close to that point's landing fiber. -/
lemma BoettcherData.externalDirection_near_fiber {c z : ℂ}
    {b : OpenPartialHomeomorph ℂ ℂ} (h : BoettcherData c b)
    (hl : UniformRadialLanding b.symm) (hz : z ∈ filledSet c)
    {V : Set Circle} (hV : IsOpen V)
    (hf : {ξ | externalLanding b.symm ξ = z} ⊆ V) :
    ∃ δ > (0 : ℝ), ∀ w : ℂ, w ∉ filledSet c → dist w z < δ →
      externalDirection b w ∈ V := by
  obtain ⟨ε, hε, hεfiber⟩ := circle_fiber_neighborhood
    (hl.continuous_externalLanding h.inverse_continuousOn) hV hf
  obtain ⟨τ, hτ, hτland⟩ := hl.estimate (show 0 < ε / 2 by positivity)
  obtain ⟨κ, hκ, hκfar⟩ := h.inverse_far τ hτ
  refine ⟨min κ (ε / 2), lt_min hκ (by positivity), fun w hw hwd => ?_⟩
  have hws : w ∈ b.source := h.source.symm ▸ hw
  have hwn : ‖b w‖ < 1 + τ := by
    by_contra hn
    have hfar := hκfar (b w) (not_lt.mp hn)
    rw [b.left_inv hws] at hfar
    have hdist : infDist w (filledSet c) ≤ dist w z := infDist_le_dist_of_mem hz
    linarith [min_le_left κ (ε / 2)]
  have hland := hτland (externalDirection b w) ‖b w‖ ⟨h.norm_gt_one hws, hwn⟩
  rw [externalDirection_decompose, b.left_inv hws] at hland
  apply hεfiber
  calc
    dist (externalLanding b.symm (externalDirection b w)) z ≤
        dist w (externalLanding b.symm (externalDirection b w)) + dist w z :=
      dist_triangle_left _ _ _
    _ < ε := by linarith [min_le_right κ (ε / 2)]

/-- Disjoint neighborhoods of the root directions distinguish every connected
escaping set sufficiently close to the root. -/
lemma BoettcherData.connected_escaping_sector {c z : ℂ}
    {b : OpenPartialHomeomorph ℂ ℂ} (h : BoettcherData c b)
    (hl : UniformRadialLanding b.symm) (hz : z ∈ filledSet c)
    {U V : Set Circle} (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hf : {ξ | externalLanding b.symm ξ = z} ⊆ U ∪ V) :
    ∃ δ > (0 : ℝ), ∀ S : Set ℂ, IsPreconnected S →
      S ⊆ (filledSet c)ᶜ ∩ ball z δ →
      MapsTo (externalDirection b) S U ∨ MapsTo (externalDirection b) S V := by
  obtain ⟨δ, hδ, hδdir⟩ := h.externalDirection_near_fiber hl hz (hU.union hV) hf
  refine ⟨δ, hδ, fun S hS hsub => ?_⟩
  have himg : IsPreconnected (externalDirection b '' S) :=
    hS.image _ (h.externalDirection_continuousOn.mono fun w hw => (hsub hw).1)
  have hcover : externalDirection b '' S ⊆ U ∪ V := by
    rintro _ ⟨w, hw, rfl⟩
    exact hδdir w (hsub hw).1 (hsub hw).2
  simpa only [image_subset_iff, mapsTo_iff_image_subset] using
    himg.subset_or_subset hU hV hUV hcover

lemma BoettcherData.externalDirection_externalRay {c : ℂ}
    {b : OpenPartialHomeomorph ℂ ℂ} (h : BoettcherData c b) (ξ : Circle) (s : ℝ) :
    externalDirection b (externalRay b ξ s) = ξ := by
  have hr : 0 < rayRadius s := zero_lt_one.trans (rayRadius_gt_one s)
  have ht : (rayRadius s : ℂ) * (ξ : ℂ) ∈ b.target := by
    rw [h.target]
    change 1 < ‖(rayRadius s : ℂ) * (ξ : ℂ)‖
    rw [norm_rayRadius_mul]
    exact rayRadius_gt_one s
  have he := externalDirection_decompose b (externalRay b ξ s)
  unfold externalRay at he
  rw [b.right_inv ht, norm_rayRadius_mul] at he
  exact Circle.coe_injective (mul_left_cancel₀
    (Complex.ofReal_ne_zero.mpr (ne_of_gt hr)) he)

end Submission.Obl.root_characteristic_loop_common_access
