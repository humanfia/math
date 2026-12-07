import Submission.Port.RealIrreducible
import Mathlib
import Submission.LeanPool.RiemannMappingTheorem.DerivInj

/-!
# Holomorphic maps close to a translation cover a disc

If `g` is holomorphic on `closedBall u₀ r` with `‖g u - (u + v)‖ ≤ ε` there and `2ε < r`, then every
point within `r - ε` of `u₀ + v` is `g u` for some `u ∈ ball u₀ r`
(`exists_preimage_of_near_translation`). Proof: open mapping plus a connectedness argument, the
boundary circle being mapped outside the disc `ball (u₀ + v) (r - ε)`.
-/

open Set Metric Filter Topology

namespace Submission.Obl.attachment_periodic_access_height

theorem exists_preimage_of_near_translation {g : ℂ → ℂ} {u₀ v : ℂ} {r ε : ℝ}
    (hg : DifferentiableOn ℂ g (closedBall u₀ r)) (hε : 0 ≤ ε) (hεr : 2 * ε < r)
    (hclose : ∀ u ∈ closedBall u₀ r, ‖g u - (u + v)‖ ≤ ε) :
    ∀ y : ℂ, ‖y - (u₀ + v)‖ < r - ε → ∃ u ∈ ball u₀ r, g u = y := by
  have hr : 0 < r := by linarith
  set T : Set ℂ := ball (u₀ + v) (r - ε) with hT
  -- the image of the open ball is open
  have hopen : IsOpen (g '' ball u₀ r) := by
    have han : AnalyticOnNhd ℂ g (ball u₀ r) :=
      (hg.mono ball_subset_closedBall).analyticOnNhd isOpen_ball
    rcases han.is_constant_or_isOpen (convex_ball u₀ r).isPreconnected with ⟨w, hw⟩ | h
    · exfalso
      -- a constant map cannot stay `ε`-close to a translation on a disc of radius `> 2ε`
      set s : ℝ := r / 2 + ε / 2 with hs
      have hs1 : 2 * ε < 2 * s := by rw [hs]; linarith
      have hsr : s < r := by rw [hs]; linarith
      have hs0 : 0 ≤ s := by rw [hs]; positivity
      have hq1 : u₀ + (s : ℂ) ∈ ball u₀ r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hs0]
        exact hsr
      have hq2 : u₀ - (s : ℂ) ∈ ball u₀ r := by
        rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg hs0]
        exact hsr
      have h1 := hclose _ (ball_subset_closedBall hq1)
      have h2 := hclose _ (ball_subset_closedBall hq2)
      rw [hw _ hq1] at h1
      rw [hw _ hq2] at h2
      have h3 : ‖(u₀ + (s : ℂ) + v) - (u₀ - (s : ℂ) + v)‖ ≤ 2 * ε := by
        calc ‖(u₀ + (s : ℂ) + v) - (u₀ - (s : ℂ) + v)‖ =
            ‖(w - (u₀ - (s : ℂ) + v)) - (w - (u₀ + (s : ℂ) + v))‖ := by ring_nf
          _ ≤ ‖w - (u₀ - (s : ℂ) + v)‖ + ‖w - (u₀ + (s : ℂ) + v)‖ := norm_sub_le _ _
          _ ≤ 2 * ε := by linarith
      have h4 : ‖(u₀ + (s : ℂ) + v) - (u₀ - (s : ℂ) + v)‖ = 2 * s := by
        rw [show (u₀ + (s : ℂ) + v) - (u₀ - (s : ℂ) + v) = ((2 * s : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      linarith
    · exact h _ subset_rfl isOpen_ball
  -- points of `T` in the closure of the image are in the image
  have hclosed : ∀ y ∈ T, y ∈ closure (g '' ball u₀ r) → y ∈ g '' ball u₀ r := by
    intro y hy hcl
    have hcpt : IsCompact (g '' closedBall u₀ r) :=
      (isCompact_closedBall u₀ r).image_of_continuousOn hg.continuousOn
    have hy' : y ∈ g '' closedBall u₀ r :=
      (hcpt.isClosed.closure_subset_iff.mpr (image_mono ball_subset_closedBall)) hcl
    obtain ⟨u, hu, rfl⟩ := hy'
    by_cases hub : u ∈ ball u₀ r
    · exact ⟨u, hub, rfl⟩
    · exfalso
      rw [mem_closedBall, dist_eq_norm] at hu
      rw [mem_ball, dist_eq_norm, not_lt] at hub
      have hur : ‖u - u₀‖ = r := le_antisymm hu hub
      have h1 := hclose u (by rw [mem_closedBall, dist_eq_norm]; exact hu)
      rw [hT, mem_ball, dist_eq_norm] at hy
      have h2 : ‖u - u₀‖ ≤ ‖g u - (u₀ + v)‖ + ‖g u - (u + v)‖ := by
        calc ‖u - u₀‖ = ‖(g u - (u₀ + v)) - (g u - (u + v))‖ := by ring_nf
          _ ≤ ‖g u - (u₀ + v)‖ + ‖g u - (u + v)‖ := norm_sub_le _ _
      linarith
  have hsub : T ⊆ g '' ball u₀ r ∪ (closure (g '' ball u₀ r))ᶜ := by
    intro y hy
    by_cases h : y ∈ closure (g '' ball u₀ r)
    · exact Or.inl (hclosed y hy h)
    · exact Or.inr h
  have hdisj : T ∩ (g '' ball u₀ r ∩ (closure (g '' ball u₀ r))ᶜ) = ∅ := by
    ext y
    simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and, not_not]
    intro _ h1
    exact subset_closure h1
  have hg0 : g u₀ ∈ T ∩ g '' ball u₀ r := by
    refine ⟨?_, u₀, mem_ball_self hr, rfl⟩
    rw [hT, mem_ball, dist_eq_norm]
    have := hclose u₀ (mem_closedBall_self hr.le)
    linarith
  intro y hy
  have hyT : y ∈ T := by rw [hT, mem_ball, dist_eq_norm]; exact hy
  rcases isPreconnected_iff_subset_of_disjoint.mp (convex_ball (u₀ + v) (r - ε)).isPreconnected
    _ _ hopen isClosed_closure.isOpen_compl hsub hdisj with h | h
  · obtain ⟨u, hu, hgu⟩ := h hyT
    exact ⟨u, hu, hgu⟩
  · exact absurd (subset_closure hg0.2) (h hg0.1)

/-- **Holomorphic inverse.** An injective holomorphic map on an open set has open image and a
holomorphic inverse there. -/
theorem exists_holomorphic_inverse {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hi : InjOn f U) :
    ∃ g : ℂ → ℂ, IsOpen (f '' U) ∧ MapsTo g (f '' U) U ∧ (∀ w ∈ U, g (f w) = w) ∧
      (∀ y ∈ f '' U, f (g y) = y) ∧ DifferentiableOn ℂ g (f '' U) := by
  classical
  set g := Function.invFunOn f U with hg
  have hleft : ∀ w ∈ U, g (f w) = w := fun w hw => hi.leftInvOn_invFunOn hw
  have hright : ∀ y ∈ f '' U, f (g y) = y := by
    rintro _ ⟨w, hw, rfl⟩
    rw [hleft w hw]
  have hmaps : MapsTo g (f '' U) U := by
    rintro _ ⟨w, hw, rfl⟩
    rw [hleft w hw]
    exact hw
  have hstrict : ∀ w ∈ U, HasStrictDerivAt f (deriv f w) w := fun w hw =>
    ((hf.analyticOnNhd hU) w hw).hasStrictDerivAt
  have hne : ∀ w ∈ U, deriv f w ≠ 0 := fun w hw => deriv_ne_zero_of_inj hU hf hi hw
  -- near `f w₀`, `g` agrees with the local inverse
  have hloc : ∀ w₀ (hw₀ : w₀ ∈ U), g =ᶠ[𝓝 (f w₀)]
      (hstrict w₀ hw₀).localInverse f (deriv f w₀) w₀ (hne w₀ hw₀) := by
    intro w₀ hw₀
    set L := (hstrict w₀ hw₀).localInverse f (deriv f w₀) w₀ (hne w₀ hw₀) with hL
    have hLc : ContinuousAt L (f w₀) :=
      (HasStrictDerivAt.hasDerivAt ((hstrict w₀ hw₀).to_localInverse (hne w₀ hw₀))).continuousAt
    have hL0 : L (f w₀) = w₀ := ((hstrict w₀ hw₀).eventually_left_inverse (hne w₀ hw₀)).self_of_nhds
    have h1 : ∀ᶠ y in 𝓝 (f w₀), L y ∈ U := by
      have hUn : U ∈ 𝓝 (L (f w₀)) := by rw [hL0]; exact hU.mem_nhds hw₀
      exact hLc.eventually_mem hUn
    have h2 := (hstrict w₀ hw₀).eventually_right_inverse (hne w₀ hw₀)
    filter_upwards [h1, h2] with y hy1 hy2
    calc g y = g (f (L y)) := by rw [hy2]
      _ = L y := hleft _ hy1
  have himage_open : IsOpen (f '' U) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨w₀, hw₀, rfl⟩
    have hmap := (hstrict w₀ hw₀).map_nhds_eq (hne w₀ hw₀)
    rw [← hmap]
    exact image_mem_map (hU.mem_nhds hw₀)
  refine ⟨g, himage_open, hmaps, hleft, hright, ?_⟩
  rintro _ ⟨w₀, hw₀, rfl⟩
  have hd := (HasStrictDerivAt.hasDerivAt ((hstrict w₀ hw₀).to_localInverse (hne w₀ hw₀))).differentiableAt
  exact (hd.congr_of_eventuallyEq (hloc w₀ hw₀)).differentiableWithinAt

end Submission.Obl.attachment_periodic_access_height
