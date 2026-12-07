import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_characteristic_component_attachment.LocalPullback

/-!
# Sequences witnessing failure of connected attachment

In an open plane domain, connected attachment is equivalent to uniformly
joining sufficiently close pairs inside each prescribed ball. Failure can
therefore be witnessed by one sequence, relative to any chosen reference
sequence. For the canonical basin, the critical return orbit is a reference
sequence entirely inside the component and converging to the parabolic point.
-/

open Set Filter Topology Metric Function

namespace Submission.Obl.parabolic_characteristic_component_attachment

/-- A path formulation of connected attachment, with no boundary model. -/
theorem locallyAttached_iff_joinedIn {U : Set ℂ} {z : ℂ}
    (hUo : IsOpen U) (hz : z ∈ closure U) :
    LocallyAttached U z ↔ ∀ r : ℝ, 0 < r → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ U ∩ ball z δ, ∀ y ∈ U ∩ ball z δ,
        JoinedIn (U ∩ ball z r) x y := by
  constructor
  · intro h r hr
    obtain ⟨δ, hδ, V, hVo, hVc, hVsub, hVabs⟩ := h r hr
    refine ⟨δ, hδ, fun x hx y hy => ?_⟩
    exact ((hVo.isConnected_iff_isPathConnected.mp hVc).joinedIn
      x (hVabs hx) y (hVabs hy)).mono hVsub
  · intro h r hr
    obtain ⟨δ, hδ, hj⟩ := h r hr
    obtain ⟨a, haδ, haU⟩ := mem_closure_iff_nhds.mp hz _ (ball_mem_nhds z hδ)
    have ha : a ∈ U ∩ ball z δ := ⟨haU, haδ⟩
    have har : a ∈ U ∩ ball z r := (hj a ha a ha).mem.1
    refine ⟨δ, hδ, connectedComponentIn (U ∩ ball z r) a,
      (hUo.inter isOpen_ball).connectedComponentIn,
      isConnected_connectedComponentIn_iff.mpr har,
      connectedComponentIn_subset _ _, ?_⟩
    intro y hy
    obtain ⟨p, hp⟩ := hj a ha y hy
    have hs : range p ⊆ connectedComponentIn (U ∩ ball z r) a :=
      (isPreconnected_range p.continuous).subset_connectedComponentIn
        ⟨0, p.source⟩ (by rintro _ ⟨t, rfl⟩; exact hp t)
    exact hs ⟨1, p.target⟩

/-- If attachment fails, one sequence tending to the boundary point cannot
be joined locally to any prescribed reference sequence. -/
theorem exists_nonjoining_sequence_of_not_locallyAttached {U : Set ℂ} {z : ℂ}
    (hUo : IsOpen U) (hz : z ∈ closure U) (hbad : ¬ LocallyAttached U z)
    (a : ℕ → ℂ) :
    ∃ r : ℝ, 0 < r ∧ ∃ w : ℕ → ℂ, (∀ n : ℕ, w n ∈ U) ∧
      Tendsto w atTop (𝓝 z) ∧
      ∀ n : ℕ, ¬ JoinedIn (U ∩ ball z r) (w n) (a n) := by
  classical
  rw [locallyAttached_iff_joinedIn hUo hz] at hbad
  push Not at hbad
  obtain ⟨r, hr, hsep⟩ := hbad
  have hδ (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  choose x hx y hy hxy using fun n : ℕ => hsep (1 / ((n : ℝ) + 1)) (hδ n)
  let w : ℕ → ℂ := fun n =>
    if JoinedIn (U ∩ ball z r) (x n) (a n) then y n else x n
  have hw (n : ℕ) : w n ∈ U ∩ ball z (1 / ((n : ℝ) + 1)) := by
    dsimp only [w]
    split_ifs
    · exact hy n
    · exact hx n
  have hn (n : ℕ) : ¬ JoinedIn (U ∩ ball z r) (w n) (a n) := by
    dsimp only [w]
    split_ifs with h
    · intro h'
      exact hxy n (h.trans h'.symm)
    · exact h
  refine ⟨r, hr, w, fun n => (hw n).1, ?_, hn⟩
  have hlim : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(tendsto_order.mp hlim).2 ε hε] with n hn
  exact (hw n).2.trans hn

open parabolic_characteristic_component_properties

/-- The bad sequence may be compared with the critical return orbit. Both
sequences lie in U and tend to z, but no pair with the same index is joined
inside the one fixed neighborhood. -/
theorem critical_tail_nonjoining_sequence {c z : ℂ} {U : Set ℂ}
    (hU : U = connectedComponentIn (interior (basin (returnMap c) z)) c)
    (hc : c ∈ U) (hmap : MapsTo (returnMap c) U U) (hz : z ∈ frontier U)
    (hbad : ¬ LocallyAttached U z) :
    ∃ r : ℝ, 0 < r ∧ ∃ w : ℕ → ℂ, (∀ n : ℕ, w n ∈ U) ∧
      Tendsto w atTop (𝓝 z) ∧
      (∀ n : ℕ, (returnMap c)^[n] c ∈ U) ∧
      Tendsto (fun n : ℕ => (returnMap c)^[n] c) atTop (𝓝 z) ∧
      ∀ n : ℕ, ¬ JoinedIn (U ∩ ball z r) (w n) ((returnMap c)^[n] c) := by
  have hUo : IsOpen U := hU ▸ isOpen_interior.connectedComponentIn
  obtain ⟨r, hr, w, hw, ht, hn⟩ :=
    exists_nonjoining_sequence_of_not_locallyAttached hUo hz.1 hbad
      (fun n => (returnMap c)^[n] c)
  exact ⟨r, hr, w, hw, ht, fun n => hmap.iterate n hc,
    interior_subset (connectedComponentIn_subset _ _ (hU ▸ hc)), hn⟩

end Submission.Obl.parabolic_characteristic_component_attachment
