-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/BallHomotopy.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

public import Submission.Seed.HSPort.hs_newman.BallCollapse

/-!
# Homotopies of compactified ball maps

Moving a target or changing the collapse radius preserves degree as long as
the entire family avoids the image of the boundary.
-/

public section

namespace Submission.Seed.HSPort.hs_newman

open Set Metric
open scoped unitInterval

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]

/-- A family of maps and targets with a common boundary gap gives a homotopy
between its compactified endpoint maps. -/
theorem compactified_ball_maps_homotopic (W : Set X) (hWo : IsOpen W)
    (hK : IsCompact (closure W)) (f : C(I × closure W, E))
    (c : C(I, E)) (r : C(I, ℝ)) (hr : ∀ t, 0 < r t)
    (hgap : ∀ t (x : closure W), (x : X) ∉ W → r t ≤ dist (f (t, x)) (c t))
    (G₀ G₁ : C(OnePoint X, OnePoint E))
    (hG₀ : ∀ x : closure W,
      G₀ ((x : X) : OnePoint X) = ballCollapse (c 0) (r 0) (f (0, x)))
    (hG₁ : ∀ x : closure W,
      G₁ ((x : X) : OnePoint X) = ballCollapse (c 1) (r 1) (f (1, x)))
    (hout₀ : ∀ x : OnePoint X, x ∉ ((↑) : X → OnePoint X) '' W → G₀ x = OnePoint.infty)
    (hout₁ : ∀ x : OnePoint X, x ∉ ((↑) : X → OnePoint X) '' W → G₁ x = OnePoint.infty) :
    G₀.Homotopic G₁ := by
  obtain ⟨G, hG, hout⟩ := exists_parametric_compactified_ball_map W hWo hK f c r hr hgap
  refine ⟨{ toContinuousMap := G, map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro z
    change G (0, z) = G₀ z
    by_cases hz : z ∈ ((↑) : X → OnePoint X) '' W
    · obtain ⟨x, hx, rfl⟩ := hz
      rw [hG 0 ⟨x, subset_closure hx⟩, hG₀ ⟨x, subset_closure hx⟩]
    · rw [hout 0 z hz, hout₀ z hz]
  · intro z
    change G (1, z) = G₁ z
    by_cases hz : z ∈ ((↑) : X → OnePoint X) '' W
    · obtain ⟨x, hx, rfl⟩ := hz
      rw [hG 1 ⟨x, subset_closure hx⟩, hG₁ ⟨x, subset_closure hx⟩]
    · rw [hout 1 z hz, hout₁ z hz]

variable [FiniteDimensional ℝ E]

/-- A compact family of centers and positive radii is jointly continuous even
at the point at infinity. -/
theorem continuous_compactBallCollapse {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (c : C(P, E)) (r : C(P, ℝ)) (hr : ∀ p, 0 < r p) :
    Continuous (fun z : P × OnePoint E => compactBallCollapse (c z.1) (r z.1) (hr z.1).ne' z.2) := by
  obtain ⟨C, hC, hc⟩ := (isCompact_range c.continuous).isBounded.exists_pos_norm_le
  obtain ⟨S, hS, hs⟩ := (isCompact_range r.continuous).isBounded.exists_pos_norm_le
  let W : Set E := ball 0 (C + S)
  have hWo : IsOpen W := isOpen_ball
  have hK : IsCompact (closure W) := (isCompact_closedBall (0 : E) (C + S)).of_isClosed_subset
    isClosed_closure (closure_minimal ball_subset_closedBall isClosed_closedBall)
  have hgap : ∀ p (x : E), x ∉ W → r p ≤ dist x (c p) := by
    intro p x hx
    have hx' : C + S ≤ ‖x‖ := by simpa only [W, mem_ball, dist_zero_right, not_lt] using hx
    have hc' : ‖c p‖ ≤ C := hc _ (mem_range_self p)
    have hs' : r p ≤ S := (le_abs_self _).trans (hs _ (mem_range_self p))
    have htri : ‖x‖ ≤ dist x (c p) + ‖c p‖ := by
      simpa only [dist_eq_norm] using norm_le_norm_sub_add x (c p)
    linarith
  let f : C(P × closure W, E) := ⟨fun z => z.2.val, by fun_prop⟩
  obtain ⟨G, hG, hout⟩ := exists_parametric_compactified_ball_map W hWo hK f c r hr
    (fun p x hx => hgap p x.val hx)
  have heq : ∀ z : P × OnePoint E,
      G z = compactBallCollapse (c z.1) (r z.1) (hr z.1).ne' z.2 := by
    rintro ⟨p, z⟩
    induction z using OnePoint.rec with
    | infty =>
      rw [compactBallCollapse_infty, hout p OnePoint.infty]
      rintro ⟨x, _, hx⟩
      exact OnePoint.coe_ne_infty x hx
    | coe x =>
      rw [compactBallCollapse_coe]
      by_cases hx : x ∈ W
      · exact hG p ⟨x, subset_closure hx⟩
      · rw [hout p (x : OnePoint E), ballCollapse_of_le_dist _ _ _ (hr p) (hgap p x hx)]
        simpa only [OnePoint.coe_injective.mem_set_image] using hx
  exact G.continuous.congr heq

/-- All collapses with positive radius are homotopic, including after moving
the center. -/
theorem compactBallCollapse_homotopic (c₀ c₁ : E) (r₀ r₁ : ℝ)
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) :
    (compactBallCollapse c₀ r₀ hr₀.ne').Homotopic (compactBallCollapse c₁ r₁ hr₁.ne') := by
  let c : C(I, E) := ⟨fun t => (1 - (t : ℝ)) • c₀ + (t : ℝ) • c₁, by fun_prop⟩
  let r : C(I, ℝ) := ⟨fun t => (1 - (t : ℝ)) * r₀ + (t : ℝ) * r₁, by fun_prop⟩
  have hr : ∀ t, 0 < r t := by
    intro t
    exact (convex_Ioi (𝕜 := ℝ) (0 : ℝ)) hr₀ hr₁
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))
  refine ⟨{ toFun := fun z => compactBallCollapse (c z.1) (r z.1) (hr z.1).ne' z.2
            continuous_toFun := continuous_compactBallCollapse c r hr
            map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro x
    simp [c, r]
  · intro x
    simp [c, r]

/-- The orientation factor of a ball collapse is independent of its center
and positive radius. -/
theorem homologicalDegree_compactBallCollapse_eq (c₀ c₁ : E) (r₀ r₁ : ℝ)
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (n : ℕ)
    (e : HomologyCoordinate (OnePoint E) n) :
    homologicalDegree e e (compactBallCollapse c₀ r₀ hr₀.ne') =
      homologicalDegree e e (compactBallCollapse c₁ r₁ hr₁.ne') :=
  homologicalDegree_homotopic e e (compactBallCollapse_homotopic c₀ c₁ r₀ r₁ hr₀ hr₁)

end

end Submission.Seed.HSPort.hs_newman
