
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.ArcData
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Immersion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Tube.Arc
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Tube.Calculus
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Tube.Chart

noncomputable section

open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl


section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology Filter
open scoped ContDiff
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {ad : ArcData d} {Gα Gβ : Set Disk}
namespace TubeChart

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.transition_pos_of_isPreconnected, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Transition.lean:29-36, lib 73afa41051ce.
/-- A continuous function without zeros on a preconnected set, positive somewhere, is
positive everywhere on it. -/
theorem transition_pos_of_isPreconnected {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) {f : X → ℝ} (hf : ContinuousOn f S) (hne : ∀ x ∈ S, f x ≠ 0)
    {p : X} (hp : p ∈ S) (hfp : 0 < f p) {x : X} (hx : x ∈ S) : 0 < f x := by
  by_contra hneg
  obtain ⟨x', hx', hx'0⟩ := hS.intermediate_value hx hp hf ⟨not_lt.1 hneg, hfp.le⟩
  exact hne x' hx' hx'0

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.transition_pos_on_halfBall, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Transition.lean:38-48, lib 73afa41051ce.
/-- Positivity propagates over a half ball `{x ∈ B(x₀, ε) | 0 < ℓ x}` for a function without
zeros there. -/
theorem transition_pos_on_halfBall {x₀ : ℝ × ℝ × ℝ} {ε : ℝ} {ℓ : ℝ × ℝ × ℝ →L[ℝ] ℝ}
    {f : ℝ × ℝ × ℝ → ℝ} (hf : ContinuousOn f (Metric.ball x₀ ε))
    (hne : ∀ x ∈ Metric.ball x₀ ε, 0 < ℓ x → f x ≠ 0)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ Metric.ball x₀ ε) (hℓp : 0 < ℓ p) (hfp : 0 < f p)
    {x : ℝ × ℝ × ℝ} (hx : x ∈ Metric.ball x₀ ε) (hℓx : 0 < ℓ x) : 0 < f x := by
  have hS : Convex ℝ (Metric.ball x₀ ε ∩ {x | 0 < ℓ x}) :=
    (convex_ball x₀ ε).inter (convex_halfSpace_gt ℓ.isLinear 0)
  exact transition_pos_of_isPreconnected hS.isPreconnected (hf.mono inter_subset_left)
    (fun x hx => hne x hx.1 hx.2) ⟨hp, hℓp⟩ hfp ⟨hx, hℓx⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.transition_sign_iff_on_ball, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Transition.lean:50-72, lib 73afa41051ce.
/-- A continuous function on a ball vanishing exactly where a linear form `ℓ` does, positive
at a point where `ℓ` is positive and negative at a point where `ℓ` is negative, has the sign
of `ℓ` on the whole ball. -/
theorem transition_sign_iff_on_ball {x₀ : ℝ × ℝ × ℝ} {ε : ℝ} {ℓ : ℝ × ℝ × ℝ →L[ℝ] ℝ}
    {f : ℝ × ℝ × ℝ → ℝ} (hf : ContinuousOn f (Metric.ball x₀ ε))
    (hzero : ∀ x ∈ Metric.ball x₀ ε, f x = 0 ↔ ℓ x = 0)
    {p₁ p₂ : ℝ × ℝ × ℝ} (hp₁ : p₁ ∈ Metric.ball x₀ ε) (hℓp₁ : 0 < ℓ p₁) (hfp₁ : 0 < f p₁)
    (hp₂ : p₂ ∈ Metric.ball x₀ ε) (hℓp₂ : ℓ p₂ < 0) (hfp₂ : f p₂ < 0)
    {x : ℝ × ℝ × ℝ} (hx : x ∈ Metric.ball x₀ ε) : 0 < f x ↔ 0 < ℓ x := by
  constructor
  · intro hfx
    rcases lt_trichotomy (ℓ x) 0 with h | h | h
    · have := transition_pos_on_halfBall (ℓ := -ℓ) (f := fun x => - f x) hf.neg
        (fun y hy hℓy h0 => by
          have h1 : ℓ y < 0 := by simpa using hℓy
          exact h1.ne ((hzero y hy).1 (neg_eq_zero.1 h0)))
        hp₂ (by simpa using hℓp₂) (by simpa using hfp₂) hx (by simpa using h)
      linarith
    · exact absurd ((hzero x hx).2 h) hfx.ne'
    · exact h
  · intro hℓx
    exact transition_pos_on_halfBall hf (fun y hy h h0 => h.ne' ((hzero y hy).1 h0))
      hp₁ hℓp₁ hfp₁ hx hℓx

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.transition_mem_ball_a, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Transition.lean:74-78, lib 73afa41051ce.
theorem transition_mem_ball_a {x₀ : ℝ × ℝ × ℝ} {ε t : ℝ} (ht : |t| < ε) :
    x₀ + (t, 0, 0) ∈ Metric.ball x₀ ε := by
  rw [Metric.mem_ball, dist_self_add_left, Prod.norm_mk, Prod.norm_mk, norm_zero,
    Real.norm_eq_abs, max_self, max_eq_left (abs_nonneg t)]
  exact ht

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.transition_mem_ball_b, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Transition.lean:80-84, lib 73afa41051ce.
theorem transition_mem_ball_b {x₀ : ℝ × ℝ × ℝ} {ε t : ℝ} (ht : |t| < ε) :
    x₀ + (0, t, 0) ∈ Metric.ball x₀ ε := by
  rw [Metric.mem_ball, dist_self_add_left, Prod.norm_mk, Prod.norm_mk, norm_zero,
    Real.norm_eq_abs, max_eq_left (abs_nonneg t), max_eq_right (abs_nonneg t)]
  exact ht

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.transition_mem_ball_c, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Transition.lean:86-90, lib 73afa41051ce.
theorem transition_mem_ball_c {x₀ : ℝ × ℝ × ℝ} {ε t : ℝ} (ht : |t| < ε) :
    x₀ + (0, 0, t) ∈ Metric.ball x₀ ε := by
  rw [Metric.mem_ball, dist_self_add_left, Prod.norm_mk, Prod.norm_mk, norm_zero,
    Real.norm_eq_abs, max_eq_right (abs_nonneg t), max_eq_right (abs_nonneg t)]
  exact ht

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.transition_comp_eq_id, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Transition.lean:92-101, lib 73afa41051ce.
/-- The derivative of a map with a local left inverse has a left inverse. -/
theorem transition_comp_eq_id {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : X → Z} {g : Z → X} {x : X} {f' : X →L[ℝ] Z} {g' : Z →L[ℝ] X}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' (f x)) (hgf : ∀ᶠ y in 𝓝 x, g (f y) = y) :
    g'.comp f' = ContinuousLinearMap.id ℝ X := by
  have h1 : HasFDerivAt (g ∘ f) (g'.comp f') x := hg.comp x hf
  have h2 : HasFDerivAt (g ∘ f) (ContinuousLinearMap.id ℝ X) x :=
    (hasFDerivAt_id x).congr_of_eventuallyEq hgf
  exact h1.unique h2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.transition_injective_of_comp_eq_id, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Transition.lean:103-111, lib 73afa41051ce.
theorem transition_injective_of_comp_eq_id {X Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f' : X →L[ℝ] Z}
    {g' : Z →L[ℝ] X} (h : g'.comp f' = ContinuousLinearMap.id ℝ X) : Function.Injective f' := by
  intro u v huv
  have hu : g' (f' u) = u := by
    simpa using congrArg (fun L : X →L[ℝ] X => L u) h
  have hv : g' (f' v) = v := by
    simpa using congrArg (fun L : X →L[ℝ] X => L v) h
  rw [← hu, ← hv, huv]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.transition_zero_iff_α, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Transition.lean:116-127, lib 73afa41051ce.
omit [T2Space Y] in
/-- The two `α`-sheets agree near the arc. -/
theorem transition_zero_iff_α (hG : ArcNbhds ad Gα Gβ) {C C' : TubeChart q ρ d ad Gα Gβ}
    {y : Y} (hy : y ∈ C.O) (hy' : y ∈ C'.O) (hs : C.kind.side C.w (C.Φ (q y)).1)
    (hs' : C'.kind.side C'.w (C'.Φ (q y)).1) :
    (C.Φ (q y)).2.2 = 0 ↔ (C'.Φ (q y)).2.2 = 0 := by
  constructor
  · intro hc
    obtain ⟨z, hz, rfl⟩ := (C.sheet_α _ hy).2 ⟨hc, hs⟩
    exact ((C'.sheet_α _ hy').1 ⟨z, mem_U_of_mem hG (C.U_sub hz) hy', rfl⟩).1
  · intro hc
    obtain ⟨z, hz, rfl⟩ := (C'.sheet_α _ hy').2 ⟨hc, hs'⟩
    exact ((C.sheet_α _ hy).1 ⟨z, mem_U_of_mem hG (C'.U_sub hz) hy, rfl⟩).1

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.transition_zero_iff_β, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Transition.lean:130-141, lib 73afa41051ce.
omit [T2Space Y] in
/-- The two `β`-sheets agree near the arc. -/
theorem transition_zero_iff_β (hG : ArcNbhds ad Gα Gβ) {C C' : TubeChart q ρ d ad Gα Gβ}
    {y : Y} (hy : y ∈ C.O) (hy' : y ∈ C'.O) (hs : C.kind.side C.w (C.Φ (q y)).1)
    (hs' : C'.kind.side C'.w (C'.Φ (q y)).1) :
    (C.Φ (q y)).2.1 = 0 ↔ (C'.Φ (q y)).2.1 = 0 := by
  constructor
  · intro hb
    obtain ⟨z, hz, rfl⟩ := (C.sheet_β _ hy).2 ⟨hb, hs⟩
    exact ((C'.sheet_β _ hy').1 ⟨z, mem_V_of_mem hG (C.V_sub hz) hy', rfl⟩).1
  · intro hb
    obtain ⟨z, hz, rfl⟩ := (C'.sheet_β _ hy').2 ⟨hb, hs'⟩
    exact ((C.sheet_β _ hy).1 ⟨z, mem_V_of_mem hG (C'.V_sub hz) hy, rfl⟩).1

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.transition_sign_α, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Transition.lean:144-154, lib 73afa41051ce.
omit [T2Space Y] in
/-- On the `α`-sheet, the two `b`-coordinates have the same sign. -/
theorem transition_sign_α (hG : ArcNbhds ad Gα Gβ) {C C' : TubeChart q ρ d ad Gα Gβ}
    {y : Y} (hy : y ∈ C.O) (hy' : y ∈ C'.O) (hs : C.kind.side C.w (C.Φ (q y)).1)
    (hc : (C.Φ (q y)).2.2 = 0) :
    (0 < (C.Φ (q y)).2.1 ↔ 0 < (C'.Φ (q y)).2.1) ∧
      ((C.Φ (q y)).2.1 = 0 ↔ (C'.Φ (q y)).2.1 = 0) := by
  obtain ⟨z, hz, rfl⟩ := (C.sheet_α _ hy).2 ⟨hc, hs⟩
  have hz' := mem_U_of_mem hG (C.U_sub hz) hy'
  obtain ⟨h1, h2⟩ := C.side_α z hz
  obtain ⟨h1', h2'⟩ := C'.side_α z hz'
  exact ⟨h1.trans h1'.symm, h2.trans h2'.symm⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.transition_sign_β, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Transition.lean:157-167, lib 73afa41051ce.
omit [T2Space Y] in
/-- On the `β`-sheet, the two `c`-coordinates have the same sign. -/
theorem transition_sign_β (hG : ArcNbhds ad Gα Gβ) {C C' : TubeChart q ρ d ad Gα Gβ}
    {y : Y} (hy : y ∈ C.O) (hy' : y ∈ C'.O) (hs : C.kind.side C.w (C.Φ (q y)).1)
    (hb : (C.Φ (q y)).2.1 = 0) :
    (0 < (C.Φ (q y)).2.2 ↔ 0 < (C'.Φ (q y)).2.2) ∧
      ((C.Φ (q y)).2.2 = 0 ↔ (C'.Φ (q y)).2.2 = 0) := by
  obtain ⟨z, hz, rfl⟩ := (C.sheet_β _ hy).2 ⟨hb, hs⟩
  have hz' := mem_V_of_mem hG (C.V_sub hz) hy'
  obtain ⟨h1, h2⟩ := C.side_β z hz
  obtain ⟨h1', h2'⟩ := C'.side_β z hz'
  exact ⟨h1.trans h1'.symm, h2.trans h2'.symm⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.transition_exists_ball, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Transition.lean:169-188, lib 73afa41051ce.
/-- A ball around the arc point in the coordinates of `C` on which both charts are on their
sheet side. -/
theorem transition_exists_ball (hq : IsLocalHomeomorph q) [Nonempty Y]
    (hd : GoodImmersion q ρ d) (hG : ArcNbhds ad Gα Gβ) {C C' : TubeChart q ρ d ad Gα Gβ}
    {s : unitInterval} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (h : ad.γ s ∈ C.O) (h' : ad.γ s ∈ C'.O) :
    ∃ ε > 0, ∀ x ∈ Metric.ball (C.Φ (q (ad.γ s))) ε, x ∈ C.Φ.target ∧
      C.inv hq x ∈ C'.O ∧ C.kind.side C.w x.1 ∧
      C'.kind.side C'.w (C'.Φ (q (C.inv hq x))).1 := by
  have hx₀ := C.coord_mem_target h
  have hN := (eventually_side hq.continuous hd hG hs0 hs1 h).and
    (eventually_side hq.continuous hd hG hs0 hs1 h')
  have hc : Tendsto (C.inv hq) (𝓝 (C.Φ (q (ad.γ s)))) (𝓝 (ad.γ s)) := by
    have := C.continuousAt_inv hq hx₀
    rwa [ContinuousAt, C.inv_coord hq h] at this
  have hev := (C.Φ.open_target.eventually_mem hx₀).and (hc.eventually hN)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨ε, hε, fun x hx => ?_⟩
  obtain ⟨hxT, ⟨-, hside, -⟩, ⟨hO', hside', -⟩⟩ := hball x hx
  rw [C.coord_inv hq hxT] at hside
  exact ⟨hxT, hO', hside, hside'⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.transition_continuousOn, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Transition.lean:191-197, lib 73afa41051ce.
omit [T2Space Y] in
theorem transition_continuousOn (hq : IsLocalHomeomorph q) [Nonempty Y]
    {C C' : TubeChart q ρ d ad Gα Gβ} {B : Set (ℝ × ℝ × ℝ)}
    (hB : ∀ x ∈ B, x ∈ C.Φ.target ∧ C.inv hq x ∈ C'.O) :
    ContinuousOn (fun x => C'.Φ (q (C.inv hq x))) B := by
  intro x hx
  exact ((C'.continuousAt_coord hq.continuous (hB x hx).2).comp
    (C.continuousAt_inv hq (hB x hx).1)).continuousWithinAt

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.transition_core, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Transition.lean:199-280, lib 73afa41051ce.
/-- **Core of the comparison**: on a small ball around the arc point in the coordinates of
`C`, the coordinates `b'`, `c'` of `C'` have the signs of `b`, `c`. -/
theorem transition_core (hq : IsLocalHomeomorph q) [Nonempty Y] (hd : GoodImmersion q ρ d)
    (hG : ArcNbhds ad Gα Gβ) {C C' : TubeChart q ρ d ad Gα Gβ} {s : unitInterval}
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) (h : ad.γ s ∈ C.O) (h' : ad.γ s ∈ C'.O) :
    ∃ ε > 0, ∀ x ∈ Metric.ball (C.Φ (q (ad.γ s))) ε, x ∈ C.Φ.target ∧
      C.inv hq x ∈ C'.O ∧ C.kind.side C.w x.1 ∧
      C'.kind.side C'.w (C'.Φ (q (C.inv hq x))).1 ∧
      ((0 < (C'.Φ (q (C.inv hq x))).2.1 ↔ 0 < x.2.1) ∧
        ((C'.Φ (q (C.inv hq x))).2.1 = 0 ↔ x.2.1 = 0)) ∧
      ((0 < (C'.Φ (q (C.inv hq x))).2.2 ↔ 0 < x.2.2) ∧
        ((C'.Φ (q (C.inv hq x))).2.2 = 0 ↔ x.2.2 = 0)) := by
  obtain ⟨ε, hε, hB⟩ := transition_exists_ball hq hd hG hs0 hs1 h h'
  have hx₀ : (C.Φ (q (ad.γ s))).2 = 0 := coord_γ hG h
  have hcont := transition_continuousOn hq (B := Metric.ball (C.Φ (q (ad.γ s))) ε)
    (fun x hx => ⟨(hB x hx).1, (hB x hx).2.1⟩)
  -- zero sets
  have hzb : ∀ x ∈ Metric.ball (C.Φ (q (ad.γ s))) ε,
      (C'.Φ (q (C.inv hq x))).2.1 = 0 ↔ x.2.1 = 0 := by
    intro x hx
    obtain ⟨hxT, hO', hside, hside'⟩ := hB x hx
    have := transition_zero_iff_β hG (C.inv_mem hq hxT) hO' (by rwa [C.coord_inv hq hxT])
      hside'
    rw [C.coord_inv hq hxT] at this
    exact this.symm
  have hzc : ∀ x ∈ Metric.ball (C.Φ (q (ad.γ s))) ε,
      (C'.Φ (q (C.inv hq x))).2.2 = 0 ↔ x.2.2 = 0 := by
    intro x hx
    obtain ⟨hxT, hO', hside, hside'⟩ := hB x hx
    have := transition_zero_iff_α hG (C.inv_mem hq hxT) hO' (by rwa [C.coord_inv hq hxT])
      hside'
    rw [C.coord_inv hq hxT] at this
    exact this.symm
  -- test points on the `α`-sheet
  have htb : ∀ t, |t| < ε →
      (0 < (C'.Φ (q (C.inv hq (C.Φ (q (ad.γ s)) + (0, t, 0))))).2.1 ↔ 0 < t) ∧
      ((C'.Φ (q (C.inv hq (C.Φ (q (ad.γ s)) + (0, t, 0))))).2.1 = 0 ↔ t = 0) := by
    intro t ht
    obtain ⟨hxT, hO', hside, -⟩ := hB _ (transition_mem_ball_b ht)
    have := transition_sign_α hG (C.inv_mem hq hxT) hO' (by rwa [C.coord_inv hq hxT])
      (by rw [C.coord_inv hq hxT]; simp [hx₀])
    rw [C.coord_inv hq hxT] at this
    simp only [Prod.snd_add, hx₀, zero_add] at this
    exact ⟨this.1.symm, this.2.symm⟩
  -- test points on the `β`-sheet
  have htc : ∀ t, |t| < ε →
      (0 < (C'.Φ (q (C.inv hq (C.Φ (q (ad.γ s)) + (0, 0, t))))).2.2 ↔ 0 < t) ∧
      ((C'.Φ (q (C.inv hq (C.Φ (q (ad.γ s)) + (0, 0, t))))).2.2 = 0 ↔ t = 0) := by
    intro t ht
    obtain ⟨hxT, hO', hside, -⟩ := hB _ (transition_mem_ball_c ht)
    have := transition_sign_β hG (C.inv_mem hq hxT) hO' (by rwa [C.coord_inv hq hxT])
      (by rw [C.coord_inv hq hxT]; simp [hx₀])
    rw [C.coord_inv hq hxT] at this
    simp only [Prod.snd_add, hx₀, zero_add] at this
    exact ⟨this.1.symm, this.2.symm⟩
  have hε2 : |ε / 2| < ε := by rw [abs_of_pos (half_pos hε)]; exact half_lt_self hε
  have hε2' : |-(ε / 2)| < ε := by rwa [abs_neg]
  have hneg : -(ε / 2) < 0 := neg_lt_zero.2 (half_pos hε)
  refine ⟨ε, hε, fun x hx => ⟨(hB x hx).1, (hB x hx).2.1, (hB x hx).2.2.1, (hB x hx).2.2.2,
    ⟨?_, hzb x hx⟩, ⟨?_, hzc x hx⟩⟩⟩
  · refine transition_sign_iff_on_ball (ℓ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) hcont.snd.fst hzb
      (transition_mem_ball_b hε2) ?_ ((htb _ hε2).1.2 (half_pos hε))
      (transition_mem_ball_b hε2') ?_ ?_ hx
    · show 0 < (C.Φ (q (ad.γ s)) + (0, ε / 2, 0)).2.1
      simp [hx₀, hε]
    · show (C.Φ (q (ad.γ s)) + (0, -(ε / 2), 0)).2.1 < 0
      simp [hx₀, hε]
    · have h1 := htb _ hε2'
      exact lt_of_le_of_ne (not_lt.1 fun h0 => (lt_asymm (h1.1.1 h0) hneg))
        (fun h0 => hneg.ne (h1.2.1 h0))
  · refine transition_sign_iff_on_ball (ℓ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) hcont.snd.snd hzc
      (transition_mem_ball_c hε2) ?_ ((htc _ hε2).1.2 (half_pos hε))
      (transition_mem_ball_c hε2') ?_ ?_ hx
    · show 0 < (C.Φ (q (ad.γ s)) + (0, 0, ε / 2)).2.2
      simp [hx₀, hε]
    · show (C.Φ (q (ad.γ s)) + (0, 0, -(ε / 2))).2.2 < 0
      simp [hx₀, hε]
    · have h1 := htc _ hε2'
      exact lt_of_le_of_ne (not_lt.1 fun h0 => (lt_asymm (h1.1.1 h0) hneg))
        (fun h0 => hneg.ne (h1.2.1 h0))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.transition_injective, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Transition.lean:283-319, lib 73afa41051ce.
omit [T2Space Y] in
/-- The transition map between two charts is differentiable at a common point, with an
injective derivative. -/
theorem transition_injective {C C' : TubeChart q ρ d ad Gα Gβ} {y₀ : E}
    (h : y₀ ∈ C.Φ.source) (h' : y₀ ∈ C'.Φ.source) :
    DifferentiableAt ℝ (fun x => C'.Φ (C.Φ.symm x)) (C.Φ y₀) ∧
      Function.Injective (fderiv ℝ (fun x => C'.Φ (C.Φ.symm x)) (C.Φ y₀)) := by
  have hx₀T : C.Φ y₀ ∈ C.Φ.target := C.Φ.map_source h
  have hsymm : C.Φ.symm (C.Φ y₀) = y₀ := C.Φ.left_inv h
  have hdsymm : DifferentiableAt ℝ C.Φ.symm (C.Φ y₀) :=
    (C.smooth_symm.contDiffAt (C.Φ.open_target.mem_nhds hx₀T)).differentiableAt (by simp)
  have hdΦ' : DifferentiableAt ℝ C'.Φ (C.Φ.symm (C.Φ y₀)) := by
    rw [hsymm]
    exact (C'.smooth.contDiffAt (C'.Φ.open_source.mem_nhds h')).differentiableAt (by simp)
  have hT : DifferentiableAt ℝ (fun x => C'.Φ (C.Φ.symm x)) (C.Φ y₀) := hdΦ'.comp _ hdsymm
  refine ⟨hT, ?_⟩
  have hx₀T' : C'.Φ y₀ ∈ C'.Φ.target := C'.Φ.map_source h'
  have hsymm' : C'.Φ.symm (C'.Φ y₀) = y₀ := C'.Φ.left_inv h'
  have hdsymm' : DifferentiableAt ℝ C'.Φ.symm (C'.Φ y₀) :=
    (C'.smooth_symm.contDiffAt (C'.Φ.open_target.mem_nhds hx₀T')).differentiableAt (by simp)
  have hdΦ : DifferentiableAt ℝ C.Φ (C'.Φ.symm (C'.Φ y₀)) := by
    rw [hsymm']
    exact (C.smooth.contDiffAt (C.Φ.open_source.mem_nhds h)).differentiableAt (by simp)
  have hS : DifferentiableAt ℝ (fun x => C.Φ (C'.Φ.symm x)) (C'.Φ y₀) := hdΦ.comp _ hdsymm'
  have hS' : HasFDerivAt (fun x => C.Φ (C'.Φ.symm x))
      (fderiv ℝ (fun x => C.Φ (C'.Φ.symm x)) (C'.Φ y₀))
      ((fun x => C'.Φ (C.Φ.symm x)) (C.Φ y₀)) := by
    simp only [hsymm]
    exact hS.hasFDerivAt
  have hST : ∀ᶠ x in 𝓝 (C.Φ y₀),
      (fun x => C.Φ (C'.Φ.symm x)) ((fun x => C'.Φ (C.Φ.symm x)) x) = x := by
    have h1 := C.Φ.open_target.eventually_mem hx₀T
    have h2 : ∀ᶠ x in 𝓝 (C.Φ y₀), C.Φ.symm x ∈ C'.Φ.source :=
      (C.Φ.continuousAt_symm hx₀T).preimage_mem_nhds
        (by rw [hsymm]; exact C'.Φ.open_source.mem_nhds h')
    filter_upwards [h1, h2] with x hx1 hx2
    simp only [C'.Φ.left_inv hx2, C.Φ.right_inv hx1]
  exact transition_injective_of_comp_eq_id (transition_comp_eq_id hT.hasFDerivAt hS' hST)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.transition_mono_axis, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Transition.lean:322-344, lib 73afa41051ce.
omit [T2Space Y] in
/-- The transition is increasing along the arc: a point of the positive `a`-axis of `C` near
the arc point is a later point of the arc. -/
theorem transition_mono_axis (hq : IsLocalHomeomorph q) [Nonempty Y] (hG : ArcNbhds ad Gα Gβ)
    {C C' : TubeChart q ρ d ad Gα Gβ} {s : unitInterval} (h : ad.γ s ∈ C.O)
    (h' : ad.γ s ∈ C'.O) {u : ℝ} (hu : 0 < u)
    (hxT : C.Φ (q (ad.γ s)) + (u, 0, 0) ∈ C.Φ.target)
    (hO' : C.inv hq (C.Φ (q (ad.γ s)) + (u, 0, 0)) ∈ C'.O)
    (hside : C.kind.side C.w (C.Φ (q (ad.γ s)) + (u, 0, 0)).1) :
    (C'.Φ (q (ad.γ s))).1 < (C'.Φ (q (C.inv hq (C.Φ (q (ad.γ s)) + (u, 0, 0))))).1 := by
  have hx₀ : (C.Φ (q (ad.γ s))).2 = 0 := coord_γ hG h
  have hy := C.inv_mem hq hxT
  have hco := C.coord_inv hq hxT
  obtain ⟨t, ht⟩ := exists_γ_of_axis hG hy (by rw [hco]; simp [hx₀]) (by rw [hco]; simp [hx₀])
    (by rw [hco]; exact hside)
  have hat : (C.Φ (q (ad.γ t))).1 = (C.Φ (q (ad.γ s))).1 + u := by
    rw [← ht, hco]; simp
  have hst : s < t := by
    rcases lt_trichotomy s t with hlt | heq | hgt
    · exact hlt
    · subst heq; linarith
    · have := C.mono t s (ht ▸ hy) h hgt; linarith
  rw [ht]
  exact C'.mono s t h' (ht ▸ hO') hst

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.eventually_sign, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Transition.lean:346-363, lib 73afa41051ce.
/-- **Sign consistency** of two tube charts near an interior point of the arc. -/
theorem eventually_sign (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d)
    (hG : ArcNbhds ad Gα Gβ) {C C' : TubeChart q ρ d ad Gα Gβ} {s : unitInterval}
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) (h : ad.γ s ∈ C.O) (h' : ad.γ s ∈ C'.O) :
    ∀ᶠ y in 𝓝 (ad.γ s),
      (0 < (C.Φ (q y)).2.1 ↔ 0 < (C'.Φ (q y)).2.1) ∧
      ((C.Φ (q y)).2.1 = 0 ↔ (C'.Φ (q y)).2.1 = 0) ∧
      (0 < (C.Φ (q y)).2.2 ↔ 0 < (C'.Φ (q y)).2.2) ∧
      ((C.Φ (q y)).2.2 = 0 ↔ (C'.Φ (q y)).2.2 = 0) := by
  have : Nonempty Y := ⟨ad.γ s⟩
  obtain ⟨ε, hε, hB⟩ := transition_core hq hd hG hs0 hs1 h h'
  have hO : ∀ᶠ y in 𝓝 (ad.γ s), y ∈ C.O := C.isOpen_O.eventually_mem h
  have hball : ∀ᶠ y in 𝓝 (ad.γ s), C.Φ (q y) ∈ Metric.ball (C.Φ (q (ad.γ s))) ε :=
    (C.continuousAt_coord hq.continuous h).preimage_mem_nhds (Metric.ball_mem_nhds _ hε)
  filter_upwards [hO, hball] with y hy hyb
  obtain ⟨-, -, -, -, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩⟩ := hB _ hyb
  rw [C.inv_coord hq hy] at hb1 hb2 hc1 hc2
  exact ⟨hb1.symm, hb2.symm, hc1.symm, hc2.symm⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.transition_flagAdapted, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Transition.lean:365-399, lib 73afa41051ce.
/-- **Adapted transitions**: the transition between two tube charts has an adapted
derivative at an interior point of the arc. -/
theorem transition_flagAdapted (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d)
    (hG : ArcNbhds ad Gα Gβ) {C C' : TubeChart q ρ d ad Gα Gβ} {s : unitInterval}
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) (h : ad.γ s ∈ C.O) (h' : ad.γ s ∈ C'.O) :
    ∃ M, HasFDerivAt (fun x => C'.Φ (C.Φ.symm x)) M (C.Φ (q (ad.γ s))) ∧ FlagAdapted M := by
  have : Nonempty Y := ⟨ad.γ s⟩
  have hsrc : q (ad.γ s) ∈ C.Φ.source := C.source_eq ▸ mem_image_of_mem q h
  have hsrc' : q (ad.γ s) ∈ C'.Φ.source := C'.source_eq ▸ mem_image_of_mem q h'
  obtain ⟨hT, hinj⟩ := transition_injective hsrc hsrc'
  refine ⟨_, hT.hasFDerivAt, ?_⟩
  obtain ⟨ε, hε, hB⟩ := transition_core hq hd hG hs0 hs1 h h'
  have hTx : ∀ x ∈ C.Φ.target, C'.Φ (C.Φ.symm x) = C'.Φ (q (C.inv hq x)) :=
    fun x hx => by rw [C.q_inv hq hx]
  have hball : Metric.ball (C.Φ (q (ad.γ s))) ε ∈ 𝓝 (C.Φ (q (ad.γ s))) :=
    Metric.ball_mem_nhds _ hε
  refine flagAdapted_of_preserves hT.hasFDerivAt hinj (coord_γ hG h) ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hball] with x hx hc
    obtain ⟨hxT, -, -, -, -, ⟨-, hc2⟩⟩ := hB x hx
    rw [hTx x hxT]; exact hc2.2 hc
  · filter_upwards [hball] with x hx hb
    obtain ⟨hxT, -, -, -, ⟨-, hb2⟩, -⟩ := hB x hx
    rw [hTx x hxT]; exact hb2.2 hb
  · filter_upwards [hball] with x hx hb
    obtain ⟨hxT, -, -, -, ⟨hb1, -⟩, -⟩ := hB x hx
    rw [hTx x hxT]; exact hb1.2 hb
  · filter_upwards [hball] with x hx hc
    obtain ⟨hxT, -, -, -, -, ⟨hc1, -⟩⟩ := hB x hx
    rw [hTx x hxT]; exact hc1.2 hc
  · filter_upwards [Ioo_mem_nhdsGT hε] with u hu
    have hp := transition_mem_ball_a (x₀ := C.Φ (q (ad.γ s)))
      (by rw [abs_of_pos hu.1]; exact hu.2)
    obtain ⟨hxT, hO', hside, -⟩ := hB _ hp
    rw [hTx _ hxT, hTx _ (C.coord_mem_target h), C.inv_coord hq h]
    exact transition_mono_axis hq hG h h' hu.1 hxT hO' hside

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.TubeChart.self_transition, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Transition.lean:401-407, lib 73afa41051ce.
/-- The transition of a chart to itself has the identity derivative. -/
theorem self_transition (C : TubeChart q ρ d ad Gα Gβ) {x : ℝ × ℝ × ℝ}
    (hx : x ∈ C.Φ.target) :
    HasFDerivAt (fun x => C.Φ (C.Φ.symm x)) (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) x := by
  refine (hasFDerivAt_id x).congr_of_eventuallyEq ?_
  filter_upwards [C.Φ.open_target.eventually_mem hx] with y hy
  exact C.Φ.right_inv hy

end TubeChart
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end
end

end
