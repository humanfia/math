/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/IntersectionObservations.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o059, branch x0501, commit c62f226.
Source: Submission/Obl/br3_positive_aspect_rate_improvement/IntersectionObservations.lean. Written in this workspace by x0501; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.RectangleGrids
import Submission.Lib.BR3PacketFinite.CoarseLabels

/-!
Actual intersection observations for two same-time equal-shape apertures.
A transverse angle lower bound `σ` gives tangent width `A/σ` and normal
width `A`. The pair of original labels determines the new observation up
to an absolute number of spatial floor cells.
-/

namespace Submission.Obl.br3_selected_profile_affine_block_laws.IntersectionObservations

open Finset MeasureTheory
open Submission.Lib.BR3Transport

abbrev RawLabel (m : ℕ) (J : Type*) := Fin m × J × (ℤ × ℤ) × (ℤ × ℤ)

variable {Ω J : Type*} [Fintype Ω] {m : ℕ}

noncomputable def raw (A σ P : ℝ) (θ : Fin m → ℂ) (left : Ω → Fin m)
    (right : Ω → J) (V X : Ω → ℂ) (ω : Ω) : RawLabel m J :=
  let Q := θ (left ω)
  (left ω, right ω, RectangleGrids.index (A / σ) A Q (V ω),
    RectangleGrids.index ((A / σ) * P) (A * P) Q (X ω))

noncomputable def range (A σ P : ℝ) (θ : Fin m → ℂ) (left : Ω → Fin m)
    (right : Ω → J) (V X : Ω → ℂ) : Finset (RawLabel m J) := by
  classical
  exact univ.image (raw A σ P θ left right V X)

abbrev Label (A σ P : ℝ) (θ : Fin m → ℂ) (left : Ω → Fin m)
    (right : Ω → J) (V X : Ω → ℂ) := ↥(range A σ P θ left right V X)

noncomputable def obs (A σ P : ℝ) (θ : Fin m → ℂ) (left : Ω → Fin m)
    (right : Ω → J) (V X : Ω → ℂ) (ω : Ω) : Label A σ P θ left right V X := by
  classical
  exact ⟨raw A σ P θ left right V X ω, mem_image_of_mem _ (mem_univ _)⟩

/-- Exact compatibility of the newly recorded intersection cells. -/
theorem obs_geometry {A σ P : ℝ} (hA : 0 < A) (hσ : 0 < σ) (hP : 0 < P)
    (θ : Fin m → ℂ) (hθ : ∀ j, ‖θ j‖ = 1) (left : Ω → Fin m)
    (right : Ω → J) (V X : Ω → ℂ) (ω : Ω) :
    let q := (obs A σ P θ left right V X ω).val
    let Q := θ q.1
    q.1 = left ω ∧ q.2.1 = right ω ∧ ‖Q‖ = 1 ∧
      InRectangle (V ω) (RectangleGrids.origin (A / σ) A Q q.2.2.1) Q (A / σ) A ∧
      InRectangle (X ω) (RectangleGrids.origin ((A / σ) * P) (A * P) Q q.2.2.2) Q
        ((A / σ) * P) (A * P) := by
  dsimp only
  have hQ : ‖θ (left ω)‖ = 1 := hθ _
  have hQ0 : θ (left ω) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hQ
    exact zero_ne_one hQ
  exact ⟨rfl, rfl, hQ,
    RectangleGrids.rectangle_index (A / σ) A _ _ (div_pos hA hσ) hA hQ0,
    RectangleGrids.rectangle_index ((A / σ) * P) (A * P) _ _
      (mul_pos (div_pos hA hσ) hP) (mul_pos hA hP) hQ0⟩

omit [Fintype Ω] in
/-- The accepted transverse-intersection geometry with one fixed
enlargement in both coordinates. -/
theorem intersection_rectangle {B A σ : ℝ} {R S v v₀ Z Z' : ℂ}
    (hA : 0 ≤ A) (hσ : 0 < σ) (hR : ‖R‖ = 1) (hS : ‖S‖ = 1)
    (hangle : σ ≤ |(S / R).im|)
    (hv : InRectangle v Z R B A) (hv₀ : InRectangle v₀ Z R B A)
    (hv' : InRectangle v Z' S B A) (hv₀' : InRectangle v₀ Z' S B A) :
    InRectangle v v₀ R (4 * (A / σ)) (4 * A) := by
  have hc := rectangle_intersection_cover hR hS (hσ.trans_le hangle) hv hv₀ hv' hv₀'
  refine ⟨hc.1.trans ?_, hc.2.trans (by linarith)⟩
  calc
    4 * A / |(S / R).im| ≤ 4 * A / σ :=
      div_le_div_of_nonneg_left (by positivity) hσ hangle
    _ = 4 * (A / σ) := by ring

noncomputable def menu (A σ P : ℝ) (θ : Fin m → ℂ) (l : Fin m) (j : J)
    (V₀ X₀ : ℂ) : Finset (RawLabel m J) := by
  classical
  exact ((RectangleGrids.menu 4 (A / σ) A (θ l) V₀) ×ˢ
    (RectangleGrids.menu 4 ((A / σ) * P) (A * P) (θ l) X₀)).image
      (fun vx => (l, j, vx.1, vx.2))

theorem menu_card (A σ P : ℝ) (θ : Fin m → ℂ) (l : Fin m) (j : J) (V₀ X₀ : ℂ) :
    (menu A σ P θ l j V₀ X₀).card ≤ 11 ^ 4 := by
  classical
  exact card_image_le.trans (by simp only [card_product, RectangleGrids.menu_card]; norm_num)

section Representatives

noncomputable def representative (p : Ω → ℝ) (left : Ω → Fin m) (right : Ω → J)
    (ω₀ : Ω) (l : Fin m) (j : J) : Ω := by
  classical
  exact if h : ∃ ω, left ω = l ∧ right ω = j ∧ 0 < p ω then Classical.choose h else ω₀

theorem representative_spec (p : Ω → ℝ) (left : Ω → Fin m) (right : Ω → J)
    (ω₀ : Ω) (ω : Ω) (hω : 0 < p ω) :
    let v := representative p left right ω₀ (left ω) (right ω)
    left v = left ω ∧ right v = right ω ∧ 0 < p v := by
  have h : ∃ v, left v = left ω ∧ right v = right ω ∧ 0 < p v := ⟨ω, rfl, rfl, hω⟩
  simp only [representative, dite_eq_left h]
  exact Classical.choose_spec h

/-- The intersection observation is decoded from its two input labels up
to the fixed spatial menu centered at an actual point of their support. -/
theorem raw_mem_menu {B A σ P : ℝ}
    (hA : 0 < A) (hσ : 0 < σ) (hP : 0 < P)
    (θ : Fin m → ℂ) (hθ : ∀ j, ‖θ j‖ = 1)
    (R Z W : J → ℂ) (hR : ∀ j, ‖R j‖ = 1) (z w : Fin m → ℂ)
    (left : Ω → Fin m) (right : Ω → J) (V X : Ω → ℂ)
    (p : Ω → ℝ) (ω₀ : Ω)
    (hcompat : ∀ ω, 0 < p ω →
      InRectangle (V ω) (z (left ω)) (θ (left ω)) B A ∧
      InRectangle (X ω) (w (left ω)) (θ (left ω)) (B * P) (A * P) ∧
      InRectangle (V ω) (Z (right ω)) (R (right ω)) B A ∧
      InRectangle (X ω) (W (right ω)) (R (right ω)) (B * P) (A * P))
    (hangle : ∀ ω, 0 < p ω → σ ≤ |(R (right ω) / θ (left ω)).im|)
    (ω : Ω) (hω : 0 < p ω) :
    raw A σ P θ left right V X ω ∈
      menu A σ P θ (left ω) (right ω)
        (V (representative p left right ω₀ (left ω) (right ω)))
        (X (representative p left right ω₀ (left ω) (right ω))) := by
  classical
  let v := representative p left right ω₀ (left ω) (right ω)
  obtain ⟨hl, hr, hpv⟩ := representative_spec p left right ω₀ ω hω
  have hv := hcompat v hpv
  rw [hl, hr] at hv
  have hcur := hcompat ω hω
  have hvel := intersection_rectangle hA.le hσ (hθ _) (hR _) (hangle ω hω)
    hcur.1 hv.1 hcur.2.2.1 hv.2.2.1
  have hpos := intersection_rectangle (mul_pos hA hP).le hσ (hθ _) (hR _) (hangle ω hω)
    hcur.2.1 hv.2.1 hcur.2.2.2 hv.2.2.2
  have hvel' := RectangleGrids.index_mem_menu 4 (div_pos hA hσ) hA hvel
  have hpos' : RectangleGrids.index ((A / σ) * P) (A * P) (θ (left ω)) (X ω) ∈
      RectangleGrids.menu 4 ((A / σ) * P) (A * P) (θ (left ω)) (X v) := by
    apply RectangleGrids.index_mem_menu 4 (mul_pos (div_pos hA hσ) hP) (mul_pos hA hP)
    convert hpos using 1 <;> ring
  refine mem_image.mpr ⟨
    (RectangleGrids.index (A / σ) A (θ (left ω)) (V ω),
      RectangleGrids.index ((A / σ) * P) (A * P) (θ (left ω)) (X ω)),
    mem_product.mpr ⟨hvel', hpos'⟩, ?_⟩
  rfl

end Representatives

section Entropy

open Submission.Lib.BR3PacketFinite.Information

variable [Fintype J] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace J] [MeasurableSingletonClass J]

/-- The pair determines the actual intersection label with absolute
conditional entropy cost, including every zero-probability convention. -/
theorem conditional_entropy_le {B A σ P : ℝ}
    (hA : 0 < A) (hσ : 0 < σ) (hP : 0 < P)
    (θ : Fin m → ℂ) (hθ : ∀ j, ‖θ j‖ = 1)
    (R Z W : J → ℂ) (hR : ∀ j, ‖R j‖ = 1) (z w : Fin m → ℂ)
    (left : Ω → Fin m) (right : Ω → J) (V X : Ω → ℂ)
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (hcompat : ∀ ω, 0 < p ω →
      InRectangle (V ω) (z (left ω)) (θ (left ω)) B A ∧
      InRectangle (X ω) (w (left ω)) (θ (left ω)) (B * P) (A * P) ∧
      InRectangle (V ω) (Z (right ω)) (R (right ω)) B A ∧
      InRectangle (X ω) (W (right ω)) (R (right ω)) (B * P) (A * P))
    (hangle : ∀ ω, 0 < p ω → σ ≤ |(R (right ω) / θ (left ω)).im|) :
    conditional (tableMeasure p) (obs A σ P θ left right V X)
      (fun ω => (left ω, right ω)) ≤ Real.log (11 ^ 4 : ℕ) := by
  classical
  have := tableMeasure_probability p hp hp1
  obtain ⟨ω₀, _, _⟩ := (sum_pos_iff_of_nonneg (fun ω _ => hp ω)).mp
    (show 0 < ∑ ω, p ω by rw [hp1]; norm_num)
  have : Nonempty (Label A σ P θ left right V X) := ⟨obs A σ P θ left right V X ω₀⟩
  let list (q : Fin m × J) : Finset (Label A σ P θ left right V X) :=
    (menu A σ P θ q.1 q.2
      (V (representative p left right ω₀ q.1 q.2))
      (X (representative p left right ω₀ q.1 q.2))).subtype
        (fun raw => raw ∈ range A σ P θ left right V X)
  have hcard (q : Fin m × J) : (list q).card ≤ 11 ^ 4 := by
    change ((menu A σ P θ q.1 q.2 _ _).subtype _).card ≤ _
    rw [card_subtype]
    exact (card_filter_le _ _).trans (menu_card A σ P θ q.1 q.2 _ _)
  apply conditional_le_log_of_ae_lists (tableMeasure p)
    (obs A σ P θ left right V X) (fun ω => (left ω, right ω)) list (by norm_num) ?_ hcard
  rw [ae_iff, tableMeasure_apply p hp]
  apply ENNReal.ofReal_eq_zero.mpr
  apply le_of_eq
  apply sum_eq_zero
  intro ω _
  split_ifs with hbad
  · by_contra hn
    have hpos : 0 < p ω := lt_of_le_of_ne (hp ω) (Ne.symm hn)
    have hm := raw_mem_menu hA hσ hP θ hθ R Z W hR z w left right V X p ω₀
      hcompat hangle ω hpos
    have hgood : obs A σ P θ left right V X ω ∈ list (left ω, right ω) :=
      mem_subtype.mpr hm
    exact hbad hgood
  · rfl

end Entropy

end Submission.Obl.br3_selected_profile_affine_block_laws.IntersectionObservations
