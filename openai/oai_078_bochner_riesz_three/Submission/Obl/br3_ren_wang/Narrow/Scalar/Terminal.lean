-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Scalar/Terminal.lean; prior attribution follows.
-- Fine S1 cost weakened to its raw central branch by o005/x0093, 2026-10-21.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Scalar/Terminal.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.Narrow.Scalar.Reductions

/-!
# Terminal components: a shape on the rescaled last component is a shape on the whole profile

Own code of session x0827 (o209). o005/x0114's menu holds on a terminal component `[a₀, 1]`,
`a₀ = 1 - L`. There the point profile touches its baseline, `h a₀ = d a₀`, and is rescaled to
`H t = (h (a₀ + L t) - h a₀) / L`; the pencil is rescaled to `G t = g (L t) / L`. A shape
(`S1Gain` or `S2Gain`) of `(H, G)` with gain `e'` gives the same shape of `(h, g)` with gain
`L e'`. The baseline prefix `[0, a₀]` costs at least `t a₀` (`windowCost_lower_with_starting_excess`,
o005/x0114, ported). The prefix merges into the following soft window, because the central
window cost splits additively at `a₀`. All other costs are homogeneous under rescaling.
-/

namespace Submission.Obl.br3_ren_wang.Narrow.Scalar

open Submission.Lib.BR3ChartChainCuts (cutCost cutCost_mono)

/-- `cutCost` is positively homogeneous in its length, entropies and tail. -/
theorem cutCost_smul {p γ l A B t L : ℝ} (hL : 0 < L) :
    cutCost p γ (L * l) (L * A) (L * B) (L * t) = L * cutCost p γ l A B t := by
  unfold cutCost
  split_ifs with hp
  · rw [mul_add, mul_max_of_nonneg _ _ hL.le]
    congr 1
    congr 1
    ring
  · rw [mul_add, mul_max_of_nonneg _ _ hL.le, mul_max_of_nonneg _ _ hL.le,
      mul_max_of_nonneg _ _ hL.le]
    congr 1
    congr 1
    · ring
    · congr 1
      · ring
      · congr 1 <;> ring

/-- The central window cost splits additively at an interior point. -/
theorem windowCost_split (h : ℝ → ℝ) (k : ℝ) {a₀ A x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hyA : y ≤ A) (ha₀ : 0 ≤ a₀) (ha₀A : a₀ ≤ A) :
    ∃ x₁ y₁ x₂ y₂ : ℝ, 0 ≤ x₁ ∧ x₁ ≤ y₁ ∧ y₁ ≤ a₀ ∧ a₀ ≤ x₂ ∧ x₂ ≤ y₂ ∧ y₂ ≤ A ∧
      windowCost h k 0 A x y = windowCost h k 0 a₀ x₁ y₁ + windowCost h k a₀ A x₂ y₂ := by
  by_cases h1 : y ≤ a₀
  · refine ⟨x, y, a₀, a₀, hx, hxy, h1, le_rfl, le_rfl, ha₀A, ?_⟩
    unfold windowCost; ring
  by_cases h2 : a₀ ≤ x
  · refine ⟨a₀, a₀, x, y, ha₀, le_rfl, le_rfl, h2, hxy, hyA, ?_⟩
    unfold windowCost; ring
  · push Not at h1 h2
    refine ⟨x, a₀, a₀, y, hx, h2.le, le_rfl, le_rfl, h1.le, hyA, ?_⟩
    unfold windowCost; ring

/-- Rescaling of the central window cost. -/
theorem windowCost_rescale (h : ℝ → ℝ) (k : ℝ) {a₀ L : ℝ} (hL : 0 < L) (x₀ x₁ x y : ℝ) :
    windowCost h k (a₀ + L * x₀) (a₀ + L * x₁) (a₀ + L * x) (a₀ + L * y) =
      L * windowCost (fun t => (h (a₀ + L * t) - h a₀) / L) k x₀ x₁ x y := by
  unfold windowCost
  field_simp
  ring

/-- Rescaling of an increment of `h`. -/
theorem incr_rescale (h : ℝ → ℝ) {a₀ L : ℝ} (hL : 0 < L) (x y : ℝ) :
    h (a₀ + L * y) - h (a₀ + L * x) =
      L * ((fun t => (h (a₀ + L * t) - h a₀) / L) y - (fun t => (h (a₀ + L * t) - h a₀) / L) x) := by
  simp only
  field_simp
  ring

/-- Data of a terminal component: `0 < L ≤ 1`, `a₀ = 1 - L`, a point contact at `a₀`, and the
point profile above its baseline on `[0, 1]`. The soft coefficient `k = s/2 - γ` satisfies the two
nonnegativity conditions of the expansion. -/
structure TerminalData (h : ℝ → ℝ) (s d γ L : ℝ) : Prop where
  hL : 0 < L
  hL1 : L ≤ 1
  h_zero : h 0 = 0
  contact : h (1 - L) = d * (1 - L)
  base : ∀ t ∈ Set.Icc (0 : ℝ) 1, d * t ≤ h t
  hA : 0 ≤ d / 2 - (s / 2 - γ)
  hB : 0 ≤ 1 - d / 2 - (s / 2 - γ)

/-- The baseline prefix costs at least its baseline rate. -/
theorem prefix_lower {h : ℝ → ℝ} {s d γ L : ℝ} (T : TerminalData h s d γ L)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 - L) :
    ((d + s) / 2 - γ) * (1 - L) ≤ windowCost h (s / 2 - γ) 0 (1 - L) x y := by
  have h1 := Menu.ProfileFunctional.windowCost_lower_with_starting_excess (h := h) (d := d)
    (k := s / 2 - γ) (a := 0) (b := 1 - L) (p := x) (q := y) T.hA T.hB le_rfl
    (by linarith [T.hL]) hx hxy hy T.base
  rw [menu_windowCost, T.h_zero] at h1
  have e1 : ((d + s) / 2 - γ) * (1 - L) = (d / 2 + (s / 2 - γ)) * (1 - L - 0) - (0 - d * 0) := by
    ring
  linarith

/-- Rescaling of the full inherited floor. -/
theorem innerFull_rescale (h : ℝ → ℝ) {a₀ L : ℝ} (hL : 0 < L) (α γ a' c' u' p' q' : ℝ) :
    innerFull h α γ (a₀ + L * a') (L * c') (L * u') (L * p') (L * q') =
      L * innerFull (fun t => (h (a₀ + L * t) - h a₀) / L) α γ a' c' u' p' q' := by
  unfold innerFull
  have e1 : a₀ + L * a' + L * u' = a₀ + L * (a' + u') := by ring
  have e2 : a₀ + L * a' + L * p' = a₀ + L * (a' + p') := by ring
  have e3 : a₀ + L * a' + L * q' = a₀ + L * (a' + q') := by ring
  rw [e1, e2, e3]
  have hA : h (a₀ + L * (a' + p')) - h (a₀ + L * (a' + u')) =
      L * ((h (a₀ + L * (a' + p')) - h a₀) / L - (h (a₀ + L * (a' + u')) - h a₀) / L) := by
    field_simp; ring
  have hB : h (a₀ + L * (a' + q')) - h (a₀ + L * (a' + u')) =
      L * ((h (a₀ + L * (a' + q')) - h a₀) / L - (h (a₀ + L * (a' + u')) - h a₀) / L) := by
    field_simp; ring
  have hl : L * q' - L * p' = L * (q' - p') := by ring
  have ht : L * u' + L * c' - L * q' = L * (u' + c' - q') := by ring
  rw [hA, hB, hl, ht, cutCost_smul hL]
  simp only
  field_simp
  ring

/-- Terminal S1: an S1 scheme of the rescaled component is an S1 scheme of the whole profile. -/
theorem terminal_s1 {h g : ℝ → ℝ} {s d γ L : ℝ} (T : TerminalData h s d γ L)
    (hS : S1Gain (fun t => (h (1 - L + L * t) - h (1 - L)) / L) (fun t => g (L * t) / L) s d γ) :
    S1Gain h g s d γ := by
  have hL := T.hL
  obtain ⟨a', c', α, β, e', ha', hc', hac', hα, hα1, hβ, hβ1, he', hcoarse', hfine', hcost'⟩ :=
    hS
  refine ⟨1 - L + L * a', L * c', α, β, L * e', by nlinarith [T.hL1], by positivity,
    by nlinarith, hα, hα1, hβ, hβ1, by positivity, ?_, ?_, ?_⟩
  · intro t ht0 ht1
    have h1 := hcoarse' (t / L) (by positivity) (by rw [div_le_iff₀ hL]; linarith)
    simp only at h1
    rw [mul_div_cancel₀ t hL.ne'] at h1
    have h2 : α * (t / L) * L = α * t := by field_simp
    have h3 := mul_le_mul_of_nonneg_right h1 hL.le
    rw [h2, div_mul_cancel₀ _ hL.ne'] at h3
    exact h3
  · intro t ht0 ht1
    have h1 := hfine' (t / L) (by positivity) (by
      rw [div_le_iff₀ hL]; nlinarith)
    simp only at h1
    have e1 : L * (c' + t / L) = L * c' + t := by field_simp
    rw [e1] at h1
    have h3 := mul_le_mul_of_nonneg_right h1 hL.le
    have h2 : β * (t / L) * L = β * t := by field_simp
    have h4 : (g (L * c' + t) / L - g (L * c') / L) * L = g (L * c' + t) - g (L * c') := by
      field_simp
    rw [h2, h4] at h3
    exact h3
  · intro oP oQ u v p q r z hcut
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hcut
    -- rescaled cut variables
    obtain ⟨u', rfl⟩ : ∃ u', u = L * u' := ⟨u / L, by field_simp⟩
    obtain ⟨v', rfl⟩ : ∃ v', v = L * v' := ⟨v / L, by field_simp⟩
    obtain ⟨p', rfl⟩ : ∃ p', p = L * p' := ⟨p / L, by field_simp⟩
    obtain ⟨q', rfl⟩ : ∃ q', q = L * q' := ⟨q / L, by field_simp⟩
    obtain ⟨r', rfl⟩ : ∃ r', r = L * r' := ⟨r / L, by field_simp⟩
    obtain ⟨z', rfl⟩ : ∃ z', z = L * z' := ⟨z / L, by field_simp⟩
    -- the head split
    obtain ⟨x₁, y₁, x₂, y₂, hx₁, hx₁y₁, hy₁, hx₂, hx₂y₂, hy₂, hsplit⟩ :=
      windowCost_split h (s / 2 - γ) (a₀ := 1 - L) (A := 1 - L + L * a') h1 h2 h3
        (by linarith [T.hL1]) (by nlinarith)
    obtain ⟨x₂', rfl⟩ : ∃ x', x₂ = 1 - L + L * x' := ⟨(x₂ - (1 - L)) / L, by field_simp; ring⟩
    obtain ⟨y₂', rfl⟩ : ∃ y', y₂ = 1 - L + L * y' := ⟨(y₂ - (1 - L)) / L, by field_simp; ring⟩
    have hpre := prefix_lower T hx₁ hx₁y₁ hy₁
    have hhead : windowCost h (s / 2 - γ) (1 - L) (1 - L + L * a') (1 - L + L * x₂')
        (1 - L + L * y₂') = L * windowCost (fun t => (h (1 - L + L * t) - h (1 - L)) / L)
          (s / 2 - γ) 0 a' x₂' y₂' := by
      have := windowCost_rescale h (s / 2 - γ) (a₀ := 1 - L) hL 0 a' x₂' y₂'
      simpa using this
    -- rescaled cut ranges
    have dv : ∀ x y : ℝ, L * x ≤ L * y → x ≤ y := fun x y hxy => (mul_le_mul_iff_right₀ hL).mp hxy
    have hcutr : CutsIn a' c' x₂' y₂' u' v' p' q' r' z' := by
      refine ⟨dv 0 x₂' (by linarith), dv _ _ (by linarith), dv _ _ (by linarith),
        dv 0 u' (by linarith), dv _ _ h5, dv _ _ (by linarith), dv _ _ h7, dv _ _ h8,
        dv _ _ (by linarith), dv _ _ h10, dv _ _ h11, dv _ _ (by linarith)⟩
    have hgain := hcost' x₂' y₂' u' v' p' q' r' z' hcutr
    have htube : tubeOuterCost β γ (L * v' - L * u')
        (innerFull h α γ (1 - L + L * a') (L * c') (L * u') (L * p') (L * q'))
        (innerFull h α γ (1 - L + L * a') (L * c') (L * v') (L * r') (L * z'))
        (1 - (1 - L + L * a') - L * c' - L * v') =
        L * tubeOuterCost β γ (v' - u')
          (innerFull (fun t => (h (1 - L + L * t) - h (1 - L)) / L) α γ a' c' u' p' q')
          (innerFull (fun t => (h (1 - L + L * t) - h (1 - L)) / L) α γ a' c' v' r' z')
          (1 - a' - c' - v') := by
      rw [innerFull_rescale h hL, innerFull_rescale h hL]
      have e1 : L * v' - L * u' = L * (v' - u') := by ring
      have e2 : 1 - (1 - L + L * a') - L * c' - L * v' = L * (1 - a' - c' - v') := by ring
      rw [e1, e2, tubeOuterCost_smul hL]
    unfold s1Cost at hgain ⊢
    rw [hsplit, hhead, htube]
    have hT0 : ((d + s) / 2 - γ) * (1 - L) + L * ((d + s) / 2 - γ + e') =
        (d + s) / 2 - γ + L * e' := by ring
    have hm := mul_le_mul_of_nonneg_left hgain hL.le
    rw [mul_add] at hm
    linarith

/-- Terminal S2: an S2 scheme of the rescaled component is an S2 scheme of the whole profile. -/
theorem terminal_s2 {h g : ℝ → ℝ} {s d γ L : ℝ} (T : TerminalData h s d γ L)
    (hS : S2Gain (fun t => (h (1 - L + L * t) - h (1 - L)) / L) (fun t => g (L * t) / L) s d γ) :
    S2Gain h g s d γ := by
  have hL := T.hL
  obtain ⟨a₁', a₂', α, e', ha₁', ha₁₂', ha₂', hα, hα1, he', hcert', hcost'⟩ := hS
  refine ⟨1 - L + L * a₁', 1 - L + L * a₂', α, L * e', by nlinarith [T.hL1], by nlinarith,
    by nlinarith, hα, hα1, by positivity, ?_, ?_⟩
  · intro t ht0 ht1
    have h1 := hcert' (t / L) (by positivity) (by rw [div_le_iff₀ hL]; nlinarith)
    simp only at h1
    rw [mul_div_cancel₀ t hL.ne'] at h1
    have h2 : α * (t / L) * L = α * t := by field_simp
    have h3 := mul_le_mul_of_nonneg_right h1 hL.le
    rw [h2, div_mul_cancel₀ _ hL.ne'] at h3
    exact h3
  · intro oP oQ p q u v hcut
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hcut
    have hp0 : 1 - L ≤ p := by nlinarith
    obtain ⟨p', rfl⟩ : ∃ x', p = 1 - L + L * x' := ⟨(p - (1 - L)) / L, by field_simp; ring⟩
    obtain ⟨q', rfl⟩ : ∃ x', q = 1 - L + L * x' := ⟨(q - (1 - L)) / L, by field_simp; ring⟩
    obtain ⟨u', rfl⟩ : ∃ x', u = 1 - L + L * x' := ⟨(u - (1 - L)) / L, by field_simp; ring⟩
    obtain ⟨v', rfl⟩ : ∃ x', v = 1 - L + L * x' := ⟨(v - (1 - L)) / L, by field_simp; ring⟩
    obtain ⟨x₁, y₁, x₂, y₂, hx₁, hx₁y₁, hy₁, hx₂, hx₂y₂, hy₂, hsplit⟩ :=
      windowCost_split h (s / 2 - γ) (a₀ := 1 - L) (A := 1 - L + L * a₁') h1 h2 h3
        (by linarith [T.hL1]) (by nlinarith)
    obtain ⟨x₂', rfl⟩ : ∃ x', x₂ = 1 - L + L * x' := ⟨(x₂ - (1 - L)) / L, by field_simp; ring⟩
    obtain ⟨y₂', rfl⟩ : ∃ y', y₂ = 1 - L + L * y' := ⟨(y₂ - (1 - L)) / L, by field_simp; ring⟩
    have hpre := prefix_lower T hx₁ hx₁y₁ hy₁
    have hhead : windowCost h (s / 2 - γ) (1 - L) (1 - L + L * a₁') (1 - L + L * x₂')
        (1 - L + L * y₂') = L * windowCost (fun t => (h (1 - L + L * t) - h (1 - L)) / L)
          (s / 2 - γ) 0 a₁' x₂' y₂' := by
      have := windowCost_rescale h (s / 2 - γ) (a₀ := 1 - L) hL 0 a₁' x₂' y₂'
      simpa using this
    have hlast : windowCost h (s / 2 - γ) (1 - L + L * a₂') 1 (1 - L + L * u')
        (1 - L + L * v') = L * windowCost (fun t => (h (1 - L + L * t) - h (1 - L)) / L)
          (s / 2 - γ) a₂' 1 u' v' := by
      have := windowCost_rescale h (s / 2 - γ) (a₀ := 1 - L) hL a₂' 1 u' v'
      have e1 : 1 - L + L * 1 = 1 := by ring
      rw [e1] at this
      exact this
    have hmid : cutCost α γ (1 - L + L * q' - (1 - L + L * p'))
        (h (1 - L + L * p') - h (1 - L + L * a₁')) (h (1 - L + L * q') - h (1 - L + L * a₁'))
        (1 - L + L * a₂' - (1 - L + L * q')) =
        L * cutCost α γ (q' - p')
          ((fun t => (h (1 - L + L * t) - h (1 - L)) / L) p' -
            (fun t => (h (1 - L + L * t) - h (1 - L)) / L) a₁')
          ((fun t => (h (1 - L + L * t) - h (1 - L)) / L) q' -
            (fun t => (h (1 - L + L * t) - h (1 - L)) / L) a₁')
          (a₂' - q') := by
      have hA := incr_rescale h (a₀ := 1 - L) hL a₁' p'
      have hB := incr_rescale h (a₀ := 1 - L) hL a₁' q'
      have e1 : 1 - L + L * q' - (1 - L + L * p') = L * (q' - p') := by ring
      have e2 : 1 - L + L * a₂' - (1 - L + L * q') = L * (a₂' - q') := by ring
      rw [hA, hB, e1, e2, cutCost_smul hL]
    have dv : ∀ x y : ℝ, L * x ≤ L * y → x ≤ y := fun x y hxy => (mul_le_mul_iff_right₀ hL).mp hxy
    have hcutr : Cuts2In a₁' a₂' x₂' y₂' p' q' u' v' :=
      ⟨dv 0 x₂' (by linarith), dv _ _ (by linarith), dv _ _ (by linarith),
        dv _ _ (by linarith), dv _ _ (by linarith), dv _ _ (by linarith),
        dv _ _ (by linarith), dv _ _ (by linarith), dv _ _ (by linarith)⟩
    have hgain := hcost' x₂' y₂' p' q' u' v' hcutr
    unfold s2Cost at hgain ⊢
    rw [hsplit, hhead, hmid, hlast]
    have hT0 : ((d + s) / 2 - γ) * (1 - L) + L * ((d + s) / 2 - γ + e') =
        (d + s) / 2 - γ + L * e' := by ring
    have hm := mul_le_mul_of_nonneg_left hgain hL.le
    rw [mul_add, mul_add] at hm
    linarith

end Submission.Obl.br3_ren_wang.Narrow.Scalar
