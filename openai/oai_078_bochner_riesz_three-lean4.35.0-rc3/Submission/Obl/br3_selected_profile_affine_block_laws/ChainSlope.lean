/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ChainSlope.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.DenseChains

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Set

noncomputable def shapeVariation (b a : ℝ → ℝ) (u v : ℝ) : ℝ :=
  |b v - b u| + |a v - a u| + |v - u|

/-- The inner finite-law argument asserts this for every fixed finite
chain. Its strict margin pays for actual changes of clock and shape. -/
def ChainAspectLowerBound (D : Set ℝ) (b a : ℝ → ℝ) (m C : ℝ) : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ q : Fin (k + 1) → ℝ, StrictMono q →
    (∀ j, q j ∈ D) → ∀ d : ℝ, 0 ≤ d →
    (∀ j : Fin k, d + C * shapeVariation b a (q j.castSucc) (q j.succ) <
      min (a (q j.castSucc) - b (q j.castSucc)) (a (q j.succ) - b (q j.succ))) →
    m * (q (Fin.last k) - q 0) ≤ a (q (Fin.last k)) - b (q (Fin.last k)) - d

lemma abs_increment_le_of_linear_errors {f : ℝ → ℝ} {f' x u v ε : ℝ}
    (hu : |f u - f x - f' * (u - x)| ≤ ε)
    (hv : |f v - f x - f' * (v - x)| ≤ ε) (huv : u ≤ v) :
    |f v - f u| ≤ |f'| * (v - u) + 2 * ε := by
  have hu' := abs_le.mp hu
  have hv' := abs_le.mp hv
  have hpos := mul_le_mul_of_nonneg_right (le_abs_self f') (sub_nonneg.mpr huv)
  have hneg := mul_le_mul_of_nonneg_right (neg_le_abs f') (sub_nonneg.mpr huv)
  rw [abs_le]
  constructor <;> nlinarith only [hu'.1, hu'.2, hv'.1, hv'.2, hpos, hneg]

lemma point_lower_of_linear_error {f : ℝ → ℝ} {f' x u ε h : ℝ}
    (herr : |f u - f x - f' * (u - x)| ≤ ε) (hu : |u - x| ≤ h) :
    f x - |f'| * h - ε ≤ f u := by
  have he := (abs_le.mp herr).1
  have hm : |f' * (u - x)| ≤ |f'| * h := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hu (abs_nonneg f')
  have hn := (neg_le_abs (f' * (u - x))).trans hm
  nlinarith only [he, hn]

lemma aspect_increment_le_of_linear_errors {b a : ℝ → ℝ} {b' a' x u v ε : ℝ}
    (hbu : |b u - b x - b' * (u - x)| ≤ ε)
    (hbv : |b v - b x - b' * (v - x)| ≤ ε)
    (hau : |a u - a x - a' * (u - x)| ≤ ε)
    (hav : |a v - a x - a' * (v - x)| ≤ ε) :
    (a v - b v) - (a u - b u) ≤ (a' - b') * (v - u) + 4 * ε := by
  have hbu' := abs_le.mp hbu
  have hbv' := abs_le.mp hbv
  have hau' := abs_le.mp hau
  have hav' := abs_le.mp hav
  nlinarith only [hbu'.1, hbu'.2, hbv'.1, hbv'.2, hau'.1, hau'.2, hav'.1, hav'.2]

/-- The outer tangent calculation on one finite chain. The reference
path need not be continuous or absolutely continuous away from x. -/
theorem chain_slope_bound_from_errors {D : Set ℝ} {b a : ℝ → ℝ} {m C x b' a' η h : ℝ}
    (hchain : ChainAspectLowerBound D b a m C) (hC : 0 ≤ C) (hη : 0 < η) (hh : 0 < h)
    (he : 0 < a x - b x) {k : ℕ} (hk : 0 < k)
    (q : Fin (k + 1) → ℝ) (hq : StrictMono q) (hqD : ∀ j, q j ∈ D)
    (hnear : ∀ j, |q j - x| ≤ h) (hspan : h ≤ q (Fin.last k) - q 0)
    (hmesh : ∀ j : Fin k, (|a'| + |b'| + 1) * (q j.succ - q j.castSucc) ≤ η * h)
    (hb : ∀ j, |b (q j) - b x - b' * (q j - x)| ≤ η * h)
    (ha : ∀ j, |a (q j) - a x - a' * (q j - x)| ≤ η * h)
    (hsmall : (3 * (|a'| + |b'| + 1) + (5 * C + 7) * η) * h ≤ (a x - b x) / 2) :
    m ≤ max (a' - b') 0 + (5 * C + 5) * η := by
  let M := |a'| + |b'| + 1
  let α := max (a' - b') 0
  let Δ := q (Fin.last k) - q 0
  let d := a (q (Fin.last k)) - b (q (Fin.last k)) - α * Δ - (5 * C + 5) * η * h
  have hM : 0 < M := by dsimp [M]; positivity
  have hα : 0 ≤ α := le_max_right _ _
  have hαM : α ≤ M := by
    apply max_le
    · dsimp [M]
      linarith only [le_abs_self a', neg_le_abs b']
    · exact hM.le
  have hΔ : 0 < Δ := hh.trans_le hspan
  have hΔup : Δ ≤ 2 * h := by
    have ht := abs_le.mp (hnear (Fin.last k))
    have hr := abs_le.mp (hnear 0)
    dsimp only [Δ]
    linarith only [ht.2, hr.1]
  have hαΔ : α * Δ ≤ 2 * M * h := by
    have h₁ := mul_le_mul_of_nonneg_right hΔup hα
    have h₂ := mul_le_mul_of_nonneg_right hαM hh.le
    nlinarith only [h₁, h₂]
  have heerr (j : Fin (k + 1)) :
      |(a (q j) - b (q j)) - (a x - b x) - (a' - b') * (q j - x)| ≤ 2 * (η * h) := by
    have hb' := abs_le.mp (hb j)
    have ha' := abs_le.mp (ha j)
    rw [abs_le]
    constructor <;> nlinarith only [hb'.1, hb'.2, ha'.1, ha'.2]
  have hE : |a' - b'| ≤ M := (abs_sub a' b').trans (by dsimp [M]; linarith)
  have helt : a x - b x - M * h - 2 * (η * h) ≤
      a (q (Fin.last k)) - b (q (Fin.last k)) := by
    have hp := point_lower_of_linear_error (f := fun u => a u - b u) (f' := a' - b')
      (heerr (Fin.last k)) (hnear (Fin.last k))
    have hm := mul_le_mul_of_nonneg_right hE hh.le
    linarith only [hp, hm]
  have hd : 0 ≤ d := by
    dsimp only [d, M] at *
    nlinarith only [helt, hαΔ, hsmall, he]
  have hnode (j : Fin (k + 1)) :
      a (q (Fin.last k)) - b (q (Fin.last k)) - α * Δ - 4 * (η * h) ≤ a (q j) - b (q j) := by
    have hjlast := hq.monotone (Fin.le_last j)
    have hfirstj := hq.monotone (Fin.zero_le j)
    have hgap : a' - b' ≤ α := le_max_left _ _
    have h₁ := mul_le_mul_of_nonneg_right hgap (sub_nonneg.mpr hjlast)
    have h₂ := mul_le_mul_of_nonneg_left (show q (Fin.last k) - q j ≤ Δ by
      dsimp [Δ]; linarith only [hfirstj]) hα
    have heinc := aspect_increment_le_of_linear_errors (hb j) (hb (Fin.last k)) (ha j) (ha (Fin.last k))
    nlinarith only [h₁, h₂, heinc]
  have hvar (j : Fin k) : shapeVariation b a (q j.castSucc) (q j.succ) ≤ 5 * (η * h) := by
    have hj : q j.castSucc ≤ q j.succ := (hq (show j.castSucc < j.succ from Fin.castSucc_lt_succ)).le
    have hbinc := abs_increment_le_of_linear_errors (hb j.castSucc) (hb j.succ) hj
    have hainc := abs_increment_le_of_linear_errors (ha j.castSucc) (ha j.succ) hj
    dsimp only [shapeVariation]
    rw [abs_of_nonneg (sub_nonneg.mpr hj)]
    nlinarith only [hbinc, hainc, hmesh j]
  have hmargin (j : Fin k) : d + C * shapeVariation b a (q j.castSucc) (q j.succ) <
      min (a (q j.castSucc) - b (q j.castSucc)) (a (q j.succ) - b (q j.succ)) := by
    have hc := mul_le_mul_of_nonneg_left (hvar j) hC
    have hp := mul_pos hη hh
    dsimp only [d]
    apply lt_min <;> nlinarith only [hc, hp, hnode j.castSucc, hnode j.succ]
  have hinner := hchain k hk q hq hqD d hd hmargin
  have hscale := mul_le_mul_of_nonneg_left hspan (show 0 ≤ (5 * C + 5) * η by positivity)
  have hmain : m * Δ ≤ (α + (5 * C + 5) * η) * Δ := by
    dsimp only [d, Δ] at hinner
    dsimp only [Δ] at *
    nlinarith only [hinner, hscale]
  exact (mul_le_mul_iff_left₀ hΔ).mp hmain

end Submission.Obl.br3_selected_profile_affine_block_laws
