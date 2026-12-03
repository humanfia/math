/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/FiniteBlockChainTest.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/FiniteBlockChainTest.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 1b85da7461792b52846f51f5ea9054f641124932.
Source: Submission/Obl/br3_transport_of_cap_bounds/FiniteBlockChainTest.lean.
Relocated into o080; all previous provenance comments retained.
-/

-- Adapted from the SAME LOT tree g-oai-078-329f89, obligation o134,
-- session x0484, branch x0484, commit 2f33578, file Submission/Obl/br3_selected_critical_information_profile/ChainTest.lean
-- (that session's original code from the supplied paper and Mathlib).
-- Only the owned module paths and namespace were renamed.

import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteBlockProjectionTest

/-!
# Projection tests with vanishing losses

Written by session x0484 for o134, from the supplied paper (Section 7) and
Mathlib.

`ChainTest ρ κ d s t` is one finite projection test at precision `ρ` whose
losses are all at most `ρ^(-κ)`: a finite pair law with its product bound, a
point law carried by positive points whose two coordinates have Frostman
dimension `d`, label slopes of Frostman dimension `s`, and per-label coverings
of the projections by at most `ρ^(-t-κ)` intervals of radius `ρ`.

`ChainTest.rate_ge`: if such tests exist at arbitrarily small precision with
arbitrarily small loss, then PROJ gives `min 1 (min d ((d+s)/2)) ≤ t`.

`cover_of_bins`: projections lying within `C ρ` of translated integer bins are
covered by `(2C+2)` intervals of radius `ρ` per bin.
-/

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile.FiniteBlocks

open Finset
open Submission.Lib.BR3RateModel

/-- One finite projection test at precision `ρ` with all losses at most
`ρ^(-κ)`, point dimension `d`, slope dimension `s` and projected-cell exponent
`t`. -/
structure ChainTest (ρ κ d s t : ℝ) where
  np : ℕ
  nl : ℕ
  π : Fin np → Fin nl → ℝ
  nonneg : ∀ P θ, 0 ≤ π P θ
  total : ∑ P, ∑ θ, π P θ = 1
  K : ℝ
  K_pos : 0 < K
  K_le : K ≤ ρ ^ (-κ)
  pair : ∀ P θ, π P θ ≤ K * pointMarginal π P * labelMarginal π θ
  ν : Fin np → ℝ
  ν_nonneg : ∀ P, 0 ≤ ν P
  ν_total : ∑ P, ν P = 1
  ν_supp : ∀ P, 0 < ν P → 0 < pointMarginal π P
  x : Fin np → ℝ
  y : Fin np → ℝ
  xy_le : ∀ P, |x P| ≤ 1 ∧ |y P| ≤ 1
  a : Fin nl → ℝ
  a_le : ∀ θ, |a θ| ≤ 1
  point_frostman : ∀ z₀ z₁ r : ℝ, ρ ≤ r → r ≤ 1 →
    ∑ P ∈ univ.filter (fun P => |x P - z₀| ≤ r ∧ |y P - z₁| ≤ r), ν P ≤ ρ ^ (-κ) * r ^ d
  label_frostman : ∀ t' r : ℝ, ρ ≤ r → r ≤ 1 →
    ∑ θ ∈ univ.filter (fun θ => |a θ - t'| ≤ r), labelMarginal π θ ≤ ρ ^ (-κ) * r ^ s
  M : ℕ
  M_le : (M : ℝ) ≤ ρ ^ (-t - κ)
  cover : ∀ θ, ∃ S : Finset ℝ, S.card ≤ M ∧
    ∀ P, 0 < ν P → 0 < π P θ → ∃ c ∈ S, |y P - a θ * x P - c| ≤ ρ

theorem rpow_neg_le_rpow_neg {ρ κ η : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (h : κ ≤ η) :
    ρ ^ (-κ) ≤ ρ ^ (-η) :=
  Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)

/-- A family of projection tests with vanishing losses forces the projected
cell exponent above PROJ's exponent. -/
theorem ChainTest.rate_ge (H : ProjectionHypothesis) {d s t : ℝ}
    (hd : 0 < d) (hd2 : d ≤ 2) (hs : 0 < s) (hs1 : s ≤ 1)
    (hfam : ∀ κ : ℝ, 0 < κ → ∀ ρ₁ : ℝ, 0 < ρ₁ →
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < ρ₁ ∧ Nonempty (ChainTest ρ κ d s t)) :
    min 1 (min d ((d + s) / 2)) ≤ t := by
  set q := min 1 (min d ((d + s) / 2)) with hq
  by_contra hcon
  push Not at hcon
  set α := (q - t) / 2 with hα
  have hαpos : 0 < α := by rw [hα]; linarith
  obtain ⟨η, ρ₁, hη, hρ₁, Hρ⟩ :=
    blockLaw_projection_test.{0, 0} H hd hd2 hs hs1 hαpos
  obtain ⟨ρ, hρ, hρlt, ⟨F⟩⟩ :=
    hfam (min η (α / 2)) (lt_min hη (by linarith)) (min ρ₁ 1) (lt_min hρ₁ one_pos)
  have hρρ₁ : ρ < ρ₁ := hρlt.trans_le (min_le_left _ _)
  have hρ1 : ρ < 1 := hρlt.trans_le (min_le_right _ _)
  have hκη : min η (α / 2) ≤ η := min_le_left _ _
  have hmono := rpow_neg_le_rpow_neg hρ hρ1 hκη
  have hlow := Hρ ρ hρ hρρ₁ (Fin F.np) (Fin F.nl) F.π F.K F.ν F.x F.y F.a F.M
    F.nonneg F.total F.K_pos (F.K_le.trans hmono) F.pair F.ν_nonneg F.ν_total F.ν_supp
    F.xy_le F.a_le
    (fun z₀ z₁ r hr hr1 => (F.point_frostman z₀ z₁ r hr hr1).trans
      (mul_le_mul_of_nonneg_right hmono (Real.rpow_nonneg (hρ.le.trans hr) _)))
    (fun t' r hr hr1 => (F.label_frostman t' r hr hr1).trans
      (mul_le_mul_of_nonneg_right hmono (Real.rpow_nonneg (hρ.le.trans hr) _)))
    F.cover
  have hb := exponent_of_cell_bounds hρ hρ1 hlow F.M_le
  have : min η (α / 2) ≤ α / 2 := min_le_right _ _
  rw [hα] at this hb
  linarith

/-- Projections within `C ρ` of translated integer bins are covered by
`(2C+2)` intervals of radius `ρ` per bin. -/
theorem cover_of_bins {ρ : ℝ} (hρ : 0 < ρ) (C : ℕ) (Ks : Finset ℤ) (T : ℝ)
    (A : Set ℝ) (hA : ∀ a ∈ A, ∃ k ∈ Ks, |a - (k * ρ - T)| ≤ C * ρ) :
    ∃ S : Finset ℝ, S.card ≤ (2 * C + 2) * Ks.card ∧ ∀ a ∈ A, ∃ c ∈ S, |a - c| ≤ ρ := by
  classical
  let S : Finset ℝ := (Ks ×ˢ range (2 * C + 2)).image
    (fun p => (p.1 : ℝ) * ρ - T + ((p.2 : ℝ) - C) * ρ)
  refine ⟨S, ?_, ?_⟩
  · calc S.card ≤ (Ks ×ˢ range (2 * C + 2)).card := card_image_le
      _ = (2 * C + 2) * Ks.card := by rw [card_product, card_range, mul_comm]
  · intro a ha
    obtain ⟨k, hk, hak⟩ := hA a ha
    -- write `a = kρ - T + y ρ` with `|y| ≤ C`
    set y := (a - (k * ρ - T)) / ρ with hy
    have hya : a = k * ρ - T + y * ρ := by rw [hy]; field_simp; ring
    have hyabs : |y| ≤ C := by
      rw [hy, abs_div, abs_of_pos hρ, div_le_iff₀ hρ]; exact hak
    have hy1 : -(C : ℝ) ≤ y := by linarith [neg_abs_le y]
    have hy2 : y ≤ C := le_trans (le_abs_self y) hyabs
    -- the nearest lower grid point
    set i := ⌊y + C⌋ with hi
    have hi0 : 0 ≤ i := Int.floor_nonneg.mpr (by linarith)
    have hi1 : i ≤ 2 * C := by
      have h1 : ⌊y + C⌋ ≤ ⌊((2 * C : ℕ) : ℝ)⌋ := Int.floor_le_floor (by push_cast; linarith)
      rw [Int.floor_natCast] at h1
      rw [hi]; exact_mod_cast h1
    refine ⟨(k : ℝ) * ρ - T + ((i.toNat : ℝ) - C) * ρ, ?_, ?_⟩
    · refine mem_image.mpr ⟨(k, i.toNat), mem_product.mpr ⟨hk, ?_⟩, rfl⟩
      rw [mem_range]
      have : i.toNat ≤ 2 * C := by omega
      omega
    · have hcast : ((i.toNat : ℕ) : ℝ) = (i : ℝ) := by
        have : ((i.toNat : ℕ) : ℤ) = i := Int.toNat_of_nonneg hi0
        exact_mod_cast this
      rw [hcast, hya]
      have hfl := Int.floor_le (y + C)
      have hfl2 := Int.lt_floor_add_one (y + C)
      rw [← hi] at hfl hfl2
      have : k * ρ - T + y * ρ - (k * ρ - T + (i - C) * ρ) = (y + C - i) * ρ := by ring
      rw [this, abs_mul, abs_of_pos hρ]
      have h1 : |y + C - i| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      calc |y + C - i| * ρ ≤ 1 * ρ := mul_le_mul_of_nonneg_right h1 hρ.le
        _ = ρ := one_mul ρ

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile.FiniteBlocks
