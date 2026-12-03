import Submission.Obl.br3_affine_block_law_closure_rules.ChainTest
import Submission.Obl.br3_affine_block_law_closure_rules.BinProduct
import Submission.Obl.br3_affine_block_law_closure_rules.DirectionGeometry

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3RateModel

/-- A bounded enlargement of finitely many centers costs a bounded number of intervals. -/
theorem cover_of_finite_centers {δ : ℝ} (hδ : 0 < δ) (C : ℕ)
    {ι : Type*} (T : Finset ι) (center : ι → ℝ) (S : Set ℝ)
    (hS : ∀ z ∈ S, ∃ i ∈ T, |z - center i| ≤ C * δ) :
    ∃ U : Finset ℝ, U.card ≤ (2 * C + 2) * T.card ∧
      ∀ z ∈ S, ∃ c ∈ U, |z - c| ≤ δ := by
  classical
  obtain ⟨V, hV, hcover⟩ := cover_of_bins hδ C {0} 0
    {t : ℝ | |t| ≤ C * δ} (by
      intro t ht
      exact ⟨0, mem_singleton.mpr rfl, by simpa using ht⟩)
  have hV' : V.card ≤ 2 * C + 2 := by simpa using hV
  let U := (T ×ˢ V).image (fun p => center p.1 + p.2)
  refine ⟨U, ?_, ?_⟩
  · calc
      U.card ≤ (T ×ˢ V).card := card_image_le
      _ = T.card * V.card := card_product _ _
      _ ≤ T.card * (2 * C + 2) := Nat.mul_le_mul_left _ hV'
      _ = _ := Nat.mul_comm _ _
  · intro z hz
    obtain ⟨i, hi, hzi⟩ := hS z hz
    obtain ⟨c, hc, hzc⟩ := hcover (z - center i) hzi
    refine ⟨center i + c, mem_image.mpr ⟨(i, c), mem_product.mpr ⟨hi, hc⟩, rfl⟩, ?_⟩
    convert hzc using 1 <;> congr 1 <;> ring

/-- A finite radial-direction test on one rescaled parameter child. -/
structure ChordTest (δ κ d u : ℝ) where
  np : ℕ
  nl : ℕ
  π : Fin np → Fin nl → ℝ
  nonneg : ∀ a k, 0 ≤ π a k
  total : ∑ a, ∑ k, π a k = 1
  K : ℝ
  K_pos : 0 < K
  K_le : K ≤ δ ^ (-κ)
  pair : ∀ a k, π a k ≤ K * pointMarginal π a * labelMarginal π k
  x : Fin np → ℝ
  y : Fin np → ℝ
  xy_le : ∀ a, |x a| ≤ 1 ∧ |y a| ≤ 1
  slope : Fin nl → ℝ
  slope_le : ∀ k, |slope k| ≤ 1
  point_cap : ∀ z₀ z₁ ℓ : ℝ, δ ≤ ℓ → ℓ ≤ 1 →
    ∑ a ∈ univ.filter (fun a => |x a - z₀| ≤ ℓ ∧ |y a - z₁| ≤ ℓ),
      pointMarginal π a ≤ δ ^ (-κ) * ℓ ^ d
  slope_cap : ∀ t ℓ : ℝ, δ ≤ ℓ → ℓ ≤ 1 →
    ∑ k ∈ univ.filter (fun k => |slope k - t| ≤ ℓ), labelMarginal π k ≤ δ ^ (-κ) * ℓ ^ u
  h : ℝ
  sep : ℝ
  h_pos : 0 < h
  sep_pos : 0 < sep
  h_small : 2 * h ≤ sep
  error_small : 4 * h / sep ≤ δ
  displacement : Fin nl → ℝ
  displacement_lower : ∀ k, sep ≤ |displacement k|
  displacement_upper : ∀ k, |displacement k| ≤ 1
  direction : Fin np → Fin nl → ℝ
  chord : ∀ a k, 0 < π a k →
    direction a k * (displacement k - h * x a) =
      slope k * displacement k - h * y a
  M : ℕ
  direction_bins : ∀ k, ∃ T : Finset ℤ, T.card ≤ M ∧
    ∀ a, 0 < π a k → ⌊direction a k / (h * δ)⌋ ∈ T

namespace ChordTest

variable {δ κ d u : ℝ} (D : ChordTest δ κ d u)

/-- Linearization converts the actual direction-bin count into a projection cover. -/
theorem projection_cover (hδ : 0 < δ) (k : Fin D.nl) :
    ∃ U : Finset ℝ, U.card ≤ 6 * D.M ∧ ∀ a, 0 < D.π a k →
      ∃ c ∈ U, |D.y a - D.slope k * D.x a - c| ≤ δ := by
  classical
  obtain ⟨T, hT, hbin⟩ := D.direction_bins k
  let center : ℤ → ℝ := fun b =>
    (D.slope k - (b : ℝ) * (D.h * δ)) * D.displacement k / D.h
  let S : Set ℝ := {z | ∃ a, 0 < D.π a k ∧ z = D.y a - D.slope k * D.x a}
  obtain ⟨U, hU, hcover⟩ := cover_of_finite_centers hδ 2 T center S (by
    rintro z ⟨a, ha, rfl⟩
    refine ⟨⌊D.direction a k / (D.h * δ)⌋, hbin a ha, ?_⟩
    have hclose : |D.direction a k - (⌊D.direction a k / (D.h * δ)⌋ : ℝ) * (D.h * δ)| ≤
        D.h * δ := by
      exact abs_sub_bin_le (mul_pos D.h_pos hδ) (D.direction a k)
    have hlin := chord_direction_linearization D.h_pos D.sep_pos hδ.le D.h_small
      (D.displacement_lower k) (D.displacement_upper k) (D.slope_le k)
      (D.xy_le a).1 (D.xy_le a).2 (D.chord a k ha) hclose
    exact hlin.trans (by change δ + 4 * D.h / D.sep ≤ (2 : ℕ) * δ; nlinarith [D.error_small]))
  have hU' : U.card ≤ 6 * T.card := by simpa using hU
  refine ⟨U, hU'.trans (Nat.mul_le_mul_left 6 hT), fun a ha => ?_⟩
  exact hcover _ ⟨a, ha, rfl⟩

/-- A local chord test is an ordinary scalar projection test, with a fixed factor six. -/
noncomputable def toChainTest {e : ℝ} (hδ : 0 < δ)
    (hM : ((6 * D.M : ℕ) : ℝ) ≤ δ ^ (-e - κ)) : ChainTest δ κ d u e where
  np := D.np
  nl := D.nl
  π := D.π
  nonneg := D.nonneg
  total := D.total
  K := D.K
  K_pos := D.K_pos
  K_le := D.K_le
  pair := D.pair
  ν := pointMarginal D.π
  ν_nonneg := pointMarginal_nonneg D.nonneg
  ν_total := D.total
  ν_supp := fun _ ha => ha
  x := D.x
  y := D.y
  xy_le := D.xy_le
  a := D.slope
  a_le := D.slope_le
  point_frostman := D.point_cap
  label_frostman := D.slope_cap
  M := 6 * D.M
  M_le := hM
  cover := by
    intro k
    obtain ⟨U, hU, hc⟩ := D.projection_cover hδ k
    exact ⟨U, hU, fun a _ ha => hc a ha⟩

end ChordTest

end Submission.Obl.br3_affine_block_law_closure_rules
