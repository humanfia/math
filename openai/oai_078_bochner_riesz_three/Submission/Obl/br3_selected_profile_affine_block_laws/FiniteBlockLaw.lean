/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/FiniteBlockLaw.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/FiniteBlockLaw.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 1b85da7461792b52846f51f5ea9054f641124932.
Source: Submission/Obl/br3_transport_of_cap_bounds/FiniteBlockLaw.lean.
Relocated into o080; all previous provenance comments retained.
-/

-- Adapted from the SAME LOT tree g-oai-078-329f89, obligation o134,
-- session x0484, branch x0484, commit 2f33578, file Submission/Obl/br3_selected_critical_information_profile/BlockLaw.lean
-- (that session's original code from the supplied paper and Mathlib).
-- Only the owned module paths and namespace were renamed.

import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteBlockChainTest
import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteBlockBinProduct

/-!
# The one-label block law of the rate transfer

Written by session x0484 for o134, from the supplied paper (Section 7, "One
finite affine-block law" and the first projection tests) and Mathlib.

A `BlockLaw ρ κ rate s σ` is the finite point–label law extracted at a regular
plane point (paper (7.x)): rounded pre-label data `X,Y,W,Z`, label increments
`c,r`, the canonical sheared coordinates `shear X Y W Z c r`, with
* the pair bound against the product of its own marginals,
* the four-coordinate product bound in every positive label column,
* interval caps of the four coordinates with exponents `rate j`,
* interval caps of the two parameters with exponents `s` and `σ`,
* per-label counts of the occupied full-precision bins of each coordinate,
all with losses at most `ρ^(-κ)`.

This file proves the window and slice Frostman bounds needed by the four
distinct-clock projection tests.
-/

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile.FiniteBlocks

open Finset
open Submission.Lib.BR3RateModel

/-- The canonical post-label coordinates of a pre-label point `(X,Y,W,Z)` at a
label with normalized increments `(c,r)`: `X, Y+cX, W+rX, Z+cW+rY+crX`. -/
def shear (X Y W Z c r : ℝ) : Fin 4 → ℝ :=
  ![X, Y + c * X, W + r * X, Z + c * W + r * Y + c * r * X]

/-- The one-label block law at precision `ρ` with losses at most `ρ^(-κ)`. -/
structure BlockLaw (ρ κ : ℝ) (rate : Fin 4 → ℝ) (s σ : ℝ) where
  np : ℕ
  nl : ℕ
  π : Fin np → Fin nl → ℝ
  nonneg : ∀ P θ, 0 ≤ π P θ
  total : ∑ P, ∑ θ, π P θ = 1
  K : ℝ
  K_pos : 0 < K
  K_le : K ≤ ρ ^ (-κ)
  pair : ∀ P θ, π P θ ≤ K * pointMarginal π P * labelMarginal π θ
  X : Fin np → ℝ
  Y : Fin np → ℝ
  W : Fin np → ℝ
  Z : Fin np → ℝ
  c : Fin nl → ℝ
  r : Fin nl → ℝ
  data_le : ∀ P, |X P| ≤ 1 / 4 ∧ |Y P| ≤ 1 / 4 ∧ |W P| ≤ 1 / 4 ∧ |Z P| ≤ 1 / 4
  label_le : ∀ θ, |c θ| ≤ 1 / 4 ∧ |r θ| ≤ 1 / 4
  product : ∀ θ, 0 < labelMarginal π θ → ∀ k : Fin 4 → ℤ,
    colMass π θ (fun P j => bin ρ (shear (X P) (Y P) (W P) (Z P) (c θ) (r θ) j)) k *
        labelMarginal π θ ^ 3 ≤
      K * ∏ j, colMass π θ
        (fun P => bin ρ (shear (X P) (Y P) (W P) (Z P) (c θ) (r θ) j)) (k j)
  caps : ∀ θ, 0 < labelMarginal π θ → ∀ (j : Fin 4) (t ℓ : ℝ), ρ ≤ ℓ →
    ∑ P ∈ univ.filter
        (fun P => |shear (X P) (Y P) (W P) (Z P) (c θ) (r θ) j - t| ≤ ℓ), π P θ ≤
      ρ ^ (-κ) * ℓ ^ rate j * labelMarginal π θ
  c_caps : ∀ t ℓ : ℝ, ρ ≤ ℓ →
    ∑ θ ∈ univ.filter (fun θ => |c θ - t| ≤ ℓ), labelMarginal π θ ≤ ρ ^ (-κ) * ℓ ^ s
  r_caps : ∀ t ℓ : ℝ, ρ ≤ ℓ →
    ∑ θ ∈ univ.filter (fun θ => |r θ - t| ≤ ℓ), labelMarginal π θ ≤ ρ ^ (-κ) * ℓ ^ σ
  support : ∀ θ, 0 < labelMarginal π θ → ∀ j : Fin 4,
    (((univ.filter (fun P => 0 < π P θ)).image
      (fun P => bin ρ (shear (X P) (Y P) (W P) (Z P) (c θ) (r θ) j))).card : ℝ) ≤
      ρ ^ (-rate j - κ)

namespace BlockLaw

variable {ρ κ : ℝ} {rate : Fin 4 → ℝ} {s σ : ℝ} (B : BlockLaw ρ κ rate s σ)

/-- The sheared coordinates of a point at a label. -/
def Q (P : Fin B.np) (θ : Fin B.nl) : Fin 4 → ℝ :=
  shear (B.X P) (B.Y P) (B.W P) (B.Z P) (B.c θ) (B.r θ)

/-- The label marginal. -/
def lam (θ : Fin B.nl) : ℝ := labelMarginal B.π θ

/-- The bins of the sheared coordinates. -/
noncomputable def bins (θ : Fin B.nl) (P : Fin B.np) (j : Fin 4) : ℤ := bin ρ (B.Q P θ j)

theorem Q_zero (P : Fin B.np) (θ : Fin B.nl) : B.Q P θ 0 = B.X P := rfl
theorem Q_one (P : Fin B.np) (θ : Fin B.nl) : B.Q P θ 1 = B.Y P + B.c θ * B.X P := rfl
theorem Q_two (P : Fin B.np) (θ : Fin B.nl) : B.Q P θ 2 = B.W P + B.r θ * B.X P := rfl
theorem Q_three (P : Fin B.np) (θ : Fin B.nl) :
    B.Q P θ 3 = B.Z P + B.c θ * B.W P + B.r θ * B.Y P + B.c θ * B.r θ * B.X P := rfl

theorem abs_Q_le (P : Fin B.np) (θ : Fin B.nl) (j : Fin 4) : |B.Q P θ j| ≤ 1 := by
  obtain ⟨hX, hY, hW, hZ⟩ := B.data_le P
  obtain ⟨hc, hr⟩ := B.label_le θ
  have hcX : |B.c θ * B.X P| ≤ 1 / 16 := by
    rw [abs_mul]; nlinarith [abs_nonneg (B.c θ), abs_nonneg (B.X P)]
  have hrX : |B.r θ * B.X P| ≤ 1 / 16 := by
    rw [abs_mul]; nlinarith [abs_nonneg (B.r θ), abs_nonneg (B.X P)]
  have hcW : |B.c θ * B.W P| ≤ 1 / 16 := by
    rw [abs_mul]; nlinarith [abs_nonneg (B.c θ), abs_nonneg (B.W P)]
  have hrY : |B.r θ * B.Y P| ≤ 1 / 16 := by
    rw [abs_mul]; nlinarith [abs_nonneg (B.r θ), abs_nonneg (B.Y P)]
  have hcrX : |B.c θ * B.r θ * B.X P| ≤ 1 / 16 := by
    rw [abs_mul, abs_mul]
    have h1 : |B.c θ| * |B.r θ| ≤ 1 / 16 := by
      nlinarith [abs_nonneg (B.c θ), abs_nonneg (B.r θ)]
    nlinarith [abs_nonneg (B.c θ), abs_nonneg (B.r θ), abs_nonneg (B.X P),
      mul_nonneg (abs_nonneg (B.c θ)) (abs_nonneg (B.r θ))]
  fin_cases j
  · change |B.X P| ≤ 1; linarith
  · change |B.Y P + B.c θ * B.X P| ≤ 1
    linarith [abs_add_le (B.Y P) (B.c θ * B.X P)]
  · change |B.W P + B.r θ * B.X P| ≤ 1
    linarith [abs_add_le (B.W P) (B.r θ * B.X P)]
  · change |B.Z P + B.c θ * B.W P + B.r θ * B.Y P + B.c θ * B.r θ * B.X P| ≤ 1
    have := abs_add_le (B.Z P + B.c θ * B.W P + B.r θ * B.Y P) (B.c θ * B.r θ * B.X P)
    have := abs_add_le (B.Z P + B.c θ * B.W P) (B.r θ * B.Y P)
    have := abs_add_le (B.Z P) (B.c θ * B.W P)
    linarith

theorem lam_nonneg (θ : Fin B.nl) : 0 ≤ B.lam θ := labelMarginal_nonneg B.nonneg θ

theorem pointMarginal_pos_of {P : Fin B.np} {θ : Fin B.nl} (h : 0 < B.π P θ) :
    0 < pointMarginal B.π P :=
  lt_of_lt_of_le h (single_le_sum (f := fun θ' => B.π P θ') (fun θ' _ => B.nonneg P θ')
    (mem_univ θ))

theorem lam_pos_of {P : Fin B.np} {θ : Fin B.nl} (h : 0 < B.π P θ) : 0 < B.lam θ :=
  lt_of_lt_of_le h (single_le_sum (f := fun P' => B.π P' θ) (fun P' _ => B.nonneg P' θ)
    (mem_univ P))

/-- The four-coordinate product bound, in the form used for sets of points. -/
theorem mass_le (θ : Fin B.nl) (hθ : 0 < B.lam θ) (t : Fin 4 → Finset ℤ)
    (S : Finset (Fin B.np)) (hS : ∀ P ∈ S, 0 < B.π P θ → ∀ j, B.bins θ P j ∈ t j)
    (Bd : Fin 4 → ℝ)
    (hBd : ∀ j, ∑ k ∈ t j, colMass B.π θ (fun P => B.bins θ P j) k ≤ Bd j) :
    (∑ P ∈ S, B.π P θ) * B.lam θ ^ 3 ≤ B.K * ∏ j, Bd j := by
  refine (colMass_le_of_product B.nonneg θ (B.bins θ) hθ (B.product θ hθ) t S hS).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ B.K_pos.le
  exact prod_le_prod₀ (fun j _ => sum_nonneg fun k _ => colMass_nonneg B.nonneg θ _ k)
    (fun j _ => hBd j)

/-- All values of one coordinate together carry the whole label column. -/
theorem sum_image_bins (θ : Fin B.nl) (j : Fin 4) :
    ∑ k ∈ univ.image (fun P => B.bins θ P j), colMass B.π θ (fun P => B.bins θ P j) k =
      B.lam θ :=
  sum_colMass_image B.π θ _

/-- The bins met by a window of one coordinate. -/
theorem sum_window_bins (hρ : 0 < ρ) (θ : Fin B.nl) (hθ : 0 < B.lam θ) (j : Fin 4)
    (z ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    ∑ k ∈ (univ.filter (fun P => |B.Q P θ j - z| ≤ ℓ)).image (fun P => B.bins θ P j),
        colMass B.π θ (fun P => B.bins θ P j) k ≤
      ρ ^ (-κ) * (ℓ + ρ) ^ rate j * B.lam θ := by
  refine (sum_colMass_window_le B.nonneg hρ θ (fun P => B.Q P θ j) z ℓ).trans ?_
  exact B.caps θ hθ j z (ℓ + ρ) (by linarith)

end BlockLaw

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile.FiniteBlocks
