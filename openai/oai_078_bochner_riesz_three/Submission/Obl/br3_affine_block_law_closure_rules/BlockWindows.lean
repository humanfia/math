import Submission.Obl.br3_affine_block_law_closure_rules.BlockLaw

-- Relocated by session x0840 for o211 from this tree's o134 repository, branch x0484
-- (commit 2f33578e), file Submission/Obl/br3_selected_critical_information_profile/BlockWindows.lean, written there by
-- session x0484 (its own provenance note follows). Only the namespace and imports changed.

/-!
# Window and slice bounds for the block law

Written by session x0484 for o134, from the supplied paper (Section 7, the
first projection tests) and Mathlib.

* `mass_window01`, `mass_window02`: a square window in the coordinates
  `(X, Y_θ)` or `(X, W_θ)` of one label column has mass at most
  `K ρ^(-2κ) (ℓ+ρ)^(a₀+aᵢ) λ`.
* `mass_slice01`, `mass_slice02`: with two bins fixed (`X` and `Y_θ`, or `X`
  and `W_θ`), a window in the other two coordinates has mass at most
  `K m₀ mᵢ ρ^(-2κ) (ℓ+ρ)^(..) / λ`.
* `exists_typical_slice`: some fixed pair of bins has positive mass and joint
  mass at least half the product of its marginals (divided by `λ`).
-/

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset
open Submission.Lib.BR3RateModel

namespace BlockLaw

variable {ρ κ : ℝ} {rate : Fin 4 → ℝ} {s σ : ℝ} (B : BlockLaw ρ κ rate s σ)

/-- The bins of coordinate `j` met by the window `|Q_j - z| ≤ ℓ`. -/
noncomputable def winBins (θ : Fin B.nl) (j : Fin 4) (z ℓ : ℝ) : Finset ℤ :=
  (univ.filter (fun P => |B.Q P θ j - z| ≤ ℓ)).image (fun P => B.bins θ P j)

/-- All bins of coordinate `j`. -/
noncomputable def allBins (θ : Fin B.nl) (j : Fin 4) : Finset ℤ :=
  univ.image (fun P => B.bins θ P j)

theorem mem_winBins {θ : Fin B.nl} {j : Fin 4} {z ℓ : ℝ} {P : Fin B.np}
    (h : |B.Q P θ j - z| ≤ ℓ) : B.bins θ P j ∈ B.winBins θ j z ℓ :=
  mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ P, h⟩)

theorem mem_allBins (θ : Fin B.nl) (j : Fin 4) (P : Fin B.np) :
    B.bins θ P j ∈ B.allBins θ j := mem_image_of_mem _ (mem_univ P)

/-- The column mass of coordinate `j`. -/
noncomputable def cm (θ : Fin B.nl) (j : Fin 4) (k : ℤ) : ℝ :=
  colMass B.π θ (fun P => B.bins θ P j) k

theorem sum_cm_allBins (θ : Fin B.nl) (j : Fin 4) :
    ∑ k ∈ B.allBins θ j, B.cm θ j k = B.lam θ := B.sum_image_bins θ j

theorem sum_cm_winBins (hρ : 0 < ρ) (θ : Fin B.nl) (hθ : 0 < B.lam θ) (j : Fin 4)
    (z ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    ∑ k ∈ B.winBins θ j z ℓ, B.cm θ j k ≤ ρ ^ (-κ) * (ℓ + ρ) ^ rate j * B.lam θ :=
  B.sum_window_bins hρ θ hθ j z ℓ hℓ

theorem cm_nonneg (θ : Fin B.nl) (j : Fin 4) (k : ℤ) : 0 ≤ B.cm θ j k :=
  colMass_nonneg B.nonneg θ _ k

/-- A square window in `(X, Y_θ)`. -/
theorem mass_window01 (hρ : 0 < ρ) (θ : Fin B.nl) (hθ : 0 < B.lam θ)
    (z₀ z₁ ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    (∑ P ∈ univ.filter (fun P => |B.Q P θ 0 - z₀| ≤ ℓ ∧ |B.Q P θ 1 - z₁| ≤ ℓ), B.π P θ) *
        B.lam θ ^ 3 ≤
      B.K * ((ρ ^ (-κ) * (ℓ + ρ) ^ rate 0 * B.lam θ) *
        (ρ ^ (-κ) * (ℓ + ρ) ^ rate 1 * B.lam θ) * B.lam θ * B.lam θ) := by
  have h := B.mass_le θ hθ ![B.winBins θ 0 z₀ ℓ, B.winBins θ 1 z₁ ℓ, B.allBins θ 2, B.allBins θ 3]
    (univ.filter (fun P => |B.Q P θ 0 - z₀| ≤ ℓ ∧ |B.Q P θ 1 - z₁| ≤ ℓ))
    (by
      intro P hP _ j
      obtain ⟨h0, h1⟩ := (mem_filter.mp hP).2
      fin_cases j
      · exact B.mem_winBins h0
      · exact B.mem_winBins h1
      · exact B.mem_allBins θ 2 P
      · exact B.mem_allBins θ 3 P)
    ![ρ ^ (-κ) * (ℓ + ρ) ^ rate 0 * B.lam θ, ρ ^ (-κ) * (ℓ + ρ) ^ rate 1 * B.lam θ,
      B.lam θ, B.lam θ]
    (by
      intro j
      fin_cases j
      · exact B.sum_cm_winBins hρ θ hθ 0 z₀ ℓ hℓ
      · exact B.sum_cm_winBins hρ θ hθ 1 z₁ ℓ hℓ
      · exact (B.sum_cm_allBins θ 2).le
      · exact (B.sum_cm_allBins θ 3).le)
  rw [Fin.prod_univ_four] at h
  simpa using h

/-- A square window in `(X, W_θ)`. -/
theorem mass_window02 (hρ : 0 < ρ) (θ : Fin B.nl) (hθ : 0 < B.lam θ)
    (z₀ z₁ ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    (∑ P ∈ univ.filter (fun P => |B.Q P θ 0 - z₀| ≤ ℓ ∧ |B.Q P θ 2 - z₁| ≤ ℓ), B.π P θ) *
        B.lam θ ^ 3 ≤
      B.K * ((ρ ^ (-κ) * (ℓ + ρ) ^ rate 0 * B.lam θ) * B.lam θ *
        (ρ ^ (-κ) * (ℓ + ρ) ^ rate 2 * B.lam θ) * B.lam θ) := by
  have h := B.mass_le θ hθ ![B.winBins θ 0 z₀ ℓ, B.allBins θ 1, B.winBins θ 2 z₁ ℓ, B.allBins θ 3]
    (univ.filter (fun P => |B.Q P θ 0 - z₀| ≤ ℓ ∧ |B.Q P θ 2 - z₁| ≤ ℓ))
    (by
      intro P hP _ j
      obtain ⟨h0, h2⟩ := (mem_filter.mp hP).2
      fin_cases j
      · exact B.mem_winBins h0
      · exact B.mem_allBins θ 1 P
      · exact B.mem_winBins h2
      · exact B.mem_allBins θ 3 P)
    ![ρ ^ (-κ) * (ℓ + ρ) ^ rate 0 * B.lam θ, B.lam θ,
      ρ ^ (-κ) * (ℓ + ρ) ^ rate 2 * B.lam θ, B.lam θ]
    (by
      intro j
      fin_cases j
      · exact B.sum_cm_winBins hρ θ hθ 0 z₀ ℓ hℓ
      · exact (B.sum_cm_allBins θ 1).le
      · exact B.sum_cm_winBins hρ θ hθ 2 z₁ ℓ hℓ
      · exact (B.sum_cm_allBins θ 3).le)
  rw [Fin.prod_univ_four] at h
  simpa using h

/-- With the bins of `X` and `Y_θ` fixed, a square window in `(W_θ, Z_θ)`. -/
theorem mass_slice01 (hρ : 0 < ρ) (θ : Fin B.nl) (hθ : 0 < B.lam θ) (k₀ k₁ : ℤ)
    (z₀ z₁ ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    (∑ P ∈ univ.filter (fun P => B.bins θ P 0 = k₀ ∧ B.bins θ P 1 = k₁ ∧
        |B.Q P θ 2 - z₀| ≤ ℓ ∧ |B.Q P θ 3 - z₁| ≤ ℓ), B.π P θ) * B.lam θ ^ 3 ≤
      B.K * (B.cm θ 0 k₀ * B.cm θ 1 k₁ * (ρ ^ (-κ) * (ℓ + ρ) ^ rate 2 * B.lam θ) *
        (ρ ^ (-κ) * (ℓ + ρ) ^ rate 3 * B.lam θ)) := by
  have h := B.mass_le θ hθ ![{k₀}, {k₁}, B.winBins θ 2 z₀ ℓ, B.winBins θ 3 z₁ ℓ]
    (univ.filter (fun P => B.bins θ P 0 = k₀ ∧ B.bins θ P 1 = k₁ ∧
        |B.Q P θ 2 - z₀| ≤ ℓ ∧ |B.Q P θ 3 - z₁| ≤ ℓ))
    (by
      intro P hP _ j
      obtain ⟨h0, h1, h2, h3⟩ := (mem_filter.mp hP).2
      fin_cases j
      · simpa using h0
      · simpa using h1
      · exact B.mem_winBins h2
      · exact B.mem_winBins h3)
    ![B.cm θ 0 k₀, B.cm θ 1 k₁, ρ ^ (-κ) * (ℓ + ρ) ^ rate 2 * B.lam θ,
      ρ ^ (-κ) * (ℓ + ρ) ^ rate 3 * B.lam θ]
    (by
      intro j
      fin_cases j
      · simp [cm]
      · simp [cm]
      · exact B.sum_cm_winBins hρ θ hθ 2 z₀ ℓ hℓ
      · exact B.sum_cm_winBins hρ θ hθ 3 z₁ ℓ hℓ)
  rw [Fin.prod_univ_four] at h
  simpa using h

/-- With the bins of `X` and `W_θ` fixed, a square window in `(Y_θ, Z_θ)`. -/
theorem mass_slice02 (hρ : 0 < ρ) (θ : Fin B.nl) (hθ : 0 < B.lam θ) (k₀ k₂ : ℤ)
    (z₀ z₁ ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    (∑ P ∈ univ.filter (fun P => B.bins θ P 0 = k₀ ∧ B.bins θ P 2 = k₂ ∧
        |B.Q P θ 1 - z₀| ≤ ℓ ∧ |B.Q P θ 3 - z₁| ≤ ℓ), B.π P θ) * B.lam θ ^ 3 ≤
      B.K * (B.cm θ 0 k₀ * (ρ ^ (-κ) * (ℓ + ρ) ^ rate 1 * B.lam θ) * B.cm θ 2 k₂ *
        (ρ ^ (-κ) * (ℓ + ρ) ^ rate 3 * B.lam θ)) := by
  have h := B.mass_le θ hθ ![{k₀}, B.winBins θ 1 z₀ ℓ, {k₂}, B.winBins θ 3 z₁ ℓ]
    (univ.filter (fun P => B.bins θ P 0 = k₀ ∧ B.bins θ P 2 = k₂ ∧
        |B.Q P θ 1 - z₀| ≤ ℓ ∧ |B.Q P θ 3 - z₁| ≤ ℓ))
    (by
      intro P hP _ j
      obtain ⟨h0, h2, h1, h3⟩ := (mem_filter.mp hP).2
      fin_cases j
      · simpa using h0
      · exact B.mem_winBins h1
      · simpa using h2
      · exact B.mem_winBins h3)
    ![B.cm θ 0 k₀, ρ ^ (-κ) * (ℓ + ρ) ^ rate 1 * B.lam θ, B.cm θ 2 k₂,
      ρ ^ (-κ) * (ℓ + ρ) ^ rate 3 * B.lam θ]
    (by
      intro j
      fin_cases j
      · simp [cm]
      · exact B.sum_cm_winBins hρ θ hθ 1 z₀ ℓ hℓ
      · simp [cm]
      · exact B.sum_cm_winBins hρ θ hθ 3 z₁ ℓ hℓ)
  rw [Fin.prod_univ_four] at h
  simpa using h

/-- The joint column mass of a pair of bins. -/
noncomputable def cm2 (θ : Fin B.nl) (i j : Fin 4) (k : ℤ × ℤ) : ℝ :=
  colMass B.π θ (fun P => (B.bins θ P i, B.bins θ P j)) k

/-- Some pair of bins of two coordinates is typical: positive joint mass, and
joint mass times `λ` at least half the product of the two marginal masses. -/
theorem exists_typical_slice (θ : Fin B.nl) (hθ : 0 < B.lam θ) (i j : Fin 4) :
    ∃ k : ℤ × ℤ, 0 < B.cm2 θ i j k ∧
      B.cm θ i k.1 * B.cm θ j k.2 ≤ 2 * B.lam θ * B.cm2 θ i j k := by
  classical
  by_contra hno
  push Not at hno
  set T := B.allBins θ i ×ˢ B.allBins θ j with hT
  -- the joint masses add up to the label marginal
  have hsum : ∑ k ∈ T, B.cm2 θ i j k = B.lam θ := by
    unfold cm2 colMass
    rw [sum_fiberwise_of_maps_to (s := univ) (t := T)
      (g := fun P => (B.bins θ P i, B.bins θ P j))
      (fun P _ => mem_product.mpr ⟨B.mem_allBins θ i P, B.mem_allBins θ j P⟩)]
    rfl
  -- the products of marginals add up to its square
  have hprod : ∑ k ∈ T, B.cm θ i k.1 * B.cm θ j k.2 = B.lam θ * B.lam θ := by
    have h := (sum_mul_sum (B.allBins θ i) (B.allBins θ j) (B.cm θ i) (B.cm θ j)).symm
    rw [B.sum_cm_allBins θ i, B.sum_cm_allBins θ j] at h
    rw [hT, sum_product, h]
  -- every term is strictly below half of its product, or vanishes
  have hterm : ∀ k ∈ T, 2 * B.lam θ * B.cm2 θ i j k ≤ B.cm θ i k.1 * B.cm θ j k.2 := by
    intro k _
    by_cases hk : 0 < B.cm2 θ i j k
    · exact (hno k hk).le
    · have h0 : B.cm2 θ i j k = 0 :=
        le_antisymm (not_lt.mp hk) (colMass_nonneg B.nonneg θ _ k)
      rw [h0, mul_zero]
      exact mul_nonneg (B.cm_nonneg θ i _) (B.cm_nonneg θ j _)
  -- some term has positive mass, where the inequality is strict
  obtain ⟨k₀, hk₀T, hk₀⟩ : ∃ k ∈ T, 0 < B.cm2 θ i j k := by
    by_contra hall
    push Not at hall
    have : ∑ k ∈ T, B.cm2 θ i j k ≤ 0 := sum_nonpos hall
    linarith
  have hstrict : ∑ k ∈ T, 2 * B.lam θ * B.cm2 θ i j k <
      ∑ k ∈ T, B.cm θ i k.1 * B.cm θ j k.2 :=
    sum_lt_sum hterm ⟨k₀, hk₀T, hno k₀ hk₀⟩
  rw [← mul_sum, hsum, hprod] at hstrict
  nlinarith

end BlockLaw

end Submission.Obl.br3_affine_block_law_closure_rules
