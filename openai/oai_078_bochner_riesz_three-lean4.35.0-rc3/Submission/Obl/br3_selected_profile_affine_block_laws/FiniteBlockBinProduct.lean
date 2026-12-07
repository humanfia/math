/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/FiniteBlockBinProduct.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/FiniteBlockBinProduct.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 1b85da7461792b52846f51f5ea9054f641124932.
Source: Submission/Obl/br3_transport_of_cap_bounds/FiniteBlockBinProduct.lean.
Relocated into o080; all previous provenance comments retained.
-/

-- Adapted from the SAME LOT tree g-oai-078-329f89, obligation o134,
-- session x0484, branch x0484, commit 2f33578, file Submission/Obl/br3_selected_critical_information_profile/BinProduct.lean
-- (that session's original code from the supplied paper and Mathlib).
-- Only the owned module paths and namespace were renamed.

import Mathlib

/-!
# Grid bins and products of coordinate marginals

Written by session x0484 for o134 (Mathlib only), for the block laws of the
paper's Section 7.

* `bin ρ t = ⌊t/ρ⌋`, with `abs_sub_bin_le` and `abs_sub_lt_of_bin_eq`.
* `colMass π θ F k`: the mass of label column `θ` where the point observation
  `F` takes the value `k`.
* `colMass_le_of_product`: if the joint law of four binned coordinates in one
  label column is at most `K/λ³` times the product of the four coordinate
  marginals, then the mass of any set of points whose bins lie in prescribed
  finite sets `t j` is at most `K/λ³` times `∏ j, ∑ k ∈ t j, marginal_j k`.
  This one estimate gives both the two-coordinate products and the bounds on
  slices with two coordinates fixed.
-/

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile.FiniteBlocks

open Finset

/-- The integer bin of a real number at precision `ρ`. -/
noncomputable def bin (ρ t : ℝ) : ℤ := ⌊t / ρ⌋

theorem bin_mul_le {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) : (bin ρ t : ℝ) * ρ ≤ t := by
  have := Int.floor_le (t / ρ)
  unfold bin
  calc (⌊t / ρ⌋ : ℝ) * ρ ≤ t / ρ * ρ := mul_le_mul_of_nonneg_right this hρ.le
    _ = t := by field_simp

theorem lt_bin_add_one_mul {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) : t < ((bin ρ t : ℝ) + 1) * ρ := by
  have := Int.lt_floor_add_one (t / ρ)
  unfold bin
  calc t = t / ρ * ρ := by field_simp
    _ < ((⌊t / ρ⌋ : ℝ) + 1) * ρ := mul_lt_mul_of_pos_right this hρ

/-- A real number is within `ρ` of the left end of its bin. -/
theorem abs_sub_bin_le {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) : |t - (bin ρ t : ℝ) * ρ| ≤ ρ := by
  have h1 := bin_mul_le hρ t
  have h2 := lt_bin_add_one_mul hρ t
  rw [abs_le]; constructor <;> nlinarith

/-- Two real numbers in the same bin are closer than `ρ`. -/
theorem abs_sub_lt_of_bin_eq {ρ : ℝ} (hρ : 0 < ρ) {t t' : ℝ} (h : bin ρ t = bin ρ t') :
    |t - t'| < ρ := by
  have h1 := bin_mul_le hρ t
  have h2 := lt_bin_add_one_mul hρ t
  have h1' := bin_mul_le hρ t'
  have h2' := lt_bin_add_one_mul hρ t'
  rw [h] at h1 h2
  rw [abs_lt]; constructor <;> nlinarith

variable {np nl : ℕ}

/-- The mass of label column `θ` where the point observation `F` equals `k`. -/
def colMass (π : Fin np → Fin nl → ℝ) (θ : Fin nl) {α : Type*} [DecidableEq α]
    (F : Fin np → α) (k : α) : ℝ :=
  ∑ P ∈ univ.filter (fun P => F P = k), π P θ

theorem colMass_nonneg {π : Fin np → Fin nl → ℝ} (hπ : ∀ P θ, 0 ≤ π P θ) (θ : Fin nl)
    {α : Type*} [DecidableEq α] (F : Fin np → α) (k : α) : 0 ≤ colMass π θ F k :=
  sum_nonneg fun P _ => hπ P θ

/-- The column masses over all values of an observation add up to the label
marginal. -/
theorem sum_colMass_image (π : Fin np → Fin nl → ℝ) (θ : Fin nl)
    {α : Type*} [DecidableEq α] (F : Fin np → α) :
    ∑ k ∈ univ.image F, colMass π θ F k = ∑ P, π P θ :=
  sum_fiberwise_of_maps_to (fun P _ => mem_image_of_mem F (mem_univ P)) (fun P => π P θ)

/-- Mass of a set of points whose four bins lie in prescribed finite sets,
under a four-coordinate product bound in the label column. -/
theorem colMass_le_of_product {π : Fin np → Fin nl → ℝ} (hπ : ∀ P θ, 0 ≤ π P θ)
    (θ : Fin nl) (b : Fin np → Fin 4 → ℤ) {K lam : ℝ} (hlam : 0 < lam)
    (hprod : ∀ k : Fin 4 → ℤ,
      colMass π θ b k * lam ^ 3 ≤ K * ∏ j, colMass π θ (fun P => b P j) (k j))
    (t : Fin 4 → Finset ℤ) (S : Finset (Fin np))
    (hS : ∀ P ∈ S, 0 < π P θ → ∀ j, b P j ∈ t j) :
    (∑ P ∈ S, π P θ) * lam ^ 3 ≤
      K * ∏ j, ∑ k ∈ t j, colMass π θ (fun P => b P j) k := by
  classical
  have hlam3 : 0 < lam ^ 3 := pow_pos hlam 3
  -- restrict to points whose bins lie in the prescribed sets
  have h1 : ∑ P ∈ S, π P θ ≤
      ∑ P ∈ univ.filter (fun P => b P ∈ Fintype.piFinset t), π P θ := by
    calc ∑ P ∈ S, π P θ = ∑ P ∈ S.filter (fun P => 0 < π P θ), π P θ := by
          rw [sum_filter]
          refine sum_congr rfl fun P _ => ?_
          split_ifs with h
          · rfl
          · exact le_antisymm (not_lt.mp h) (hπ P θ)
      _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun P _ _ => hπ P θ)
          intro P hP
          obtain ⟨hPS, hPpos⟩ := mem_filter.mp hP
          exact mem_filter.mpr ⟨mem_univ P,
            Fintype.mem_piFinset.mpr (hS P hPS hPpos)⟩
  -- split the restricted mass along the values of the bin vector
  have h2 : ∑ P ∈ univ.filter (fun P => b P ∈ Fintype.piFinset t), π P θ =
      ∑ k ∈ Fintype.piFinset t, colMass π θ b k := by
    unfold colMass
    rw [← sum_fiberwise_of_maps_to (s := univ.filter (fun P => b P ∈ Fintype.piFinset t))
      (t := Fintype.piFinset t) (g := b) (fun P hP => (mem_filter.mp hP).2)]
    refine sum_congr rfl fun k hk => ?_
    rw [filter_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext P
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h; exact h.2
    · intro h; exact ⟨h ▸ hk, h⟩
  -- product bound term by term, then factor the sum of products
  have h3 : (∑ k ∈ Fintype.piFinset t, colMass π θ b k) * lam ^ 3 ≤
      K * ∑ k ∈ Fintype.piFinset t, ∏ j, colMass π θ (fun P => b P j) (k j) := by
    rw [sum_mul, mul_sum]
    exact sum_le_sum fun k _ => hprod k
  have h4 : ∑ k ∈ Fintype.piFinset t, ∏ j, colMass π θ (fun P => b P j) (k j) =
      ∏ j, ∑ k ∈ t j, colMass π θ (fun P => b P j) k :=
    (prod_univ_sum t (fun j k => colMass π θ (fun P => b P j) k)).symm
  calc (∑ P ∈ S, π P θ) * lam ^ 3
      ≤ (∑ P ∈ univ.filter (fun P => b P ∈ Fintype.piFinset t), π P θ) * lam ^ 3 :=
        mul_le_mul_of_nonneg_right h1 hlam3.le
    _ = (∑ k ∈ Fintype.piFinset t, colMass π θ b k) * lam ^ 3 := by rw [h2]
    _ ≤ _ := by rw [← h4]; exact h3

/-- Column masses over a set of values add up to the mass of the points whose
value lies in that set. -/
theorem sum_colMass_eq (π : Fin np → Fin nl → ℝ) (θ : Fin nl)
    {α : Type*} [DecidableEq α] (F : Fin np → α) (T : Finset α) :
    ∑ k ∈ T, colMass π θ F k = ∑ P ∈ univ.filter (fun P => F P ∈ T), π P θ := by
  classical
  unfold colMass
  rw [← sum_fiberwise_of_maps_to (s := univ.filter (fun P => F P ∈ T)) (t := T) (g := F)
    (fun P hP => (mem_filter.mp hP).2)]
  refine sum_congr rfl fun k hk => ?_
  rw [filter_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext P
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h; exact ⟨h ▸ hk, h⟩
  · intro h; exact h.2

/-- The bins of a coordinate met by a window carry at most the mass of the
window enlarged by `ρ`. -/
theorem sum_colMass_window_le {π : Fin np → Fin nl → ℝ} (hπ : ∀ P θ, 0 ≤ π P θ)
    {ρ : ℝ} (hρ : 0 < ρ) (θ : Fin nl) (q : Fin np → ℝ) (z r : ℝ) :
    ∑ k ∈ (univ.filter (fun P => |q P - z| ≤ r)).image (fun P => bin ρ (q P)),
        colMass π θ (fun P => bin ρ (q P)) k ≤
      ∑ P ∈ univ.filter (fun P => |q P - z| ≤ r + ρ), π P θ := by
  classical
  rw [sum_colMass_eq]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun P _ _ => hπ P θ)
  intro P hP
  obtain ⟨P', hP', hbin⟩ := mem_image.mp (mem_filter.mp hP).2
  have hP'z := (mem_filter.mp hP').2
  have hclose := abs_sub_lt_of_bin_eq hρ hbin
  refine mem_filter.mpr ⟨mem_univ P, ?_⟩
  calc |q P - z| = |(q P - q P') + (q P' - z)| := by ring_nf
    _ ≤ |q P - q P'| + |q P' - z| := abs_add_le _ _
    _ ≤ ρ + r := by
        have : |q P - q P'| = |q P' - q P| := abs_sub_comm _ _
        linarith
    _ = r + ρ := add_comm _ _

/-- The values attained by a coordinate, all at once. -/
theorem sum_colMass_univ_image (π : Fin np → Fin nl → ℝ) (θ : Fin nl)
    {α : Type*} [DecidableEq α] (F : Fin np → α) :
    ∑ k ∈ univ.image F, colMass π θ F k = ∑ P, π P θ := sum_colMass_image π θ F

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile.FiniteBlocks
