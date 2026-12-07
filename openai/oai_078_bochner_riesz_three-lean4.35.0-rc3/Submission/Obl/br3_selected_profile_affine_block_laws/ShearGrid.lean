/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ShearGrid.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ShearGrid.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 498fcf6cac4ae18827cb8f6d7c6ad88edd726f24.
Source: Submission/Obl/br3_transport_of_cap_bounds/ShearGrid.lean.
Relocated into o080; original provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.LineGrid

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open scoped BigOperators

/-- The canonical two-parameter affine-block shear of Section 7, with a
single common origin in all four coordinates. -/
def blockShear (c r : ℝ) (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p 0, p 1 + c * p 0, p 2 + r * p 0,
    p 3 + c * p 2 + r * p 1 + c * r * p 0]

lemma blockShear_zero (p : Fin 4 → ℝ) : blockShear 0 0 p = p := by
  ext k
  fin_cases k <;> simp [blockShear]

lemma blockShear_comp (c₀ r₀ c₁ r₁ : ℝ) (p : Fin 4 → ℝ) :
    blockShear c₁ r₁ (blockShear c₀ r₀ p) = blockShear (c₀ + c₁) (r₀ + r₁) p := by
  ext k
  fin_cases k <;> simp [blockShear] <;> ring

lemma blockShear_frame_change (c₀ r₀ c₁ r₁ : ℝ) (p : Fin 4 → ℝ) :
    blockShear (c₁ - c₀) (r₁ - r₀) (blockShear c₀ r₀ p) = blockShear c₁ r₁ p := by
  rw [blockShear_comp]
  congr 1 <;> ring

lemma blockShear_inverse (c r : ℝ) (p : Fin 4 → ℝ) :
    blockShear (-c) (-r) (blockShear c r p) = p := by
  simpa only [add_neg_cancel] using (blockShear_comp c r (-c) (-r) p).trans
    (by simp only [add_neg_cancel, blockShear_zero])

lemma blockShear_injective (c r : ℝ) : Function.Injective (blockShear c r) := by
  intro p q hpq
  have hh := congrArg (blockShear (-c) (-r)) hpq
  simpa only [blockShear_inverse] using hh

lemma blockShear_sub (c r : ℝ) (p q : Fin 4 → ℝ) :
    blockShear c r (p - q) = blockShear c r p - blockShear c r q := by
  ext k
  fin_cases k <;> simp [blockShear] <;> ring

/-- Explicit coordinate bounds avoid any choice of a Euclidean operator norm. -/
lemma blockShear_coordinate_bound {c r C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hc : |c| ≤ C) (hr : |r| ≤ C) (p : Fin 4 → ℝ)
    (hp : ∀ k, |p k| ≤ δ) : ∀ k, |blockShear c r p k| ≤ (1 + C) ^ 2 * δ := by
  have hmul (a : ℝ) (ha : |a| ≤ C) (k : Fin 4) : |a * p k| ≤ C * δ := by
    rw [abs_mul]
    exact mul_le_mul ha (hp k) (abs_nonneg _) hC
  have hcr : |c * r * p 0| ≤ C * C * δ := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hc hr (abs_nonneg _) hC) (hp 0)
      (abs_nonneg _) (mul_nonneg hC hC)
  intro k
  fin_cases k
  · change |p 0| ≤ (1 + C) ^ 2 * δ
    exact (hp 0).trans (by nlinarith [mul_nonneg (sq_nonneg C) hδ, mul_nonneg hC hδ])
  · change |p 1 + c * p 0| ≤ (1 + C) ^ 2 * δ
    calc
      _ ≤ |p 1| + |c * p 0| := abs_add_le _ _
      _ ≤ δ + C * δ := add_le_add (hp 1) (hmul c hc 0)
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg C) hδ, mul_nonneg hC hδ]
  · change |p 2 + r * p 0| ≤ (1 + C) ^ 2 * δ
    calc
      _ ≤ |p 2| + |r * p 0| := abs_add_le _ _
      _ ≤ δ + C * δ := add_le_add (hp 2) (hmul r hr 0)
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg C) hδ, mul_nonneg hC hδ]
  · change |p 3 + c * p 2 + r * p 1 + c * r * p 0| ≤ (1 + C) ^ 2 * δ
    calc
      _ ≤ |p 3 + c * p 2 + r * p 1| + |c * r * p 0| := abs_add_le _ _
      _ ≤ (|p 3| + |c * p 2| + |r * p 1|) + |c * r * p 0| := by
        gcongr
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (δ + C * δ + C * δ) + C * C * δ := by
        gcongr
        · exact hp 3
        · exact hmul c hc 2
        · exact hmul r hr 1
      _ = _ := by ring

lemma blockShear_coordinate_lipschitz {c r C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hc : |c| ≤ C) (hr : |r| ≤ C) (p q : Fin 4 → ℝ)
    (hpq : ∀ k, |p k - q k| ≤ δ) :
    ∀ k, |blockShear c r p k - blockShear c r q k| ≤ (1 + C) ^ 2 * δ := by
  have hh := blockShear_coordinate_bound hC hδ hc hr (p - q) hpq
  rw [blockShear_sub] at hh
  exact hh

/-- Lower representatives on a common scalar mesh. -/
noncomputable def blockGridIndex (ρ : ℝ) (p : Fin 4 → ℝ) : Fin 4 → ℤ :=
  fun k => ⌊p k / ρ⌋

noncomputable def blockGridPoint (ρ : ℝ) (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun k => ρ * (blockGridIndex ρ p k : ℝ)

lemma blockGridPoint_error {ρ : ℝ} (hρ : 0 < ρ) (p : Fin 4 → ℝ) (k : Fin 4) :
    |p k - blockGridPoint ρ p k| ≤ ρ := by
  exact Submission.Lib.BR3ScalarExpansion.dist_floor_bin_le hρ (p k)

/-- Canonical bins from the same rounded pre-label point and bins from the
physical shear differ by a uniformly bounded integer radius. -/
lemma blockShear_rounding_bins_close {ρ c r C : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hc : |c| ≤ C) (hr : |r| ≤ C) (N : ℕ) (hN : (1 + C) ^ 2 ≤ (N : ℝ))
    (p : Fin 4 → ℝ) (k : Fin 4) :
    |blockGridIndex ρ (blockShear c r p) k -
      blockGridIndex ρ (blockShear c r (blockGridPoint ρ p)) k| ≤ (N : ℤ) := by
  have hcoord := blockShear_coordinate_lipschitz hC hρ.le hc hr p
    (blockGridPoint ρ p) (blockGridPoint_error hρ p) k
  have hreal : |blockShear c r p k / ρ -
      blockShear c r (blockGridPoint ρ p) k / ρ| ≤ (N : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hρ]
    exact (div_le_iff₀ hρ).mpr (hcoord.trans (mul_le_mul_of_nonneg_right hN hρ.le))
  have hh := Finset.mem_Icc.mp (floor_mem_integer_neighbors N hreal)
  change |⌊blockShear c r p k / ρ⌋ -
    ⌊blockShear c r (blockGridPoint ρ p) k / ρ⌋| ≤ (N : ℤ)
  rw [abs_le]
  constructor <;> omega

/-- Coordinatewise bounded ambiguity costs a fixed grid-neighborhood factor
on every finite retained subset. -/
lemma grid_image_card_le_of_close {α : Type*} {d : ℕ}
    (E : Finset α) (f g : α → Fin d → ℤ) (N : ℕ)
    (hclose : ∀ x ∈ E, ∀ k, |f x k - g x k| ≤ (N : ℤ)) :
    (E.image f).card ≤ (2 * N + 1) ^ d * (E.image g).card := by
  classical
  have hsub : E.image f ⊆ (E.image g).biUnion (fun q => integerGridNeighbors q N) := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_biUnion.mpr ⟨g x, Finset.mem_image_of_mem g hx,
      mem_integerGridNeighbors_of_abs_le (hclose x hx)⟩
  calc
    _ ≤ ((E.image g).biUnion (fun q => integerGridNeighbors q N)).card := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ E.image g, (integerGridNeighbors q N).card := Finset.card_biUnion_le
    _ = _ := by simp [card_integerGridNeighbors, mul_comm]

/-- One grid description has a bounded number of values over each fixed
value of a coordinatewise-close description. -/
lemma grid_fiber_card_le_of_close {α : Type*} {d : ℕ}
    (E : Finset α) (f g : α → Fin d → ℤ) (N : ℕ)
    (hclose : ∀ x ∈ E, ∀ k, |f x k - g x k| ≤ (N : ℤ)) (q : Fin d → ℤ) :
    ((E.filter (fun x => g x = q)).image f).card ≤ (2 * N + 1) ^ d := by
  classical
  have hsub : (E.filter (fun x => g x = q)).image f ⊆ integerGridNeighbors q N := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hxE, hxq⟩ := Finset.mem_filter.mp hx
    apply mem_integerGridNeighbors_of_abs_le
    simpa only [hxq] using hclose x hxE
  simpa only [card_integerGridNeighbors] using Finset.card_le_card hsub

/-- Either system of post-shear bins has support at most a constant times the
other, including after arbitrary conditioning represented by `E`. -/
lemma blockShear_grid_support_comparison {α : Type*} (E : Finset α) (p : α → Fin 4 → ℝ)
    {ρ c r C : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C) (hc : |c| ≤ C) (hr : |r| ≤ C)
    (N : ℕ) (hN : (1 + C) ^ 2 ≤ (N : ℝ)) :
    ((E.image (fun x => blockGridIndex ρ (blockShear c r (p x)))).card ≤
      (2 * N + 1) ^ 4 *
      (E.image (fun x => blockGridIndex ρ (blockShear c r (blockGridPoint ρ (p x))))).card) ∧
    ((E.image (fun x => blockGridIndex ρ (blockShear c r (blockGridPoint ρ (p x))))).card ≤
      (2 * N + 1) ^ 4 *
      (E.image (fun x => blockGridIndex ρ (blockShear c r (p x)))).card) := by
  constructor
  · apply grid_image_card_le_of_close
    intro x hx k
    exact blockShear_rounding_bins_close hρ hC hc hr N hN (p x) k
  · apply grid_image_card_le_of_close
    intro x hx k
    rw [abs_sub_comm]
    exact blockShear_rounding_bins_close hρ hC hc hr N hN (p x) k

/-- The same ambiguity bound holds when the frame parameters vary with a
recorded finite label, since the coefficient bound is uniform. -/
lemma blockShear_variable_grid_support_comparison {α : Type*}
    (E : Finset α) (p : α → Fin 4 → ℝ) (c r : α → ℝ)
    {ρ C : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hc : ∀ x ∈ E, |c x| ≤ C) (hr : ∀ x ∈ E, |r x| ≤ C)
    (N : ℕ) (hN : (1 + C) ^ 2 ≤ (N : ℝ)) :
    ((E.image (fun x => blockGridIndex ρ (blockShear (c x) (r x) (p x)))).card ≤
      (2 * N + 1) ^ 4 *
      (E.image (fun x => blockGridIndex ρ
        (blockShear (c x) (r x) (blockGridPoint ρ (p x))))).card) ∧
    ((E.image (fun x => blockGridIndex ρ
        (blockShear (c x) (r x) (blockGridPoint ρ (p x))))).card ≤
      (2 * N + 1) ^ 4 *
      (E.image (fun x => blockGridIndex ρ (blockShear (c x) (r x) (p x)))).card) := by
  constructor
  · apply grid_image_card_le_of_close
    intro x hx k
    exact blockShear_rounding_bins_close hρ hC (hc x hx) (hr x hx) N hN (p x) k
  · apply grid_image_card_le_of_close
    intro x hx k
    rw [abs_sub_comm]
    exact blockShear_rounding_bins_close hρ hC (hc x hx) (hr x hx) N hN (p x) k

end Submission.Obl.br3_selected_profile_affine_block_laws
