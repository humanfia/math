/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/AnchoredGrid.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/AnchoredGrid.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 498fcf6cac4ae18827cb8f6d7c6ad88edd726f24.
Source: Submission/Obl/br3_transport_of_cap_bounds/AnchoredGrid.lean.
Relocated into o080; original provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.LineGrid

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open scoped BigOperators

/-- Observe position at the lower endpoint of the observed time cell. -/
noncomputable def anchoredPointCell {d : ℕ} (δ c : ℝ) (V A : Fin d → ℝ) :
    ℤ × (Fin d → ℤ) :=
  (⌊c / δ⌋, fun k => ⌊(A k + (δ * (⌊c / δ⌋ : ℝ)) * V k) / δ⌋)

lemma anchoredPointCell_determined_by_time {d : ℕ} (δ c c' : ℝ)
    (V A : Fin d → ℝ) (ht : ⌊c / δ⌋ = ⌊c' / δ⌋) :
    anchoredPointCell δ c V A = anchoredPointCell δ c' V A := by
  simp only [anchoredPointCell, ht]

lemma anchoredPointCell_eq_iff_time {d : ℕ} (δ c c' : ℝ) (V A : Fin d → ℝ) :
    anchoredPointCell δ c V A = anchoredPointCell δ c' V A ↔ ⌊c / δ⌋ = ⌊c' / δ⌋ := by
  exact ⟨fun h => congrArg Prod.fst h, anchoredPointCell_determined_by_time δ c c' V A⟩

lemma anchoredPointCell_image_card_eq_time {α : Type*} {d : ℕ}
    (E : Finset α) (δ : ℝ) (c : α → ℝ) (V A : Fin d → ℝ) :
    (E.image (fun x => anchoredPointCell δ (c x) V A)).card =
      (E.image (fun x => ⌊c x / δ⌋)).card := by
  classical
  let f : ℤ → ℤ × (Fin d → ℤ) :=
    fun q => (q, fun k => ⌊(A k + (δ * (q : ℝ)) * V k) / δ⌋)
  have hf : Function.Injective f := by
    intro a b hab
    exact congrArg Prod.fst hab
  calc
    _ = ((E.image (fun x => ⌊c x / δ⌋)).image f).card := by
      rw [Finset.image_image]
      rfl
    _ = _ := Finset.card_image_of_injective _ hf

/-- With bounded velocity, moving from the physical time to the cell anchor
changes position bins by a fixed integer radius. -/
lemma physical_anchored_position_bins_close {d : ℕ} {δ c : ℝ} (hδ : 0 < δ)
    (V A : Fin d → ℝ) (N : ℕ) (hV : ∀ k, |V k| ≤ (N : ℝ)) (k : Fin d) :
    |(physicalPointCell δ c (fun l => A l + c * V l)).2 k -
      (anchoredPointCell δ c V A).2 k| ≤ (N : ℤ) := by
  have ht : |c - δ * (⌊c / δ⌋ : ℝ)| ≤ δ :=
    Submission.Lib.BR3ScalarExpansion.dist_floor_bin_le hδ c
  have hraw : |(A k + c * V k) - (A k + (δ * (⌊c / δ⌋ : ℝ)) * V k)| ≤
      (N : ℝ) * δ := by
    calc
      _ = |(c - δ * (⌊c / δ⌋ : ℝ)) * V k| := congrArg abs (by ring)
      _ = |c - δ * (⌊c / δ⌋ : ℝ)| * |V k| := abs_mul _ _
      _ ≤ δ * (N : ℝ) := mul_le_mul ht (hV k) (abs_nonneg _) hδ.le
      _ = _ := mul_comm _ _
  have hclose : |(A k + c * V k) / δ -
      (A k + (δ * (⌊c / δ⌋ : ℝ)) * V k) / δ| ≤ (N : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hδ]
    exact (div_le_iff₀ hδ).mpr hraw
  have hh := Finset.mem_Icc.mp (floor_mem_integer_neighbors N hclose)
  change |⌊(A k + c * V k) / δ⌋ -
    ⌊(A k + (δ * (⌊c / δ⌋ : ℝ)) * V k) / δ⌋| ≤ (N : ℤ)
  rw [abs_le]
  constructor <;> omega

/-- Spatial neighbors with the time cell held exactly fixed. -/
def pointCellNeighbors {d : ℕ} (q : ℤ × (Fin d → ℤ)) (N : ℕ) :
    Finset (ℤ × (Fin d → ℤ)) :=
  (integerGridNeighbors q.2 N).image (fun z => (q.1, z))

lemma card_pointCellNeighbors {d : ℕ} (q : ℤ × (Fin d → ℤ)) (N : ℕ) :
    (pointCellNeighbors q N).card = (2 * N + 1) ^ d := by
  rw [pointCellNeighbors, Finset.card_image_of_injective]
  · exact card_integerGridNeighbors _ _
  · intro a b hab
    exact congrArg Prod.snd hab

lemma mem_pointCellNeighbors_of_close {d : ℕ} {p q : ℤ × (Fin d → ℤ)}
    (N : ℕ) (ht : p.1 = q.1) (hx : ∀ k, |p.2 k - q.2 k| ≤ (N : ℤ)) :
    p ∈ pointCellNeighbors q N := by
  apply Finset.mem_image.mpr
  exact ⟨p.2, mem_integerGridNeighbors_of_abs_le hx, Prod.ext ht.symm rfl⟩

lemma pointCell_fiber_card_le_of_close {α : Type*} {d : ℕ}
    (E : Finset α) (f g : α → ℤ × (Fin d → ℤ)) (N : ℕ)
    (ht : ∀ x ∈ E, (f x).1 = (g x).1)
    (hx : ∀ x ∈ E, ∀ k, |(f x).2 k - (g x).2 k| ≤ (N : ℤ))
    (q : ℤ × (Fin d → ℤ)) :
    ((E.filter (fun x => g x = q)).image f).card ≤ (2 * N + 1) ^ d := by
  classical
  have hsub : (E.filter (fun x => g x = q)).image f ⊆ pointCellNeighbors q N := by
    intro b hb
    obtain ⟨x, hxmem, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hxE, hxq⟩ := Finset.mem_filter.mp hxmem
    apply mem_pointCellNeighbors_of_close N
    · simpa only [hxq] using ht x hxE
    · simpa only [hxq] using hx x hxE
  simpa only [card_pointCellNeighbors] using Finset.card_le_card hsub

lemma pointCell_image_card_le_of_close {α : Type*} {d : ℕ}
    (E : Finset α) (f g : α → ℤ × (Fin d → ℤ)) (N : ℕ)
    (ht : ∀ x ∈ E, (f x).1 = (g x).1)
    (hx : ∀ x ∈ E, ∀ k, |(f x).2 k - (g x).2 k| ≤ (N : ℤ)) :
    (E.image f).card ≤ (2 * N + 1) ^ d * (E.image g).card := by
  classical
  have hsub : E.image f ⊆ (E.image g).biUnion (fun q => pointCellNeighbors q N) := by
    intro b hb
    obtain ⟨x, hxE, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_biUnion.mpr ⟨g x, Finset.mem_image_of_mem g hxE,
      mem_pointCellNeighbors_of_close N (ht x hxE) (hx x hxE)⟩
  calc
    _ ≤ ((E.image g).biUnion (fun q => pointCellNeighbors q N)).card := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ E.image g, (pointCellNeighbors q N).card := Finset.card_biUnion_le
    _ = _ := by simp [card_pointCellNeighbors, mul_comm]

/-- Anchored and physical observations determine one another up to bounded
spatial ambiguity, on every finite retained population. -/
lemma physical_anchored_support_comparison {α : Type*} {d : ℕ}
    (E : Finset α) (c : α → ℝ) (V A : α → Fin d → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (N : ℕ) (hV : ∀ x ∈ E, ∀ k, |V x k| ≤ (N : ℝ)) :
    ((E.image (fun x => physicalPointCell δ (c x) (fun k => A x k + c x * V x k))).card ≤
      (2 * N + 1) ^ d * (E.image (fun x => anchoredPointCell δ (c x) (V x) (A x))).card) ∧
    ((E.image (fun x => anchoredPointCell δ (c x) (V x) (A x))).card ≤
      (2 * N + 1) ^ d *
      (E.image (fun x => physicalPointCell δ (c x) (fun k => A x k + c x * V x k))).card) := by
  constructor
  · apply pointCell_image_card_le_of_close
    · intro x hx
      rfl
    · intro x hx k
      exact physical_anchored_position_bins_close hδ (V x) (A x) N (hV x hx) k
  · apply pointCell_image_card_le_of_close
    · intro x hx
      rfl
    · intro x hx k
      rw [abs_sub_comm]
      exact physical_anchored_position_bins_close hδ (V x) (A x) N (hV x hx) k

/-- On an exact particle fiber, physical point-cell count costs only a fixed
factor beyond its time-cell count. -/
lemma particle_physical_support_le_time {α : Type*} {d : ℕ}
    (E : Finset α) (c : α → ℝ) (V A : Fin d → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (N : ℕ) (hV : ∀ k, |V k| ≤ (N : ℝ)) :
    (E.image (fun x => physicalPointCell δ (c x) (fun k => A k + c x * V k))).card ≤
      (2 * N + 1) ^ d * (E.image (fun x => ⌊c x / δ⌋)).card := by
  have hh := (physical_anchored_support_comparison E c (fun _ => V) (fun _ => A)
    hδ N (fun _ _ => hV)).1
  rwa [anchoredPointCell_image_card_eq_time] at hh

end Submission.Obl.br3_selected_profile_affine_block_laws
