/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ComplexGrid.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ComplexGrid.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 498fcf6cac4ae18827cb8f6d7c6ad88edd726f24.
Source: Submission/Obl/br3_transport_of_cap_bounds/ComplexGrid.lean.
Relocated into o080; original provenance comments retained.
-/

import Submission.Lib.BR3Transport

/-! Isotropic particle cells for the finite normalization of transport tables. -/

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open scoped BigOperators

/-- The two integer coordinates of the isotropic square containing `z`. -/
noncomputable def complexCell (s : ℝ) (z : ℂ) : ℤ × ℤ :=
  (⌊z.re / s⌋, ⌊z.im / s⌋)

/-- The lower corner of an isotropic square. -/
noncomputable def complexCellCenter (s : ℝ) (q : ℤ × ℤ) : ℂ :=
  ⟨s * q.1, s * q.2⟩

/-- The cell-normalized particle always lies in the fixed complex disk of
radius two, without any assumption on the original domain bound. -/
lemma norm_complexCell_normalize_le_two {s : ℝ} (hs : 0 < s) (z : ℂ) :
    ‖s⁻¹ • (z - complexCellCenter s (complexCell s z))‖ ≤ 2 := by
  have hre : (s⁻¹ • (z - complexCellCenter s (complexCell s z))).re =
      Int.fract (z.re / s) := by
    simp only [complexCell, complexCellCenter, Complex.smul_re, Complex.sub_re,
      smul_eq_mul, Int.fract]
    field_simp [hs.ne']
  have him : (s⁻¹ • (z - complexCellCenter s (complexCell s z))).im =
      Int.fract (z.im / s) := by
    simp only [complexCell, complexCellCenter, Complex.smul_im, Complex.sub_im,
      smul_eq_mul, Int.fract]
    field_simp [hs.ne']
  have hh := Complex.norm_le_abs_re_add_abs_im
    (s⁻¹ • (z - complexCellCenter s (complexCell s z)))
  rw [hre, him, abs_of_nonneg (Int.fract_nonneg _),
    abs_of_nonneg (Int.fract_nonneg _)] at hh
  linarith [Int.fract_lt_one (z.re / s), Int.fract_lt_one (z.im / s)]

/-- Integer floor preserves an integer-radius interval. -/
lemma floor_mem_integer_neighbors {x y : ℝ} (N : ℕ) (h : |x - y| ≤ N) :
    ⌊x⌋ ∈ Finset.Icc (⌊y⌋ - (N : ℤ)) (⌊y⌋ + (N : ℤ)) := by
  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
  · have hh : y - (N : ℝ) ≤ x := by linarith [(abs_le.mp h).1]
    simpa only [Int.floor_sub_natCast] using Int.floor_mono hh
  · have hh : x ≤ y + (N : ℝ) := by linarith [(abs_le.mp h).2]
    simpa only [Int.floor_add_natCast] using Int.floor_mono hh

/-- A fixed finite neighborhood of an isotropic grid square. -/
def complexCellNeighbors (q : ℤ × ℤ) (N : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (q.1 - (N : ℤ)) (q.1 + (N : ℤ)) ×ˢ
    Finset.Icc (q.2 - (N : ℤ)) (q.2 + (N : ℤ))

lemma card_complexCellNeighbors (q : ℤ × ℤ) (N : ℕ) :
    (complexCellNeighbors q N).card = (2 * N + 1) ^ 2 := by
  simp only [complexCellNeighbors, Finset.card_product, Int.card_Icc]
  have h1 : q.1 + (N : ℤ) + 1 - (q.1 - N) = ((2 * N + 1 : ℕ) : ℤ) := by omega
  have h2 : q.2 + (N : ℤ) + 1 - (q.2 - N) = ((2 * N + 1 : ℕ) : ℤ) := by omega
  rw [h1, h2]
  simp only [Int.toNat_natCast, pow_two]

/-- Euclidean closeness bounds both integer coordinates of the grid cell. -/
lemma complexCell_mem_neighbors {s : ℝ} (hs : 0 < s) {z w : ℂ} (N : ℕ)
    (hz : ‖z - w‖ ≤ N * s) :
    complexCell s z ∈ complexCellNeighbors (complexCell s w) N := by
  refine Finset.mem_product.mpr ⟨?_, ?_⟩
  · apply floor_mem_integer_neighbors
    rw [← sub_div, abs_div, abs_of_pos hs]
    apply (div_le_iff₀ hs).mpr
    exact (Complex.abs_re_le_norm (z - w)).trans hz
  · apply floor_mem_integer_neighbors
    rw [← sub_div, abs_div, abs_of_pos hs]
    apply (div_le_iff₀ hs).mpr
    exact (Complex.abs_im_le_norm (z - w)).trans hz

/-- An isotropic rectangle in any unit complex frame lies in a disk of twice
its coordinate radius. -/
lemma norm_le_two_mul_of_frame_bounds {z r : ℂ} {s : ℝ} (hr : ‖r‖ = 1)
    (hre : |(z * r).re| ≤ s) (him : |(z * r).im| ≤ s) : ‖z‖ ≤ 2 * s := by
  have hnorm : ‖z * r‖ = ‖z‖ := by rw [norm_mul, hr, mul_one]
  calc
    ‖z‖ = ‖z * r‖ := hnorm.symm
    _ ≤ |(z * r).re| + |(z * r).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ s + s := add_le_add hre him
    _ = 2 * s := by ring

/-- The particle cells meeting one target column have bounded cardinality,
uniformly in scale, orientation, and the original particle alphabet. -/
lemma target_particle_cells_card_le {ι : Type*} (P : Finset ι)
    (V A : ι → ℂ) (z w r : ℂ) {s c : ℝ} (hs : 0 < s)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hr : ‖r‖ = 1)
    (hcompat : ∀ i ∈ P,
      |((V i - z) * r).re| ≤ s ∧ |((V i - z) * r).im| ≤ s ∧
      |((A i + c • V i - w) * r).re| ≤ s ∧
      |((A i + c • V i - w) * r).im| ≤ s) :
    (P.image (fun i => (complexCell s (V i), complexCell s (A i)))).card ≤ 2025 := by
  classical
  let S : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
    complexCellNeighbors (complexCell s z) 2 ×ˢ
      complexCellNeighbors (complexCell s (w - c • z)) 4
  have hsub : P.image (fun i => (complexCell s (V i), complexCell s (A i))) ⊆ S := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hv1, hv2, hx1, hx2⟩ := hcompat i hi
    have hv : ‖V i - z‖ ≤ 2 * s := norm_le_two_mul_of_frame_bounds hr hv1 hv2
    have hx : ‖A i + c • V i - w‖ ≤ 2 * s := norm_le_two_mul_of_frame_bounds hr hx1 hx2
    have ha : ‖A i - (w - c • z)‖ ≤ 4 * s := by
      have hid : A i - (w - c • z) = (A i + c • V i - w) - c • (V i - z) := by
        simp only [Algebra.smul_def]
        ring
      rw [hid]
      calc
        _ ≤ ‖A i + c • V i - w‖ + ‖c • (V i - z)‖ := norm_sub_le _ _
        _ = ‖A i + c • V i - w‖ + c * ‖V i - z‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc.1]
        _ ≤ 2 * s + 2 * s := add_le_add hx (by
          calc
            c * ‖V i - z‖ ≤ ‖V i - z‖ := mul_le_of_le_one_left (norm_nonneg _) hc.2
            _ ≤ 2 * s := hv)
        _ = _ := by ring
    exact Finset.mem_product.mpr ⟨complexCell_mem_neighbors hs 2 hv,
      complexCell_mem_neighbors hs 4 ha⟩
  calc
    _ ≤ S.card := Finset.card_le_card hsub
    _ = 2025 := by
      simp only [S, Finset.card_product, card_complexCellNeighbors]
      norm_num

end Submission.Obl.br3_selected_profile_affine_block_laws
