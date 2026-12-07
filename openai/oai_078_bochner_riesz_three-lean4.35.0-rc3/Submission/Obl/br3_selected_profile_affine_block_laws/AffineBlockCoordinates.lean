/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/AffineBlockCoordinates.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/AffineBlockCoordinates.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 3bbce5cd8932204e7691f3a4f7847bd12acee9b6.
Source: Submission/Obl/br3_transport_of_cap_bounds/AffineBlockCoordinates.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedPrefixData
import Submission.Obl.br3_selected_profile_affine_block_laws.AdmissibleBoxes

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open scoped Classical

/-- Fixed factors make both normalized label increments at most 1/4,
while preserving the common two-parameter shear in all four coordinates. -/
def affineBlockWidths (s t r : ℝ) : Fin 4 → ℝ :=
  ![s, 4 * s * t, 4 * s * r, 16 * s * t * r]

lemma affineBlockWidths_pos {s t r : ℝ} (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) :
    ∀ j, 0 < affineBlockWidths s t r j := by
  intro j
  fin_cases j <;> simp [affineBlockWidths] <;> positivity

lemma normalized_affineBlockShear {s t u : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0)
    (c r : ℝ) (p : Fin 4 → ℝ) :
    normalizedBoxShear (affineBlockWidths s t u) c r p =
      blockShear (c / (4 * t)) (r / (4 * u)) p := by
  ext j
  fin_cases j <;>
    simp [normalizedBoxShear, affineBlockWidths, boxDilation, blockShear] <;>
    field_simp [hs, ht, hu] <;> ring

/-- Center in the actual coarse scalar cells, then normalize the widths. -/
noncomputable def affineBlockResidual (ε : ℝ) (L widths data : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun j => (data j - scalarDepthRepresentative ε (L j) (data j)) / widths j

lemma affineBlockResidual_bound {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (L widths data : Fin 4 → ℝ) (hL : ∀ j, 0 ≤ L j) (hwidth : ∀ j, 8 * ε ^ L j ≤ widths j) :
    ∀ j, |affineBlockResidual ε L widths data j| ≤ 1 / 8 := by
  intro j
  have hpow := Real.rpow_pos_of_pos hε (L j)
  have hwidthpos : 0 < widths j := lt_of_lt_of_le (by positivity) (hwidth j)
  have herr := scalarDepthRepresentative_error ε (L j) (data j)
  have hmesh := parameterDepthLevel_mesh_le hε hε1 (hL j)
  change |(data j - scalarDepthRepresentative ε (L j) (data j)) / widths j| ≤ _
  rw [abs_div, abs_of_nonneg herr.1, abs_of_pos hwidthpos]
  apply (div_le_iff₀ hwidthpos).mpr
  linarith only [herr.2.le.trans hmesh, hwidth j]

lemma affineBlockResidual_round_bound {ε ρ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hρ : 0 < ρ) (hρsmall : ρ ≤ 1 / 8) (L widths data : Fin 4 → ℝ)
    (hL : ∀ j, 0 ≤ L j) (hwidth : ∀ j, 8 * ε ^ L j ≤ widths j) :
    ∀ j, |blockGridPoint ρ (affineBlockResidual ε L widths data) j| ≤ 1 / 4 := by
  intro j
  have hb := affineBlockResidual_bound hε hε1 L widths data hL hwidth j
  have he := blockGridPoint_error hρ (affineBlockResidual ε L widths data) j
  have ht := abs_add_le (affineBlockResidual ε L widths data j)
    (blockGridPoint ρ (affineBlockResidual ε L widths data) j - affineBlockResidual ε L widths data j)
  have heq : affineBlockResidual ε L widths data j +
      (blockGridPoint ρ (affineBlockResidual ε L widths data) j - affineBlockResidual ε L widths data j) =
      blockGridPoint ρ (affineBlockResidual ε L widths data) j := by ring
  rw [heq, abs_sub_comm] at ht
  linarith only [hb, he, ht, hρsmall]

lemma affineBlock_label_bound {t u c r : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hc : |c| ≤ t) (hr : |r| ≤ u) :
    |c / (4 * t)| ≤ 1 / 4 ∧ |r / (4 * u)| ≤ 1 / 4 := by
  constructor
  · rw [abs_div, abs_of_pos (by positivity : 0 < 4 * t)]
    apply (div_le_iff₀ (by positivity : 0 < 4 * t)).mpr
    linarith only [hc]
  · rw [abs_div, abs_of_pos (by positivity : 0 < 4 * u)]
    apply (div_le_iff₀ (by positivity : 0 < 4 * u)).mpr
    linarith only [hr]

/-- The actual canonical post-coordinates use ONE rounded pre-label point. -/
noncomputable def affineBlockCanonicalData (ε ρ t u : ℝ) (L widths data : Fin 4 → ℝ)
    (c r : ℝ) : Fin 4 → ℝ :=
  blockShear (c / (4 * t)) (r / (4 * u))
    (blockGridPoint ρ (affineBlockResidual ε L widths data))

lemma affineBlockCanonicalData_bound {ε ρ t u c r : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hρ : 0 < ρ) (hρsmall : ρ ≤ 1 / 8)
    (ht : 0 < t) (hu : 0 < u) (hc : |c| ≤ t) (hr : |r| ≤ u)
    (L widths data : Fin 4 → ℝ) (hL : ∀ j, 0 ≤ L j) (hwidth : ∀ j, 8 * ε ^ L j ≤ widths j) :
    ∀ j, |affineBlockCanonicalData ε ρ t u L widths data c r j| ≤ 1 := by
  obtain ⟨hc', hr'⟩ := affineBlock_label_bound ht hu hc hr
  have h := blockShear_coordinate_bound (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) hc' hr'
    (blockGridPoint ρ (affineBlockResidual ε L widths data))
    (affineBlockResidual_round_bound hε hε1 hρ hρsmall L widths data hL hwidth)
  intro j
  exact (h j).trans (by norm_num)

/-- The origin is sheared along with the data, so centering preserves
exactly the same normalized shear at every label. -/
lemma centered_normalized_shear (widths data origin : Fin 4 → ℝ)
    (hwidth : ∀ j, widths j ≠ 0) (c r : ℝ) :
    normalizedBoxShear widths c r (fun j => (data j - origin j) / widths j) =
      fun j => (blockShear c r data j - blockShear c r origin j) / widths j := by
  have hd : boxDilation widths (fun j => (data j - origin j) / widths j) = data - origin := by
    ext j
    simp only [boxDilation, Pi.sub_apply]
    field_simp [hwidth j]
  ext j
  unfold normalizedBoxShear
  rw [hd, blockShear_sub]
  rfl

lemma affineBlockCanonicalData_rounding_error {ε ρ t u c r : ℝ}
    (hρ : 0 < ρ) (ht : 0 < t) (hu : 0 < u) (hc : |c| ≤ t) (hr : |r| ≤ u)
    (L widths data : Fin 4 → ℝ) :
    ∀ j, |affineBlockCanonicalData ε ρ t u L widths data c r j -
      blockShear (c / (4 * t)) (r / (4 * u)) (affineBlockResidual ε L widths data) j| ≤ 2 * ρ := by
  obtain ⟨hc', hr'⟩ := affineBlock_label_bound ht hu hc hr
  have h := blockShear_coordinate_lipschitz (by norm_num : (0 : ℝ) ≤ 1 / 4) hρ.le hc' hr'
    (affineBlockResidual ε L widths data) (blockGridPoint ρ (affineBlockResidual ε L widths data))
    (blockGridPoint_error hρ (affineBlockResidual ε L widths data))
  intro j
  rw [abs_sub_comm]
  exact (h j).trans (mul_le_mul_of_nonneg_right (by norm_num) hρ.le)

/-- Every coarser canonical prefix has the same constant ambiguity,
while the canonical symbol remains a function of the rounded point. -/
lemma affineBlockCanonicalData_prefix_bins_close {ε ρ δ t u c r : ℝ}
    (hρ : 0 < ρ) (hρδ : ρ ≤ δ) (ht : 0 < t) (hu : 0 < u) (hc : |c| ≤ t) (hr : |r| ≤ u)
    (L widths data : Fin 4 → ℝ) (j : Fin 4) :
    |⌊affineBlockCanonicalData ε ρ t u L widths data c r j / δ⌋ -
      ⌊blockShear (c / (4 * t)) (r / (4 * u)) (affineBlockResidual ε L widths data) j / δ⌋| ≤ (2 : ℤ) := by
  have hδ : 0 < δ := hρ.trans_le hρδ
  have herror := affineBlockCanonicalData_rounding_error (ε := ε) hρ ht hu hc hr L widths data j
  have hreal : |affineBlockCanonicalData ε ρ t u L widths data c r j / δ -
      blockShear (c / (4 * t)) (r / (4 * u)) (affineBlockResidual ε L widths data) j / δ| ≤ (2 : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hδ]
    apply (div_le_iff₀ hδ).mpr
    exact herror.trans (mul_le_mul_of_nonneg_left hρδ (by norm_num))
  have h := Finset.mem_Icc.mp (floor_mem_integer_neighbors 2 hreal)
  rw [abs_le]
  constructor <;> omega

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
