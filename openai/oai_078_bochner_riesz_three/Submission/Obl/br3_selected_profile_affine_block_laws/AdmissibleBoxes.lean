/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/AdmissibleBoxes.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/AdmissibleBoxes.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 498fcf6cac4ae18827cb8f6d7c6ad88edd726f24.
Source: Submission/Obl/br3_transport_of_cap_bounds/AdmissibleBoxes.lean.
Relocated into o080; original provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ShearGrid

namespace Submission.Obl.br3_selected_profile_affine_block_laws

/-- A diagonal change of box widths. -/
def boxDilation (s : Fin 4 → ℝ) (p : Fin 4 → ℝ) : Fin 4 → ℝ := fun k => s k * p k

noncomputable def normalizedBoxShear (s : Fin 4 → ℝ) (c r : ℝ)
    (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun k => blockShear c r (boxDilation s p) k / s k

/-- The four admissible depth inequalities are exactly the four elementary
side-length comparisons needed to move the time and normal labels. -/
lemma blockShear_anisotropic_bound {s : Fin 4 → ℝ} {c r δ : ℝ}
    (hs : ∀ k, 0 < s k) (hδ : 0 ≤ δ)
    (hcX : |c| * s 0 ≤ s 1) (hrX : |r| * s 0 ≤ s 2)
    (hcW : |c| * s 2 ≤ s 3) (hrY : |r| * s 1 ≤ s 3)
    (p : Fin 4 → ℝ) (hp : ∀ k, |p k| ≤ δ * s k) :
    ∀ k, |blockShear c r p k| ≤ 4 * δ * s k := by
  have hmul (a : ℝ) (j k : Fin 4) (ha : |a| * s j ≤ s k) :
      |a * p j| ≤ δ * s k := by
    calc
      _ = |a| * |p j| := abs_mul _ _
      _ ≤ |a| * (δ * s j) := mul_le_mul_of_nonneg_left (hp j) (abs_nonneg _)
      _ = δ * (|a| * s j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ha hδ
  have hcr : |c * r| * s 0 ≤ s 3 := by
    calc
      _ = |c| * (|r| * s 0) := by rw [abs_mul]; ring
      _ ≤ |c| * s 2 := mul_le_mul_of_nonneg_left hrX (abs_nonneg _)
      _ ≤ _ := hcW
  intro k
  fin_cases k
  · change |p 0| ≤ 4 * δ * s 0
    exact (hp 0).trans (by nlinarith [mul_nonneg hδ (hs 0).le])
  · change |p 1 + c * p 0| ≤ 4 * δ * s 1
    exact ((abs_add_le _ _).trans (add_le_add (hp 1) (hmul c 0 1 hcX))).trans
      (by nlinarith [mul_nonneg hδ (hs 1).le])
  · change |p 2 + r * p 0| ≤ 4 * δ * s 2
    exact ((abs_add_le _ _).trans (add_le_add (hp 2) (hmul r 0 2 hrX))).trans
      (by nlinarith [mul_nonneg hδ (hs 2).le])
  · change |p 3 + c * p 2 + r * p 1 + c * r * p 0| ≤ 4 * δ * s 3
    calc
      _ ≤ |p 3 + c * p 2 + r * p 1| + |c * r * p 0| := abs_add_le _ _
      _ ≤ (|p 3| + |c * p 2| + |r * p 1|) + |c * r * p 0| := by
        gcongr
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (δ * s 3 + δ * s 3 + δ * s 3) + δ * s 3 :=
        add_le_add (add_le_add (add_le_add (hp 3) (hmul c 2 3 hcW))
          (hmul r 1 3 hrY)) (hmul (c * r) 0 3 hcr)
      _ = _ := by ring

lemma normalizedBoxShear_bound {s : Fin 4 → ℝ} {c r δ : ℝ}
    (hs : ∀ k, 0 < s k) (hδ : 0 ≤ δ)
    (hcX : |c| * s 0 ≤ s 1) (hrX : |r| * s 0 ≤ s 2)
    (hcW : |c| * s 2 ≤ s 3) (hrY : |r| * s 1 ≤ s 3)
    (p : Fin 4 → ℝ) (hp : ∀ k, |p k| ≤ δ) :
    ∀ k, |normalizedBoxShear s c r p k| ≤ 4 * δ := by
  have hh := blockShear_anisotropic_bound hs hδ hcX hrX hcW hrY (boxDilation s p) ?_
  · intro k
    change |blockShear c r (boxDilation s p) k / s k| ≤ _
    rw [abs_div, abs_of_pos (hs k)]
    exact (div_le_iff₀ (hs k)).mpr (hh k)
  · intro k
    dsimp only [boxDilation]
    rw [abs_mul, abs_of_pos (hs k), mul_comm δ]
    exact mul_le_mul_of_nonneg_left (hp k) (hs k).le

lemma normalizedBoxShear_sub (s : Fin 4 → ℝ) (c r : ℝ) (p q : Fin 4 → ℝ) :
    normalizedBoxShear s c r (p - q) = normalizedBoxShear s c r p - normalizedBoxShear s c r q := by
  have hbox : boxDilation s (p - q) = boxDilation s p - boxDilation s q := by
    ext k
    simp only [boxDilation, Pi.sub_apply, mul_sub]
  ext k
  change blockShear c r (boxDilation s (p - q)) k / s k = _
  rw [hbox, blockShear_sub]
  simp only [Pi.sub_apply, sub_div, normalizedBoxShear]

lemma normalizedBoxShear_lipschitz {s : Fin 4 → ℝ} {c r δ : ℝ}
    (hs : ∀ k, 0 < s k) (hδ : 0 ≤ δ)
    (hcX : |c| * s 0 ≤ s 1) (hrX : |r| * s 0 ≤ s 2)
    (hcW : |c| * s 2 ≤ s 3) (hrY : |r| * s 1 ≤ s 3)
    (p q : Fin 4 → ℝ) (hpq : ∀ k, |p k - q k| ≤ δ) :
    ∀ k, |normalizedBoxShear s c r p k - normalizedBoxShear s c r q k| ≤ 4 * δ := by
  have hh := normalizedBoxShear_bound hs hδ hcX hrX hcW hrY (p - q) hpq
  rwa [normalizedBoxShear_sub] at hh

/-- An admissible box change preserves physical/canonical grid observations
up to four bins in each coordinate, independently of the four box widths. -/
lemma normalizedBoxShear_rounding_bins_close {s : Fin 4 → ℝ} {c r ρ : ℝ}
    (hs : ∀ k, 0 < s k) (hρ : 0 < ρ)
    (hcX : |c| * s 0 ≤ s 1) (hrX : |r| * s 0 ≤ s 2)
    (hcW : |c| * s 2 ≤ s 3) (hrY : |r| * s 1 ≤ s 3)
    (p : Fin 4 → ℝ) (k : Fin 4) :
    |blockGridIndex ρ (normalizedBoxShear s c r p) k -
      blockGridIndex ρ (normalizedBoxShear s c r (blockGridPoint ρ p)) k| ≤ (4 : ℤ) := by
  have hh := normalizedBoxShear_lipschitz hs hρ.le hcX hrX hcW hrY p
    (blockGridPoint ρ p) (blockGridPoint_error hρ p) k
  have hreal : |normalizedBoxShear s c r p k / ρ -
      normalizedBoxShear s c r (blockGridPoint ρ p) k / ρ| ≤ (4 : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hρ]
    exact (div_le_iff₀ hρ).mpr hh
  have hb := Finset.mem_Icc.mp (floor_mem_integer_neighbors 4 hreal)
  change |⌊normalizedBoxShear s c r p k / ρ⌋ -
    ⌊normalizedBoxShear s c r (blockGridPoint ρ p) k / ρ⌋| ≤ (4 : ℤ)
  rw [abs_le]
  constructor <;> omega

lemma normalizedBoxShear_support_comparison {α : Type*}
    (E : Finset α) (p : α → Fin 4 → ℝ) (s : Fin 4 → ℝ) (c r : α → ℝ)
    (hs : ∀ k, 0 < s k) {ρ : ℝ} (hρ : 0 < ρ)
    (hcX : ∀ x ∈ E, |c x| * s 0 ≤ s 1) (hrX : ∀ x ∈ E, |r x| * s 0 ≤ s 2)
    (hcW : ∀ x ∈ E, |c x| * s 2 ≤ s 3) (hrY : ∀ x ∈ E, |r x| * s 1 ≤ s 3) :
    ((E.image (fun x => blockGridIndex ρ (normalizedBoxShear s (c x) (r x) (p x)))).card ≤
      9 ^ 4 * (E.image (fun x => blockGridIndex ρ
        (normalizedBoxShear s (c x) (r x) (blockGridPoint ρ (p x))))).card) ∧
    ((E.image (fun x => blockGridIndex ρ
        (normalizedBoxShear s (c x) (r x) (blockGridPoint ρ (p x))))).card ≤
      9 ^ 4 * (E.image (fun x => blockGridIndex ρ (normalizedBoxShear s (c x) (r x) (p x)))).card) := by
  constructor
  · apply grid_image_card_le_of_close (N := 4)
    intro x hx k
    exact normalizedBoxShear_rounding_bins_close hs hρ (hcX x hx) (hrX x hx)
      (hcW x hx) (hrY x hx) (p x) k
  · apply grid_image_card_le_of_close (N := 4)
    intro x hx k
    rw [abs_sub_comm]
    exact normalizedBoxShear_rounding_bins_close hs hρ (hcX x hx) (hrX x hx)
      (hcW x hx) (hrY x hx) (p x) k

/-- The scalar power comparison used by each admissible edge. -/
lemma admissible_rpow_side_bound {ε a clock source target : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (ha : |a| ≤ ε ^ clock)
    (hdepth : target - source ≤ clock) : |a| * ε ^ source ≤ ε ^ target := by
  calc
    _ ≤ ε ^ clock * ε ^ source := mul_le_mul_of_nonneg_right ha (Real.rpow_pos_of_pos hε _).le
    _ = ε ^ (clock + source) := (Real.rpow_add hε clock source).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)

lemma admissible_rpow_box_comparisons {ε c r v m : ℝ} (L : Fin 4 → ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hc : |c| ≤ ε ^ v) (hr : |r| ≤ ε ^ (m * v))
    (hYX : L 1 - L 0 ≤ v) (hWX : L 2 - L 0 ≤ m * v)
    (hZW : L 3 - L 2 ≤ v) (hZY : L 3 - L 1 ≤ m * v) :
    (|c| * ε ^ L 0 ≤ ε ^ L 1) ∧ (|r| * ε ^ L 0 ≤ ε ^ L 2) ∧
      (|c| * ε ^ L 2 ≤ ε ^ L 3) ∧ (|r| * ε ^ L 1 ≤ ε ^ L 3) := by
  exact ⟨admissible_rpow_side_bound hε hε1 hc hYX,
    admissible_rpow_side_bound hε hε1 hr hWX,
    admissible_rpow_side_bound hε hε1 hc hZW,
    admissible_rpow_side_bound hε hε1 hr hZY⟩

/-- At every admissible depth tuple, changing labels within their cells is
uniformly Lipschitz after normalizing the four data widths. -/
lemma admissible_rpow_shear_lipschitz {ε c r v m δ : ℝ} (L : Fin 4 → ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 ≤ δ)
    (hc : |c| ≤ ε ^ v) (hr : |r| ≤ ε ^ (m * v))
    (hYX : L 1 - L 0 ≤ v) (hWX : L 2 - L 0 ≤ m * v)
    (hZW : L 3 - L 2 ≤ v) (hZY : L 3 - L 1 ≤ m * v)
    (p q : Fin 4 → ℝ) (hpq : ∀ k, |p k - q k| ≤ δ) :
    ∀ k, |normalizedBoxShear (fun j => ε ^ L j) c r p k -
      normalizedBoxShear (fun j => ε ^ L j) c r q k| ≤ 4 * δ := by
  obtain ⟨h1, h2, h3, h4⟩ := admissible_rpow_box_comparisons L hε hε1 hc hr hYX hWX hZW hZY
  exact normalizedBoxShear_lipschitz (fun _ => Real.rpow_pos_of_pos hε _) hδ h1 h2 h3 h4 p q hpq

end Submission.Obl.br3_selected_profile_affine_block_laws
