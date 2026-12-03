/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/FrameGridRecovery.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/FrameGridRecovery.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
Source: Submission/Obl/br3_transport_of_cap_bounds/FrameGridRecovery.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ObservationInformation
import Submission.Obl.br3_selected_profile_affine_block_laws.MixedInformation

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open MeasureTheory
open scoped Classical

/-- Allow the factor two introduced by rounding each admissible box width
to a dyadic width. The product term then has factor four. -/
lemma blockShear_anisotropic_bound_two {s : Fin 4 → ℝ} {c r δ : ℝ}
    (hs : ∀ k, 0 < s k) (hδ : 0 ≤ δ)
    (hcX : |c| * s 0 ≤ 2 * s 1) (hrX : |r| * s 0 ≤ 2 * s 2)
    (hcW : |c| * s 2 ≤ 2 * s 3) (hrY : |r| * s 1 ≤ 2 * s 3)
    (p : Fin 4 → ℝ) (hp : ∀ k, |p k| ≤ δ * s k) :
    ∀ k, |blockShear c r p k| ≤ 9 * δ * s k := by
  have hmul (a : ℝ) (j k : Fin 4) (ha : |a| * s j ≤ 2 * s k) :
      |a * p j| ≤ 2 * δ * s k := by
    calc
      _ = |a| * |p j| := abs_mul _ _
      _ ≤ |a| * (δ * s j) := mul_le_mul_of_nonneg_left (hp j) (abs_nonneg _)
      _ = δ * (|a| * s j) := by ring
      _ ≤ δ * (2 * s k) := mul_le_mul_of_nonneg_left ha hδ
      _ = _ := by ring
  have hcr : |c * r| * s 0 ≤ 4 * s 3 := by
    calc
      _ = |c| * (|r| * s 0) := by rw [abs_mul]; ring
      _ ≤ |c| * (2 * s 2) := mul_le_mul_of_nonneg_left hrX (abs_nonneg _)
      _ = 2 * (|c| * s 2) := by ring
      _ ≤ 2 * (2 * s 3) := mul_le_mul_of_nonneg_left hcW (by norm_num)
      _ = _ := by ring
  have hcrp : |c * r * p 0| ≤ 4 * δ * s 3 := by
    rw [abs_mul]
    calc
      |c * r| * |p 0| ≤ |c * r| * (δ * s 0) :=
        mul_le_mul_of_nonneg_left (hp 0) (abs_nonneg _)
      _ = δ * (|c * r| * s 0) := by ring
      _ ≤ δ * (4 * s 3) := mul_le_mul_of_nonneg_left hcr hδ
      _ = _ := by ring
  intro k
  fin_cases k
  · change |p 0| ≤ 9 * δ * s 0
    exact (hp 0).trans (by nlinarith [mul_nonneg hδ (hs 0).le])
  · change |p 1 + c * p 0| ≤ 9 * δ * s 1
    exact ((abs_add_le _ _).trans (add_le_add (hp 1) (hmul c 0 1 hcX))).trans
      (by nlinarith [mul_nonneg hδ (hs 1).le])
  · change |p 2 + r * p 0| ≤ 9 * δ * s 2
    exact ((abs_add_le _ _).trans (add_le_add (hp 2) (hmul r 0 2 hrX))).trans
      (by nlinarith [mul_nonneg hδ (hs 2).le])
  · change |p 3 + c * p 2 + r * p 1 + c * r * p 0| ≤ 9 * δ * s 3
    calc
      _ ≤ |p 3 + c * p 2 + r * p 1| + |c * r * p 0| := abs_add_le _ _
      _ ≤ (|p 3| + |c * p 2| + |r * p 1|) + |c * r * p 0| := by
        gcongr
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (δ * s 3 + 2 * δ * s 3 + 2 * δ * s 3) + 4 * δ * s 3 :=
        add_le_add (add_le_add (add_le_add (hp 3) (hmul c 2 3 hcW))
          (hmul r 1 3 hrY)) hcrp
      _ = _ := by ring

/-- A grid with four independently specified positive widths. -/
noncomputable def boxGridIndex (s : Fin 4 → ℝ) (p : Fin 4 → ℝ) : Fin 4 → ℤ :=
  fun k => ⌊p k / s k⌋

noncomputable def boxGridPoint (s : Fin 4 → ℝ) (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun k => s k * (boxGridIndex s p k : ℝ)

lemma boxGridPoint_error {s : Fin 4 → ℝ} (hs : ∀ k, 0 < s k)
    (p : Fin 4 → ℝ) (k : Fin 4) : |p k - boxGridPoint s p k| ≤ s k := by
  exact blockGridPoint_error (hs k) p k

/-- The sheared true point and sheared old grid representative meet a
fixed number of new cells. The estimate also applies to the inverse shear. -/
lemma boxShear_rounding_bins_close {s : Fin 4 → ℝ} {c r : ℝ}
    (hs : ∀ k, 0 < s k)
    (hcX : |c| * s 0 ≤ 2 * s 1) (hrX : |r| * s 0 ≤ 2 * s 2)
    (hcW : |c| * s 2 ≤ 2 * s 3) (hrY : |r| * s 1 ≤ 2 * s 3)
    (p : Fin 4 → ℝ) (k : Fin 4) :
    |boxGridIndex s (blockShear c r p) k -
      boxGridIndex s (blockShear c r (boxGridPoint s p)) k| ≤ (9 : ℤ) := by
  have hh := blockShear_anisotropic_bound_two hs zero_le_one hcX hrX hcW hrY
    (p - boxGridPoint s p) (fun j => by simpa using boxGridPoint_error hs p j) k
  rw [blockShear_sub] at hh
  simp only [Pi.sub_apply, mul_one] at hh
  have hreal : |blockShear c r p k / s k -
      blockShear c r (boxGridPoint s p) k / s k| ≤ (9 : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos (hs k)]
    exact (div_le_iff₀ (hs k)).mpr hh
  have hb := Finset.mem_Icc.mp (floor_mem_integer_neighbors 9 hreal)
  change |⌊blockShear c r p k / s k⌋ -
    ⌊blockShear c r (boxGridPoint s p) k / s k⌋| ≤ (9 : ℤ)
  rw [abs_le]
  constructor <;> omega

section Entropy

variable {Ω E : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- Conditional on the refined label, a frame change costs at most the
fixed logarithm of 19^4 cells. The old label may be arbitrarily rare. -/
lemma boxShear_grid_recovery_entropy (μ : Measure Ω) [IsProbabilityMeasure μ]
    (label : Ω → E) (c r : E → ℝ) (s : Fin 4 → ℝ) (hs : ∀ k, 0 < s k)
    (data : Ω → Fin 4 → ℝ)
    (hbox : ∀ ω, (|c (label ω)| * s 0 ≤ 2 * s 1) ∧
      (|r (label ω)| * s 0 ≤ 2 * s 2) ∧ (|c (label ω)| * s 2 ≤ 2 * s 3) ∧
      (|r (label ω)| * s 1 ≤ 2 * s 3)) :
    Submission.Lib.BR3PacketFinite.Information.conditional μ
      (finiteGridTag (fun ω => boxGridIndex s
        (blockShear (c (label ω)) (r (label ω)) (data ω))))
      (fun ω => (finiteGridTag (fun v => boxGridIndex s (data v)) ω, label ω)) ≤
      Real.log ((19 ^ 4 : ℕ) : ℝ) := by
  let f := fun ω => boxGridIndex s (blockShear (c (label ω)) (r (label ω)) (data ω))
  let g := fun ω => boxGridIndex s (data ω)
  let : Nonempty (Finset.univ.image f) := ⟨finiteGridTag f (Classical.choice inferInstance)⟩
  let decode : (Finset.univ.image g) × E → Fin 4 → ℤ := fun q =>
    boxGridIndex s (blockShear (c q.2) (r q.2) (fun k => s k * (q.1.val k : ℝ)))
  apply conditional_le_grid_ambiguity μ (finiteGridTag f)
    (fun ω => (finiteGridTag g ω, label ω)) Subtype.val decode Subtype.val_injective 9
  apply Filter.Eventually.of_forall
  intro ω k
  obtain ⟨h1, h2, h3, h4⟩ := hbox ω
  exact boxShear_rounding_bins_close hs h1 h2 h3 h4 (data ω) k

end Entropy

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
