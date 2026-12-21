import Submission.Obl.k4_narrow_projected_row_parents.RowField
import Submission.Obl.k4_narrow_projected_row_parents.Witness
import Submission.Obl.k4_general_parent_projected_layers.Support.MeshProjection
import Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing.ShortSegments

namespace Submission.Obl.k4_narrow_projected_row_parents

open MeasureTheory Set
open Submission.Obl.k4_general_parent_projected_layers

/-- A full-time moving interval controls the transverse trajectory slope. -/
theorem slope_bound_of_projected_interval (b : Fin 6 → ℝ) (u v D : ℝ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, |b 1 + t * b 4 - u - t * v| ≤ D) :
    |b 4 - v| ≤ 2 * D := by
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  have hs := Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing.affine_slope_bound
    (m := b 4 - v) (d := b 1 - u) (s := 0) (e := 1) (by norm_num)
    (by simpa using h0) (by convert h1 using 1; congr 1; ring)
  simpa using hs

/-- Short lists of original transverse slopes become short lists of the
normalized transverse velocity. The velocity-bin error is paid at this step. -/
theorem normalized_slope_lists {g ξ E D c₃ c₄ : ℝ}
    (hg : 0 < g) (hE : 0 < E)
    (hsmall : D + |c₄| * ξ ≤ g * E) (j : ℤ) (V : Finset ℝ) :
    ∃ L : Finset ℤ, (L.card : ℝ) ≤ 6 * V.card ∧
      ∀ v ∈ V, ∀ b₃ b₄ : ℝ, |b₃ - (j : ℝ) * ξ| ≤ ξ → |b₄ - v| ≤ D →
        ⌊((b₄ - c₃ - c₄ * b₃) / g) / E⌋ ∈ L := by
  classical
  have hlocal (v : ℝ) : ∃ F : Finset ℤ, (F.card : ℝ) ≤ 6 ∧
      ∀ y : ℝ, |y - (v - c₃ - c₄ * ((j : ℝ) * ξ)) / g| ≤ E → ⌊y / E⌋ ∈ F := by
    obtain ⟨F, hF, hcover⟩ := interval_mesh_cover hE hE.le
      ((v - c₃ - c₄ * ((j : ℝ) * ξ)) / g)
    refine ⟨F, ?_, hcover⟩
    have hid : 4 * E / E + 2 = 6 := by field_simp; norm_num
    rwa [hid] at hF
  choose F hF hcover using hlocal
  refine ⟨V.biUnion F, ?_, ?_⟩
  · calc ((V.biUnion F).card : ℝ) ≤ ∑ v ∈ V, ((F v).card : ℝ) := by
           exact_mod_cast Finset.card_biUnion_le
         _ ≤ ∑ _v ∈ V, (6 : ℝ) := Finset.sum_le_sum fun v _ => hF v
         _ = 6 * V.card := by simp [mul_comm]
  · intro v hv b₃ b₄ hvel hslope
    apply Finset.mem_biUnion.mpr
    refine ⟨v, hv, hcover v _ ?_⟩
    have hid : (b₄ - c₃ - c₄ * b₃) / g - (v - c₃ - c₄ * ((j : ℝ) * ξ)) / g =
        ((b₄ - v) - c₄ * (b₃ - (j : ℝ) * ξ)) / g := by ring
    rw [hid, abs_div, abs_of_pos hg, div_le_iff₀ hg]
    calc |(b₄ - v) - c₄ * (b₃ - (j : ℝ) * ξ)|
        ≤ |b₄ - v| + |c₄| * |b₃ - (j : ℝ) * ξ| := by
          simpa only [sub_eq_add_neg, abs_neg, abs_mul] using
            abs_add_le (b₄ - v) (-(c₄ * (b₃ - (j : ℝ) * ξ)))
      _ ≤ D + |c₄| * ξ := add_le_add hslope (mul_le_mul_of_nonneg_left hvel (abs_nonneg _))
      _ ≤ E * g := by simpa only [mul_comm] using hsmall

variable {α : Type} [MeasurableSpace α]

/-- The frozen projected slice controls every assigned line's transverse slope. -/
theorem Model.Slice.slope_bound {cfg : Model α} {wide : Bool} {L a m s : ℝ}
    {τ : ℕ → ℕ} {H : ℕ → ℝ} {ρ' : ℕ → Measure (α × ℝ)}
    {β : ℕ → ℝ → ℝ} {n' : ℕ → ℝ → ℕ}
    {C : (k : ℕ) → (s : ℝ) → Fin (n' k s) → Set α}
    {tag : (k : ℕ) → (s : ℝ) → Fin (n' k s) → Fin 2 → ℤ}
    {u v : (k : ℕ) → (s : ℝ) → Fin (n' k s) → ℝ}
    {G : (k : ℕ) → (s : ℝ) → Fin (n' k s) → MvPolynomial (Fin 2) ℝ}
    {k : ℕ} (h : Slice cfg wide L a m τ H ρ' β n' C tag u v G k s)
    {i : Fin (n' k s)} {l : α} (hl : l ∈ C k s i) :
    |cfg.b (τ k) l 4 - v k s i| ≤ 2 * H k * β k s := by
  obtain ⟨-, -, -, -, -, hlabels, -⟩ := h
  have hf := (hlabels i).2.2.2.1 l hl
  have hb := slope_bound_of_projected_interval (cfg.b (τ k) l) (u k s i) (v k s i)
    (H k * β k s) (fun t ht => (hf.2.2 t ht).1)
  simpa only [mul_assoc] using hb

end Submission.Obl.k4_narrow_projected_row_parents
