import Submission.Obl.br3_affine_block_law_closure_rules.LocalPairGeometry
import Submission.Obl.br3_affine_block_law_closure_rules.StripDichotomy

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset

namespace LocalPairChart

variable {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ ρ κ sep : ℝ}
    {D : GroupedBlockLaw r A s σ ρ κ} {q : Fin D.M → Fin D.M → ℝ} {b : ℕ}
    (L : LocalPairChart D q b sep)

noncomputable def parameterStrip (t : ℝ) (ht : |t| ≤ 1) : UnitParameterStrip where
  u := if L.vertical then t else 1
  v := if L.vertical then 1 else t
  c := if L.vertical then D.parameterCorner D.g b L.anchor - t * D.parameterCorner D.e b L.anchor
    else t * D.parameterCorner D.g b L.anchor - D.parameterCorner D.e b L.anchor
  normalized := by
    cases hc : L.vertical <;> simp only [hc, ite_true, Bool.false_eq_true, ite_false, abs_one]
    · exact max_eq_left ht
    · exact max_eq_right ht

theorem in_parameterStrip (hsep : 0 < sep) (hsep1 : sep ≤ 1)
    (hmesh : 1 / (2 : ℝ) ^ b ≤ 1 / 2) (t : ℝ) (ht : |t| ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) (k : Fin D.M) (hk : k ∈ L.pins) (hclose : |L.slope k - t| ≤ α) :
    |(L.parameterStrip t ht).v * D.g k - (L.parameterStrip t ht).u * D.e k -
      (L.parameterStrip t ht).c| ≤ α := by
  have hu0 : L.rawU k ≠ 0 := by
    have hpos := hsep.trans_le (L.separated k hk).1
    exact abs_pos.mp hpos
  have hupper : |L.rawU k| ≤ 1 := by simpa only [u, ite_eq_left hk] using L.u_upper hmesh k
  have heq : L.rawV k - t * L.rawU k = (L.slope k - t) * L.rawU k := by
    simp only [slope, u, v, ite_eq_left hk]
    field_simp
  have hres : |L.rawV k - t * L.rawU k| ≤ α := by
    rw [heq, abs_mul]
    exact (mul_le_mul hclose hupper (abs_nonneg _) hα).trans_eq (mul_one α)
  cases hc : L.vertical
  · simp only [parameterStrip, hc, Bool.false_eq_true, ite_false, one_mul]
    rw [show t * D.g k - D.e k -
        (t * D.parameterCorner D.g b L.anchor - D.parameterCorner D.e b L.anchor) =
        -(L.rawV k - t * L.rawU k) by
          simp only [rawV, rawU, frameX, frameY, hc, Bool.false_eq_true, ite_false]
          ring, abs_neg]
    exact hres
  · simp only [parameterStrip, hc, ite_true, one_mul]
    convert hres using 1 <;>
      simp only [rawV, rawU, frameX, frameY, hc, ite_true] <;> congr 1 <;> ring

theorem slope_interval_le_strip (hsep : 0 < sep) (hsep1 : sep ≤ 1)
    (hmesh : 1 / (2 : ℝ) ^ b ≤ 1 / 2) (t : ℝ) (ht : |t| ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) :
    ∑ k ∈ univ.filter (fun k => k ∈ L.pins ∧ |L.slope k - t| ≤ α), D.ν k ≤
      D.stripMass α (L.parameterStrip t ht) := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk
    obtain ⟨hpin, hclose⟩ := (mem_filter.mp hk).2
    exact mem_filter.mpr ⟨mem_univ k, L.in_parameterStrip hsep hsep1 hmesh t ht hα k hpin hclose⟩
  · intro k _ _
    exact D.label_nonneg k

end LocalPairChart

end Submission.Obl.br3_affine_block_law_closure_rules
