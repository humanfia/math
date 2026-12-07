/- Inlined from LOT tree g-oai-074, obligation o250, session x0879,
commit c77c1a90bc277c8885ed3af05e20668071ee3318, file Submission/Obl/k4_horizontal_wide_interval_return/Wide/PaletteCount.lean.
Namespace and imports renamed for o274; earlier provenance retained below. -/
/- Adapted within this LOT tree (g-oai-074) from o218 `k4_horizontal_endpoint_wide_return`,
session x0764, branch x0764, commit bc59dbcc1b4f69bb8941ad6a108ac9183fa22bd8, file
Submission/Obl/k4_horizontal_endpoint_wide_return/Wide/PaletteCount.lean (namespace renamed into o250's). -/
import Mathlib

set_option autoImplicit false
set_option linter.unusedVariables false

/-!
# Counting output bins by integrating against the velocity palette

The terminal support count of the wide-interval proposition (paper `prop:wide-interval`,
"Scalar support after subtraction"): at a fixed base cell, for every single velocity bin only
`L` residual bins occur; output states with conditional velocity domination
`m(β, v) ≤ C π(v) m(β)` have compatible velocity bins of palette mass `≥ 1/C`; hence at most
`C L` residual bins occur in total, independently of the number of velocity bins.

`card_bins_le_of_palette` is the finite double-counting statement (weights `m β v ≥ 0`,
a probability vector `π`).  Rate-free.
-/

namespace Submission.Obl.k4_wide_three_layer_scalar_inputs.Inherited.Wide

open Finset

/-- An occupied state with conditional palette domination has compatible bins of palette mass
at least `1/C`. -/
theorem palette_mass_ge {V : Type*} (S : Finset V) (m : V → ℝ) (π : V → ℝ) {C : ℝ}
    (hm : ∀ v ∈ S, 0 ≤ m v) (hdom : ∀ v ∈ S, m v ≤ C * π v * ∑ u ∈ S, m u)
    (hpos : 0 < ∑ u ∈ S, m u) :
    1 ≤ C * ∑ v ∈ S.filter (fun v => 0 < m v), π v := by
  have htot : ∑ u ∈ S, m u = ∑ u ∈ S.filter (fun v => 0 < m v), m u := by
    rw [Finset.sum_filter_of_ne]
    intro u hu hne
    exact lt_of_le_of_ne (hm u hu) (Ne.symm hne)
  have hle : ∑ u ∈ S, m u ≤ C * (∑ v ∈ S.filter (fun v => 0 < m v), π v) * ∑ u ∈ S, m u := by
    calc ∑ u ∈ S, m u = ∑ u ∈ S.filter (fun v => 0 < m v), m u := htot
      _ ≤ ∑ v ∈ S.filter (fun v => 0 < m v), C * π v * ∑ u ∈ S, m u :=
          Finset.sum_le_sum fun v hv => hdom v (Finset.mem_filter.mp hv).1
      _ = C * (∑ v ∈ S.filter (fun v => 0 < m v), π v) * ∑ u ∈ S, m u := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  exact (le_mul_iff_one_le_left hpos).mp (by simpa only [one_mul] using hle)

/-- **Palette integration of bin counts.** Let `m β v ≥ 0` be the mass of residual bin `β ∈ B`
in velocity bin `v ∈ S` at a fixed base cell.  If every occupied bin has conditional palette
domination `m β v ≤ C π(v) Σ_u m β u` and, for each single velocity bin, at most `L` residual
bins are occupied, then at most `C L` residual bins are occupied, for a probability vector `π`
on `S`. -/
theorem card_bins_le_of_palette {Bt V : Type*} [DecidableEq Bt] (B : Finset Bt) (S : Finset V)
    (m : Bt → V → ℝ) (π : V → ℝ) {C L : ℝ} (hC : 0 ≤ C)
    (hm : ∀ β ∈ B, ∀ v ∈ S, 0 ≤ m β v) (hπ : ∀ v ∈ S, 0 ≤ π v) (hπ1 : ∑ v ∈ S, π v ≤ 1)
    (hdom : ∀ β ∈ B, 0 < ∑ u ∈ S, m β u → ∀ v ∈ S, m β v ≤ C * π v * ∑ u ∈ S, m β u)
    (hL : ∀ v ∈ S, ((B.filter fun β => 0 < m β v).card : ℝ) ≤ L) (hL0 : 0 ≤ L) :
    ((B.filter fun β => 0 < ∑ u ∈ S, m β u).card : ℝ) ≤ C * L := by
  set occ := B.filter fun β => 0 < ∑ u ∈ S, m β u with hocc
  have hone : ∀ β ∈ occ, 1 ≤ C * ∑ v ∈ S.filter (fun v => 0 < m β v), π v := by
    intro β hβ
    obtain ⟨hβB, hβpos⟩ := Finset.mem_filter.mp hβ
    exact palette_mass_ge S (m β) π (hm β hβB) (hdom β hβB hβpos) hβpos
  calc (occ.card : ℝ) = ∑ _β ∈ occ, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ β ∈ occ, C * ∑ v ∈ S.filter (fun v => 0 < m β v), π v :=
        Finset.sum_le_sum hone
    _ = C * ∑ β ∈ occ, ∑ v ∈ S, if 0 < m β v then π v else 0 := by
        rw [← Finset.mul_sum]; congr 1
        apply Finset.sum_congr rfl; intro β _; rw [Finset.sum_filter]
    _ = C * ∑ v ∈ S, π v * ((occ.filter fun β => 0 < m β v).card : ℝ) := by
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro v _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ C * ∑ v ∈ S, π v * L := by
        gcongr with v hv
        · exact hπ v hv
        · calc ((occ.filter fun β => 0 < m β v).card : ℝ)
              ≤ ((B.filter fun β => 0 < m β v).card : ℝ) := by
                exact_mod_cast Finset.card_le_card (by
                  intro β hβ
                  simp only [Finset.mem_filter, occ] at hβ ⊢
                  exact ⟨hβ.1.1, hβ.2⟩)
            _ ≤ L := hL v hv
    _ = C * ((∑ v ∈ S, π v) * L) := by rw [Finset.sum_mul]
    _ ≤ C * (1 * L) := by gcongr
    _ = C * L := by ring

end Submission.Obl.k4_wide_three_layer_scalar_inputs.Inherited.Wide
