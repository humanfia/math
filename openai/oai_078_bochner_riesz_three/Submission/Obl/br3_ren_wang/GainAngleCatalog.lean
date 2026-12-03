import Submission.Obl.br3_ren_wang.PositiveToleranceSchedule
import Submission.Lib.BR3ChartChainCuts

/-! Finite rational angle catalogs depending on a gain level, before compactness. -/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.ToleranceSchedule

open Finset
open Submission.Lib.BR3ChartChainCuts (cutCost)

noncomputable def gainLevel (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)

theorem gainLevel_pos (i : ℕ) : 0 < gainLevel i := by
  unfold gainLevel
  positivity

theorem gainLevel_le_gain {g : ℝ} (hg : 0 < g) : gainLevel (gainIndex g) ≤ g := by
  have hi : (0 : ℝ) < gainIndex g := Nat.cast_pos.mpr (gainIndex_pos hg)
  have hh := reciprocal_gainIndex_le hg
  have hlow : 1 / ((gainIndex g : ℝ) + 1) ≤ 1 / (gainIndex g : ℝ) :=
    one_div_le_one_div_of_le hi (by linarith)
  exact hlow.trans hh

theorem gainLevel_antitone : Antitone gainLevel := by
  intro i j hij
  unfold gainLevel
  apply one_div_le_one_div_of_le (by positivity)
  have hh : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
  linarith only [hh]

noncomputable def angleCatalog (i : ℕ) : Finset ℝ :=
  (Icc 1 (64 * (i + 1))).image (fun j : ℕ => (j : ℝ) / (64 * ((i : ℝ) + 1)))

theorem angleCatalog_valid {i : ℕ} {α : ℝ} (hα : α ∈ angleCatalog i) :
    0 < α ∧ α ≤ 1 := by
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hα
  obtain ⟨hj0, hj1⟩ := mem_Icc.mp hj
  have hden : 0 < 64 * ((i : ℝ) + 1) := by positivity
  constructor
  · exact div_pos (Nat.cast_pos.mpr (by omega)) hden
  · apply (div_le_one hden).mpr
    exact_mod_cast hj1

/-- Every angle at least the fixed gain level can be rounded down to a
finite rational catalog, with an error at most one sixty-fourth of that level. -/
theorem exists_angleCatalog_below {i : ℕ} {α : ℝ}
    (hαlo : gainLevel i ≤ α) (hα1 : α ≤ 1) :
    ∃ β ∈ angleCatalog i, β ≤ α ∧ α - β ≤ gainLevel i / 64 := by
  let Q : ℝ := 64 * ((i : ℝ) + 1)
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  have hα : 0 < α := (gainLevel_pos i).trans_le hαlo
  let j : ℕ := ⌊α * Q⌋₊
  have hjle : (j : ℝ) ≤ α * Q := Nat.floor_le (by positivity)
  have hjlt : α * Q < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlo : 1 ≤ α * Q := by
    have hh := mul_le_mul_of_nonneg_right hαlo hQ.le
    have heq : gainLevel i * Q = 64 := by
      unfold gainLevel Q
      field_simp
    rw [heq] at hh
    linarith only [hh]
  have hj0 : 1 ≤ j := by
    exact (Nat.le_floor_iff (by positivity : 0 ≤ α * Q)).mpr (by exact_mod_cast hlo)
  have hj1 : j ≤ 64 * (i + 1) := by
    have hh := mul_le_mul_of_nonneg_right hα1 hQ.le
    have hbound : (j : ℝ) ≤ 64 * ((i : ℝ) + 1) := by
      dsimp only [Q] at hjle hh
      linarith only [hjle, hh]
    exact_mod_cast hbound
  refine ⟨(j : ℝ) / Q, mem_image.mpr ⟨j, mem_Icc.mpr ⟨hj0, hj1⟩, rfl⟩,
    (div_le_iff₀ hQ).mpr hjle, ?_⟩
  have hbound : α - (j : ℝ) / Q ≤ 1 / Q := by
    apply (le_div_iff₀ hQ).mpr
    have heq : (α - (j : ℝ) / Q) * Q = α * Q - j := by field_simp
    rw [heq]
    linarith only [hjlt]
  have heq : 1 / Q = gainLevel i / 64 := by
    unfold Q gainLevel
    field_simp
  exact hbound.trans_eq heq

/-- Lowering a positive pencil angle by δ costs at most δ times the
window length in the full four-branch functional. -/
theorem cutCost_le_lower_angle {p q γ L A B tail : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hqp : q ≤ p) (hL : 0 ≤ L) :
    cutCost p γ L A B tail ≤ cutCost q γ L A B tail + (p - q) * L := by
  let C := max (A + q * L) (max ((A + B) / 2)
    (max ((A + B + q * L) / 2 - γ * L) (B + (q - 1) * L)))
  have h₁ : A + q * L ≤ C := le_max_left _ _
  have h₂ : (A + B) / 2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : (A + B + q * L) / 2 - γ * L ≤ C :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₄ : B + (q - 1) * L ≤ C :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hδ : 0 ≤ (p - q) * L := mul_nonneg (sub_nonneg.mpr hqp) hL
  have hmax : max (A + p * L) (max ((A + B) / 2)
      (max ((A + B + p * L) / 2 - γ * L) (B + (p - 1) * L))) ≤ C + (p - q) * L := by
    apply max_le (by nlinarith only [h₁])
    apply max_le (by linarith only [h₂, hδ])
    exact max_le (by nlinarith only [h₃, hδ]) (by nlinarith only [h₄])
  simp only [cutCost, hp.ne', hq.ne', ite_false]
  change _ + tail ≤ C + tail + (p - q) * L
  linarith only [hmax]

end Submission.Obl.br3_ren_wang.ToleranceSchedule
