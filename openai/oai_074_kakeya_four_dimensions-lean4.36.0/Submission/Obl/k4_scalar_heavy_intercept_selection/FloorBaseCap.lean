import Mathlib
import Submission.Lib.K4MovingMeshBoxes.Geometry

/-! Rectangular caps on the original law give caps on normalized base cells. -/

namespace Submission.Obl.k4_scalar_heavy_intercept_selection

open MeasureTheory Set
open scoped BigOperators

noncomputable section

def normalizedCell (h ξ : ℝ) (z₀ z : Fin 2 → ℝ) : Fin 2 → ℤ :=
  fun e => ⌊(z e - z₀ e) / h / ξ⌋

def physicalBaseCell (δ : ℝ) (z : Fin 2 → ℝ) : Fin 2 → ℤ :=
  fun e => ⌊z e / δ⌋

/-- A translated normalized cell lies in a physical square of side `h * ξ`.
The containing square is expressed in the original physical coordinates. -/
theorem normalizedCell_coordinate_bound {h ξ : ℝ} (hh : 0 < h) (hξ : 0 < ξ)
    {z₀ z : Fin 2 → ℝ} {q : Fin 2 → ℤ}
    (hq : normalizedCell h ξ z₀ z = q) (e : Fin 2) :
    |z e - (z₀ e + (q e : ℝ) * (h * ξ))| ≤ h * ξ := by
  have hδ : 0 < h * ξ := mul_pos hh hξ
  have hf := Int.floor_eq_iff.mp (congrFun hq e)
  change (q e : ℝ) ≤ (z e - z₀ e) / h / ξ ∧
    (z e - z₀ e) / h / ξ < (q e : ℝ) + 1 at hf
  rw [div_div, le_div_iff₀ hδ, div_lt_iff₀ hδ] at hf
  rw [abs_le]
  constructor <;> nlinarith only [hf.1, hf.2, hδ]

/-- The cap is taken from the unchanged original law `ρ`. The new law may be
any submeasure with a bounded hidden-coordinate window over each base cell. -/
theorem normalized_cell_cap_of_rectangular_caps {Ω : Type*} [MeasurableSpace Ω]
    (μ ρ : Measure Ω) (base : Ω → Fin 2 → ℝ) (signal : Ω → ℝ)
    (h ξ w L C : ℝ) (z₀ : Fin 2 → ℝ) (center : (Fin 2 → ℤ) → ℝ)
    (hh : 0 < h) (hξ : 0 < ξ) (hw : 0 < w) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hμ : μ ≤ ρ)
    (hfit : ∀ᵐ p ∂μ,
      |signal p - center (normalizedCell h ξ z₀ (base p))| ≤ L * w)
    (hcap : ∀ (q : Fin 2 → ℤ) (a : ℤ),
      ρ {p | physicalBaseCell (h * ξ) (base p) = q ∧ ⌊signal p / w⌋ = a} ≤
        ENNReal.ofReal C)
    (q : Fin 2 → ℤ) :
    μ {p | normalizedCell h ξ z₀ (base p) = q} ≤
      ENNReal.ofReal (36 * (4 * L + 2) * C) := by
  classical
  have hδ : 0 < h * ξ := mul_pos hh hξ
  obtain ⟨F₀, hF₀, hc₀⟩ := Submission.Lib.K4MovingMeshBoxes.interval_mesh_cover
    hδ hδ.le (z₀ 0 + (q 0 : ℝ) * (h * ξ))
  obtain ⟨F₁, hF₁, hc₁⟩ := Submission.Lib.K4MovingMeshBoxes.interval_mesh_cover
    hδ hδ.le (z₀ 1 + (q 1 : ℝ) * (h * ξ))
  obtain ⟨J, hJ, hcJ⟩ := Submission.Lib.K4MovingMeshBoxes.interval_mesh_cover
    hw (mul_nonneg hL hw.le) (center q)
  have hF₀' : (F₀.card : ℝ) ≤ 6 := by
    convert hF₀ using 1 <;> field_simp <;> norm_num
  have hF₁' : (F₁.card : ℝ) ≤ 6 := by
    convert hF₁ using 1 <;> field_simp <;> norm_num
  have hJ' : (J.card : ℝ) ≤ 4 * L + 2 := by
    convert hJ using 1 <;> field_simp
  let Q : Finset (Fin 2 → ℤ) := (F₀ ×ˢ F₁).image (fun v => ![v.1, v.2])
  let F : Finset ((Fin 2 → ℤ) × ℤ) := Q ×ˢ J
  have hQcard : (Q.card : ℝ) ≤ 36 := by
    calc
      _ ≤ ((F₀ ×ˢ F₁).card : ℝ) := Nat.cast_le.mpr Finset.card_image_le
      _ = (F₀.card : ℝ) * F₁.card := by simp
      _ ≤ 6 * 6 := mul_le_mul hF₀' hF₁' (Nat.cast_nonneg _) (by norm_num)
      _ = 36 := by norm_num
  have hFcard : (F.card : ℝ) ≤ 36 * (4 * L + 2) := by
    simp only [F, Finset.card_product, Nat.cast_mul]
    exact mul_le_mul hQcard hJ' (Nat.cast_nonneg _) (by norm_num)
  let E : ((Fin 2 → ℤ) × ℤ) → Set Ω := fun v =>
    {p | physicalBaseCell (h * ξ) (base p) = v.1 ∧ ⌊signal p / w⌋ = v.2}
  have hcover : {p | normalizedCell h ξ z₀ (base p) = q} ≤ᵐ[μ]
      ⋃ v ∈ F, E v := by
    filter_upwards [hfit] with p hp
    intro hpq
    have hb₀ := normalizedCell_coordinate_bound hh hξ hpq 0
    have hb₁ := normalizedCell_coordinate_bound hh hξ hpq 1
    have hmemQ : physicalBaseCell (h * ξ) (base p) ∈ Q := by
      apply Finset.mem_image.mpr
      refine ⟨(⌊base p 0 / (h * ξ)⌋, ⌊base p 1 / (h * ξ)⌋),
        Finset.mem_product.mpr ⟨hc₀ _ hb₀, hc₁ _ hb₁⟩, ?_⟩
      ext e
      fin_cases e <;> rfl
    have hmemJ : ⌊signal p / w⌋ ∈ J := hcJ _ (by simpa only [hpq] using hp)
    exact mem_iUnion.mpr ⟨(physicalBaseCell (h * ξ) (base p), ⌊signal p / w⌋),
      mem_iUnion.mpr ⟨Finset.mem_product.mpr ⟨hmemQ, hmemJ⟩, rfl, rfl⟩⟩
  calc
    _ ≤ μ (⋃ v ∈ F, E v) := measure_mono_ae hcover
    _ ≤ ∑ v ∈ F, μ (E v) := measure_biUnion_finset_le F _
    _ ≤ ∑ _v ∈ F, ENNReal.ofReal C := by
      apply Finset.sum_le_sum
      intro v hv
      exact (hμ (E v)).trans (hcap v.1 v.2)
    _ = ENNReal.ofReal ((F.card : ℝ) * C) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hFcard hC)

end

end Submission.Obl.k4_scalar_heavy_intercept_selection
