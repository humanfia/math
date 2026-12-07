/- Adapted from: here:o250
Session x0877; original source Submission/Obl/k4_horizontal_wide_interval_return/PlanarMesh.lean. -/
import Submission.Lib.K4MovingMeshBoxes.Geometry

namespace Submission.Lib.K4CommonFieldCore

open MeasureTheory Set
open scoped ENNReal

/-- Fine square caps sum over a planar rectangle with no loss in the fine
mesh exponent. Any original incidence condition is kept. -/
theorem planar_rectangle_cap {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : Ω → Fin 2 → ℝ) (condition : Ω → Prop)
    {δ C R₀ R₁ : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hδ₀ : δ ≤ R₀) (hδ₁ : δ ≤ R₁)
    (hcap : ∀ q : Fin 2 → ℤ,
      μ {p | (fun i => ⌊Z p i / δ⌋) = q ∧ condition p} ≤ ENNReal.ofReal (C * δ ^ 2))
    (center : Fin 2 → ℝ) :
    μ {p | |Z p 0 - center 0| ≤ R₀ ∧ |Z p 1 - center 1| ≤ R₁ ∧ condition p} ≤
      ENNReal.ofReal (36 * C * R₀ * R₁) := by
  classical
  have hR₀ : 0 ≤ R₀ := hδ.le.trans hδ₀
  have hR₁ : 0 ≤ R₁ := hδ.le.trans hδ₁
  obtain ⟨F₀, hc₀, hF₀⟩ := Submission.Lib.K4MovingMeshBoxes.interval_mesh_cover hδ hR₀ (center 0)
  obtain ⟨F₁, hc₁, hF₁⟩ := Submission.Lib.K4MovingMeshBoxes.interval_mesh_cover hδ hR₁ (center 1)
  have hcard (F : Finset ℤ) (R : ℝ) (hc : (F.card : ℝ) ≤ 4 * R / δ + 2)
      (hδR : δ ≤ R) : (F.card : ℝ) * δ ≤ 6 * R := by
    calc (F.card : ℝ) * δ ≤ (4 * R / δ + 2) * δ := mul_le_mul_of_nonneg_right hc hδ.le
      _ = 4 * R + 2 * δ := by field_simp
      _ ≤ _ := by linarith only [hδR]
  have hcards : ((F₀ ×ˢ F₁).card : ℝ) * δ ^ 2 ≤ 36 * R₀ * R₁ := by
    calc ((F₀ ×ˢ F₁).card : ℝ) * δ ^ 2 = ((F₀.card : ℝ) * δ) * ((F₁.card : ℝ) * δ) := by
          rw [Finset.card_product, Nat.cast_mul]
          ring
      _ ≤ (6 * R₀) * (6 * R₁) := mul_le_mul (hcard F₀ R₀ hc₀ hδ₀) (hcard F₁ R₁ hc₁ hδ₁)
        (by positivity) (by positivity)
      _ = _ := by ring
  have hsub : {p | |Z p 0 - center 0| ≤ R₀ ∧ |Z p 1 - center 1| ≤ R₁ ∧ condition p} ⊆
      ⋃ q ∈ F₀ ×ˢ F₁, {p | (fun i => ⌊Z p i / δ⌋) = ![q.1, q.2] ∧ condition p} := by
    intro p hp
    refine mem_iUnion₂.mpr ⟨(⌊Z p 0 / δ⌋, ⌊Z p 1 / δ⌋),
      Finset.mem_product.mpr ⟨hF₀ _ hp.1, hF₁ _ hp.2.1⟩, ?_, hp.2.2⟩
    funext i
    fin_cases i <;> rfl
  calc _ ≤ μ (⋃ q ∈ F₀ ×ˢ F₁,
          {p | (fun i => ⌊Z p i / δ⌋) = ![q.1, q.2] ∧ condition p}) := measure_mono hsub
    _ ≤ ∑ q ∈ F₀ ×ˢ F₁, μ {p | (fun i => ⌊Z p i / δ⌋) = ![q.1, q.2] ∧ condition p} :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ F₀ ×ˢ F₁, ENNReal.ofReal (C * δ ^ 2) :=
      Finset.sum_le_sum (fun q _ => hcap ![q.1, q.2])
    _ = ENNReal.ofReal (((F₀ ×ˢ F₁).card : ℝ) * (C * δ ^ 2)) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc ((F₀ ×ˢ F₁).card : ℝ) * (C * δ ^ 2)
          = C * (((F₀ ×ˢ F₁).card : ℝ) * δ ^ 2) := by ring
        _ ≤ C * (36 * R₀ * R₁) := mul_le_mul_of_nonneg_left hcards hC
        _ = _ := by ring

/-- Each product-grid vertex in any two bounded directions has the correct
area-sized original mass bound. Only the forward basis is used, so there is
no inverse-determinant loss in this cap. -/
theorem planar_grid_cell_cap {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z X : Ω → Fin 2 → ℝ) (condition : Ω → Prop)
    (offset u v : Fin 2 → ℝ) {δ ω C H : ℝ}
    (hδ : 0 < δ) (hω : 0 < ω) (hδω : δ ≤ ω) (hC : 0 ≤ C) (hH : 1 ≤ H)
    (hu : ∀ i, |u i| ≤ H) (hv : ∀ i, |v i| ≤ H)
    (hforward : ∀ p i, Z p i = offset i + u i * X p 0 + v i * X p 1)
    (hcap : ∀ q : Fin 2 → ℤ,
      μ {p | (fun i => ⌊Z p i / δ⌋) = q ∧ condition p} ≤ ENNReal.ofReal (C * δ ^ 2))
    (q : Fin 2 → ℤ) :
    μ {p | (fun i => ⌊X p i / ω⌋) = q ∧ condition p} ≤
      ENNReal.ofReal (36 * C * H ^ 2 * ω ^ 2) := by
  let c : Fin 2 → ℝ := fun i => ω * ((q i : ℝ) + 1 / 2)
  let center : Fin 2 → ℝ := fun i => offset i + u i * c 0 + v i * c 1
  have hδH : δ ≤ H * ω := hδω.trans (le_mul_of_one_le_left hω.le hH)
  have hsub : {p | (fun i => ⌊X p i / ω⌋) = q ∧ condition p} ⊆
      {p | |Z p 0 - center 0| ≤ H * ω ∧ |Z p 1 - center 1| ≤ H * ω ∧ condition p} := by
    intro p hp
    have hx (i : Fin 2) : |X p i - c i| ≤ ω / 2 := by
      have hh := Int.floor_eq_iff.mp (congrFun hp.1 i)
      rw [le_div_iff₀ hω, div_lt_iff₀ hω] at hh
      rw [abs_le]
      dsimp [c]
      constructor <;> linarith only [hh.1, hh.2]
    have hz (i : Fin 2) : |Z p i - center i| ≤ H * ω := by
      have heq : Z p i - center i = u i * (X p 0 - c 0) + v i * (X p 1 - c 1) := by
        rw [hforward]
        dsimp [center]
        ring
      rw [heq]
      calc _ ≤ |u i * (X p 0 - c 0)| + |v i * (X p 1 - c 1)| := abs_add_le _ _
        _ ≤ H * (ω / 2) + H * (ω / 2) := by simp only [abs_mul]; gcongr <;> first | exact hu _ | exact hv _ | exact hx _
        _ = _ := by ring
    exact ⟨hz 0, hz 1, hp.2⟩
  have hh := (measure_mono hsub).trans
    (planar_rectangle_cap μ Z condition hδ hC hδH hδH hcap center)
  convert hh using 1
  congr 1
  ring

/-- A grid assigned from an old state representative has the same area
bound when the representative differs from the actual point by one old
mesh width. This permits every selection to retain whole old states. -/
theorem planar_grid_cell_cap_of_approximation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z X : Ω → Fin 2 → ℝ) (condition : Ω → Prop)
    (offset u v : Fin 2 → ℝ) {δ ω C H : ℝ}
    (hδ : 0 < δ) (hω : 0 < ω) (hδω : δ ≤ ω) (hC : 0 ≤ C) (hH : 1 ≤ H)
    (hu : ∀ i, |u i| ≤ H) (hv : ∀ i, |v i| ≤ H)
    (hforward : ∀ p, condition p → ∀ i, |Z p i-(offset i+u i*X p 0+v i*X p 1)| ≤ δ)
    (hcap : ∀ q : Fin 2 → ℤ,
      μ {p | (fun i => ⌊Z p i / δ⌋) = q ∧ condition p} ≤ ENNReal.ofReal (C * δ ^ 2))
    (q : Fin 2 → ℤ) :
    μ {p | (fun i => ⌊X p i / ω⌋) = q ∧ condition p} ≤
      ENNReal.ofReal (144 * C * H ^ 2 * ω ^ 2) := by
  let c : Fin 2 → ℝ := fun i => ω*((q i : ℝ)+1/2)
  let center : Fin 2 → ℝ := fun i => offset i+u i*c 0+v i*c 1
  have hδH : δ ≤ H*ω := hδω.trans (le_mul_of_one_le_left hω.le hH)
  have hδH₂ : δ ≤ 2*H*ω := hδH.trans (by nlinarith)
  have hsub : {p | (fun i => ⌊X p i / ω⌋) = q ∧ condition p} ⊆
      {p | |Z p 0-center 0| ≤ 2*H*ω ∧ |Z p 1-center 1| ≤ 2*H*ω ∧ condition p} := by
    intro p hp
    have hx (i : Fin 2) : |X p i-c i| ≤ ω/2 := by
      have hh := Int.floor_eq_iff.mp (congrFun hp.1 i)
      rw [le_div_iff₀ hω, div_lt_iff₀ hω] at hh
      rw [abs_le]
      dsimp [c]
      constructor <;> linarith only [hh.1, hh.2]
    have hz (i : Fin 2) : |Z p i-center i| ≤ 2*H*ω := by
      have heq : Z p i-center i =
          (Z p i-(offset i+u i*X p 0+v i*X p 1))+
            (u i*(X p 0-c 0)+v i*(X p 1-c 1)) := by dsimp [center]; ring
      rw [heq]
      calc _ ≤ |Z p i-(offset i+u i*X p 0+v i*X p 1)|+
            (|u i*(X p 0-c 0)|+|v i*(X p 1-c 1)|) :=
              (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
        _ ≤ δ+(H*(ω/2)+H*(ω/2)) := by
          gcongr
          · exact hforward p hp.2 i
          · simpa only [abs_mul] using mul_le_mul (hu i) (hx 0) (abs_nonneg _) (by linarith)
          · simpa only [abs_mul] using mul_le_mul (hv i) (hx 1) (abs_nonneg _) (by linarith)
        _ ≤ 2*H*ω := by linarith only [hδH]
    exact ⟨hz 0,hz 1,hp.2⟩
  have hh := (measure_mono hsub).trans
    (planar_rectangle_cap μ Z condition hδ hC hδH₂ hδH₂ hcap center)
  convert hh using 1
  congr 1
  ring

end Submission.Lib.K4CommonFieldCore
