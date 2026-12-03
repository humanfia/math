/- Adapted from: here:o250
Session x0877; original source Submission/Obl/k4_horizontal_wide_interval_return/NearbyMenus.lean. -/
import Submission.Lib.K4MovingMeshBoxes.Geometry

namespace Submission.Lib.K4CommonFieldCore

open Finset

/-- A bounded neighborhood in two coarse chart coordinates meets only a
constant number of charts. Their image menus retain the local list bound. -/
theorem exists_nearby_chart_menu {B D : Type*} [DecidableEq B] [DecidableEq D]
    (menu : (ℤ × ℤ) → Finset B) (φ : B → D) (good : D → Prop)
    {χ₀ χ₁ r₀ r₁ H : ℝ} (hχ₀ : 0 < χ₀) (hχ₁ : 0 < χ₁)
    (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hrχ₀ : r₀ ≤ χ₀) (hrχ₁ : r₁ ≤ χ₁)
    (hH : 0 ≤ H) (hcard : ∀ q, ((menu q).card : ℝ) ≤ H)
    (hgood : ∀ q, ∀ a ∈ menu q, good (φ a)) (c₀ c₁ : ℝ) :
    ∃ F : Finset D, (F.card : ℝ) ≤ 36*H ∧ (∀ a ∈ F, good a) ∧
      ∀ x y : ℝ, |x-c₀| ≤ r₀ → |y-c₁| ≤ r₁ →
        ∀ a ∈ menu (⌊x/χ₀⌋,⌊y/χ₁⌋), φ a ∈ F := by
  classical
  obtain ⟨F₀,hc₀,hF₀⟩ := Submission.Lib.K4MovingMeshBoxes.interval_mesh_cover hχ₀ hr₀ c₀
  obtain ⟨F₁,hc₁,hF₁⟩ := Submission.Lib.K4MovingMeshBoxes.interval_mesh_cover hχ₁ hr₁ c₁
  have h₀ : (F₀.card : ℝ) ≤ 6 := hc₀.trans (by
    have : 4*r₀/χ₀ ≤ 4 := (div_le_iff₀ hχ₀).2 (by linarith)
    linarith)
  have h₁ : (F₁.card : ℝ) ≤ 6 := hc₁.trans (by
    have : 4*r₁/χ₁ ≤ 4 := (div_le_iff₀ hχ₁).2 (by linarith)
    linarith)
  let S := F₀ ×ˢ F₁
  let F := S.biUnion (fun q => (menu q).image φ)
  have hS : (S.card : ℝ) ≤ 36 := by
    dsimp only [S]
    rw [Finset.card_product, Nat.cast_mul]
    calc (F₀.card : ℝ)*(F₁.card : ℝ) ≤ 6*6 :=
          mul_le_mul h₀ h₁ (Nat.cast_nonneg _) (by norm_num)
      _ = 36 := by norm_num
  refine ⟨F, ?_, ?_, ?_⟩
  · calc (F.card : ℝ) ≤ ∑ q ∈ S, (((menu q).image φ).card : ℝ) := by
          exact_mod_cast (Finset.card_biUnion_le : F.card ≤ ∑ q ∈ S, ((menu q).image φ).card)
      _ ≤ ∑ _q ∈ S, H := by
          apply Finset.sum_le_sum
          intro q _
          exact (Nat.cast_le.mpr (Finset.card_image_le)).trans (hcard q)
      _ = (S.card : ℝ)*H := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 36*H := mul_le_mul_of_nonneg_right hS hH
  · intro a ha
    obtain ⟨q, _, hqa⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hqa
    exact hgood q b hb
  · intro x y hx hy a ha
    apply Finset.mem_biUnion.mpr
    exact ⟨(⌊x/χ₀⌋,⌊y/χ₁⌋), Finset.mem_product.mpr ⟨hF₀ x hx,hF₁ y hy⟩,
      Finset.mem_image.mpr ⟨a,ha,rfl⟩⟩

def translatedRowModel (a : Fin 3 → ℝ) (s : ℝ) : Fin 3 → ℝ :=
  ![a 0+a 1*s,a 1,a 2]

theorem translatedRowModel_bound {a : Fin 3 → ℝ} {s H : ℝ}
    (hH : 0 ≤ H) (ha : ∀ i, |a i| ≤ H) :
    ∀ i, |translatedRowModel a s i| ≤ H*(1+|s|) := by
  have hH' : H ≤ H*(1+|s|) := by nlinarith [abs_nonneg s]
  intro i
  fin_cases i <;> simp only [translatedRowModel]
  · calc |a 0+a 1*s| ≤ |a 0|+|a 1*s| := abs_add_le _ _
      _ ≤ H+H*|s| := by rw [abs_mul]; gcongr; exact ha 0; exact ha 1
      _ = _ := by ring
  · exact (ha 1).trans hH'
  · exact (ha 2).trans hH'

end Submission.Lib.K4CommonFieldCore
