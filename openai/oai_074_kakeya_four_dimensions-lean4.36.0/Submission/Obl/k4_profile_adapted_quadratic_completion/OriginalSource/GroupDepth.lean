/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/GroupDepth.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/GroupDepth.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.AtlasData
import Submission.Obl.k4_finite_affine_parent_sources.SourceDepth

/-! A genuine deeper original level inside the finer own-fit horizon. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open Submission.Obl.k4_finite_affine_parent_sources

noncomputable section

def groupDepth (m : ℕ) (s : ℕ → ℝ) (κ₁ Ξ : ℝ) (i : ℕ) : ℕ :=
  gridDepth m s (s i + 4 * Ξ / κ₁)

/-- The frozen grid chooses a strictly later original level without using
an event, intercept, or selected group. -/
theorem groupDepth_nominal {κ₁ ρ Ξ δ₀ u0 : ℝ} {m : ℕ} {s : ℕ → ℝ}
    (hgrid : Grid κ₁ ρ m s Ξ δ₀ u0) (hκ : 0 < κ₁)
    (hsmall : Ξ ≤ κ₁ / 512) (i : ℕ) (hi : i < m) (hsi : s i ≤ 1 / 2) :
    i < groupDepth m s κ₁ Ξ i ∧ groupDepth m s κ₁ Ξ i < m ∧
      s i + 3 * Ξ / κ₁ ≤ s (groupDepth m s κ₁ Ξ i) ∧
      s (groupDepth m s κ₁ Ξ i) ≤ s i + 4 * Ξ / κ₁ := by
  obtain ⟨⟨hm,hs0,hstrict,hlast⟩,hΞ,hΞ1,hδ,hδρ,heven,hm2,hs,hmesh,
    hδΞ,hδu,hδρ100,hu0,huΞ⟩ := hgrid
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hΞκ : 0 < Ξ / κ₁ := div_pos hΞ hκ
  have hsmall' : 4 * Ξ / κ₁ ≤ 1 / 128 := by
    apply (div_le_iff₀ hκ).mpr
    linarith
  have htarget : s i + 4 * Ξ / κ₁ ≤ s (m-1) := by
    rw [hlast]
    linarith
  have hmesh' (j : ℕ) (hj : j + 1 < m) : s (j+1)-s j ≤ 1 / (m : ℝ) := by
    rw [hs (j+1),hs j]
    push_cast
    exact le_of_eq (by ring)
  have hj : groupDepth m s κ₁ Ξ i < m := gridDepth_lt hm s _
  have hup : s (groupDepth m s κ₁ Ξ i) ≤ s i + 4 * Ξ / κ₁ :=
    gridDepth_le_target hi (le_add_of_nonneg_right (by positivity))
  have hlo := target_le_gridDepth (by positivity : (0 : ℝ) ≤ 1 / m) hmesh' hm htarget
  change s i + 4 * Ξ / κ₁ ≤ s (groupDepth m s κ₁ Ξ i) + 1 / m at hlo
  have hlow : s i + 3 * Ξ / κ₁ ≤ s (groupDepth m s κ₁ Ξ i) := by
    simp only [mul_div_assoc] at hlo ⊢
    linarith only [hlo,hmesh]
  refine ⟨?_,hj,hlow,hup⟩
  by_contra hn
  have hji : groupDepth m s κ₁ Ξ i ≤ i := Nat.le_of_not_gt hn
  have hjiR : (groupDepth m s κ₁ Ξ i : ℝ) ≤ i := by exact_mod_cast hji
  have hsle : s (groupDepth m s κ₁ Ξ i) ≤ s i := by
    rw [hs _,hs i]
    exact div_le_div_of_nonneg_right (by linarith) hmR.le
  simp only [mul_div_assoc] at hlow
  linarith only [hlow,hsle,hΞκ]

section Actual

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → MeasureTheory.Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σ)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df q : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s Ξ Mf Df q α e H)

include hp ha in
/-- At the chosen original level there is room for gain Xi, at least two
Xi of clock separation, and at least Xi of UNUSED own-fit precision. -/
theorem groupDepth_actual {ρ u0 : ℝ} (hNk : 2 ≤ Nk) (hL : 0 < L)
    (hgrid : Grid κ₁ ρ m s Ξ δ₀ u0) (hκ : 0 < κ₁) (hκ1 : κ₁ ≤ 1)
    (he : 0 < e) (he1 : e ≤ 1 / 8) (hfitSmall : Ξ ≤ e * κ₁ ^ 2 / 64)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    let j := groupDepth m s κ₁ Ξ a.level
    a.level < j ∧ j < m ∧
    p.r a.level ≤ p.r j + Ξ * L ∧ p.r j + 2 * Ξ * L ≤ L ∧
    2 * Ξ * L ≤ (κ₁ * (s j - s a.level) - 2 * δ₀) * L ∧
    p.r j + Ξ * L + Ξ * L ≤ p.r a.level + e *
      (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log Nk) ∧
    L / 8 ≤ p.r j + Ξ * L - ρ * Ξ * L := by
  dsimp only
  have hκsq : κ₁ ^ 2 ≤ κ₁ := by nlinarith only [hκ,hκ1]
  have heκsq : e * κ₁ ^ 2 ≤ (1 / 8 : ℝ) * κ₁ :=
    mul_le_mul he1 hκsq (sq_nonneg _) (by norm_num)
  have hsmall : Ξ ≤ κ₁ / 512 := by linarith only [hfitSmall,heκsq]
  have hg := hgrid
  obtain ⟨⟨hm,hs0,hstrict,hlast⟩,hΞ,hΞ1,hδ,hδρ,heven,hm2,hs,hmesh,
    hδΞ,hδu,hδρ100,hu0,huΞ⟩ := hg
  have hav := ha
  obtain ⟨hi,hsi0,hsi1,hβ,hβΞ,hn,hd,hlst,hcharts,hdeep,hmass⟩ := hav
  obtain ⟨hij,hjm,hlo,hup⟩ := groupDepth_nominal hgrid hκ hsmall a.level hi hsi1
  let j := groupDepth m s κ₁ Ξ a.level
  have hri := hp.level_bounds a.level hi
  have hrj := hp.level_bounds j hjm
  have hriAbs := abs_le.mp hri.1
  have hrjAbs := abs_le.mp hrj.1
  have hlogN : 0 < Real.log Nk := Real.log_pos (by linarith only [hNk])
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by linarith only [hNk] : 0 < Nk) _)
    hri.2.2.1
  rw [Real.log_rpow (by linarith only [hNk] : 0 < Nk)] at hlog
  have hclock : (κ₁ * s a.level - δ₀) * L ≤
      Real.log ((2 : ℝ) ^ p.T a.level) / Real.log Nk :=
    (le_div_iff₀ hlogN).mpr (by nlinarith only [hlog])
  have hclocke := mul_le_mul_of_nonneg_left hclock he.le
  have hΞκ : Ξ ≤ Ξ / κ₁ := (le_div_iff₀ hκ).mpr (by nlinarith only [hκ1,hΞ])
  have hgain16 : 16 * Ξ / κ₁ ≤ e * κ₁ / 4 := by
    apply (div_le_iff₀ hκ).mpr
    nlinarith only [hfitSmall]
  have hlo' := (div_le_iff₀ hκ).mp (show (3 * Ξ) / κ₁ ≤ s j - s a.level by linarith only [hlo])
  have hup' := (le_div_iff₀ hκ).mp (show s j - s a.level ≤ (4 * Ξ) / κ₁ by linarith only [hup])
  simp only [mul_div_assoc] at hlo hup hgain16
  have hdeltaSmall : δ₀ ≤ Ξ / 100 := hδΞ
  have hsi1' : s j ≤ 1 / 2 + 1 / 128 := by
    have hh : 4 * Ξ / κ₁ ≤ 1 / 128 := by
      apply (div_le_iff₀ hκ).mpr
      linarith only [hsmall]
    simp only [mul_div_assoc] at hh
    linarith only [hup,hsi1,hh]
  have hdepthlo : (s a.level - δ₀) * L ≤ p.r a.level := by nlinarith only [hriAbs.1]
  have hdepthhi : p.r j ≤ (s j + δ₀) * L := by nlinarith only [hrjAbs.2]
  have hdepthjlo : (s j - δ₀) * L ≤ p.r j := by nlinarith only [hrjAbs.1]
  have hdepthiHi : p.r a.level ≤ (s a.level + δ₀) * L := by nlinarith only [hriAbs.2]
  refine ⟨hij,hjm,?_,?_,?_,?_,?_⟩
  · have hcoef : s a.level + δ₀ ≤ s j - δ₀ + Ξ := by
      nlinarith only [hlo,hδΞ,hΞκ,hΞ]
    have hh := mul_le_mul_of_nonneg_right hcoef hL.le
    nlinarith only [hh,hdepthiHi,hdepthjlo]
  · have hcoef : s j + δ₀ + 2 * Ξ ≤ 1 := by
      linarith only [hsi1',hδΞ,hΞ1]
    have hh := mul_le_mul_of_nonneg_right hcoef hL.le
    nlinarith only [hh,hdepthhi]
  · exact mul_le_mul_of_nonneg_right (by linarith only [hlo',hδΞ,hΞ]) hL.le
  · have hgap : s j + δ₀ + 2 * Ξ ≤
        s a.level - δ₀ + e * (κ₁ * s a.level - δ₀) := by
      have hmul := mul_le_mul_of_nonneg_left hsi0 (mul_nonneg he.le hκ.le)
      have heδ : e * δ₀ ≤ δ₀ / 8 := by nlinarith only [he1,hδ]
      nlinarith only [hup,hgain16,hmul,heδ,hδΞ,hΞκ,hΞ]
    have hh := mul_le_mul_of_nonneg_right hgap hL.le
    nlinarith only [hh,hdepthhi,hdepthlo,hclocke]
  · have hρXi : ρ * Ξ ≤ Ξ := mul_le_of_le_one_left hΞ.le hρ1
    have hcoef : (1 : ℝ) / 8 ≤ s j - δ₀ + Ξ - ρ * Ξ := by
      nlinarith only [hlo,hsi0,hδΞ,hΞ1,hρXi,hΞκ,hΞ]
    have hh := mul_le_mul_of_nonneg_right hcoef hL.le
    nlinarith only [hh,hdepthjlo]

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
