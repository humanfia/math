import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.GroupDepth
import Submission.Obl.k4_uncapped_native_capping.UWE.DepthGrid

/-! A literal original clock and a fixed-grid class query with spare depth. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open Submission.Obl.k4_uncapped_native_capping.UWE (coarseDepthGrid)

noncomputable section

set_option maxHeartbeats 1000000

theorem grid_double_gain {κ ρ Ξ δ u : ℝ} {m : ℕ} {s : ℕ → ℝ}
    (hg : Grid κ ρ m s Ξ δ u) (hκ : 0 < κ) (hsmall : 2 * Ξ ≤ 1 / 8) :
    Grid κ ρ m s (2 * Ξ) δ u := by
  obtain ⟨hm,hΞ,hΞ8,hδ,hδρ,hev,hm2,hs,hmesh,hδ100,hδu,hδρ100,hu,huΞ⟩ := hg
  refine ⟨hm,by positivity,hsmall,hδ,?_,hev,hm2,hs,?_,?_,hδu,?_,hu,?_⟩
  · nlinarith
  · calc
      1 / (m : ℝ) ≤ Ξ / κ := hmesh
      _ ≤ 2 * Ξ / κ := div_le_div_of_nonneg_right (by linarith) hκ.le
  · linarith
  · nlinarith
  · linarith

theorem AtlasData.Valid.gain_mono {W : ℕ} {p : OriginalPath W} {a : AtlasData p}
    {N L : ℝ} {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {m : ℕ} {s : ℕ → ℝ}
    {Ξ Ξ' : ℝ} {Mf Df q : ℕ} {α e : ℝ} {H : Fin W → Set Incidence}
    (ha : a.Valid N L ω ν E B m s Ξ Mf Df q α e H) (hΞ : Ξ ≤ Ξ') :
    a.Valid N L ω ν E B m s Ξ' Mf Df q α e H := by
  obtain ⟨hi,hs0,hs1,hg,hgΞ,hrest⟩ := ha
  exact ⟨hi,hs0,hs1,hg,hgΞ.trans hΞ,hrest⟩

section Actual

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {N L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 N L ω ν E B f κ₁ m s δ₀ Mp Dp σ)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df q : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid N L ω ν E B m s Ξ Mf Df q α e H)

include hp ha in
/-- The class query belongs to a grid fixed before the path. Four gains of
clock separation and two gains of unused own-fit precision remain available. -/
theorem narrow_depth_choice {ρ u loss : ℝ} (hN : 2 ≤ N) (hL : 0 < L)
    (hg : Grid κ₁ ρ m s Ξ δ₀ u) (hκ : 0 < κ₁) (hκ1 : κ₁ ≤ 1)
    (he : 0 < e) (he1 : e ≤ 1 / 8) (hfit : 2 * Ξ ≤ e * κ₁ ^ 2 / 64)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hloss : 0 < loss) (hlossΞ : loss ≤ Ξ * L / 2) :
    let j := groupDepth m s κ₁ (2 * Ξ) a.level
    a.level < j ∧ j < m ∧ p.r a.level ≤ p.r j ∧
    4 * Ξ * L ≤ (κ₁ * (s j - s a.level) - 2 * δ₀) * L ∧
    ∃ rc ∈ coarseDepthGrid L loss,
      p.r j + Ξ * L ≤ rc ∧ rc ≤ p.r j + 2 * Ξ * L ∧
      rc - p.r j ≤ L / 8 ∧ p.r j + 2 * (rc - p.r j) ≤ L ∧
      rc + 2 * Ξ * L ≤ p.r a.level + e *
        (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log N) := by
  dsimp only
  have hΞ : 0 < Ξ := hg.2.1
  have hδ : δ₀ ≤ Ξ / 100 := hg.2.2.2.2.2.2.2.2.2.1
  have hκsq : κ₁ ^ 2 ≤ κ₁ := by nlinarith
  have hsmall : 2 * Ξ ≤ κ₁ / 512 := by
    have hh := mul_le_mul he1 hκsq (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 8)
    linarith
  have hg2 := grid_double_gain hg hκ (hsmall.trans (by linarith))
  have ha2 := ha.gain_mono (show Ξ ≤ 2 * Ξ by linarith)
  obtain ⟨hij,hjm,hri,hroom,hclock,hfitroom,hlow⟩ :=
    groupDepth_actual hp ha2 hN hL hg2 hκ hκ1 he he1 hfit hρ hρ1
  let j := groupDepth m s κ₁ (2 * Ξ) a.level
  obtain ⟨_,_,hlo,hhi⟩ := groupDepth_nominal hg2 hκ hsmall a.level ha.1 ha.2.2.1
  have hlo' : s a.level + 6 * (Ξ / κ₁) ≤ s j := by
    simpa only [show 3 * (2 * Ξ) / κ₁ = 6 * (Ξ / κ₁) by ring] using hlo
  have hiAbs := abs_le.mp (hp.level_bounds a.level ha.1).1
  have hjAbs := abs_le.mp (hp.level_bounds j hjm).1
  have hΞκ : Ξ ≤ Ξ / κ₁ := (le_div_iff₀ hκ).mpr (by nlinarith)
  have hrmono : p.r a.level ≤ p.r j := by
    have hc : s a.level + 2 * δ₀ ≤ s j := by
      nlinarith only [hlo',hδ,hΞκ,hΞ]
    have hh := mul_le_mul_of_nonneg_right hc hL.le
    nlinarith only [hh,hiAbs,hjAbs]
  have hrj0 : 0 ≤ p.r j := by
    have hc : 0 ≤ s j - δ₀ := by
      have hsi := ha.2.1
      nlinarith only [hlo',hδ,hΞκ,hΞ,hsi]
    have hh := mul_nonneg hc hL.le
    nlinarith only [hh,hjAbs]
  have htarget0 : 0 ≤ p.r j + 2 * Ξ * L := by positivity
  have htargetL : p.r j + 2 * Ξ * L ≤ L := by nlinarith only [hroom,hΞ,hL]
  obtain ⟨rc,hrc,hbelow,hgap⟩ :=
    Submission.Obl.k4_uncapped_native_capping.UWE.exists_coarseDepthGrid hloss htarget0 htargetL
  refine ⟨hij,hjm,hrmono,by nlinarith only [hclock],rc,hrc,?_,hbelow,?_,?_,?_⟩
  · change p.r j + Ξ * L ≤ rc
    nlinarith only [hgap,hlossΞ,mul_pos hΞ hL]
  · have hΞ8 : 2 * Ξ ≤ 1 / 8 := hsmall.trans (by linarith)
    nlinarith only [hbelow,mul_le_mul_of_nonneg_right hΞ8 hL.le]
  · nlinarith only [hbelow,hroom]
  · nlinarith only [hbelow,hfitroom]

include hp in
/-- The coarse-cell mesh is the exact ratio of two original clocks. -/
theorem clock_mesh_of_gap {i j : ℕ} (hi : i < m) (hj : j < m)
    (hN : 1 < N) {γ : ℝ} (hγ : 0 < γ)
    (hgap : γ ≤ (κ₁ * (s j - s i) - 2 * δ₀) * L) :
    p.T i ≤ p.T j ∧ 0 < (2 : ℕ) ^ (p.T j - p.T i) ∧
      N ^ γ ≤ ((2 : ℕ) ^ (p.T j - p.T i) : ℝ) ∧
      ((2 : ℕ) ^ (p.T j - p.T i) : ℝ) * ((2 : ℝ) ^ p.T j)⁻¹ =
        ((2 : ℝ) ^ p.T i)⁻¹ := by
  have hN0 : 0 < N := by linarith
  have hbi := (hp.level_bounds i hi).2.2.2.1
  have hbj := (hp.level_bounds j hj).2.2.1
  have hclock : N ^ γ * (2 : ℝ) ^ p.T i ≤ (2 : ℝ) ^ p.T j := by
    calc _ ≤ N ^ γ * N ^ ((κ₁ * s i + δ₀) * L) :=
           mul_le_mul_of_nonneg_left hbi (Real.rpow_nonneg hN0.le _)
         _ = N ^ (γ + (κ₁ * s i + δ₀) * L) := (Real.rpow_add hN0 _ _).symm
         _ ≤ N ^ ((κ₁ * s j - δ₀) * L) :=
           Real.rpow_le_rpow_of_exponent_le hN.le (by nlinarith only [hgap])
         _ ≤ _ := hbj
  have hpow : 1 < N ^ γ := Real.one_lt_rpow hN hγ
  have hT : p.T i ≤ p.T j := by
    apply (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
    exact (le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ 2 ^ p.T i) hpow.le).trans hclock
  have heq : (2 : ℝ) ^ p.T j = (2 : ℝ) ^ (p.T j - p.T i) * (2 : ℝ) ^ p.T i := by
    rw [← pow_add, Nat.sub_add_cancel hT]
  have hD : N ^ γ ≤ (2 : ℝ) ^ (p.T j - p.T i) := by
    rw [heq] at hclock
    exact (mul_le_mul_iff_left₀ (by positivity : (0 : ℝ) < 2 ^ p.T i)).mp hclock
  refine ⟨hT,by positivity,by exact_mod_cast hD,?_⟩
  push_cast
  rw [heq]
  field_simp

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
