import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NarrowDepths
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.GroupStage
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.WindowNumerics

/-! Actual fixed-grid class scales, with subpower class width and literal clock mesh. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open Submission.Obl.k4_uncapped_native_capping.UWE (coarseDepthGrid)

noncomputable section
set_option maxHeartbeats 1000000

def narrowClassCeiling (N α : ℝ) : ℝ := 4 * N ^ (2 * α)
def narrowClassWidth (N α rc : ℝ) : ℝ := narrowClassCeiling N α * delta N rc

theorem narrow_class_precision {N α rc horizon : ℝ} (hN : 1 ≤ N) (hα : 0 ≤ α)
    (hdepth : rc ≤ horizon) :
    N ^ α ≤ narrowClassCeiling N α ∧
      delta N rc ≤ narrowClassWidth N α rc ∧
      N ^ α * delta N horizon + narrowClassWidth N α rc / 2 ≤
        narrowClassCeiling N α * delta N rc ∧
      N ^ α * delta N horizon + N ^ α * delta N rc ≤ narrowClassWidth N α rc / 2 := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hp : N ^ α ≤ N ^ (2 * α) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have h1 : 1 ≤ N ^ (2 * α) := Real.one_le_rpow hN (by linarith)
  have hδ : 0 < delta N rc := Submission.Lib.K4XInterface.gδ_pos _ _
  have hh : delta N horizon ≤ delta N rc :=
    Submission.Obl.k4_clean_cover_graph_atlas.delta_antitone hN hdepth
  have hm := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hN0.le α)
  have hpδ := mul_le_mul_of_nonneg_right hp hδ.le
  unfold narrowClassWidth narrowClassCeiling
  constructor
  · nlinarith [Real.rpow_nonneg hN0.le (2 * α)]
  constructor
  · nlinarith only [h1,hδ]
  constructor <;> nlinarith only [hm,hpδ,hδ,Real.rpow_nonneg hN0.le (2 * α)]

theorem narrow_class_width_pos {N α rc : ℝ} (hN : 0 < N) :
    0 < narrowClassWidth N α rc := by
  unfold narrowClassWidth narrowClassCeiling
  have hh : 0 < delta N rc := Submission.Lib.K4XInterface.gδ_pos _ _
  positivity

theorem narrow_class_width_le_one {N L α rc : ℝ} (hN : 1 ≤ N)
    (hα : α ≤ L / 32) (hrc : L / 8 ≤ rc) (hlarge : 8 ≤ N ^ (L / 16)) :
    narrowClassWidth N α rc ≤ 1 := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hδ := (Submission.Obl.k4_profile_density_bounds.width_bounds hN0 rc).2
  have hpow : N ^ (2 * α - rc) ≤ N ^ (-(L / 16)) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  calc narrowClassWidth N α rc ≤ (4 * N ^ (2 * α)) * (2 * N ^ (-rc)) :=
         mul_le_mul_of_nonneg_left hδ (by unfold narrowClassCeiling; positivity)
       _ = 8 * N ^ (2 * α - rc) := by rw [sub_eq_add_neg,Real.rpow_add hN0]; ring
       _ ≤ 8 * N ^ (-(L / 16)) := mul_le_mul_of_nonneg_left hpow (by norm_num)
       _ ≤ 1 := by
         rw [Real.rpow_neg hN0.le]
         exact (mul_inv_le_iff₀ (Real.rpow_pos_of_pos hN0 _)).mpr (by simpa only [one_mul] using hlarge)

theorem narrow_class_light_ceiling {N α gain τ : ℝ} (hN : 1 ≤ N)
    (hα : 2 * α ≤ gain / 2) (hτ : 0 ≤ τ) (hlarge : 4 ≤ N ^ (gain / 2)) :
    narrowClassCeiling N α ≤ N ^ (gain + τ) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  calc narrowClassCeiling N α ≤ N ^ (gain / 2) * N ^ (2 * α) :=
         mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hN0.le _)
       _ = N ^ (gain / 2 + 2 * α) := (Real.rpow_add hN0 _ _).symm
       _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN (by linarith)

structure NarrowClassScales {W : ℕ} (p : OriginalPath W) (a : AtlasData p)
    (N L ρ Ξ α e loss κ₁ : ℝ) (m : ℕ) (s : ℕ → ℝ) where
  level : ℕ
  depth : ℝ
  gain : ℝ
  mesh : ℕ
  level_eq : level = groupDepth m s κ₁ (2 * Ξ) a.level
  level_valid : level < m
  atlas_before : a.level < level
  depth_mem : depth ∈ coarseDepthGrid L loss
  class_lower : L / 8 ≤ depth
  class_upper : depth ≤ L
  gain_lower : Ξ ≤ gain
  gain_upper : gain ≤ 1 / 8
  class_depth : p.r level + gain * L = depth
  room : p.r level + 2 * gain * L ≤ L
  original_depth_gap : p.r a.level + 4 * Ξ * L ≤ p.r level
  own_horizon : depth + 2 * Ξ * L ≤ p.r a.level + e *
    (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log N)
  deep : ∀ b : Fin p.C, p.lev b = level → a.deep N L α b
  mesh_pos : 1 ≤ mesh
  mesh_gain : N ^ (4 * Ξ * L) ≤ (mesh : ℝ)
  mesh_clock : (mesh : ℝ) * ((2 : ℝ) ^ p.T level)⁻¹ = ((2 : ℝ) ^ p.T a.level)⁻¹

section Actual

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {N L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 N L ω ν E B f κ₁ m s δ₀ Mp Dp σ)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid N L ω ν E B m s Ξ Mf Df 2 α e H)

include hp ha in
theorem exists_narrow_class_scales {ρ u loss : ℝ} (hN : 2 ≤ N) (hL : 0 < L)
    (hg : Grid κ₁ ρ m s Ξ δ₀ u) (hκ : 0 < κ₁) (hκ1 : κ₁ ≤ 1)
    (he : 0 < e) (he1 : e ≤ 1 / 8) (hfit : 2 * Ξ ≤ e * κ₁ ^ 2 / 64)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hloss : 0 < loss) (hlossΞ : loss ≤ Ξ * L / 2)
    (hα : α ≤ groupToleranceBound L ρ (2 * Ξ)) :
    Nonempty (NarrowClassScales p a N L ρ Ξ α e loss κ₁ m s) := by
  have hΞ : 0 < Ξ := hg.2.1
  have hδ : δ₀ ≤ Ξ / 100 := hg.2.2.2.2.2.2.2.2.2.1
  have hκsq : κ₁ ^ 2 ≤ κ₁ := by nlinarith
  have hsmall : 2 * Ξ ≤ κ₁ / 512 := by
    have hh := mul_le_mul he1 hκsq (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 8)
    linarith
  have hg2 := grid_double_gain hg hκ (hsmall.trans (by linarith))
  have ha2 := ha.gain_mono (show Ξ ≤ 2 * Ξ by linarith)
  let j := groupDepth m s κ₁ (2 * Ξ) a.level
  obtain ⟨hij,hjm,hmono,hclock,rc,hrc,hrclo,hrchi,hgainhi,hroom,hprecision⟩ :=
    narrow_depth_choice hp ha hN hL hg hκ hκ1 he he1 hfit hρ hρ1 hloss hlossΞ
  obtain ⟨_,_,hlo,_⟩ := groupDepth_nominal hg2 hκ hsmall a.level ha.1 ha.2.2.1
  have hlo' : s a.level + 6 * (Ξ / κ₁) ≤ s j := by
    simpa only [show 3 * (2 * Ξ) / κ₁ = 6 * (Ξ / κ₁) by ring] using hlo
  have hiAbs := abs_le.mp (hp.level_bounds a.level ha.1).1
  have hjAbs := abs_le.mp (hp.level_bounds j hjm).1
  have hΞκ : Ξ ≤ Ξ / κ₁ := (le_div_iff₀ hκ).mpr (by nlinarith)
  have hdepthgap : p.r a.level + 4 * Ξ * L ≤ p.r j := by
    have hc : s a.level + 2 * δ₀ + 4 * Ξ ≤ s j := by nlinarith only [hlo',hδ,hΞκ,hΞ]
    have hh := mul_le_mul_of_nonneg_right hc hL.le
    nlinarith only [hh,hiAbs,hjAbs]
  have hri : L / 8 ≤ p.r a.level := by
    have hsi := ha.2.1
    have hΞ8 := hg.2.2.1
    have hc : 1 / 8 ≤ s a.level - δ₀ := by linarith only [hsi,hδ,hΞ8]
    have hh := mul_le_mul_of_nonneg_right hc hL.le
    nlinarith only [hh,hiAbs]
  let ag := (rc - p.r j) / L
  have hag : ag * L = rc - p.r j := div_mul_cancel₀ _ hL.ne'
  obtain ⟨hT,hDpos,hDgain,hDratio⟩ :=
    clock_mesh_of_gap hp ha.1 hjm (show 1 < N by linarith) (by positivity : 0 < 4 * Ξ * L) hclock
  refine ⟨{
    level := j
    depth := rc
    gain := ag
    mesh := 2 ^ (p.T j - p.T a.level)
    level_eq := rfl
    level_valid := hjm
    atlas_before := hij
    depth_mem := hrc
    class_lower := ?_
    class_upper := ?_
    gain_lower := ?_
    gain_upper := ?_
    class_depth := by linarith only [hag]
    room := by nlinarith only [hroom,hag]
    original_depth_gap := hdepthgap
    own_horizon := hprecision
    deep := fun b hb => groupDepth_deep hp ha2 hN hL hg2 hκ hκ1 he he1 hfit hρ hρ1 hα b hb
    mesh_pos := Nat.succ_le_of_lt (by positivity)
    mesh_gain := by simpa only [Nat.cast_pow,Nat.cast_ofNat,j] using hDgain
    mesh_clock := by simpa only [Nat.cast_pow,Nat.cast_ofNat,j] using hDratio
  }⟩
  · have hh : p.r a.level ≤ rc := hmono.trans (hrclo.trans' (by nlinarith only [mul_pos hΞ hL]))
    exact hri.trans hh
  · exact (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid_bounds hL.le hloss hrc).2
  · apply (le_div_iff₀ hL).mpr
    linarith only [hrclo]
  · apply (div_le_iff₀ hL).mpr
    dsimp only [j]
    linarith only [hgainhi]

include hp ha in
theorem atlas_clock_polynomial_bound (hN : 1 ≤ N) (hL : 0 ≤ L)
    (hκ : 0 ≤ κ₁) (hκ1 : κ₁ ≤ 1) (hδ : δ₀ ≤ 1 / 2) :
    (2 : ℝ) ^ p.T a.level ≤ N ^ ⌈L⌉₊ := by
  have hi := hp.level_bounds a.level ha.1
  have hsi0 : 0 ≤ s a.level := by linarith [ha.2.1]
  have hsi1 := ha.2.2.1
  have hnom : κ₁ * s a.level + δ₀ ≤ 1 := by nlinarith
  calc _ ≤ N ^ ((κ₁ * s a.level + δ₀) * L) := hi.2.2.2.1
       _ ≤ N ^ ((⌈L⌉₊ : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hN
         ((mul_le_of_le_one_left hL hnom).trans (Nat.le_ceil _))
       _ = _ := Real.rpow_natCast _ _

end Actual
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
