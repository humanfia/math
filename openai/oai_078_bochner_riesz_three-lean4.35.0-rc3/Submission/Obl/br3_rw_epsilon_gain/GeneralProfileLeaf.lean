-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/GeneralProfileLeaf.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.GeneralProfileUniform
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part35

open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high

/-! Uniformity for point profiles of dimension theta above the angular slope s. -/

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.UniformityLeaf, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Leaves.lean:121-133, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Leaf (U), the profile analysis: approximate monotonicity, slope `≤ 1`, endpoint `s n`,
the lower bounds and the premise, all with additive slack `e n`, force
`F t ≤ s t + d n`. (x0651's `small_frontloading_of_all_scale_energy` is the exact form.) -/
def UniformityLeaf (s θ : ℝ) : Prop :=
  ∀ d : ℝ, 0 < d → ∃ e : ℝ, 0 < e ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ F G : ℕ → ℝ,
    |F n - s * n| ≤ e * n →
    (∀ i j : ℕ, i ≤ j → j ≤ n → F i ≤ F j + e * n) →
    (∀ i j : ℕ, i ≤ j → j ≤ n → F j - F i ≤ ((j : ℝ) - i) + e * n) →
    (∀ t : ℕ, t ≤ n → s * t - e * n ≤ F t) →
    (∀ t : ℕ, t ≤ n → θ * (t : ℝ) - e * n ≤ G t ∧ G t ≤ 2 * t + e * n) →
    (∀ h a : ℕ, 0 < h → h ≤ a → a ≤ n → ∃ y : ℕ, h ≤ y ∧ y ≤ a ∧
      G y + F (a - y) ≤ F a + G h - F h + e * n) →
    ∀ t : ℕ, t ≤ n → F t ≤ s * t + d * n

end
end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.uniformityLeaf, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Uniformity.lean:76-140, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **The uniformity leaf** from x0651's `small_frontloading_of_all_scale_energy`. -/
theorem uniformityLeaf {s θ : ℝ} (hs0 : 0 < s) (hsθ : s < θ) (hθ : θ ≤ 1) :
    UniformityLeaf s θ := by
  intro d hd
  obtain ⟨d', hd'⟩ : ∃ d' : ℝ, d' = min (d / 2) s := ⟨_, rfl⟩
  have hd'0 : 0 < d' := by rw [hd']; exact lt_min (by positivity) hs0
  have hd's : d' ≤ s := by rw [hd']; exact min_le_right _ _
  have hd'd : d' ≤ d / 2 := by rw [hd']; exact min_le_left _ _
  obtain ⟨εx, n₀, hεx, _, hX⟩ :=
    Profiles.small_frontloading hs0 hsθ hθ hd'0
  refine ⟨min (εx / 8) (d / 8), lt_min (by positivity) (by positivity), n₀, ?_⟩
  intro n hn F G hFn hmono hlip hFge hG hprem t ht
  set e := min (εx / 8) (d / 8) with he
  have he0 : 0 < e := lt_min (by positivity) (by positivity)
  have heεx : e ≤ εx / 8 := min_le_left _ _
  have hed : e ≤ d / 8 := min_le_right _ _
  have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hen : 0 ≤ e * n := by positivity
  have heεn : 8 * (e * n) ≤ εx * n := by nlinarith
  have hedn : 8 * (e * n) ≤ d * n := by nlinarith
  -- the shifted envelope
  set H : ℕ → ℝ := envelope F n with hH
  set δ : ℝ := s * n - H n with hδ
  have hHle : ∀ j, j ≤ n → H j ≤ F j := fun j hj => envelope_le F hj
  have hHge : ∀ j, j ≤ n → F j - e * n ≤ H j := fun j hj => le_envelope F hmono hlip hj
  have hFn' := abs_le.mp hFn
  have hδ1 : δ ≤ 2 * (e * n) := by
    have := hHge n le_rfl
    rw [hδ]; linarith
  have hδ2 : -(e * n) ≤ δ := by
    have := hHle n le_rfl
    rw [hδ]; linarith
  have hfin := hX n hn G (fun j => H j + δ)
    (by simp only [hδ]; ring)
    (fun i j hij _ => by
      have := envelope_mono F n hij
      simp only [hH] at this ⊢
      linarith)
    (fun t ht => by
      have := (hG t ht).1
      linarith)
    (fun t ht => by
      have := (hG t ht).2
      linarith)
    (fun t ht => by
      have h1 := hFge t ht
      have h2 := hHge t ht
      beta_reduce
      linarith)
    (fun a h ha hh hha => by
      obtain ⟨y, hy1, hy2, hy3⟩ := hprem h a hh hha ha
      refine ⟨y, hy1, hy2, ?_⟩
      have h1 := hHle (a - y) (le_trans (Nat.sub_le a y) ha)
      have h2 := hHge a ha
      have h3 := hHle h (le_trans hha ha)
      beta_reduce
      linarith)
    t ht
  have h1 := hHge t ht
  have h2 : d' * n ≤ d / 2 * n := mul_le_mul_of_nonneg_right hd'd hn'
  beta_reduce at hfin
  linarith

end
end Submission.Obl.br3_rw_epsilon_gain.GeneralBush
