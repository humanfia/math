-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/GeneralBushLineFrostman.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.GeneralBushWindow
import Submission.Obl.br3_rw_epsilon_gain.GeneralBushCounts

open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high

/-! Line-chart nonconcentration from the actual pin moment at every palette scale. -/

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.lineFrConst, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowLineFrostman.lean:385-387, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The constant of the tube-line Frostman bound of a window tube. -/
noncomputable def lineFrostmanConstant (r s ε c Cp L d B : ℝ) : ℝ :=
  max 1 (windowConstant r s ε (r ^ (-ε)) c Cp L * r ^ (-(4 * d)) * (320 * B) ^ (2 * s))

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.window_line_frostman, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowLineFrostman.lean:403-543, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Tube-line Frostman of a window tube**, in the frame of `caseA_window_false` /
`caseA_window_two_ends_false` (x0672): axis `tubeAxis T`, central line `lineChart (tubeAxis T) T`,
vertical scale `4 · 16 ρ`, every `ρ' ≥ δ / (100 ρ)` (below both tolerances `243 δ / (128 ρ)` and
`tubeTol (27 δ) (16 ρ) (ρ / 2) ≥ 108 δ / (64 ρ)`). With near-uniform bushes
`|F t - s t| ≤ d n`:
`#{j ∈ windowLines : tubeLine j ∈ ρ'-square} ≤ lineFrConst · ρ' ^ (2 s) · #windowLines`. -/
theorem Config.window_line_frostman_of_moments (hC : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hn : 0 < n) (hr1 : r < 1)
    {a h : ℕ} (ha : a ≤ n) (hh : h ≤ n)
    (hδρ : 2 * palScale r n a ≤ palScale r n h) (hrρ : 10 * r ≤ palScale r n h)
    (hρsmall : 21440 * palBase r n * palScale r n h ≤ 1 / 2)
    {T : E2 × E2} (hT : T ∈ S.image (fun q => tb h (tb a (cls q))))
    {p₀ : E2} (hp₀ : p₀ ∈ S.image Prod.fst) {c : ℝ} (hrc : r ≤ c)
    (hcfar : r ^ (-κ) * c ^ (θ - s) ≤ 1 / 2) (Cp : ℝ) (hCp0 : 0 ≤ Cp)
    (hMoments : ∀ i : ℕ, i ≤ n → 2 * r ≤ palScale r n i →
      26 * palScale r n i ≤ 1 / 2 →
      (∑ t ∈ S.image (fun q => tb i (cls q)),
        (((S.filter (fun q => tb i (cls q) = t)).image Prod.fst).card : ℝ) ^ 2) ≤
          Cp * ((S.image Prod.fst).card : ℝ) ^ 2) {d : ℝ}
    (hunif : ∀ t : ℕ, t ≤ n → |bushProfile r n S p₀ t - s * t| ≤ d * n) :
    ∀ x y ρ' : ℝ, palScale r n a / (100 * palScale r n h) ≤ ρ' →
      (((windowLines S cls tb a h T).filter (fun j =>
        |(tubeLine (tubeAxis T) (lineChart (tubeAxis T) T).1 (lineChart (tubeAxis T) T).2
          (4 * (16 * palScale r n h)) j).1 - x| ≤ ρ' ∧
        |(tubeLine (tubeAxis T) (lineChart (tubeAxis T) T).1 (lineChart (tubeAxis T) T).2
          (4 * (16 * palScale r n h)) j).2 - y| ≤ ρ')).card : ℝ) ≤
      lineFrostmanConstant r s ε c Cp (S.image cls).card d
        (palBase r n) * ρ' ^ (2 * s) * (windowLines S cls tb a h T).card := by
  classical
  intro x y ρ' hρ'
  have hr := hC.fail.r_pos
  have hB := palBase_gt_one hr hr1 hn
  have hpal : ∀ j : ℕ, 0 < palScale r n j := fun j =>
    Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hr _) _
  set δ := palScale r n a with hδdef
  set ρ := palScale r n h with hρdef
  set B := palBase r n with hBdef
  have hδ : 0 < δ := hpal a
  have hρ : 0 < ρ := hpal h
  have hrδ : r ≤ δ := r_le_palScale hr hr1 hn ha
  have hρ'pos : 0 < ρ' := lt_of_lt_of_le (by positivity) hρ'
  set J := windowLines S cls tb a h T with hJdef
  set Sq := J.filter (fun j =>
    |(tubeLine (tubeAxis T) (lineChart (tubeAxis T) T).1 (lineChart (tubeAxis T) T).2
      (4 * (16 * ρ)) j).1 - x| ≤ ρ' ∧
    |(tubeLine (tubeAxis T) (lineChart (tubeAxis T) T).1 (lineChart (tubeAxis T) T).2
      (4 * (16 * ρ)) j).2 - y| ≤ ρ') with hSqdef
  have hSqJ : (Sq.card : ℝ) ≤ J.card := by exact_mod_cast Finset.card_filter_le _ _
  have hK1 : 1 ≤ lineFrostmanConstant r s ε c Cp
      (S.image cls).card d B := le_max_left _ _
  by_cases hbig : 1 ≤ ρ'
  · -- trivial range
    have : 1 ≤ ρ' ^ (2 * s) := Real.one_le_rpow hbig (by linarith)
    calc (Sq.card : ℝ) ≤ J.card := hSqJ
      _ = 1 * 1 * J.card := by ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          exact mul_le_mul hK1 this zero_le_one (by linarith)
  · push Not at hbig
    -- the facts of `T`
    obtain ⟨qT, hqTS, hqTT⟩ := Finset.mem_image.mp hT
    obtain ⟨htbJ₁a, htbJ₀a, hJ₀4, -, -, -⟩ := hC.tube_facts ha
    obtain ⟨htbJ₁h, htbJ₀h, -, hJ₁nh, -, -⟩ := hC.tube_facts hh
    have hTJ₁ : T ∈ J₁ h := by
      rw [← hqTT]; exact htbJ₁h _ (htbJ₀a _ (hC.label_facts hqTS).2.2.2.1)
    obtain ⟨hT4, hT2⟩ := hJ₁nh T hTJ₁
    have hρ12 : ρ ≤ 1 / 2 := by nlinarith
    -- the transversality of the window lines
    have hgeo := (window_geometry hC ha hh hrδ T).1
    have hJt : ∀ j ∈ J, ‖j.2‖ = 1 ∧ ‖j.1‖ ≤ 4 ∧ 1 / 2 ≤ |inner ℝ j.2 (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp (tubeAxis T))| := by
      intro j hj
      obtain ⟨h1, h2, h3, h4⟩ := hgeo j hj
      exact ⟨h1, h2, (near_tube_chart (lam := 4 * (16 * ρ)) hT2 hT4 h1 hρ12 (by positivity)
        h3 h4).1⟩
    -- the palette index at the scale `W = 5 λ ρ' = 320 ρ ρ'`
    set W := 5 * (4 * (16 * ρ)) * ρ' with hW
    have hWδ2 : 2 * δ ≤ W := by
      have h1 : δ / (100 * ρ) * ρ ≤ ρ' * ρ := mul_le_mul_of_nonneg_right hρ' hρ.le
      have h2 : δ / (100 * ρ) * ρ = δ / 100 := by field_simp
      rw [hW]; nlinarith
    have hWδ : δ ≤ W := by linarith
    have hW1 : W ≤ 1 := by
      rw [hW]; nlinarith
    obtain ⟨i, hia, hWi, hiBW⟩ := exists_palette_index hr hr1 hn hWδ hW1
    have hi : i ≤ n := le_trans hia ha
    have hw67 : 67 * palScale r n i ≤ 1 / 2 := by
      have : palScale r n i ≤ B * (320 * ρ) := by
        calc palScale r n i ≤ B * W := hiBW
          _ ≤ B * (320 * ρ) := by
              apply mul_le_mul_of_nonneg_left _ (by linarith)
              rw [hW]; nlinarith
      nlinarith
    have hrw : 2 * r ≤ palScale r n i := by linarith
    have hsq := hC.window_square_le_of_moment (cT := (lineChart (tubeAxis T) T).1)
      (aT := (lineChart (tubeAxis T) T).2) hs0 hs1 ha hh hi (le_trans hWδ hWi) hw67 hrw hδρ hrρ
      (by nlinarith) (hC.bal_tube2 h hh a ha) hT hp₀ hrc hcfar Cp hCp0 (hMoments i hi hrw (by linarith))
      (tubeAxis_norm hT2) (by positivity : (0 : ℝ) < 4 * (16 * ρ)) hρ'pos hWi hJt x y
    -- the arc-average ratio
    obtain ⟨q₀, hq₀S, hq₀p⟩ := Finset.mem_image.mp hp₀
    have hne : (bushOf S p₀).Nonempty := ⟨q₀.2, by rw [mem_bushOf, ← hq₀p]; exact hq₀S⟩
    have hratio := arcAvg_ratio_sq_le hr hr1 hn hne hi hh hunif
    have hscale : palScale r n i / ρ ≤ 320 * B * ρ' := by
      rw [div_le_iff₀ hρ]
      calc palScale r n i ≤ B * W := hiBW
        _ = 320 * B * ρ' * ρ := by rw [hW]; ring
    have hpow : (palScale r n i / ρ) ^ (2 * s) ≤ (320 * B) ^ (2 * s) * ρ' ^ (2 * s) := by
      have h320 : (0 : ℝ) ≤ 320 * B := by linarith
      rw [← Real.mul_rpow h320 hρ'pos.le]
      exact Real.rpow_le_rpow (div_nonneg (hpal i).le hρ.le) hscale (by linarith)
    -- the constants
    have hK : 0 ≤ r ^ (-ε) := Real.rpow_nonneg hr.le _
    have hc : 0 < c := lt_of_lt_of_le hr hrc
    have hwin0 : 0 ≤ windowConstant r s ε (r ^ (-ε)) c Cp (S.image cls).card := by
      unfold windowConstant
      have hq := quadConst_nonneg (s := s) (ε := ε) hr hK hc
      have hn := nearTubeConst_pos.le
      positivity
    have hwin : windowConstant r s ε (r ^ (-ε)) c Cp (S.image cls).card ≤
        windowConstant r s ε (r ^ (-ε)) c Cp (S.image cls).card := le_rfl
    have hr4 : 0 ≤ r ^ (-(4 * d)) := Real.rpow_nonneg hr.le _
    have hsq0 : (0 : ℝ) ≤ (arcAvg (palScale r n i) S p₀ / arcAvg (palScale r n h) S p₀) ^ 2 :=
      sq_nonneg _
    calc (Sq.card : ℝ)
        ≤ windowConstant r s ε (r ^ (-ε)) c Cp (S.image cls).card *
          (arcAvg (palScale r n i) S p₀ / arcAvg (palScale r n h) S p₀) ^ 2 * J.card := hsq
      _ ≤ windowConstant r s ε (r ^ (-ε)) c Cp (S.image cls).card * ((palScale r n i / ρ) ^ (2 * s) * r ^ (-(4 * d))) * J.card := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          exact mul_le_mul hwin hratio hsq0 (le_trans hwin0 hwin)
      _ ≤ windowConstant r s ε (r ^ (-ε)) c Cp (S.image cls).card * (((320 * B) ^ (2 * s) * ρ' ^ (2 * s)) * r ^ (-(4 * d))) *
              J.card := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          apply mul_le_mul_of_nonneg_left _ (le_trans hwin0 hwin)
          exact mul_le_mul_of_nonneg_right hpow hr4
      _ = (windowConstant r s ε (r ^ (-ε)) c Cp (S.image cls).card * r ^ (-(4 * d)) * (320 * B) ^ (2 * s)) * ρ' ^ (2 * s) *
              J.card := by ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          apply mul_le_mul_of_nonneg_right (le_max_right _ _)
          exact Real.rpow_nonneg hρ'pos.le _

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush
