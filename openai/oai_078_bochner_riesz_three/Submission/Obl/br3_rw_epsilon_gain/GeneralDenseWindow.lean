-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/GeneralDenseWindow.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.GeneralBushMoments
import Submission.Obl.br3_rw_epsilon_gain.GeneralBushCounts

open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.DenseWindowLeaf, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseAFromDensity.lean:15-37, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The remaining density input, on the original fine pins and the actual
window objects. All geometric and numerical consequences are supplied by
`caseALeaf_of_density`. -/
def DenseWindowLeaf (s θ : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ ε' : ℝ, 0 < ε' ∧ ∃ N₀ : ℕ,
    ∀ n : ℕ, N₀ ≤ n → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r ε₀ ε κ : ℝ) (P : Finset E2) (D S J₀ : Finset (E2 × E2))
        (cls : E2 × E2 → E2 × E2) (J₁ : ℕ → Finset (E2 × E2))
        (tb : ℕ → E2 × E2 → E2 × E2),
        0 < r → r ≤ r₀ → 0 < ε₀ → ε₀ ≤ ε' → 0 < ε → ε ≤ ε' → 0 < κ → κ ≤ ε' →
        Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb →
        ∀ d : ℝ, 0 ≤ d → ∀ p₀ ∈ S.image Prod.fst, ∀ h a : ℕ,
          0 < h → h < a → a ≤ n →
          (∀ i : ℕ, h ≤ i → i ≤ a → ptProfile r n S h - s * h ≤ ptProfile r n S i - s * i) →
          (∀ t : ℕ, t ≤ n → |bushProfile r n S p₀ t - s * t| ≤ d * n) →
          ∃ T ∈ S.image (fun q => tb h (tb a (cls q))),
            r ^ (3 * d + e) * (((windowPins S cls tb a h T).image
              (tubeCol (tubeAxis T) (palScale r n h / 2))).card : ℝ) *
              (windowLines S cls tb a h T).card ≤
            ((((windowPins S cls tb a h T).image (tubeCol (tubeAxis T) (palScale r n h / 2))) ×ˢ
              windowLines S cls tb a h T).filter (fun p : ℝ × (E2 × E2) =>
                ∃ x ∈ windowPins S cls tb a h T, windowPin S cls tb a h T p.2 x ∧
                  tubeCol (tubeAxis T) (palScale r n h / 2) x = p.1)).card

end
end Submission.Obl.br3_rw_epsilon_gain.GeneralBush



-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.denseWindowLeaf, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/DenseWindowLeaf.lean:11-167, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The dense-window estimate with all regularity constants and fine-scale
cutoffs chosen before the configuration. -/
theorem denseWindowLeaf {s θ : ℝ} (hs0 : 0 ≤ s) (hsθ : s < θ) (hθ : θ ≤ 1) :
    DenseWindowLeaf s θ := by
  have hs1 : s < 1 := hsθ.trans_le hθ
  intro e he
  let ζ := min (e / 10) (1 / 10)
  let ν := ζ / 10
  let ℓ := min 1 (ζ / 100)
  let ε' := min 1 (min (ζ / 100) (min (ℓ * (θ - s) / 2) (ν * (θ - s) / 128)))
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have hζe : ζ ≤ e / 10 := min_le_left _ _
  have hζ1 : ζ ≤ 1 / 10 := min_le_right _ _
  have hν1 : ν ≤ 1 := by dsimp [ν]; linarith
  have hν : 0 < ν := by dsimp [ν]; positivity
  have hℓ : 0 < ℓ := by dsimp [ℓ]; positivity
  have hℓ1 : ℓ ≤ 1 := min_le_left _ _
  have hℓζ : ℓ ≤ ζ / 100 := min_le_right _ _
  have hε' : 0 < ε' := by
    dsimp only [ε']
    exact lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hε'1 : ε' ≤ 1 := min_le_left _ _
  have hε'ζ : ε' ≤ ζ / 100 := (min_le_right _ _).trans (min_le_left _ _)
  have hε'κ : ε' ≤ ℓ * (θ - s) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε'M : ε' ≤ ν * (θ - s) / 128 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (8 / ζ) 1)
  refine ⟨ε', hε', N₀, ?_⟩
  intro n hn₀
  have hnR : (N₀ : ℝ) ≤ n := by exact_mod_cast hn₀
  have hn1 : (1 : ℝ) < n := (lt_of_le_of_lt (le_max_right _ _) hN₀).trans_le hnR
  have hn : 0 < n := by exact_mod_cast (lt_trans zero_lt_one hn1)
  have hsize : 8 / ζ ≤ (n : ℝ) :=
    (le_max_left _ _).trans (hN₀.le.trans hnR)
  have hgap : 2 ≤ ζ * n / 4 := by
    have hh := (div_le_iff₀ hζ).mp hsize
    nlinarith
  let C : ℝ := 10000000000000000 * ((n : ℝ) + 1)
  have hCbig : (10000000000000000 : ℝ) ≤ C := by
    dsimp [C]
    nlinarith only [Nat.cast_nonneg (α := ℝ) n]
  have hC0 : 0 ≤ C := by linarith
  obtain ⟨rE, hrE, hrE4, hsecond⟩ := tube_second_moment hs0 hsθ hθ hν hν1
  obtain ⟨rB, hrB, _, hbase⟩ := exists_palBase_cutoff (by norm_num : (1 : ℝ) < 128) hn
  obtain ⟨rC, hrC, _, hconstant⟩ :=
    Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.exists_power_bound C
      (show 0 < ζ / 4 by positivity)
  obtain ⟨rF, hrF, hfarcut⟩ := Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_slab_local_linearity.exists_small_rpow
    (show 0 < ℓ * (θ - s) / 2 by positivity) (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨min rE (min rB (min rC rF)), by positivity, ?_⟩
  intro r ε₀ ε κ P D S J₀ cls J₁ tb hr hsmall hε₀ hε₀small hε hεsmall hκ hκsmall H d hd p₀ hp₀ h a hh hha han hright hunif
  have hrE' : r ≤ rE := hsmall.trans (min_le_left _ _)
  have hrB' : r ≤ rB := hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrC' : r ≤ rC := hsmall.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrF' : r ≤ rF := hsmall.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hr4 : r ≤ 1 / 4 := hrE'.trans hrE4
  have hr1 : r < 1 := by linarith only [hr4]
  have hb128 : 128 ≤ palBase r n := hbase r hr hrB'
  have hB : 1 < palBase r n := palBase_gt_one hr hr1 hn
  have hB0 : 0 < palBase r n := palBase_pos hr
  have hB2 : 1 ≤ (palBase r n) ^ (2 : ℕ) := one_le_pow₀ hB.le
  have hCpow : C ≤ palBase r n ^ (ζ * n / 4) := by
    have hc := hconstant r hr hrC'
    rw [rpow_eq_palBase hr hn] at hc
    convert hc using 1 <;> congr 1 <;> ring
  have hBpow : (palBase r n) ^ (2 : ℕ) ≤ palBase r n ^ (ζ * n / 4) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hB.le (by exact_mod_cast hgap)
  have hbudget : C * (palBase r n) ^ (2 : ℕ) * r ^ (-(ζ / 2)) ≤
      palBase r n ^ (ζ * n) := by
    calc
      _ ≤ (palBase r n ^ (ζ * n / 4)) * (palBase r n ^ (ζ * n / 4)) * r ^ (-(ζ / 2)) := by
        gcongr
      _ = palBase r n ^ (ζ * n) := by
        rw [rpow_eq_palBase hr hn, ← Real.rpow_add hB0, ← Real.rpow_add hB0]
        congr 1
        ring
  have hcoef (c k : ℝ) (hc : 0 ≤ c) (hcC : c ≤ C) (hk : k ≤ ζ / 2) :
      c * (palBase r n) ^ (2 : ℕ) * r ^ (-k) ≤ palBase r n ^ (ζ * n) := by
    apply le_trans _ hbudget
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_right hcC (sq_nonneg _)
    · exact Real.rpow_le_rpow_of_exponent_ge hr hr1.le (by linarith)
    · exact Real.rpow_nonneg hr.le _
    · exact mul_nonneg hC0 (sq_nonneg _)
  have hplain (c k : ℝ) (hc : 0 ≤ c) (hcC : c ≤ C) (hk : k ≤ ζ / 2) :
      c * r ^ (-k) ≤ palBase r n ^ (ζ * n) := by
    apply le_trans _ (hcoef c k hc hcC hk)
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr.le _)
    calc c = c * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hB2 hc
  have hεζ : ε ≤ ζ / 100 := hεsmall.trans hε'ζ
  have hε₀ζ : ε₀ ≤ ζ / 100 := hε₀small.trans hε'ζ
  have hκℓ : κ ≤ ℓ * (θ - s) / 2 := hκsmall.trans hε'κ
  have hℓs : ℓ * s ≤ ζ / 100 :=
    (mul_le_mul_of_nonneg_left hs1.le hℓ.le).trans (by simpa using hℓζ)
  have hfar : r ^ (-κ + ℓ * (θ - s)) ≤ 1 / 2 := by
    apply le_trans _ (hfarcut r hr hrF')
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1.le (by linarith)
  have hRsmall : palScale r n a ≤ 1 / 8 := by
    have hscale := palScale_le_inv_base hr hr1 hn (hh.trans_le hha.le)
    have hinv : (palBase r n)⁻¹ ≤ (128 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hb128
    linarith [hscale.trans hinv]
  have hEp0 := hsecond r ε₀ ε κ n P D S J₀ cls J₁ tb hrE'
    (hεsmall.trans hε'1) (by linarith [hεsmall.trans hε'M, hκsmall.trans hε'M])
    hb128 H h a hh hha.le han
  have hfactor : r ^ (-ν) ≤ 3 * r ^ (-(4 * ε + ν)) := by
    have hp : r ^ (-ν) ≤ r ^ (-(4 * ε + ν)) :=
      Real.rpow_le_rpow_of_exponent_ge hr hr1.le (by linarith)
    have hn : 0 ≤ r ^ (-(4 * ε + ν)) := by positivity
    linarith
  have hEp := hEp0.trans (mul_le_mul_of_nonneg_right hfactor
    (sq_nonneg (cellCount (S.image Prod.fst) (palScale r n h) : ℝ)))
  have hWcoef : 8586240 * r ^ (-4 * ε) ≤ palBase r n ^ (ζ * n) := by
    convert hplain 8586240 (4 * ε) (by norm_num) (by linarith only [hCbig]) (by linarith only [hεζ, hζ]) using 1 <;> congr 1 <;> ring
  have hEcoef : 3 * r ^ (-(4 * ε + ν)) ≤ palBase r n ^ (ζ * n) :=
    hplain 3 (4 * ε + ν) (by norm_num) (by linarith only [hCbig]) (by dsimp [ν]; linarith only [hεζ, hζ])
  have hJcoef : (67080 : ℝ) ^ (2 : ℕ) * 5200 * r ^ (-(12 * ε + ε₀ + ℓ * s)) ≤
      palBase r n ^ (ζ * n) :=
    hplain (67080 ^ (2 : ℕ) * 5200) (12 * ε + ε₀ + ℓ * s)
      (by positivity) (by norm_num; linarith only [hCbig]) (by linarith only [hεζ, hε₀ζ, hℓs, hζ])
  have hIcoef : 72 * r ^ (-2 * ε) ≤ palBase r n ^ (ζ * n) := by
    convert hplain 72 (2 * ε) (by norm_num) (by linarith only [hCbig]) (by linarith only [hεζ, hζ]) using 1 <;> congr 1 <;> ring
  have hUcoef : 4829760000000 * (palBase r n) ^ (2 : ℕ) * r ^ (-4 * ε) ≤
      palBase r n ^ (ζ * n) := by
    convert hcoef 4829760000000 (4 * ε) (by norm_num) (by linarith only [hCbig]) (by linarith only [hεζ, hζ]) using 1 <;> congr 1 <;> ring
  have hcard : ((Finset.Icc h a).card : ℝ) ≤ (n : ℝ) + 1 := by
    have hh : (Finset.Icc h a).card ≤ n + 1 := by rw [Nat.card_Icc]; omega
    exact_mod_cast hh
  have hnC : (n : ℝ) + 1 ≤ C := by dsimp [C]; nlinarith only [Nat.cast_nonneg (α := ℝ) n]
  have hpalette : ((Finset.Icc h a).card : ℝ) ≤ palBase r n ^ (ζ * n) := by
    have hb := hplain ((n : ℝ) + 1) 0 (by positivity) hnC (by positivity)
    simp only [neg_zero, Real.rpow_zero, mul_one] at hb
    exact hcard.trans hb
  have hconstantD : 10648 ≤ palBase r n ^ (ζ * n) := by
    have hb := hplain 10648 0 (by norm_num) (by linarith only [hCbig]) (by positivity)
    simpa only [neg_zero, Real.rpow_zero, mul_one] using hb
  have hhn : h ≤ n := hha.le.trans han
  have hrδ : r ≤ palScale r n a := r_le_palScale hr hr1 hn han
  have hρ : palScale r n h ≤ 1 / 2 := by
    have hscale := palScale_le_inv_base hr hr1 hn hh
    have hinv : (palBase r n)⁻¹ ≤ (128 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hb128
    linarith [hscale.trans hinv]
  have h108 : 108 * palScale r n a ≤ palScale r n h := by
    have hρpos := palScale_pos (n := n) hr h
    have hratio := palScale_ratio_le_inv hr hr1 hn hha
    have hinv : (palBase r n)⁻¹ ≤ (128 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hb128
    have hratio' : palScale r n a / palScale r n h ≤ 1 / 128 := by
      simpa only [one_div] using hratio.trans hinv
    have hx := (div_le_iff₀ hρpos).mp hratio'
    nlinarith only [hx, hρpos]
  obtain ⟨T, hT, hdense⟩ := H.dense_window_columns hr1 hn hs0 hs1.le hε.le
    hha.le han hRsmall hℓ1 hfar (by positivity : 0 ≤ ζ * n) hp₀ hEp
    hWcoef hEcoef hJcoef hIcoef hUcoef hpalette hright hunif hhn hrδ hρ h108
  have hdensity : r ^ (3 * d + e) ≤
      palBase r n ^ (-(3 * (d * n) + 9 * (ζ * n))) / 8 / 1331 := by
    rw [div_div]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 8 * 1331)).mpr
    calc
      r ^ (3 * d + e) * (8 * 1331) ≤ r ^ (3 * d + e) * palBase r n ^ (ζ * n) := by
        exact mul_le_mul_of_nonneg_left (by norm_num at hconstantD ⊢; exact hconstantD)
          (Real.rpow_nonneg hr.le _)
      _ ≤ _ := by
        rw [rpow_eq_palBase hr hn, ← Real.rpow_add hB0]
        apply Real.rpow_le_rpow_of_exponent_le hB.le
        have hh := mul_le_mul_of_nonneg_right hζe (Nat.cast_nonneg (α := ℝ) n)
        nlinarith only [hh]
  refine ⟨T, hT, le_trans ?_ hdense⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hdensity (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush


