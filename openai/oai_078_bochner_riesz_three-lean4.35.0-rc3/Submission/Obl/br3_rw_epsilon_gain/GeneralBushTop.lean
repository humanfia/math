-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/GeneralBushTop.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.GeneralBushPremise
import Submission.Obl.br3_rw_epsilon_gain.GeneralHalving

open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.CaseALeaf, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Leaves.lean:135-150, lib da2150fe199f.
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

/-- Leaf (A), case A: a window `[h, a]` with `a / 2 ≤ h ≤ (1 - c) a`, `n ≤ L a`, on which
`h` is a right-min of `G - s·id`, with near-uniform bushes `|F t - s t| ≤ d n`, is
impossible. The leaf chooses `d` and the admissible exponents `ε'` from the window
fraction `c` and the ratio `L`. -/
def CaseALeaf (s θ : ℝ) : Prop :=
  ∀ c L : ℝ, 0 < c → 1 ≤ L → ∃ d ε' : ℝ, 0 < d ∧ 0 < ε' ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    ∃ r₁ : ℝ, 0 < r₁ ∧
    ∀ (r ε₀ ε κ : ℝ) (P : Finset E2) (D S J₀ : Finset (E2 × E2))
      (cls : E2 × E2 → E2 × E2) (J₁ : ℕ → Finset (E2 × E2)) (tb : ℕ → E2 × E2 → E2 × E2),
      0 < r → r ≤ r₁ → 0 < ε₀ → ε₀ ≤ ε' → 0 < ε → ε ≤ ε' → 0 < κ → κ ≤ ε' →
      Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb →
      ∀ p₀ ∈ S.image Prod.fst, ∀ h a : ℕ, a ≤ n → (n : ℝ) ≤ L * a → (a : ℝ) ≤ 2 * h →
        (h : ℝ) + c * a ≤ a →
        (∀ i : ℕ, h ≤ i → i ≤ a → ptProfile r n S h - s * h ≤ ptProfile r n S i - s * i) →
        (∀ t : ℕ, t ≤ n → |bushProfile r n S p₀ t - s * t| ≤ d * n) →
        False

end
end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
/-- Quantitative failure is impossible at one fixed pair of dimensions. -/
def FailureImpossible (s θ : ℝ) : Prop :=
  ∃ ε₀ η r₀ : ℝ, 0 < ε₀ ∧ 0 < η ∧ 0 < r₀ ∧
    ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ P : Finset E2, ∀ D : Finset (E2 × E2),
      Data r s θ ε₀ η P D → False
end Submission.Obl.br3_rw_epsilon_gain.GeneralBush


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.high_range_of_leaves, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TopLevel.lean:254-435, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **The high range from its leaves.** -/
theorem failure_impossible_of_caseA {s θ : ℝ} (hs0 : 0 < s) (hsθ : s < θ) (hθ : θ ≤ 1)
    (hA : CaseALeaf s θ) : FailureImpossible s θ := by
  have hs1 : s < 1 := hsθ.trans_le hθ
  have hC := configLeaf hs0 hsθ hθ
  have hE := premiseLeaf hs0.le hsθ hθ
  have hU := uniformityLeaf hs0 hsθ hθ
  have h1s : 0 < θ - s := by linarith
  have h2s : 0 < 2 - s := by linarith
  -- the window fraction and the number of halvings
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (θ - s) / (8 * (2 + (θ - s))) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈4 / (θ - s)⌉₊ + 2 := ⟨_, rfl⟩
  have hKs : (4 : ℝ) / (θ - s) + 3 ≤ 2 ^ K := by
    have h1 : K + 1 ≤ 2 ^ K := Nat.lt_two_pow_self
    have h2 := Nat.le_ceil (4 / (θ - s))
    have h3 : ((K + 1 : ℕ) : ℝ) ≤ ((2 ^ K : ℕ) : ℝ) := by exact_mod_cast h1
    rw [hK] at h3
    push_cast at h3
    rw [hK]
    linarith
  have hL1 : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
  obtain ⟨d, εA, hd, hεA, NA, hA1⟩ := hA c (2 ^ K) hc0 hL1
  obtain ⟨eU, heU, NU, hU1⟩ := hU d hd
  obtain ⟨εP, hεP, NP, hE1⟩ := hE (eU / 2) (by positivity)
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ, ζ = min (min ((θ - s) / (32 * 2 ^ K)) (eU / 8)) (d / 8) :=
    ⟨_, rfl⟩
  have hζ0 : 0 < ζ := by rw [hζ]; exact lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hζ1 : ζ * 2 ^ K ≤ (θ - s) / 32 := by
    have h1 : ζ ≤ (θ - s) / (32 * 2 ^ K) := by
      rw [hζ]; exact (min_le_left _ _).trans (min_le_left _ _)
    have h2 : (0 : ℝ) < 2 ^ K := by positivity
    calc ζ * 2 ^ K ≤ (θ - s) / (32 * 2 ^ K) * 2 ^ K := mul_le_mul_of_nonneg_right h1 h2.le
      _ = (θ - s) / 32 := by field_simp
  have hζ2 : ζ ≤ eU / 8 := by rw [hζ]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hζ3 : ζ ≤ d / 8 := by rw [hζ]; exact min_le_right _ _
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = min (min εA εP) ζ := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; exact lt_min (lt_min hεA hεP) hζ0
  have hκA : κ ≤ εA := by rw [hκ]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hκP : κ ≤ εP := by rw [hκ]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hκζ : κ ≤ ζ := by rw [hκ]; exact min_le_right _ _
  obtain ⟨ε, hε0, hεκ, η₀, hη₀, hC1⟩ := hC κ hκ0
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = max (max (max NA NU) NP) (⌈64 / (θ - s)⌉₊ + 1) := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; exact le_trans (by omega) (le_max_right _ _)
  have hMs : 64 / (θ - s) ≤ (M : ℝ) := by
    have h1 : ⌈64 / (θ - s)⌉₊ + 1 ≤ M := by rw [hM]; exact le_max_right _ _
    have h2 := Nat.le_ceil (64 / (θ - s))
    have h3 : ((⌈64 / (θ - s)⌉₊ + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast h1
    push_cast at h3
    linarith
  have hM2 : 2 ≤ (θ - s) / 32 * M := by
    have := mul_le_mul_of_nonneg_left hMs (by positivity : (0 : ℝ) ≤ (θ - s) / 32)
    have h32 : (θ - s) / 32 * (64 / (θ - s)) = 2 := by field_simp; ring
    linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 ^ K * M := ⟨_, rfl⟩
  have hMn : M ≤ n := by rw [hn]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hn0 : 0 < n := lt_of_lt_of_le (by omega) hMn
  have hNAM : NA ≤ M := by
    rw [hM]; exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  have hNUM : NU ≤ M := by
    rw [hM]; exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have hNPM : NP ≤ M := by
    rw [hM]; exact le_max_of_le_left (le_max_right _ _)
  have hNA : NA ≤ n := le_trans hNAM hMn
  have hNU : NU ≤ n := le_trans hNUM hMn
  have hNP : NP ≤ n := le_trans hNPM hMn
  obtain ⟨r₁C, hr₁C, hC2⟩ := hC1 n hn0
  obtain ⟨r₁A, hr₁A, hA2⟩ := hA1 n hNA
  obtain ⟨r₁P, hr₁P, hE2⟩ := hE1 n hNP
  obtain ⟨ε₀, hε₀⟩ : ∃ ε₀ : ℝ, ε₀ = min (min η₀ εA) εP := ⟨_, rfl⟩
  have hε₀0 : 0 < ε₀ := by rw [hε₀]; exact lt_min (lt_min hη₀ hεA) hεP
  have hε₀η : ε₀ ≤ η₀ := by rw [hε₀]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hε₀A : ε₀ ≤ εA := by rw [hε₀]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hε₀P : ε₀ ≤ εP := by rw [hε₀]; exact min_le_right _ _
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, r₀ = min (min (min r₁C r₁A)
      (min r₁P (Real.exp (-(Real.log 900 / ζ))))) (1 / 2) := ⟨_, rfl⟩
  have hr₀0 : 0 < r₀ := by
    rw [hr₀]
    exact lt_min (lt_min (lt_min hr₁C hr₁A) (lt_min hr₁P (Real.exp_pos _))) (by norm_num)
  refine ⟨ε₀, ε₀, r₀, hε₀0, hε₀0, hr₀0, ?_⟩
  intro r hr hrr₀
  rw [hr₀] at hrr₀
  have hrC : r ≤ r₁C := hrr₀.trans ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _)))
  have hrA : r ≤ r₁A := hrr₀.trans ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _)))
  have hrP : r ≤ r₁P := hrr₀.trans ((min_le_left _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have hrL : r ≤ Real.exp (-(Real.log 900 / ζ)) := hrr₀.trans ((min_le_left _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hr1 : r < 1 := by
    have : r ≤ 1 / 2 := hrr₀.trans (min_le_right _ _)
    linarith
  intro P D hPD
  obtain ⟨S, J₀, cls, J₁, tb, hcfg⟩ := hC2 r ε₀ ε₀ P D hr hrC hε₀0 hε₀η hε₀0 hε₀η hPD
  have hfS := hcfg.failS
  obtain ⟨p₀, hp₀⟩ := hfS.P_ne
  have hB : 1 < palBase r n := palBase_gt_one hr hr1 hn0
  -- the additive errors: everything is at most `T = ζ n`
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ζ * n := ⟨_, rfl⟩
  have hl900 : Real.logb (palBase r n) 900 ≤ T := by
    rw [hT]; exact logb_palBase_le hr hr1 hn0 (by norm_num) hζ0 hrL
  have hl2 := logb_le_logb_900 hB (by norm_num : (0 : ℝ) < 2) (by norm_num)
  have hl4 := logb_le_logb_900 hB (by norm_num : (0 : ℝ) < 4) (by norm_num)
  have hl9 := logb_le_logb_900 hB (by norm_num : (0 : ℝ) < 9) (by norm_num)
  have hl36 := logb_le_logb_900 hB (by norm_num : (0 : ℝ) < 36) (by norm_num)
  have hl100 := logb_le_logb_900 hB (by norm_num : (0 : ℝ) < 100) (by norm_num)
  have hl2pos : 0 ≤ Real.logb (palBase r n) 2 := Real.logb_nonneg hB (by norm_num)
  have hεn : ε * n ≤ T := by
    rw [hT]; exact mul_le_mul_of_nonneg_right (hεκ.trans hκζ) hn'.le
  have hTU : 8 * T ≤ eU * n := by
    have := mul_le_mul_of_nonneg_right (by linarith : 8 * ζ ≤ eU) hn'.le
    rw [hT]; linarith
  have hTd : 8 * T ≤ d * n := by
    have := mul_le_mul_of_nonneg_right (by linarith : 8 * ζ ≤ d) hn'.le
    rw [hT]; linarith
  have hTM : 3 * T ≤ 3 * (θ - s) / 32 * M := by
    have h1 : T = ζ * 2 ^ K * M := by rw [hT, hn]; push_cast; ring
    have h2 : (0 : ℝ) ≤ M := by positivity
    have h3 := mul_le_mul_of_nonneg_right hζ1 h2
    rw [h1]
    linarith
  -- the profiles
  have hQ : (S.image Prod.fst).Nonempty := hfS.P_ne
  have hbne := bushOf_nonempty hfS hp₀
  have hGlip : ∀ i j : ℕ, i ≤ j → ptProfile r n S j - ptProfile r n S i ≤
      2 * ((j : ℝ) - i) + T := fun i j hij => by
    have := cellProfile_lip hQ hB hij (Q := S.image Prod.fst)
    unfold ptProfile; linarith
  have hGle : ∀ t : ℕ, ptProfile r n S t ≤ 2 * (t : ℝ) + T := fun t => by
    have := cellProfile_le hQ hfS.P_norm hB t
    unfold ptProfile; linarith
  have hGge : ∀ t : ℕ, t ≤ n → θ * (t : ℝ) - 3 * T ≤ ptProfile r n S t := fun t ht => by
    have := ptProfile_ge hfS hr1 hn0 hθ ht
    linarith
  have hFmono : ∀ i j : ℕ, i ≤ j → bushProfile r n S p₀ i ≤ bushProfile r n S p₀ j + T :=
    fun i j hij => by
      have := cellProfile_mono' hbne hB hij
      unfold bushProfile; linarith
  have hFlip : ∀ i j : ℕ, i ≤ j → bushProfile r n S p₀ j - bushProfile r n S p₀ i ≤
      ((j : ℝ) - i) + T := fun i j hij => by
    have := cellProfile_circle_lip hbne (bushOf_unit hfS p₀) hB hij
    unfold bushProfile; linarith
  have hFge : ∀ t : ℕ, t ≤ n → s * t - 3 * T ≤ bushProfile r n S p₀ t := fun t ht => by
    have := bushProfile_ge hfS hr1 hn0 hs1.le hp₀ ht
    linarith
  have hFn : bushProfile r n S p₀ n ≤ s * n + 2 * T := by
    have := bushProfile_n_le hfS hr1 hn0 hs0.le hs1.le hp₀
    linarith
  -- the premise and near-uniform bushes
  have hprem := hE2 r ε₀ ε κ P D S J₀ cls J₁ tb hr hrP hε₀0 hε₀P hε0
    (hεκ.trans hκP) hκ0 hκP hcfg p₀ hp₀
  have hunif := hU1 n hNU (bushProfile r n S p₀) (ptProfile r n S)
    (by
      rw [abs_le]
      have := hFge n le_rfl
      constructor <;> linarith)
    (fun i j hij _ => by have := hFmono i j hij; linarith)
    (fun i j hij _ => by have := hFlip i j hij; linarith)
    (fun t ht => by have := hFge t ht; linarith)
    (fun t ht => by
      have h1 := hGge t ht
      have h2 := hGle t
      constructor <;> linarith)
    (fun h a hh hha han => by
      obtain ⟨y, hy1, hy2, hy3⟩ := hprem h a hh hha han
      exact ⟨y, hy1, hy2, by linarith⟩)
  -- the halving selection and case A
  have htop : θ * ((2 ^ K * M : ℕ) : ℝ) - 3 * T ≤ ptProfile r n S (2 ^ K * M) := by
    have := hGge n le_rfl
    rw [← hn]
    exact this
  obtain ⟨h, a, han, hnLa, ha2h, hhca, hmin⟩ := halving_window (ptProfile r n S) (E := 3 * T)
    hs0.le hsθ hθ hKs hM1 hM2 hTM (fun i j hij => by have := hGlip i j hij; linarith) htop
    (by have := hGle M; linarith)
  rw [← hn] at han hnLa
  rw [← hc] at hhca
  exact hA2 r ε₀ ε κ P D S J₀ cls J₁ tb hr hrA hε₀0 hε₀A hε0 (hεκ.trans hκA) hκ0 hκA hcfg p₀
    hp₀ h a han hnLa ha2h hhca hmin (fun t ht => by
      rw [abs_le]
      have h1 := hFge t ht
      have h2 := hunif t ht
      constructor <;> linarith)

end
end Submission.Obl.br3_rw_epsilon_gain.GeneralBush
