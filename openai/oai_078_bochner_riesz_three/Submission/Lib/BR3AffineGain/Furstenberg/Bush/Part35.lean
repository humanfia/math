-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Bush/Part35.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part34

/-! Furstenberg bush estimate: dependency-ordered adaptation of accepted LOT code.
Each declaration keeps its exact returned provenance. The namespaces are owned
by this obligation. Simp registrations are local; decidability helpers are
transparent abbreviations. -/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

noncomputable section WZAdaptation
attribute [local simp] Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count.rot_one Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count.rot_zero Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.rot_one Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.rot_zero Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs.rot_one Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs.rot_zero
-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.ptProfile_ge, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TopLevel.lean:36-71, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
section Profiles
variable {r s ε₀ ε : ℝ} {n : ℕ} {S : Finset (E2 × E2)}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem ptProfile_ge (h : FailData r s ε₀ ε (S.image Prod.fst) S) (hr1 : r < 1) (hn : 0 < n)
    {t : ℕ} (ht : t ≤ n) :
    (t : ℝ) - Real.logb (palBase r n) 2 - 2 * ε * n ≤ ptProfile r n S t := by
  have hr := h.r_pos
  have hB := palBase_gt_one hr hr1 hn
  have hQ : (S.image Prod.fst).Nonempty := h.P_ne
  have hρ0 : 0 < palBase r n ^ (-(t : ℝ)) := Real.rpow_pos_of_pos (palBase_pos hr) _
  have hρ : r ≤ 2 * palBase r n ^ (-(t : ℝ)) := by
    have := r_le_palScale hr hr1 hn ht
    unfold palScale at this
    linarith
  have hC : 0 < r ^ (-(2 * ε)) := Real.rpow_pos_of_pos hr _
  have hfr : ∀ x ∈ S.image Prod.fst,
      (((S.image Prod.fst).filter (fun z => dist z x ≤ 2 * palBase r n ^ (-(t : ℝ)))).card : ℝ) ≤
        r ^ (-(2 * ε)) * (2 * palBase r n ^ (-(t : ℝ))) * (S.image Prod.fst).card := by
    intro x _
    refine (h.P_kt x _ hρ).trans ?_
    have hQc := h.P_card
    have heq : r ^ (-ε) * ((2 * palBase r n ^ (-(t : ℝ))) / r) =
        r ^ (-(2 * ε)) * (2 * palBase r n ^ (-(t : ℝ))) * r ^ (ε - 1) := by
      have h1 : r ^ (-(2 * ε)) * r ^ (ε - 1) = r ^ (-ε) * r⁻¹ := by
        rw [← Real.rpow_add hr, ← Real.rpow_neg_one r, ← Real.rpow_add hr]
        congr 1; ring
      calc r ^ (-ε) * ((2 * palBase r n ^ (-(t : ℝ))) / r)
          = (2 * palBase r n ^ (-(t : ℝ))) * (r ^ (-ε) * r⁻¹) := by
            rw [div_eq_mul_inv]; ring
        _ = (2 * palBase r n ^ (-(t : ℝ))) * (r ^ (-(2 * ε)) * r ^ (ε - 1)) := by rw [h1]
        _ = _ := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hQc (by positivity)
  have hge := cellProfile_ge hQ hB hC t hfr
  have hlog : Real.logb (palBase r n) (2 * r ^ (-(2 * ε))) =
      Real.logb (palBase r n) 2 + 2 * ε * n := by
    rw [Real.logb_mul (by norm_num) hC.ne', logb_palBase_rpow hr hr1 hn]; ring
  unfold ptProfile
  linarith

end Profiles
end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.high_range_of_leaves, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TopLevel.lean:254-435, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **The high range from its leaves.** -/
theorem high_range_of_leaves {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hC : ConfigLeaf s) (hE : PremiseLeaf s) (hU : UniformityLeaf s) (hA : CaseALeaf s) :
    FixedKatzTaoAt s := by
  have h1s : 0 < 1 - s := by linarith
  have h2s : 0 < 2 - s := by linarith
  -- the window fraction and the number of halvings
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (1 - s) / (8 * (2 - s)) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈2 / (1 - s)⌉₊ + 2 := ⟨_, rfl⟩
  have hKs : (2 : ℝ) / (1 - s) + 3 ≤ 2 ^ K := by
    have h1 : K + 1 ≤ 2 ^ K := Nat.lt_two_pow_self
    have h2 := Nat.le_ceil (2 / (1 - s))
    have h3 : ((K + 1 : ℕ) : ℝ) ≤ ((2 ^ K : ℕ) : ℝ) := by exact_mod_cast h1
    rw [hK] at h3
    push_cast at h3
    rw [hK]
    linarith
  have hL1 : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
  obtain ⟨d, εA, hd, hεA, NA, hA1⟩ := hA c (2 ^ K) hc0 hL1
  obtain ⟨eU, heU, NU, hU1⟩ := hU d hd
  obtain ⟨εP, hεP, NP, hE1⟩ := hE (eU / 2) (by positivity)
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = min (min ((1 - s) / (32 * 2 ^ K)) (eU / 8)) (d / 8) :=
    ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; exact lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hθ1 : θ * 2 ^ K ≤ (1 - s) / 32 := by
    have h1 : θ ≤ (1 - s) / (32 * 2 ^ K) := by
      rw [hθ]; exact (min_le_left _ _).trans (min_le_left _ _)
    have h2 : (0 : ℝ) < 2 ^ K := by positivity
    calc θ * 2 ^ K ≤ (1 - s) / (32 * 2 ^ K) * 2 ^ K := mul_le_mul_of_nonneg_right h1 h2.le
      _ = (1 - s) / 32 := by field_simp
  have hθ2 : θ ≤ eU / 8 := by rw [hθ]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hθ3 : θ ≤ d / 8 := by rw [hθ]; exact min_le_right _ _
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = min (min εA εP) θ := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; exact lt_min (lt_min hεA hεP) hθ0
  have hκA : κ ≤ εA := by rw [hκ]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hκP : κ ≤ εP := by rw [hκ]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hκθ : κ ≤ θ := by rw [hκ]; exact min_le_right _ _
  obtain ⟨ε, hε0, hεκ, η₀, hη₀, hC1⟩ := hC κ hκ0
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = max (max (max NA NU) NP) (⌈32 / (1 - s)⌉₊ + 1) := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; exact le_trans (by omega) (le_max_right _ _)
  have hMs : 32 / (1 - s) ≤ (M : ℝ) := by
    have h1 : ⌈32 / (1 - s)⌉₊ + 1 ≤ M := by rw [hM]; exact le_max_right _ _
    have h2 := Nat.le_ceil (32 / (1 - s))
    have h3 : ((⌈32 / (1 - s)⌉₊ + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast h1
    push_cast at h3
    linarith
  have hM2 : 2 ≤ (1 - s) / 16 * M := by
    have := mul_le_mul_of_nonneg_left hMs (by positivity : (0 : ℝ) ≤ (1 - s) / 16)
    have h32 : (1 - s) / 16 * (32 / (1 - s)) = 2 := by field_simp; ring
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
      (min r₁P (Real.exp (-(Real.log 900 / θ))))) (1 / 2) := ⟨_, rfl⟩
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
  have hrL : r ≤ Real.exp (-(Real.log 900 / θ)) := hrr₀.trans ((min_le_left _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hr1 : r < 1 := by
    have : r ≤ 1 / 2 := hrr₀.trans (min_le_right _ _)
    linarith
  by_contra hfail
  obtain ⟨P, D, hPD⟩ := failData_of_not hr hfail
  obtain ⟨S, J₀, cls, J₁, tb, hcfg⟩ := hC2 r ε₀ ε₀ P D hr hrC hε₀0 hε₀η hε₀0 hε₀η hPD
  have hfS := hcfg.failS
  obtain ⟨p₀, hp₀⟩ := hfS.P_ne
  have hB : 1 < palBase r n := palBase_gt_one hr hr1 hn0
  -- the additive errors: everything is at most `T = θ n`
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = θ * n := ⟨_, rfl⟩
  have hl900 : Real.logb (palBase r n) 900 ≤ T := by
    rw [hT]; exact logb_palBase_le hr hr1 hn0 (by norm_num) hθ0 hrL
  have hl2 := logb_le_logb_900 hB (by norm_num : (0 : ℝ) < 2) (by norm_num)
  have hl4 := logb_le_logb_900 hB (by norm_num : (0 : ℝ) < 4) (by norm_num)
  have hl9 := logb_le_logb_900 hB (by norm_num : (0 : ℝ) < 9) (by norm_num)
  have hl36 := logb_le_logb_900 hB (by norm_num : (0 : ℝ) < 36) (by norm_num)
  have hl100 := logb_le_logb_900 hB (by norm_num : (0 : ℝ) < 100) (by norm_num)
  have hl2pos : 0 ≤ Real.logb (palBase r n) 2 := Real.logb_nonneg hB (by norm_num)
  have hεn : ε * n ≤ T := by
    rw [hT]; exact mul_le_mul_of_nonneg_right (hεκ.trans hκθ) hn'.le
  have hTU : 8 * T ≤ eU * n := by
    have := mul_le_mul_of_nonneg_right (by linarith : 8 * θ ≤ eU) hn'.le
    rw [hT]; linarith
  have hTd : 8 * T ≤ d * n := by
    have := mul_le_mul_of_nonneg_right (by linarith : 8 * θ ≤ d) hn'.le
    rw [hT]; linarith
  have hTM : 3 * T ≤ 3 * (1 - s) / 32 * M := by
    have h1 : T = θ * 2 ^ K * M := by rw [hT, hn]; push_cast; ring
    have h2 : (0 : ℝ) ≤ M := by positivity
    have h3 := mul_le_mul_of_nonneg_right hθ1 h2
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
  have hGge : ∀ t : ℕ, t ≤ n → (t : ℝ) - 3 * T ≤ ptProfile r n S t := fun t ht => by
    have := ptProfile_ge hfS hr1 hn0 ht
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
  have htop : ((2 ^ K * M : ℕ) : ℝ) - 3 * T ≤ ptProfile r n S (2 ^ K * M) := by
    have := hGge n le_rfl
    rw [← hn]
    exact this
  obtain ⟨h, a, han, hnLa, ha2h, hhca, hmin⟩ := halving_window (ptProfile r n S) (E := 3 * T)
    hs0.le hs1 hKs hM1 hM2 hTM (fun i j hij => by have := hGlip i j hij; linarith) htop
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
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.envelope, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Uniformity.lean:20-23, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The `1`-Lipschitz monotone envelope of `F` on `[0, n]`. -/
def envelope (F : ℕ → ℝ) (n : ℕ) (j : ℕ) : ℝ :=
  (Finset.range (n + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
    (fun i => F i + max 0 ((j : ℝ) - i))

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.envelope_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Uniformity.lean:25-30, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem envelope_le (F : ℕ → ℝ) {n j : ℕ} (hj : j ≤ n) : envelope F n j ≤ F j := by
  unfold envelope
  have h := Finset.inf'_le (fun i => F i + max 0 ((j : ℝ) - i))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  simp only [sub_self, max_self, add_zero] at h
  exact h

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.envelope_lip, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Uniformity.lean:42-55, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem envelope_lip (F : ℕ → ℝ) (n : ℕ) {i j : ℕ} (hij : i ≤ j) :
    envelope F n j - envelope F n i ≤ (j : ℝ) - i := by
  unfold envelope
  obtain ⟨k, hk, hkmin⟩ := Finset.exists_mem_eq_inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
    (fun i' => F i' + max 0 ((i : ℝ) - i'))
  rw [hkmin]
  have h1 := Finset.inf'_le (fun i' => F i' + max 0 ((j : ℝ) - i')) hk
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  have h2 : max 0 ((j : ℝ) - k) ≤ max 0 ((i : ℝ) - k) + ((j : ℝ) - i) := by
    apply max_le
    · have := le_max_left 0 ((i : ℝ) - k); linarith
    · have := le_max_right 0 ((i : ℝ) - k); linarith
  beta_reduce at h1 ⊢
  linarith

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.envelope_mono, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Uniformity.lean:32-40, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem envelope_mono (F : ℕ → ℝ) (n : ℕ) {i j : ℕ} (hij : i ≤ j) :
    envelope F n i ≤ envelope F n j := by
  unfold envelope
  apply Finset.le_inf'
  intro k hk
  refine (Finset.inf'_le _ hk).trans ?_
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  have : max 0 ((i : ℝ) - k) ≤ max 0 ((j : ℝ) - k) := max_le_max le_rfl (by linarith)
  linarith

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.le_envelope, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Uniformity.lean:57-74, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- With approximate monotonicity and slope, the envelope is within `e n` of `F`. -/
theorem le_envelope (F : ℕ → ℝ) {n : ℕ} {E : ℝ}
    (hmono : ∀ i j : ℕ, i ≤ j → j ≤ n → F i ≤ F j + E)
    (hlip : ∀ i j : ℕ, i ≤ j → j ≤ n → F j - F i ≤ ((j : ℝ) - i) + E) {j : ℕ} (hj : j ≤ n) :
    F j - E ≤ envelope F n j := by
  unfold envelope
  apply Finset.le_inf'
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rcases le_total k j with hkj | hjk
  · have h1 := hlip k j hkj hj
    have h2 := le_max_right 0 ((j : ℝ) - k)
    beta_reduce
    linarith
  · have h1 := hmono j k hjk hkn
    have h2 := le_max_left 0 ((j : ℝ) - k)
    beta_reduce
    linarith

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Multiscale.profile_minimum_location, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Multiscale/ProfileObstruction.lean:78-84, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The numerical location estimate for the adjusted-profile minimum. -/
theorem profile_minimum_location
    {Gh GH β h H E : ℝ}
    (hlower : h - E ≤ Gh) (hupper : GH ≤ 2 * H + E)
    (hmin : Gh - β * h ≤ GH - β * H) :
    (1 - β) * h ≤ (2 - β) * H + 2 * E := by
  nlinarith only [hlower, hupper, hmin]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Multiscale.exists_discrete_cell_energy_obstruction, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Multiscale/ProfileUniformity.lean:5-54, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The obstruction on an additive integer palette.  In particular the
reflected angular levels `a-y` are still recorded levels. -/
theorem exists_discrete_cell_energy_obstruction
    (G F : ℕ → ℝ) {s β E : ℝ} {a ℓ H : ℕ}
    (hs : s < 1) (hβ : β < s) (hE : 0 ≤ E)
    (_hH : 0 < H) (hHℓ : H ≤ ℓ) (hℓa : ℓ ≤ a)
    (hpoint : ∀ t, H ≤ t → t ≤ a → (t : ℝ) - E ≤ G t)
    (hpointUpper : ∀ t, H ≤ t → t ≤ ℓ → G t ≤ 2 * (t : ℝ) + E)
    (hbush : ∀ t, H ≤ t → t ≤ ℓ → s * (t : ℝ) - E ≤ F t)
    (htail : ∀ z, z ≤ ℓ → F a - β * (z : ℝ) - E ≤ F (a - z))
    (hlip : ∀ u v, u ≤ v → v ≤ a → F v - F u ≤ (v : ℝ) - u)
    (hgap : 4 * E < (s - β) * (H : ℝ))
    (hbudget : (2 - s) * ((2 - β) * (H : ℝ) + 2 * E) + 5 * E * (1 - β) <
      (1 - β) ^ 2 * (ℓ : ℝ)) :
    ∃ h : ℕ, H ≤ h ∧ h ≤ ℓ ∧
      ∀ y, h ≤ y → y ≤ a →
        F a + G h - F h + E < G y + F (a - y) := by
  classical
  let T := Finset.Icc H ℓ
  have hHT : H ∈ T := Finset.mem_Icc.mpr ⟨le_rfl, hHℓ⟩
  obtain ⟨h, hhT, hmin⟩ := Finset.exists_min_image T (fun t => G t - β * (t : ℝ))
    ⟨H, hHT⟩
  obtain ⟨hHh, hhℓ⟩ := Finset.mem_Icc.mp hhT
  have hβ1 : 0 < 1 - β := by linarith
  have h2s : 0 ≤ 2 - s := by linarith
  have hlocation := profile_minimum_location
    (hpoint h hHh (hhℓ.trans hℓa))
    (hpointUpper H le_rfl hHℓ) (hmin H hHT)
  have hfar : (2 - s) * (h : ℝ) + 5 * E < (1 - β) * (ℓ : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hlocation h2s
    have hh : ((2 - s) * (h : ℝ) + 5 * E) * (1 - β) <
        ((1 - β) * (ℓ : ℝ)) * (1 - β) := by
      nlinarith only [hmul, hbudget]
    exact (mul_lt_mul_iff_left₀ hβ1).mp hh
  have hgap' : 4 * E < (s - β) * (h : ℝ) := hgap.trans_le
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hHh) (sub_pos.mpr hβ).le)
  refine ⟨h, hHh, hhℓ, ?_⟩
  intro y hhy hya
  have hb := hbush h hHh hhℓ
  by_cases hyℓ : y ≤ ℓ
  · have hm := hmin y (Finset.mem_Icc.mpr ⟨hHh.trans hhy, hyℓ⟩)
    have ht := htail y hyℓ
    nlinarith only [hm, ht, hb, hgap', hE]
  · have hyℓ' : ℓ ≤ y := (lt_of_not_ge hyℓ).le
    have ht := htail ℓ le_rfl
    have hf := hlip (a - y) (a - ℓ) (Nat.sub_le_sub_left hyℓ' a) (Nat.sub_le _ _)
    rw [Nat.cast_sub hℓa, Nat.cast_sub hya] at hf
    have hp := hpoint y (hHh.trans hhy) hya
    have hu := hpointUpper h hHh hhℓ
    nlinarith only [ht, hf, hp, hu, hb, hfar]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Multiscale.frontloading_terminal_interval, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Multiscale/ProfileObstruction.lean:12-51, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A frontloaded monotone angular profile has a long terminal interval
with exact lower slope `s-d/4`.  This selects the right endpoint by a
minimum, so it incurs no palette-gap error in the lower-slope bound. -/
theorem frontloading_terminal_interval
    (F t : ℕ → ℝ) {n K : ℕ} {s d L : ℝ}
    (hKn : K ≤ n) (hL : 0 < L) (hd : 0 < d) (hds : d ≤ s) (hs : s < 1)
    (htK : 0 ≤ t K) (htn : t n = L) (hFn : F n = s * L)
    (htmono : ∀ i j, i ≤ j → j ≤ n → t i ≤ t j)
    (hFmono : ∀ i j, i ≤ j → j ≤ n → F i ≤ F j)
    (hfront : s * t K + d * L ≤ F K) :
    ∃ a : ℕ, K < a ∧ a ≤ n ∧ 3 * d * L / 4 ≤ t a - t K ∧
      ∀ i, K ≤ i → i ≤ a →
        F a - (s - d / 4) * (t a - t i) ≤ F i := by
  classical
  let β := s - d / 4
  have hβ : 0 ≤ β := by dsimp [β]; linarith
  have hβ1 : β ≤ 1 := by dsimp [β]; linarith
  let T := Finset.Icc K n
  have hnT : n ∈ T := Finset.mem_Icc.mpr ⟨hKn, le_rfl⟩
  obtain ⟨a, haT, hmin⟩ := Finset.exists_min_image T (fun i => F i - β * t i) ⟨n, hnT⟩
  obtain ⟨hKa, han⟩ := Finset.mem_Icc.mp haT
  have ham := hmin n hnT
  rw [htn, hFn] at ham
  have htKa := htmono K a hKa han
  have hFKa := hFmono K a hKa han
  have hspan : 3 * d * L / 4 ≤ t a - t K := by
    have hm : β * (t a - t K) ≤ t a - t K :=
      mul_le_of_le_one_left (sub_nonneg.mpr htKa) hβ1
    dsimp [β] at ham hm
    nlinarith only [hfront, ham, hFKa, hm, mul_nonneg hd.le htK]
  have hKalt : K < a := lt_of_le_of_ne hKa (by
    intro h
    rw [← h, sub_self] at hspan
    have : 0 < 3 * d * L / 4 := by positivity
    linarith)
  refine ⟨a, hKalt, han, hspan, ?_⟩
  intro i hKi hia
  have hh := hmin i (Finset.mem_Icc.mpr ⟨hKi, hia.trans han⟩)
  dsimp [β] at hh
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Multiscale.frontloading_forces_energy_failure, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Multiscale/ProfileUniformity.lean:56-104, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Frontloading forces failure of the stronger energy inequality at a
coarsened resolution.  Unlike a change of the average bush exponent,
this conclusion uses the actual angular profile at every reflected level. -/
theorem frontloading_forces_energy_failure
    (G F : ℕ → ℝ) {n K H : ℕ} {s d E : ℝ}
    (hKn : K ≤ n) (hn : 0 < n) (hd : 0 < d) (hds : d ≤ s) (hs : s < 1)
    (hE : 0 ≤ E) (hH : 0 < H) (hHsmall : (H : ℝ) ≤ 3 * d * (n : ℝ) / 4)
    (hFn : F n = s * (n : ℝ))
    (hFmono : ∀ i j, i ≤ j → j ≤ n → F i ≤ F j)
    (hFlip : ∀ i j, i ≤ j → j ≤ n → F j - F i ≤ (j : ℝ) - i)
    (hpoint : ∀ t, H ≤ t → t ≤ n → (t : ℝ) - E ≤ G t)
    (hpointUpper : ∀ t, H ≤ t → t ≤ n → G t ≤ 2 * (t : ℝ) + E)
    (hbush : ∀ t, H ≤ t → t ≤ n → s * (t : ℝ) - E ≤ F t)
    (hfront : s * (K : ℝ) + d * (n : ℝ) ≤ F K)
    (hgap : 4 * E < (d / 4) * (H : ℝ))
    (hbudget : (2 - s) * ((2 - (s - d / 4)) * (H : ℝ) + 2 * E) +
        5 * E * (1 - (s - d / 4)) <
      (1 - (s - d / 4)) ^ 2 * (3 * d * (n : ℝ) / 4)) :
    ∃ a h : ℕ, K < a ∧ a ≤ n ∧ H ≤ h ∧ h ≤ a ∧
      ∀ y, h ≤ y → y ≤ a →
        F a + G h - F h + E < G y + F (a - y) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨a, hKa, han, hspan, htail⟩ := frontloading_terminal_interval F (fun i => (i : ℝ))
    hKn hnR hd hds hs (Nat.cast_nonneg _) rfl hFn
    (fun _ _ hij _ => by exact_mod_cast hij) hFmono hfront
  let ℓ := a - K
  have hℓa : ℓ ≤ a := Nat.sub_le _ _
  have hspan' : 3 * d * (n : ℝ) / 4 ≤ (ℓ : ℝ) := by
    simpa only [ℓ, Nat.cast_sub hKa.le] using hspan
  have hHℓ : H ≤ ℓ := by exact_mod_cast hHsmall.trans hspan'
  have hbudget' : (2 - s) * ((2 - (s - d / 4)) * (H : ℝ) + 2 * E) +
      5 * E * (1 - (s - d / 4)) < (1 - (s - d / 4)) ^ 2 * (ℓ : ℝ) :=
    hbudget.trans_le (mul_le_mul_of_nonneg_left hspan' (sq_nonneg _))
  have htail' : ∀ z, z ≤ ℓ →
      F a - (s - d / 4) * (z : ℝ) - E ≤ F (a - z) := by
    intro z hz
    have hza : z ≤ a := hz.trans hℓa
    have hKsub : K ≤ a - z := by dsimp [ℓ] at hz; omega
    have hh := htail (a - z) hKsub (Nat.sub_le _ _)
    rw [Nat.cast_sub hza] at hh
    nlinarith only [hh, hE]
  obtain ⟨h, hHh, hhℓ, hh⟩ := exists_discrete_cell_energy_obstruction G F hs
    (show s - d / 4 < s by linarith) hE hH hHℓ hℓa
    (fun t ht hta => hpoint t ht (hta.trans han))
    (fun t ht htℓ => hpointUpper t ht ((htℓ.trans hℓa).trans han))
    (fun t ht htℓ => hbush t ht ((htℓ.trans hℓa).trans han))
    htail' (fun i j hij hja => hFlip i j hij (hja.trans han))
    (by convert hgap using 1 <;> ring) hbudget'
  exact ⟨a, h, hKa, han, hHh, hhℓ.trans hℓa, hh⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Multiscale.profile_obstruction_budgets, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Multiscale/ProfileObstruction.lean:131-179, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Choose the starting-scale window and error tolerance before selecting
an actual palette point in that window. -/
theorem profile_obstruction_budgets {s β ℓ : ℝ}
    (hs : s < 1) (hβ : β < s) (hℓ : 0 < ℓ) :
    ∃ H₀ E₀ : ℝ, 0 < H₀ ∧ 0 < E₀ ∧ 2 * H₀ ≤ ℓ ∧
      ∀ H E : ℝ, H₀ ≤ H → H ≤ 2 * H₀ → E ≤ E₀ →
        4 * E < (s - β) * H ∧
        (2 - s) * ((2 - β) * H + 2 * E) + 5 * E * (1 - β) <
          (1 - β) ^ 2 * ℓ := by
  let A := (2 - s) * (2 - β)
  let B := 2 * (2 - s) + 5 * (1 - β)
  let T := (1 - β) ^ 2 * ℓ
  have h2s : 0 < 2 - s := by linarith
  have h2β : 0 < 2 - β := by linarith
  have h1β : 0 < 1 - β := by linarith
  have hA : 0 < A := mul_pos h2s h2β
  have hB : 0 < B := by dsimp [B]; positivity
  have hT : 0 < T := mul_pos (pow_pos h1β 2) hℓ
  let H₀ := min (ℓ / 4) (T / (16 * A))
  have hH₀ : 0 < H₀ := lt_min (by positivity) (by positivity)
  have hHℓ : 2 * H₀ ≤ ℓ := by
    have := min_le_left (ℓ / 4) (T / (16 * A))
    dsimp [H₀]
    linarith
  have hHA : A * H₀ ≤ T / 16 := by
    have hh : H₀ ≤ T / (16 * A) := min_le_right _ _
    rw [le_div_iff₀ (by positivity : 0 < 16 * A)] at hh
    nlinarith
  let E₀ := min ((s - β) * H₀ / 8) (T / (8 * B))
  have hE₀ : 0 < E₀ := lt_min (by have := sub_pos.mpr hβ; positivity) (by positivity)
  refine ⟨H₀, E₀, hH₀, hE₀, hHℓ, ?_⟩
  intro H E hHlow hHhigh hE
  have hEg : E ≤ (s - β) * H₀ / 8 := hE.trans (min_le_left _ _)
  have hEB : B * E ≤ T / 8 := by
    have hh : E ≤ T / (8 * B) := hE.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity : 0 < 8 * B)] at hh
    nlinarith
  have hAH : A * H ≤ T / 8 := by
    have hh := mul_le_mul_of_nonneg_left hHhigh hA.le
    nlinarith only [hh, hHA]
  constructor
  · have hpos : 0 < (s - β) * H₀ := mul_pos (sub_pos.mpr hβ) hH₀
    have hh := mul_le_mul_of_nonneg_left hHlow (sub_pos.mpr hβ).le
    nlinarith only [hEg, hpos, hh]
  · change (2 - s) * ((2 - β) * H + 2 * E) + 5 * E * (1 - β) < T
    have hid : (2 - s) * ((2 - β) * H + 2 * E) + 5 * E * (1 - β) =
        A * H + B * E := by dsimp [A, B]; ring
    rw [hid]
    linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Multiscale.small_frontloading_of_all_scale_energy, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Multiscale/ProfileUniformity.lean:106-173, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The stronger energy inequality at all resolutions rules out any fixed
amount of angular frontloading.  The tolerance and the number of recorded
levels are chosen before the profiles. -/
theorem small_frontloading_of_all_scale_energy {s d : ℝ}
    (hd : 0 < d) (hds : d ≤ s) (hs : s < 1) :
    ∃ ε : ℝ, ∃ n₀ : ℕ, 0 < ε ∧ 0 < n₀ ∧
      ∀ n : ℕ, n₀ ≤ n → ∀ G F : ℕ → ℝ,
        F n = s * (n : ℝ) →
        (∀ i j, i ≤ j → j ≤ n → F i ≤ F j) →
        (∀ i j, i ≤ j → j ≤ n → F j - F i ≤ (j : ℝ) - i) →
        (∀ t, t ≤ n → (t : ℝ) - ε * n ≤ G t) →
        (∀ t, t ≤ n → G t ≤ 2 * (t : ℝ) + ε * n) →
        (∀ t, t ≤ n → s * (t : ℝ) - ε * n ≤ F t) →
        (∀ a h, a ≤ n → 0 < h → h ≤ a →
          ∃ y, h ≤ y ∧ y ≤ a ∧
            G y + F (a - y) ≤ F a + G h - F h + ε * n) →
        ∀ K, K ≤ n → F K < s * (K : ℝ) + d * n := by
  let β := s - d / 4
  have hβ : β < s := by dsimp [β]; linarith
  obtain ⟨H₀, ε, hH₀, hε, hHℓ, hbudgets⟩ :=
    profile_obstruction_budgets hs hβ (show 0 < 3 * d / 4 by positivity)
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (max (1 / H₀) 1)
  have hn₀R : (0 : ℝ) < n₀ := lt_trans (by positivity) hn₀
  have hn₀N : 0 < n₀ := by exact_mod_cast hn₀R
  refine ⟨ε, n₀, hε, hn₀N, ?_⟩
  intro n hn G F hFn hmono hlip hpoint hpointUpper hbush henergy K hKn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀N.trans_le hn
  have hnN : 0 < n := hn₀N.trans_le hn
  have hn₀n : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
  have hstart : 1 < H₀ * (n : ℝ) := by
    have hh : 1 / H₀ < (n : ℝ) := ((le_max_left _ _).trans_lt hn₀).trans_le hn₀n
    rw [div_lt_iff₀ hH₀] at hh
    nlinarith only [hh]
  let H : ℕ := ⌈H₀ * (n : ℝ)⌉₊
  have hHlower : H₀ * (n : ℝ) ≤ H := Nat.le_ceil _
  have hHupper : (H : ℝ) ≤ 2 * H₀ * n := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ H₀ * (n : ℝ) by positivity)
    change (H : ℝ) < H₀ * (n : ℝ) + 1 at hh
    linarith
  have hH : 0 < H := by
    have : (0 : ℝ) < H := (mul_pos hH₀ hnR).trans_le hHlower
    exact_mod_cast this
  have hHnormLow : H₀ ≤ (H : ℝ) / n := (le_div_iff₀ hnR).mpr hHlower
  have hHnormHigh : (H : ℝ) / n ≤ 2 * H₀ := (div_le_iff₀ hnR).mpr hHupper
  obtain ⟨hgap₀, hbudget₀⟩ := hbudgets ((H : ℝ) / n) ε hHnormLow hHnormHigh le_rfl
  have hHsmall : (H : ℝ) ≤ 3 * d * (n : ℝ) / 4 := by
    have hh := mul_le_mul_of_nonneg_right hHℓ hnR.le
    nlinarith only [hHupper, hh]
  have hgap : 4 * (ε * n) < (d / 4) * (H : ℝ) := by
    convert mul_lt_mul_of_pos_right hgap₀ hnR using 1
    all_goals
      try dsimp [β]
      field_simp <;> ring
  have hbudget : (2 - s) * ((2 - (s - d / 4)) * (H : ℝ) + 2 * (ε * n)) +
      5 * (ε * n) * (1 - (s - d / 4)) <
        (1 - (s - d / 4)) ^ 2 * (3 * d * (n : ℝ) / 4) := by
    convert mul_lt_mul_of_pos_right hbudget₀ hnR using 1
    all_goals
      try dsimp [β]
      field_simp <;> ring
  apply lt_of_not_ge
  intro hfront
  obtain ⟨a, h, _, han, hHh, hha, hfail⟩ := frontloading_forces_energy_failure G F
    hKn hnN hd hds hs (mul_nonneg hε.le hnR.le) hH hHsmall hFn hmono hlip
    (fun t _ ht => hpoint t ht) (fun t _ ht => hpointUpper t ht)
    (fun t _ ht => hbush t ht) hfront hgap hbudget
  obtain ⟨y, hhy, hya, hy⟩ := henergy a h han (hH.trans_le hHh) hha
  exact (not_lt_of_ge hy) (hfail y hhy hya)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.uniformityLeaf, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Uniformity.lean:76-140, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **The uniformity leaf** from x0651's `small_frontloading_of_all_scale_energy`. -/
theorem uniformityLeaf {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : UniformityLeaf s := by
  intro d hd
  obtain ⟨d', hd'⟩ : ∃ d' : ℝ, d' = min (d / 2) s := ⟨_, rfl⟩
  have hd'0 : 0 < d' := by rw [hd']; exact lt_min (by positivity) hs0
  have hd's : d' ≤ s := by rw [hd']; exact min_le_right _ _
  have hd'd : d' ≤ d / 2 := by rw [hd']; exact min_le_left _ _
  obtain ⟨εx, n₀, hεx, _, hX⟩ :=
    Multiscale.small_frontloading_of_all_scale_energy hd'0 hd's hs1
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
    (fun i j hij _ => by
      have := envelope_lip F n hij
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
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.high_range_of_premise_caseA, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TwoLeaves.lean:17-20, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **The high range from the premise and case A.** -/
theorem high_range_of_premise_caseA {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hE : PremiseLeaf s) (hA : CaseALeaf s) : FixedKatzTaoAt s :=
  high_range_of_leaves hs0 hs1 (configLeaf hs0 hs1) hE (uniformityLeaf hs0 hs1) hA

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.incidence_energy_of_tube_second_moment, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/PrunedEnergy.lean:80-157, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open scoped BigOperators
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Coarse-tube second moments control the full fine class-cell energy
after retaining half the pin-class incidences. No class or tube balance
is assumed: the weight bound is per occupied cell. -/
theorem incidence_energy_of_tube_second_moment {ι τ : Type*}
    [DecidableEq ι] [DecidableEq τ]
    (D : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2) (U : Finset E2)
    (cell : E2 → ι) (J₀ : Finset (E2 × E2)) (tube : E2 × E2 → τ)
    {W E B : ℝ} (hW : 0 ≤ W) (hB : 0 < B)
    (hweight : ∀ t ∈ J₀.image tube,
      (∑ j ∈ J₀.filter (fun j => tube j = t), ((pinsOf D cls j ∩ U).card : ℝ)) ≤
        W * (tubeCells D cls U cell J₀ tube t).card)
    (hsecond : (∑ t ∈ J₀.image tube, ((tubeCells D cls U cell J₀ tube t).card : ℝ) ^ 2) ≤ E)
    (hbudget : 2 * W * E ≤ B * ∑ j ∈ J₀, ((pinsOf D cls j ∩ U).card : ℝ)) :
    (∑ j ∈ J₀, ((pinsOf D cls j ∩ U).card : ℝ)) ^ 2 ≤
      4 * B * J₀.card *
        ∑ j ∈ J₀, ∑ c ∈ U.image cell, ((cellPins D cls U cell j c).card : ℝ) ^ 2 := by
  classical
  let deg (t : τ) : ℝ := (tubeCells D cls U cell J₀ tube t).card
  let w (j : E2 × E2) : ℝ := (pinsOf D cls j ∩ U).card
  let mass (t : τ) : ℝ := ∑ j ∈ J₀.filter (fun j => tube j = t), w j
  let J := J₀.filter (fun j => deg (tube j) ≤ B)
  have hJJ : J ⊆ J₀ := Finset.filter_subset _ _
  have htotal : ∑ t ∈ J₀.image tube, mass t = ∑ j ∈ J₀, w j :=
    (sum_classes_eq_sum_tubes J₀ tube w).symm
  have hT : J.image tube = (J₀.image tube).filter (fun t => deg t ≤ B) := by
    ext t
    simp only [J, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨j, ⟨hj, hd⟩, rfl⟩
      exact ⟨⟨j, hj, rfl⟩, hd⟩
    · rintro ⟨⟨j, hj, rfl⟩, hd⟩
      exact ⟨j, ⟨hj, hd⟩, rfl⟩
  have hfiber : ∀ t ∈ (J₀.image tube).filter (fun t => deg t ≤ B),
      J.filter (fun j => tube j = t) = J₀.filter (fun j => tube j = t) := by
    intro t ht
    have htB := (Finset.mem_filter.mp ht).2
    ext j
    simp only [J, Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · rintro ⟨hj, hjt⟩
      exact ⟨⟨hj, by rwa [hjt]⟩, hjt⟩
  have hretained : ∑ t ∈ (J₀.image tube).filter (fun t => deg t ≤ B), mass t =
      ∑ j ∈ J, w j := by
    rw [sum_classes_eq_sum_tubes J tube w, hT]
    apply Finset.sum_congr rfl
    intro t ht
    rw [hfiber t ht]
  have hkeep := half_mass_of_second_moment (J₀.image tube) deg mass hW hB
    (fun _ _ => Nat.cast_nonneg _) hweight hsecond (by rwa [htotal])
  rw [htotal, hretained] at hkeep
  have hcs := incidences_sq_le D cls J U cell
  have hcells : (∑ j ∈ J, ((cellsHit D cls U cell j).card : ℝ)) ≤ B * J₀.card := by
    calc
      (∑ j ∈ J, ((cellsHit D cls U cell j).card : ℝ)) ≤ ∑ _j ∈ J, B := by
        apply Finset.sum_le_sum
        intro j hj
        have hjB : deg (tube j) ≤ B := (Finset.mem_filter.mp hj).2
        have hsub := cellsHit_subset_tubeCells D cls U cell J₀ tube (hJJ hj)
        exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hjB
      _ = B * J.card := by simp [mul_comm]
      _ ≤ B * J₀.card := mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Finset.card_le_card hJJ)) hB.le
  have henergy : (∑ j ∈ J, ∑ c ∈ U.image cell,
      ((cellPins D cls U cell j c).card : ℝ) ^ 2) ≤
        ∑ j ∈ J₀, ∑ c ∈ U.image cell, ((cellPins D cls U cell j c).card : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hJJ
      (fun _ _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hbound : (∑ j ∈ J, w j) ^ 2 ≤ B * J₀.card *
      ∑ j ∈ J₀, ∑ c ∈ U.image cell, ((cellPins D cls U cell j c).card : ℝ) ^ 2 := by
    refine hcs.trans ?_
    exact mul_le_mul hcells henergy
      (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
      (mul_nonneg hB.le (Nat.cast_nonneg _))
  have htotal0 : 0 ≤ ∑ j ∈ J₀, w j := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hsquare := pow_le_pow_left₀ (div_nonneg htotal0 (by norm_num)) hkeep 2
  change (∑ j ∈ J₀, w j) ^ 2 ≤ _
  nlinarith only [hsquare, hbound]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.incidence_cubic_of_tube_second_moment, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/PrunedEnergy.lean:159-181, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open scoped BigOperators
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Eliminate the degree cutoff from the pruning bound. The point mass
can be the original fine-pin mass even when the classes are coarsened. -/
theorem incidence_cubic_of_tube_second_moment {ι τ : Type*}
    [DecidableEq ι] [DecidableEq τ]
    (D : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2) (U : Finset E2)
    (cell : E2 → ι) (J₀ : Finset (E2 × E2)) (tube : E2 × E2 → τ)
    {W E : ℝ} (hW : 0 < W) (hE : 0 < E)
    (hI : 0 < ∑ j ∈ J₀, ((pinsOf D cls j ∩ U).card : ℝ))
    (hweight : ∀ t ∈ J₀.image tube,
      (∑ j ∈ J₀.filter (fun j => tube j = t), ((pinsOf D cls j ∩ U).card : ℝ)) ≤
        W * (tubeCells D cls U cell J₀ tube t).card)
    (hsecond : (∑ t ∈ J₀.image tube, ((tubeCells D cls U cell J₀ tube t).card : ℝ) ^ 2) ≤ E) :
    (∑ j ∈ J₀, ((pinsOf D cls j ∩ U).card : ℝ)) ^ 3 ≤
      8 * W * E * J₀.card *
        ∑ j ∈ J₀, ∑ c ∈ U.image cell, ((cellPins D cls U cell j c).card : ℝ) ^ 2 := by
  classical
  let I : ℝ := ∑ j ∈ J₀, ((pinsOf D cls j ∩ U).card : ℝ)
  have hI0 : 0 < I := hI
  have hB : 0 < 2 * W * E / I := by positivity
  have hh := incidence_energy_of_tube_second_moment D cls U cell J₀ tube hW.le hB
    hweight hsecond (by change 2 * W * E ≤ (2 * W * E / I) * I; simp [hI0.ne'])
  have hm := mul_le_mul_of_nonneg_right hh hI0.le
  convert hm using 1 <;> dsimp only [I] at * <;> field_simp <;> ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Multiscale.profile_energy_witness_of_cubic_errors, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Multiscale/ProfileEnergyCounts.lean:54-101, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The cutoff-free tube-pruning inequality also yields the strong energy
premise. `Ga` may be the mass exponent of the original fine pins. -/
theorem profile_energy_witness_of_cubic_errors {ι : Type*}
    (S : Finset ι) (q : ι → ℝ) {B e eU Ga Fa Gh Fh I W E J U : ℝ}
    (hS : S.Nonempty) (hB : 1 < B)
    (hW0 : 0 ≤ W) (hE0 : 0 ≤ E) (hJ0 : 0 ≤ J) (hU0 : 0 ≤ U)
    (hcard : (S.card : ℝ) ≤ B ^ e) (h8 : 8 ≤ B ^ e)
    (hI : B ^ (Ga + Fa - e) ≤ I)
    (hcubic : I ^ 3 ≤ 8 * W * E * J * U)
    (hW : W ≤ B ^ (Ga - Gh + Fa - Fh + e))
    (hE : E ≤ B ^ (2 * Gh + e))
    (hJ : J ≤ B ^ (2 * Fa + e))
    (hU : U ≤ B ^ (2 * Ga + Fa + eU) * ∑ y ∈ S, B ^ (-q y)) :
    ∃ y ∈ S, q y ≤ Fa + Gh - Fh + 8 * e + eU := by
  classical
  have hB0 : 0 < B := zero_lt_one.trans hB
  obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image S q hS
  have hsum : ∑ z ∈ S, B ^ (-q z) ≤ B ^ (e - q y) := by
    calc
      ∑ z ∈ S, B ^ (-q z) ≤ ∑ _z ∈ S, B ^ (-q y) := by
        apply Finset.sum_le_sum
        intro z hz
        exact Real.rpow_le_rpow_of_exponent_le hB.le (neg_le_neg (hmin z hz))
      _ = (S.card : ℝ) * B ^ (-q y) := by simp
      _ ≤ B ^ e * B ^ (-q y) :=
        mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hB0.le _)
      _ = B ^ (e - q y) := by
        simpa only [sub_eq_add_neg] using (Real.rpow_add hB0 e (-q y)).symm
  have hU' : U ≤ B ^ (2 * Ga + Fa + eU) * B ^ (e - q y) :=
    hU.trans (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hB0.le _))
  have hpow : (B ^ (Ga + Fa - e)) ^ (3 : ℕ) ≤
      B ^ (3 * Ga + 4 * Fa + Gh - Fh + 5 * e + eU - q y) := by
    calc
      (B ^ (Ga + Fa - e)) ^ (3 : ℕ) ≤ I ^ 3 :=
        pow_le_pow_left₀ (Real.rpow_nonneg hB0.le _) hI 3
      _ ≤ 8 * W * E * J * U := hcubic
      _ ≤ B ^ e * B ^ (Ga - Gh + Fa - Fh + e) * B ^ (2 * Gh + e) *
          B ^ (2 * Fa + e) * (B ^ (2 * Ga + Fa + eU) * B ^ (e - q y)) := by
        gcongr
      _ = B ^ (3 * Ga + 4 * Fa + Gh - Fh + 5 * e + eU - q y) := by
        repeat rw [← Real.rpow_add hB0]
        congr 1
        ring
  rw [← Real.rpow_mul_natCast hB0.le (Ga + Fa - e) 3] at hpow
  have hexp := (Real.rpow_le_rpow_left_iff hB).mp hpow
  refine ⟨y, hy, ?_⟩
  norm_num only [Nat.cast_ofNat] at hexp
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.profile_witness_of_tube_energy, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/StrongEnergy.lean:64-93, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     The energy upper-bound assembly is adapted from workspace o222/x0720,
--     Columns/ProfileCounts.lean, commit 8169359. It retains the original pins.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The strong energy witness from a tube second moment. In particular no
bound on the number of cells met by an individual coarse class is assumed.
Weighted high-degree pruning is performed inside the proof. -/
theorem profile_witness_of_tube_energy {ι τ : Type*} [DecidableEq ι] [DecidableEq τ]
    (D J : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2)
    (P : Finset E2) (cell : E2 → ι) (tube : E2 × E2 → τ) (F G : ℕ → ℝ)
    {h a : ℕ} (hha : h ≤ a) {B N e W E : ℝ} (hB : 1 < B) (hW : 0 < W) (hE : 0 < E)
    (hweight : ∀ t ∈ J.image tube,
      (∑ j ∈ J.filter (fun j => tube j = t), ((pinsOf D cls j ∩ P).card : ℝ)) ≤
        W * (tubeCells D cls P cell J tube t).card)
    (hsecond : (∑ t ∈ J.image tube, ((tubeCells D cls P cell J tube t).card : ℝ) ^ 2) ≤ E)
    (hWprofile : W ≤ B ^ (N - G h + F a - F h + e))
    (hEprofile : E ≤ B ^ (2 * G h + e))
    (hclasses : (J.card : ℝ) ≤ B ^ (2 * F a + e))
    (hI : B ^ (N + F a - e) ≤ ∑ j ∈ J, ((pinsOf D cls j ∩ P).card : ℝ))
    (henergy : (∑ j ∈ J, ∑ c ∈ P.image cell, ((cellPins D cls P cell j c).card : ℝ) ^ 2) ≤
      B ^ (2 * N + F a + 2 * e) * ∑ i ∈ Finset.Icc h a, B ^ (-(G i + F (a - i))))
    (hpalette : ((Finset.Icc h a).card : ℝ) ≤ B ^ e) (h8 : 8 ≤ B ^ e) :
    ∃ y ∈ Finset.Icc h a, G y + F (a - y) ≤ F a + G h - F h + 10 * e := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  have hI0 : 0 < ∑ j ∈ J, ((pinsOf D cls j ∩ P).card : ℝ) :=
    (Real.rpow_pos_of_pos hB0 _).trans_le hI
  have hcubic := incidence_cubic_of_tube_second_moment D cls P cell J tube hW hE hI0
    hweight hsecond
  obtain ⟨y, hy, hvalue⟩ := Multiscale.profile_energy_witness_of_cubic_errors
    (Finset.Icc h a) (fun y => G y + F (a - y))
    (Finset.nonempty_Icc.mpr hha) hB hW.le hE.le (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    hpalette h8 hI hcubic hWprofile hEprofile hclasses henergy
  exact ⟨y, hy, by linarith⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.energy_witness_of_coefficients, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/EnergyProfile.lean:32-145, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- After all geometric counts are supplied by `HighConfig`, only the
explicit numerical coefficient bounds enter the profile energy witness. -/
theorem HighConfig.energy_witness_of_coefficients
    (H : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb)
    (hr1 : r < 1) (hn : 0 < n) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    {h a : ℕ} (hha : h ≤ a) (han : a ≤ n) (hRsmall : palScale r n a ≤ 1 / 8)
    {ℓ ν e : ℝ} (hℓ1 : ℓ ≤ 1) (hfar : r ^ (-κ + ℓ * (1 - s)) ≤ 1 / 2) (he : 0 ≤ e)
    {p₀ : E2} (hp₀ : p₀ ∈ S.image Prod.fst)
    (hsecond :
      (∑ t ∈ (S.image (fun q => tb a (cls q))).image (tb h),
        ((Columns.tubeCells S (fun q => tb a (cls q)) (S.image Prod.fst)
          (cellOf (palScale r n h)) (S.image (fun q => tb a (cls q))) (tb h) t).card : ℝ) ^ 2)
        ≤ 3 * r ^ (-(4 * ε + ν)) * (cellCount (S.image Prod.fst) (palScale r n h) : ℝ) ^ 2)
    (hWcoef : 8586240 * r ^ (-4 * ε) ≤ palBase r n ^ e)
    (hEcoef : 3 * r ^ (-(4 * ε + ν)) ≤ palBase r n ^ e)
    (hJcoef : (67080 : ℝ) ^ (2 : ℕ) * 5200 * r ^ (-(12 * ε + ε₀ + ℓ * s)) ≤ palBase r n ^ e)
    (hIcoef : 72 * r ^ (-2 * ε) ≤ palBase r n ^ e)
    (hUcoef : 4829760000000 * (palBase r n) ^ (2 : ℕ) * r ^ (-4 * ε) ≤ palBase r n ^ e)
    (hpalette : ((Finset.Icc h a).card : ℝ) ≤ palBase r n ^ e)
    (h8 : 8 ≤ palBase r n ^ e) :
    ∃ y : ℕ, h ≤ y ∧ y ≤ a ∧
      ptProfile r n S y + bushProfile r n S p₀ (a - y) ≤
        bushProfile r n S p₀ a + ptProfile r n S h - bushProfile r n S p₀ h + 10 * e := by
  have hr := H.fail.r_pos
  let B := palBase r n
  let Q := S.image Prod.fst
  let J := S.image (fun q => tb a (cls q))
  let F := bushProfile r n S p₀
  let G := ptProfile r n S
  let N := Real.logb B (Q.card : ℝ)
  let W := 8586240 * r ^ (-4 * ε) * Q.card *
    cellCount (bushOf S p₀) (palScale r n a) /
      ((cellCount Q (palScale r n h) : ℝ) * cellCount (bushOf S p₀) (palScale r n h))
  let E := 3 * r ^ (-(4 * ε + ν)) * (cellCount Q (palScale r n h) : ℝ) ^ (2 : ℕ)
  have hB : 1 < B := palBase_gt_one hr hr1 hn
  have hB0 : 0 < B := zero_lt_one.trans hB
  have hQ : 0 < (Q.card : ℝ) := Nat.cast_pos.mpr H.failS.P_ne.card_pos
  have hG (i : ℕ) : B ^ G i = (cellCount Q (palScale r n i) : ℝ) :=
    rpow_ptProfile hr hr1 hn H.failS.P_ne i
  have hF (i : ℕ) : B ^ F i = (cellCount (bushOf S p₀) (palScale r n i) : ℝ) :=
    rpow_bushProfile hr hr1 hn (H.bush_nonempty hp₀) i
  have hN : B ^ N = (Q.card : ℝ) := Real.rpow_logb hB0 hB.ne' hQ
  have hNh : (0 : ℝ) < cellCount Q (palScale r n h) :=
    Nat.cast_pos.mpr (cellCount_pos H.failS.P_ne _)
  have hMa : (0 : ℝ) < cellCount (bushOf S p₀) (palScale r n a) :=
    Nat.cast_pos.mpr (cellCount_pos (H.bush_nonempty hp₀) _)
  have hMh : (0 : ℝ) < cellCount (bushOf S p₀) (palScale r n h) :=
    Nat.cast_pos.mpr (cellCount_pos (H.bush_nonempty hp₀) _)
  have hW : 0 < W := by dsimp only [W]; positivity
  have hE : 0 < E := by dsimp only [E]; positivity
  have hwpow : W = (8586240 * r ^ (-4 * ε)) * B ^ (N - G h + F a - F h) := by
    simp only [Real.rpow_sub hB0, Real.rpow_add hB0, hN, hF, hG]
    dsimp only [W]
    ring
  have hWprofile : W ≤ B ^ (N - G h + F a - F h + e) := by
    rw [hwpow, Real.rpow_add hB0]
    exact mul_le_mul_of_nonneg_right hWcoef (Real.rpow_nonneg hB0.le _) |>.trans_eq (mul_comm _ _)
  have hep : E = (3 * r ^ (-(4 * ε + ν))) * B ^ (2 * G h) := by
    rw [show 2 * G h = G h * (2 : ℕ) by norm_num; ring,
      Real.rpow_mul_natCast hB0.le, hG]
  have hEprofile : E ≤ B ^ (2 * G h + e) := by
    rw [hep, Real.rpow_add hB0]
    exact (mul_le_mul_of_nonneg_right hEcoef (Real.rpow_nonneg hB0.le _)).trans_eq (mul_comm _ _)
  have hJprofile : (J.card : ℝ) ≤ B ^ (2 * F a + e) := by
    have hh := H.coarse_class_count hr1 hn hs0 hs1 hε hℓ1 hfar han hRsmall hp₀
    have hid : (cellCount (bushOf S p₀) (palScale r n a) : ℝ) ^ (2 : ℕ) = B ^ (2 * F a) := by
      rw [show 2 * F a = F a * (2 : ℕ) by norm_num; ring, Real.rpow_mul_natCast hB0.le, hF]
    rw [hid] at hh
    apply hh.trans
    rw [Real.rpow_add hB0]
    exact (mul_le_mul_of_nonneg_right hJcoef (Real.rpow_nonneg hB0.le _)).trans_eq (mul_comm _ _)
  have hIprofile : B ^ (N + F a - e) ≤
      ∑ j ∈ J, ((pinsOf S (fun q => tb a (cls q)) j ∩ Q).card : ℝ) := by
    have hh := H.coarse_incidence_lower hr1 hn han hp₀
    apply le_trans _ hh
    rw [Real.rpow_sub hB0, Real.rpow_add hB0, hN, hF]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hIcoef
  have hsum : (∑ i ∈ Finset.Icc h a, 1 /
      ((cellCount Q (palScale r n i) : ℝ) * cellCount (bushOf S p₀) (palScale r n (a - i)))) =
      ∑ i ∈ Finset.Icc h a, B ^ (-(G i + F (a - i))) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Real.rpow_neg hB0.le, Real.rpow_add hB0, hG, hF, one_div]
  have henergy : (∑ j ∈ J, ∑ c ∈ Q.image (cellOf (palScale r n h)),
      ((Columns.cellPins S (fun q => tb a (cls q)) Q (cellOf (palScale r n h)) j c).card : ℝ) ^ 2) ≤
      B ^ (2 * N + F a + 2 * e) * ∑ i ∈ Finset.Icc h a, B ^ (-(G i + F (a - i))) := by
    have hh := H.cell_energy_count hr1 hn hha han hRsmall hp₀
    change _ ≤ _ * ∑ i ∈ Finset.Icc h a, 1 /
      ((cellCount Q (palScale r n i) : ℝ) * cellCount (bushOf S p₀) (palScale r n (a - i))) at hh
    rw [hsum] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _
      (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg hB0.le _))
    have hid : (Q.card : ℝ) ^ (2 : ℕ) * cellCount (bushOf S p₀) (palScale r n a) =
        B ^ (2 * N + F a) := by
      rw [Real.rpow_add hB0, show 2 * N = N * (2 : ℕ) by norm_num; ring,
        Real.rpow_mul_natCast hB0.le, hN, hF]
    calc
      _ = (4829760000000 * B ^ (2 : ℕ) * r ^ (-4 * ε)) * B ^ (2 * N + F a) := by
        rw [← hid]
        ring
      _ ≤ B ^ e * B ^ (2 * N + F a) :=
        mul_le_mul_of_nonneg_right hUcoef (Real.rpow_nonneg hB0.le _)
      _ = B ^ (2 * N + F a + e) := by rw [← Real.rpow_add hB0]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hB.le (by linarith)
  obtain ⟨y, hy, hvalue⟩ := Columns.profile_witness_of_tube_energy
    S J (fun q => tb a (cls q)) Q (cellOf (palScale r n h)) (tb h) F G hha hB hW hE
    (by
      intro t ht
      exact Columns.tube_mass_le_of_cell_bound S (fun q => tb a (cls q)) Q
        (cellOf (palScale r n h)) J (tb h) t
        (fun c _ => H.cell_tube_incidence_le hr1 hn hha han hRsmall hp₀ c t))
    hsecond hWprofile hEprofile hJprofile hIprofile henergy hpalette h8
  exact ⟨y, (Finset.mem_Icc.mp hy).1, (Finset.mem_Icc.mp hy).2, hvalue⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High

end WZAdaptation
