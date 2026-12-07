-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Bush/Part23.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part22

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
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.highConfig_tube_second_moment, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/EnergyGeometry.lean:118-192, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open scoped BigOperators
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The geometric second moment for the actual coarse classes of a
`HighConfig`. All logarithms and representative choices are discharged. -/
theorem highConfig_tube_second_moment (ν : ℝ) (hν : 0 < ν) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 4 ∧
      ∀ (r s ε₀ ε κ : ℝ) (n : ℕ) (P : Finset E2) (D S J₀ : Finset (E2 × E2))
        (cls : E2 × E2 → E2 × E2) (J₁ : ℕ → Finset (E2 × E2))
        (tb : ℕ → E2 × E2 → E2 × E2),
      r ≤ r₀ → ε ≤ 1 → 128 ≤ palBase r n →
      HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb →
      ∀ h a : ℕ, 0 < h → h ≤ a → a ≤ n →
      (∑ t ∈ (S.image (fun q => tb a (cls q))).image (tb h),
        ((Columns.tubeCells S (fun q => tb a (cls q)) (S.image Prod.fst)
          (cellOf (palScale r n h)) (S.image (fun q => tb a (cls q))) (tb h) t).card : ℝ) ^ 2)
        ≤ 3 * r ^ (-(4 * ε + ν)) * (cellCount (S.image Prod.fst) (palScale r n h) : ℝ) ^ 2 := by
  obtain ⟨r₀, hr₀, _, henergy⟩ :=
    Columns.balanced_tube_cells_second_moment_power
      (by norm_num : (1 : ℝ) ≤ 64) (by norm_num : (0 : ℝ) < 3) hν
  refine ⟨min r₀ (1 / 4), by positivity, min_le_right _ _, ?_⟩
  intro r s ε₀ ε κ n P D S J₀ cls J₁ tb hsmall hε hbase H h a hh hha han
  have hr := H.fail.r_pos
  have hr4 : r ≤ 1 / 4 := hsmall.trans (min_le_right _ _)
  have hr1 : r < 1 := by linarith
  have hn : 0 < n := hh.trans_le (hha.trans han)
  have hhn : h ≤ n := hha.trans han
  have hΔ := palScale_pos (n := n) hr h
  have hRΔ := palScale_antitone hr hr1 hn hha
  have hwidth : 64 * palScale r n h ≤ 1 / 2 := by
    have hbasepos := palBase_pos (n := n) hr
    have hscale := palScale_le_inv_base hr hr1 hn hh
    have hinv : (palBase r n)⁻¹ ≤ (128 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) hbase
    linarith [hscale.trans hinv]
  have hclass : ∀ j ∈ S.image (fun q => tb a (cls q)), j ∈ J₀ := by
    intro j hj
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
    exact H.coarse_class_mem han hq
  have hTsub : (S.image (fun q => tb a (cls q))).image (tb h) ⊆ J₁ h := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    exact H.tube_mem h hhn j (hclass j hj)
  have hE := henergy r (palScale r n h) (64 * palScale r n h)
    (r ^ (-2 * ε)) (r ^ (-2 * ε)) hr (hsmall.trans (min_le_left _ _))
    (r_le_palScale hr hr1 hn hhn) (by linarith) hwidth (by rfl)
    (by positivity) (by positivity)
    S (S.image (fun q => tb a (cls q))) (fun q => tb a (cls q)) (tb h)
    (S.image Prod.fst) (cellOf (palScale r n h)) H.failS.P_ne
    (H.pin_card_le_cube hr4 hε) H.failS.P_norm (H.pin_cell_balanced hhn)
    (fun _ _ _ _ heq => dist_le_of_cellOf_eq hΔ heq)
    (fun x ρ hρ => H.normalized_point_count x hρ)
    (by
      intro t ht
      have htD := H.lines_sub (H.tubes_sub h (hTsub ht))
      exact ⟨H.fail.P_norm t.1 (H.fail.D_mem t htD).1, (H.fail.D_mem t htD).2⟩)
    (by
      intro t ht u hu hne
      exact H.tubes_sep h hhn t (hTsub ht) u (hTsub hu) hne)
    (by
      intro j hj p hp
      obtain ⟨e, heS, heq⟩ := mem_pinsOf.mp (Finset.mem_inter.mp hp).1
      have hinc := H.coarse_class_incidence hr1 hn han heS
      change |inner ℝ (p - (tb a (cls (p, e))).1) (tb a (cls (p, e))).2| < _ at hinc
      rw [heq] at hinc
      have htgeom := H.tube_geo h hhn j (hclass j hj)
      have hhinc := Columns.assigned_tube_incidence
        (H.failS.P_norm p (Finset.mem_inter.mp hp).2)
        (H.fail.P_norm j.1 (H.fail.D_mem j (H.lines_sub (hclass j hj))).1)
        hinc htgeom.1 htgeom.2
      linarith)
  have hcoeff : (3 * r ^ (-2 * ε) * r ^ (-2 * ε)) * r ^ (-ν) =
      3 * r ^ (-(4 * ε + ν)) := by
    calc
      _ = 3 * (r ^ (-2 * ε) * r ^ (-2 * ε) * r ^ (-ν)) := by ring
      _ = _ := by rw [← Real.rpow_add hr, ← Real.rpow_add hr]; congr 2; ring
  rw [hcoeff] at hE
  exact hE

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.palScale_ratio_le_inv, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseACutoffs.lean:40-50, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Distinct palette indices are separated by a full factor of the base. -/
theorem palScale_ratio_le_inv {r : ℝ} {n h a : ℕ}
    (hr : 0 < r) (hr1 : r < 1) (hn : 0 < n) (ha : h < a) :
    palScale r n a / palScale r n h ≤ (palBase r n)⁻¹ := by
  have hB := palBase_gt_one hr hr1 hn
  have hB0 := palBase_pos (n := n) hr
  unfold palScale
  rw [← Real.rpow_sub hB0, ← Real.rpow_neg_one]
  apply Real.rpow_le_rpow_of_exponent_le hB.le
  have hh : (h : ℝ) + 1 ≤ a := by exact_mod_cast ha
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.rpow_eq_palBase, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/PaletteArithmetic.lean:26-28, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
section Palette
variable {r : ℝ} {n : ℕ}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem rpow_eq_palBase (hr : 0 < r) (hn : 0 < n) (x : ℝ) :
    r ^ x = palBase r n ^ (-(n : ℝ) * x) := by
  rw [Real.rpow_mul (palBase_pos hr).le, palBase_pow_n hr hn]

end Palette
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.denseWindowLeaf, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/DenseWindowLeaf.lean:11-167, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The dense-window estimate with all regularity constants and fine-scale
cutoffs chosen before the configuration. -/
theorem denseWindowLeaf {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) : DenseWindowLeaf s := by
  intro e he
  let ζ := e / 10
  let ν := ζ / 10
  let ℓ := min 1 (ζ / 100)
  let ε' := min 1 (min (ζ / 100) (ℓ * (1 - s) / 2))
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have hν : 0 < ν := by dsimp [ν]; positivity
  have hℓ : 0 < ℓ := by dsimp [ℓ]; positivity
  have hℓ1 : ℓ ≤ 1 := min_le_left _ _
  have hℓζ : ℓ ≤ ζ / 100 := min_le_right _ _
  have hε' : 0 < ε' := by
    dsimp only [ε']
    exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hε'1 : ε' ≤ 1 := min_le_left _ _
  have hε'ζ : ε' ≤ ζ / 100 := (min_le_right _ _).trans (min_le_left _ _)
  have hε'κ : ε' ≤ ℓ * (1 - s) / 2 := (min_le_right _ _).trans (min_le_right _ _)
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
  obtain ⟨rE, hrE, hrE4, hsecond⟩ := highConfig_tube_second_moment ν hν
  obtain ⟨rB, hrB, _, hbase⟩ := exists_palBase_cutoff (by norm_num : (1 : ℝ) < 128) hn
  obtain ⟨rC, hrC, _, hconstant⟩ :=
    Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.exists_power_bound C
      (show 0 < ζ / 4 by positivity)
  obtain ⟨rF, hrF, hfarcut⟩ := Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_slab_local_linearity.exists_small_rpow
    (show 0 < ℓ * (1 - s) / 2 by positivity) (by norm_num : (0 : ℝ) < 1 / 2)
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
  have hκℓ : κ ≤ ℓ * (1 - s) / 2 := hκsmall.trans hε'κ
  have hℓs : ℓ * s ≤ ζ / 100 :=
    (mul_le_mul_of_nonneg_left hs1.le hℓ.le).trans (by simpa using hℓζ)
  have hfar : r ^ (-κ + ℓ * (1 - s)) ≤ 1 / 2 := by
    apply le_trans _ (hfarcut r hr hrF')
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1.le (by linarith)
  have hRsmall : palScale r n a ≤ 1 / 8 := by
    have hscale := palScale_le_inv_base hr hr1 hn (hh.trans_le hha.le)
    have hinv : (palBase r n)⁻¹ ≤ (128 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hb128
    linarith [hscale.trans hinv]
  have hEp := hsecond r s ε₀ ε κ n P D S J₀ cls J₁ tb hrE'
    (hεsmall.trans hε'1) hb128 H h a hh hha.le han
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
      _ = _ := by
        rw [rpow_eq_palBase hr hn, ← Real.rpow_add hB0]
        congr 1
        dsimp [ζ]
        ring
  refine ⟨T, hT, le_trans ?_ hdense⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hdensity (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.tubeTol, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/ColumnCodes.lean:197-198, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The tube tolerance of the rounded columns and codes. -/
noncomputable def tubeTol (ι Δs w : ℝ) : ℝ := (2 * ι + Δs * w) / (4 * Δs) + ι / (2 * Δs)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.tubeTol_pos, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/TubeTwoEnds.lean:228-230, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem tubeTol_pos {ι Δs w : ℝ} (hι : 0 < ι) (hΔs : 0 < Δs) (hw : 0 < w) :
    0 < tubeTol ι Δs w := by
  unfold tubeTol; positivity

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.CaseALeaf, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Leaves.lean:135-150, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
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
def CaseALeaf (s : ℝ) : Prop :=
  ∀ c L : ℝ, 0 < c → 1 ≤ L → ∃ d ε' : ℝ, 0 < d ∧ 0 < ε' ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    ∃ r₁ : ℝ, 0 < r₁ ∧
    ∀ (r ε₀ ε κ : ℝ) (P : Finset E2) (D S J₀ : Finset (E2 × E2))
      (cls : E2 × E2 → E2 × E2) (J₁ : ℕ → Finset (E2 × E2)) (tb : ℕ → E2 × E2 → E2 × E2),
      0 < r → r ≤ r₁ → 0 < ε₀ → ε₀ ≤ ε' → 0 < ε → ε ≤ ε' → 0 < κ → κ ≤ ε' →
      HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb →
      ∀ p₀ ∈ S.image Prod.fst, ∀ h a : ℕ, a ≤ n → (n : ℝ) ≤ L * a → (a : ℝ) ≤ 2 * h →
        (h : ℝ) + c * a ≤ a →
        (∀ i : ℕ, h ≤ i → i ≤ a → ptProfile r n S h - s * h ≤ ptProfile r n S i - s * i) →
        (∀ t : ℕ, t ≤ n → |bushProfile r n S p₀ t - s * t| ≤ d * n) →
        False

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.lineHeight, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/AnchorCodes.lean:21-22, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Height of the line `l = (c, a)` at `x`. -/
def lineHeight (l : ℝ × ℝ) (x : ℝ) : ℝ := l.2 + l.1 * x

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.TubeCoordinates.lineChart, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/TubeCoordinates/NormalChart.lean:16-18, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from workspace o157, branch x0572 (commit 9dec67f), TubeCoordinates/NormalChart.lean;
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The slope and intercept of a normal-labelled line in the frame `v`. -/
noncomputable def lineChart (v : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) (l : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) : ℝ × ℝ :=
  (cotNormal v l.2, (pointChart v l.1).2 - cotNormal v l.2 * (pointChart v l.1).1)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.tubeLine, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/TubeTransfer.lean:31-33, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The centred, rescaled chart line of a label. -/
noncomputable def tubeLine (v : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) (cT aT lam : ℝ) (j : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) : ℝ × ℝ :=
  (((lineChart v j).1 - cT) / lam, ((lineChart v j).2 - aT) / lam)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.TwoEndsFalse, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseAWindow.lean:148-177, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The conclusion of `tube_two_ends_false` for fixed `η, δ₀`. -/
def TwoEndsFalse (e b β η δ₀ : ℝ) : Prop :=
    ∀ (v : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) (cT aT r ι Δs w M d K₀ A : ℝ), ‖v‖ = 1 → 0 < r → 0 < ι → 0 < Δs → 0 < w →
      0 < M → 1 ≤ K₀ → 0 ≤ A → 4 * Δs * w ≤ 2 * ι → ι ≤ K₀ * r →
      tubeTol ι Δs w ≤ δ₀ →
      K₀ ≤ (tubeTol ι Δs w) ^ (-η) → A ≤ (tubeTol ι Δs w) ^ (-η) →
      (tubeTol ι Δs w) ^ η ≤ d → d ≤ 1 →
      ∀ (J : Finset (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane)) (U : Finset Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) (pin : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane → Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane → Prop),
      J.Nonempty → U.Nonempty →
      (8 * (J.card : ℝ) / M ≤ (tubeTol ι Δs w) ^ (-(1 - e))) →
      (∀ j ∈ J, ‖j.2‖ = 1 ∧ ‖j.1‖ ≤ 4 ∧ 1 / 2 ≤ |inner ℝ j.2 (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)| ∧
        |(lineChart v j).1| ≤ Δs) →
      (∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → StripSep r j j') →
      (∀ j ∈ J, ∀ x ∈ U, pin j x → |inner ℝ (x - j.1) j.2| ≤ ι) →
      (∀ x ∈ U, ‖x‖ ≤ 4) →
      (∀ x ∈ U, M ≤ ((J.filter (fun j => pin j x)).card : ℝ)) →
      (∀ j ∈ J, ∀ y ∈ U.image (tubeCol v w),
        |lineHeight (tubeLine v cT aT (4 * Δs) j) y| ≤ 7 / 2) →
      d * ((U.image (tubeCol v w)).card : ℝ) * J.card ≤
        ((((U.image (tubeCol v w)) ×ˢ J).filter
          (fun p : ℝ × (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) => ∃ x ∈ U, pin p.2 x ∧ tubeCol v w x = p.1)).card : ℝ) →
      (∀ j ∈ J, ∀ z ρ : ℝ, tubeTol ι Δs w ≤ ρ →
        (((U.image (tubeCol v w)).filter (fun y => (∃ x ∈ U, pin j x ∧ tubeCol v w x = y) ∧
          |y - z| ≤ ρ)).card : ℝ) ≤
          A * ρ ^ β * (((U.image (tubeCol v w)).filter
            (fun y => ∃ x ∈ U, pin j x ∧ tubeCol v w x = y)).card : ℝ)) →
      (∀ c a ρ : ℝ, tubeTol ι Δs w ≤ ρ →
        ((J.filter (fun j => |(tubeLine v cT aT (4 * Δs) j).1 - c| ≤ ρ ∧
          |(tubeLine v cT aT (4 * Δs) j).2 - a| ≤ ρ)).card : ℝ) ≤ K₀ * ρ ^ (1 + b) * J.card) →
      64 * (J.card : ℝ) ≤ K₀ * M ^ 2 → False

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.caseA_code_transfer, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseABudget.lean:29-48, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The code exponent has the gap `(1-s)/2` needed by the expansion theorem. -/
theorem caseA_code_transfer {ρ R δ K s e : ℝ}
    (hρ : 0 < ρ) (hR : 0 < R) (hδ : 0 < δ) (hs : 0 ≤ s)
    (htol : δ ≤ 2 * (R / ρ)) (hK : K * 2 ^ s ≤ δ ^ (-e)) :
    K * (ρ / R) ^ s ≤ δ ^ (-(e + s)) := by
  rcases le_or_gt K 0 with hKn | hKp
  · exact (mul_nonpos_of_nonpos_of_nonneg hKn (Real.rpow_nonneg (by positivity) _)).trans
      (Real.rpow_nonneg hδ.le _)
  have hratio : ρ / R ≤ 2 / δ := by
    rw [div_le_div_iff₀ hR hδ]
    have hh := (le_div_iff₀ hρ).mp (show δ ≤ (2 * R) / ρ by simpa only [mul_div_assoc'] using htol)
    nlinarith only [hh]
  calc
    K * (ρ / R) ^ s ≤ K * (2 / δ) ^ s := by gcongr
    _ = (K * 2 ^ s) * δ ^ (-s) := by
      rw [Real.div_rpow (by norm_num) hδ.le, Real.rpow_neg hδ.le]
      ring
    _ ≤ δ ^ (-e) * δ ^ (-s) :=
      mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hδ.le _)
    _ = δ ^ (-(e + s)) := by rw [← Real.rpow_add hδ]; congr 1; ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.caseA_window_indices, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseAScales.lean:7-24, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A Case A window stays a fixed fraction away from both ends of the
palette, with constants independent of its length. -/
theorem caseA_window_indices {c L : ℝ} {n h a : ℕ}
    (hc : 0 < c) (hL : 1 ≤ L) (hn : 0 < n)
    (hna : (n : ℝ) ≤ L * a) (hah : (a : ℝ) ≤ 2 * h)
    (hgap : (h : ℝ) + c * a ≤ a) :
    0 < h ∧ h < a ∧ 1 / (2 * L) ≤ (h : ℝ) / n ∧
      c / L ≤ ((a : ℝ) - h) / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hL0 : 0 < L := by linarith
  have haR : (0 : ℝ) < a := by nlinarith only [hna, hnR, hL0]
  have hhR : (0 : ℝ) < h := by linarith only [haR, hah]
  have hhaR : (h : ℝ) < a := by nlinarith only [hgap, hc, haR]
  refine ⟨by exact_mod_cast hhR, by exact_mod_cast hhaR, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * L) hnR]
    nlinarith only [hna, hah, hL0]
  · rw [div_le_div_iff₀ hL0 hnR]
    nlinarith only [hna, hgap, hL0, hc]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.palBase_rpow_eq, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseANumerics.lean:18-21, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem palBase_rpow_eq {r : ℝ} (hr : 0 < r) (n : ℕ) (x : ℝ) :
    palBase r n ^ x = r ^ (-(1 / (n : ℝ)) * x) := by
  unfold palBase
  rw [← Real.rpow_mul hr.le]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.palScale_eq_rpow, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseANumerics.lean:23-28, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem palScale_eq_rpow {r : ℝ} (hr : 0 < r) (n i : ℕ) :
    palScale r n i = r ^ ((i : ℝ) / n) := by
  unfold palScale
  rw [palBase_rpow_eq hr]
  congr 1
  ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.caseA_base_times_scale, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseACutoffs.lean:8-23, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The palette discretization costs half of the fixed tube-scale margin. -/
theorem caseA_base_times_scale {r c L : ℝ} {n h a : ℕ}
    (hr : 0 < r) (hr1 : r < 1) (hc : 0 < c) (hL : 1 ≤ L) (hn : 0 < n)
    (hnL : 4 * L ≤ (n : ℝ))
    (hna : (n : ℝ) ≤ L * a) (hah : (a : ℝ) ≤ 2 * h)
    (hgap : (h : ℝ) + c * a ≤ a) :
    palBase r n * palScale r n h ≤ r ^ (1 / (4 * L)) := by
  have hh := (caseA_window_indices hc hL hn hna hah hgap).2.2.1
  have hL0 : 0 < L := by linarith
  have hinv : 1 / (n : ℝ) ≤ 1 / (4 * L) :=
    one_div_le_one_div_of_le (by positivity) hnL
  rw [palBase, palScale_eq_rpow hr, ← Real.rpow_add hr]
  apply Real.rpow_le_rpow_of_exponent_ge hr hr1.le
  have he : 1 / (2 * L) = 2 * (1 / (4 * L)) := by field_simp; ring
  rw [he] at hh
  linarith only [hh, hinv]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.tubeTol_half, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseAWindow.lean:183-188, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The tube tolerance with columns of width `ρ / 2`. -/
theorem tubeTol_half {ρ δ : ℝ} (hρ : 0 < ρ) :
    tubeTol (27 * δ) (16 * ρ) (ρ / 2) = (108 * δ + 8 * ρ ^ 2) / (64 * ρ) := by
  unfold tubeTol
  field_simp
  ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.caseA_window_scales, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseAScales.lean:53-97, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The physical tube and model scales of a Case A window. -/
theorem caseA_window_scales {r c L : ℝ} {n h a : ℕ}
    (hr : 0 < r) (hr1 : r < 1) (hc : 0 < c) (hL : 1 ≤ L) (hn : 0 < n)
    (hna : (n : ℝ) ≤ L * a) (hah : (a : ℝ) ≤ 2 * h)
    (hgap : (h : ℝ) + c * a ≤ a) :
    palScale r n h ^ (2 : ℕ) ≤ palScale r n a ∧
    palScale r n h ≤ r ^ (1 / (2 * L)) ∧
    palScale r n a / palScale r n h ≤ r ^ (c / L) ∧
    palScale r n a / palScale r n h ≤
      tubeTol (27 * palScale r n a) (16 * palScale r n h) (palScale r n h / 2) ∧
    tubeTol (27 * palScale r n a) (16 * palScale r n h) (palScale r n h / 2) ≤
      2 * r ^ (c / L) ∧
    palScale r n h ≤
      tubeTol (27 * palScale r n a) (16 * palScale r n h) (palScale r n h / 2) ∧
    4 * (16 * palScale r n h) * (palScale r n h / 2) ≤ 2 * (27 * palScale r n a) := by
  have hidx := caseA_window_indices hc hL hn hna hah hgap
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hρ := palScale_pos (n := n) hr h
  have hδ := palScale_pos (n := n) hr a
  have hsquare : palScale r n h ^ (2 : ℕ) ≤ palScale r n a := by
    rw [palScale_eq_rpow hr, palScale_eq_rpow hr, ← Real.rpow_natCast,
      ← Real.rpow_mul hr.le]
    apply Real.rpow_le_rpow_of_exponent_ge hr hr1.le
    exact (div_le_div_of_nonneg_right hah hnR.le).trans_eq (by ring)
  have hρsmall : palScale r n h ≤ r ^ (1 / (2 * L)) := by
    rw [palScale_eq_rpow hr]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1.le hidx.2.2.1
  have hratio : palScale r n a / palScale r n h ≤ r ^ (c / L) := by
    rw [palScale_eq_rpow hr, palScale_eq_rpow hr, ← Real.rpow_sub hr]
    apply Real.rpow_le_rpow_of_exponent_ge hr hr1.le
    simpa only [sub_div] using hidx.2.2.2
  have ht := tubeTol_half (δ := palScale r n a) hρ
  have htlow : palScale r n a / palScale r n h ≤
      tubeTol (27 * palScale r n a) (16 * palScale r n h) (palScale r n h / 2) := by
    rw [ht, div_le_div_iff₀ hρ (by positivity)]
    nlinarith only [hδ, hρ, sq_nonneg (palScale r n h)]
  have hthigh : tubeTol (27 * palScale r n a) (16 * palScale r n h) (palScale r n h / 2) ≤
      2 * (palScale r n a / palScale r n h) := by
    rw [ht, mul_div_assoc', div_le_div_iff₀ (by positivity) hρ]
    nlinarith only [hsquare, hδ, hρ]
  refine ⟨hsquare, hρsmall, hratio, htlow,
    hthigh.trans (mul_le_mul_of_nonneg_left hratio (by norm_num)), ?_, ?_⟩
  · rw [ht, le_div_iff₀ (by positivity)]
    nlinarith only [hsquare, hδ]
  · nlinarith only [hsquare, hδ]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.palScale_preterminal, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseACutoffs.lean:25-38, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- One palette step before the final scale is already at least `B r`. -/
theorem palScale_preterminal {r : ℝ} {n a : ℕ}
    (hr : 0 < r) (hr1 : r < 1) (hn : 0 < n) (ha : a < n) :
    palBase r n * r ≤ palScale r n a := by
  have hB := palBase_gt_one hr hr1 hn
  have hB0 := palBase_pos (n := n) hr
  calc
    palBase r n * r = palBase r n ^ (1 : ℝ) * palBase r n ^ (-(n : ℝ)) := by
      rw [Real.rpow_one, palBase_pow_n hr hn]
    _ = palBase r n ^ (1 - (n : ℝ)) := by rw [← Real.rpow_add hB0]; congr 1
    _ ≤ palScale r n a := by
      apply Real.rpow_le_rpow_of_exponent_le hB.le
      have hh : (a : ℝ) + 1 ≤ n := by exact_mod_cast ha
      linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.caseA_geometry_cutoff, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseACutoffs.lean:52-115, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- All geometric scale conditions of the selected-tube contradiction can
be imposed before seeing the configuration or the selected window. -/
theorem caseA_geometry_cutoff {c L δ₀ : ℝ}
    (hc : 0 < c) (hL : 1 ≤ L) (hδ₀ : 0 < δ₀) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 52 ∧
        ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ h a : ℕ, a < n →
          (n : ℝ) ≤ L * a → (a : ℝ) ≤ 2 * h → (h : ℝ) + c * a ≤ a →
          10 * r ≤ palScale r n a ∧
          30 * palScale r n a ≤ palScale r n h ∧
          palScale r n h ^ (2 : ℕ) ≤ palScale r n a ∧
          21440 * palBase r n * palScale r n h ≤ 1 / 2 ∧
          tubeTol (27 * palScale r n a) (16 * palScale r n h) (palScale r n h / 2) ≤ δ₀ ∧
          tubeTol (27 * palScale r n a) (16 * palScale r n h) (palScale r n h / 2) ≤
            2 * r ^ (c / L) := by
  have hL0 : 0 < L := by linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 * L + 1)
  have hN₀pos : 0 < N₀ := by
    have : (0 : ℝ) < N₀ := by linarith
    exact_mod_cast this
  obtain ⟨rW, hrW, hwidth⟩ := Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_slab_local_linearity.exists_small_rpow
    (a := 1 / (4 * L)) (B := 1 / 42880) (by positivity) (by norm_num)
  obtain ⟨rT, hrT, htolerance⟩ := Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_slab_local_linearity.exists_small_rpow
    (a := c / L) (B := δ₀ / 2) (by positivity) (by positivity)
  refine ⟨N₀, hN₀pos, ?_⟩
  intro n hn
  have hnpos : 0 < n := hN₀pos.trans_le hn
  have hnL : 4 * L ≤ (n : ℝ) := by
    have hh : (N₀ : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨rB, hrB, _, hbase⟩ := exists_palBase_cutoff (A := 128) (by norm_num) hnpos
  refine ⟨min rB (min rW (min rT (1 / 52))),
    lt_min hrB (lt_min hrW (lt_min hrT (by norm_num))),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)), ?_⟩
  intro r hr hrr h a han hna hah hgap
  have hrB' := hrr.trans (min_le_left _ _)
  have hrW' := hrr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrT' := hrr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hr52 : r ≤ 1 / 52 := hrr.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hr1 : r < 1 := by linarith
  have hB := hbase r hr hrB'
  have hidx := caseA_window_indices hc hL hnpos hna hah hgap
  have hsc := caseA_window_scales hr hr1 hc hL hnpos hna hah hgap
  have hρ := palScale_pos (n := n) hr h
  have hδ := palScale_pos (n := n) hr a
  have hB0 := palBase_pos (n := n) hr
  have h10 : 10 * r ≤ palScale r n a := by
    refine le_trans ?_ (palScale_preterminal hr hr1 hnpos han)
    exact mul_le_mul_of_nonneg_right (by linarith) hr.le
  have h30 : 30 * palScale r n a ≤ palScale r n h := by
    have hh := palScale_ratio_le_inv hr hr1 hnpos hidx.2.1
    have hratio : palScale r n a / palScale r n h ≤ 1 / 30 :=
      hh.trans (by simpa only [one_div] using
        one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 30) (by linarith : 30 ≤ palBase r n))
    have hm := (div_le_iff₀ hρ).mp hratio
    linarith
  have hwidth' := (caseA_base_times_scale hr hr1 hc hL hnpos hnL hna hah hgap).trans
    (hwidth r hr hrW')
  have htol' := htolerance r hr hrT'
  refine ⟨h10, h30, hsc.1, ?_, ?_, hsc.2.2.2.2.1⟩
  · nlinarith only [hwidth']
  · have hh := hsc.2.2.2.2.1
    linarith only [hh, htol']

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.arcTubeConst, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CoarseWolff.lean:354-355, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The packing constant of `strip_neighbor_count` at the ratio `142`. -/
noncomputable def arcTubeConst : ℝ := 2 * (64 * 142 + 2) * (36 * 142 + 2)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.nearTubeConst, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CoarseTubeCounts.lean:33-34, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The packing constant of `strip_neighbor_count` at the ratio `67`. -/
noncomputable def nearTubeConst : ℝ := 2 * (64 * 67 + 2) * (36 * 67 + 2)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.nearTubeConst_pos, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CoarseTubeCounts.lean:36-37, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem nearTubeConst_pos : 0 < nearTubeConst := by
  rw [nearTubeConst]; norm_num

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.pinConst, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TubeUpper.lean:24-27, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit 5a2c82ba2c9f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The Cauchy--Schwarz constant with all pins as points (width `26 w`, separation `w`). -/
noncomputable def pinConst (w CY : ℝ) (KY : ℕ) : ℝ :=
  128000 * (64 * (26 * w) / w + 2) * (36 * (26 * w) / w + 2) * CY *
    (1 + Real.log (1 / (26 * w))) * ((KY : ℝ) + 1) ^ 2

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.pinConst_nonneg', obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowLineFrostman.lean:365-372, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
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

theorem pinConst_nonneg' {w CY : ℝ} {KY : ℕ} (hw : 0 < w) (hw26 : 26 * w ≤ 1) (hCY : 0 ≤ CY) :
    0 ≤ pinConst w CY KY := by
  unfold pinConst
  have h26 : 0 ≤ Real.log (1 / (26 * w)) := by
    apply Real.log_nonneg; rw [le_div_iff₀ (by positivity)]; linarith
  have e1 : 0 ≤ 64 * (26 * w) / w + 2 := by positivity
  have e2 : 0 ≤ 36 * (26 * w) / w + 2 := by positivity
  positivity

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.quadConst, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowCounts.lean:134-136, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The quadratic constant of `tube_quadratic_of_fail` at ratio `K` and two-ends radius `c`. -/
noncomputable def quadConst (r s ε K c : ℝ) : ℝ :=
  2 * ((⌈4 * r ^ (-ε)⌉₊ : ℕ) : ℝ) ^ 2 * K ^ 3 * (2 * r ^ (-ε) * ((52 : ℝ) ^ s * c ^ (-s)))

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.winConst, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowLineFrostman.lean:105-108, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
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

/-- The window constant: everything but the arc-average ratio. -/
noncomputable def winConst (r s ε K c w CY : ℝ) (KY : ℕ) (L : ℝ) : ℝ :=
  nearTubeConst ^ 3 * K ^ 4 * quadConst r s ε K c * pinConst w CY KY *
    (K ^ 2 * arcTubeConst) ^ 2 * (2 * (49 * K)) ^ 2 * L / (r ^ (ε - s)) ^ 2

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.windowGeomConst, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowLinePower.lean:12-14, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The fixed geometric coefficient in the window estimate. -/
noncomputable def windowGeomConst : ℝ :=
  5200 * nearTubeConst ^ 3 * arcTubeConst ^ (2 : ℕ) * 98 ^ (2 : ℕ)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.window_coefficient_le_power, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowNumerics.lean:95-124, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The complete coefficient in the window square bound has a loss linear
in the regularity, near-extremality, and two-endedness parameters. The
geometric constants are kept explicit for reuse with different charts. -/
theorem window_coefficient_le_power {r s ε ε₀ ℓ ν Cn AC Cp L : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    (hCn : 0 ≤ Cn) (hAC : 0 ≤ AC) (hCp : 0 ≤ Cp) (hL : 0 ≤ L)
    (hCpow : Cp ≤ r ^ (-2 * ε - ν)) (hLpow : L ≤ r ^ (-(2 * s) - ε₀)) :
    Cn ^ 3 * (r ^ (-ε)) ^ (4 : ℕ) * tubeConst r s ε (r ^ ℓ) (r ^ (-ε)) * Cp *
        ((r ^ (-ε)) ^ (2 : ℕ) * AC) ^ (2 : ℕ) * (2 * (49 * r ^ (-ε))) ^ (2 : ℕ) * L /
          (r ^ (ε - s)) ^ (2 : ℕ) ≤
      (5200 * Cn ^ 3 * AC ^ (2 : ℕ) * 98 ^ (2 : ℕ)) *
        r ^ (-(20 * ε + ε₀ + ℓ * s + ν)) := by
  have hquad := tubeConst_le_power (η := ε) (k := ε) (ℓ := ℓ) hr hr1 hs1 hε
  have hquad0 := tubeConst_nonneg (s := s) (η := ε) hr (Real.rpow_pos_of_pos hr ℓ)
    (Real.rpow_nonneg hr.le (-ε))
  calc
    _ ≤ Cn ^ 3 * (r ^ (-ε)) ^ (4 : ℕ) * (5200 * r ^ (-3 * ε - 3 * ε - ℓ * s)) *
        r ^ (-2 * ε - ν) * ((r ^ (-ε)) ^ (2 : ℕ) * AC) ^ (2 : ℕ) *
        (2 * (49 * r ^ (-ε))) ^ (2 : ℕ) * r ^ (-(2 * s) - ε₀) /
          (r ^ (ε - s)) ^ (2 : ℕ) := by gcongr
    _ = (5200 * Cn ^ 3 * AC ^ (2 : ℕ) * 98 ^ (2 : ℕ)) *
        ((r ^ (-ε)) ^ (10 : ℕ) * r ^ (-3 * ε - 3 * ε - ℓ * s) *
          r ^ (-2 * ε - ν) * r ^ (-(2 * s) - ε₀) / (r ^ (ε - s)) ^ (2 : ℕ)) := by ring
    _ = _ := by
      congr 1
      rw [← Real.rpow_mul_natCast hr.le, ← Real.rpow_mul_natCast hr.le,
        ← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_sub hr]
      congr 1
      norm_num
      ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.winConst_le_power, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowLinePower.lean:24-48, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The explicit window coefficient for an actual regularized configuration. -/
theorem HighConfig.winConst_le_power
    (hC : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb)
    {ℓ ν w : ℝ} {KY : ℕ} (hr1 : r ≤ 1) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    (hw : 0 < w) (hw26 : 26 * w ≤ 1)
    (hpin : pinConst w (r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ)) KY ≤
      r ^ (-2 * ε - ν)) :
    winConst r s ε (r ^ (-ε)) (r ^ ℓ) w
      (r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ)) KY (S.image cls).card ≤
        windowGeomConst * r ^ (-(20 * ε + ε₀ + ℓ * s + ν)) := by
  classical
  have hr := hC.fail.r_pos
  have hCY : 0 ≤ r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ) :=
    div_nonneg (div_nonneg (Real.rpow_nonneg hr.le _) hr.le) (Nat.cast_nonneg _)
  have hsub : S.image cls ⊆ J₀ := by
    intro j hj
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
    exact hC.cls_mem q (hC.sub hq)
  have hlines : ((S.image cls).card : ℝ) ≤ r ^ (-(2 * s) - ε₀) :=
    (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (hC.fail.few_lines J₀ hC.lines_sub hC.lines_sep).le
  unfold winConst windowGeomConst
  exact window_coefficient_le_power hr hr1 hs1 hε nearTubeConst_pos.le
    (by unfold arcTubeConst; positivity) (pinConst_nonneg' hw hw26 hCY)
    (Nat.cast_nonneg _) hpin hlines

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.lineFrConst, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowLineFrostman.lean:385-387, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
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
noncomputable def lineFrConst (r s ε c CY : ℝ) (KY : ℕ) (L d B : ℝ) : ℝ :=
  max 1 (winConst r s ε (r ^ (-ε)) c r CY KY L * r ^ (-(4 * d)) * (320 * B) ^ (2 * s))

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.palette_coefficient_le_power, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowLoss.lean:43-75, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Rewrite the coefficient from `palette_square_decay` as one fine-scale
power. The discretization cost is exactly `2s/n`. -/
theorem palette_coefficient_le_power {r s d u K C L : ℝ} {n : ℕ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hn : 0 < n) (hs : 0 ≤ s) (hd : 0 ≤ d) (hu : 0 ≤ u)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hL : 0 ≤ L) (hKC : K ≤ C * r ^ (-u)) :
    L ^ (2 * s) + K * r ^ (-4 * d) * (palBase r n * L) ^ (2 * s) ≤
      (1 + C) * L ^ (2 * s) * r ^ (-(u + 4 * d + 2 * s / n)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hB : 0 ≤ palBase r n := (palBase_pos hr).le
  have hid : (palBase r n * L) ^ (2 * s) = r ^ (-(2 * s / n)) * L ^ (2 * s) := by
    rw [Real.mul_rpow hB hL]
    unfold palBase
    rw [← Real.rpow_mul hr.le]
    congr 2
    ring
  have hexp : 0 ≤ u + 4 * d + 2 * s / n := by positivity
  have hpow : 1 ≤ r ^ (-(u + 4 * d + 2 * s / n)) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hr hr1 (neg_nonpos.mpr hexp)
  calc
    _ ≤ L ^ (2 * s) * r ^ (-(u + 4 * d + 2 * s / n)) +
        (C * r ^ (-u)) * r ^ (-4 * d) * (palBase r n * L) ^ (2 * s) := by
      gcongr
      exact le_mul_of_one_le_right (Real.rpow_nonneg hL _) hpow
    _ = _ := by
      rw [hid]
      have hp : r ^ (-u) * r ^ (-4 * d) * r ^ (-(2 * s / n)) =
          r ^ (-(u + 4 * d + 2 * s / n)) := by
        rw [← Real.rpow_add hr, ← Real.rpow_add hr]
        congr 1
        ring
      calc _ = L ^ (2 * s) * r ^ (-(u + 4 * d + 2 * s / n)) +
          C * L ^ (2 * s) * (r ^ (-u) * r ^ (-4 * d) * r ^ (-(2 * s / n))) := by ring
        _ = _ := by rw [hp]; ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.quadConst_nonneg, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowCounts.lean:138-144, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem quadConst_nonneg {r s ε K c : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hc : 0 < c) :
    0 ≤ quadConst r s ε K c := by
  unfold quadConst
  have h1 : 0 ≤ r ^ (-ε) := Real.rpow_nonneg hr.le _
  have h2 : 0 ≤ (52 : ℝ) ^ s := Real.rpow_nonneg (by norm_num) _
  have h3 : 0 ≤ c ^ (-s) := Real.rpow_nonneg hc.le _
  positivity

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.winConst_nonneg, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowLineFrostman.lean:374-383, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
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

theorem winConst_nonneg {r s ε K c w CY L : ℝ} {KY : ℕ} (hr : 0 < r) (hK : 0 ≤ K) (hc : 0 < c)
    (hw : 0 < w) (hw26 : 26 * w ≤ 1) (hCY : 0 ≤ CY) (hL : 0 ≤ L) :
    0 ≤ winConst r s ε K c w CY KY L := by
  unfold winConst
  have hq := quadConst_nonneg (s := s) (ε := ε) hr hK hc
  have hp := pinConst_nonneg' (KY := KY) hw hw26 hCY
  have hR : 0 < (r ^ (ε - s)) ^ 2 := by have := Real.rpow_pos_of_pos hr (ε - s); positivity
  have haTC : 0 < arcTubeConst := by rw [arcTubeConst]; norm_num
  have hn := nearTubeConst_pos
  positivity

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.windowPowerConst, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowLinePower.lean:16-18, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The fixed coefficient after conversion of palette scales to radii. -/
noncomputable def windowPowerConst (s : ℝ) : ℝ :=
  (1 + windowGeomConst) * (320 : ℝ) ^ (2 * s)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.lineFrConst_le_power, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowLinePower.lean:50-84, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The full line-Frostman constant, including the measured-profile and
palette errors, is bounded by one explicit power of the fine scale. -/
theorem HighConfig.lineFrConst_le_power
    (hC : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb)
    {ℓ ν d : ℝ} {KY : ℕ} (hr1 : r ≤ 1) (hr26 : 26 * r ≤ 1) (hn : 0 < n)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε) (hε₀ : 0 ≤ ε₀)
    (hℓ : 0 ≤ ℓ) (hν : 0 ≤ ν) (hd : 0 ≤ d)
    (hpin : pinConst r (r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ)) KY ≤
      r ^ (-2 * ε - ν)) :
    lineFrConst r s ε (r ^ ℓ) (r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ)) KY
      (S.image cls).card d (palBase r n) ≤
      windowPowerConst s * r ^ (-(20 * ε + ε₀ + ℓ * s + ν + 4 * d + 2 * s / n)) := by
  have hr := hC.fail.r_pos
  have hCY : 0 ≤ r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ) :=
    div_nonneg (div_nonneg (Real.rpow_nonneg hr.le _) hr.le) (Nat.cast_nonneg _)
  have hwin := hC.winConst_le_power (ℓ := ℓ) hr1 hs1 hε hr hr26 hpin
  have hwin0 : 0 ≤ winConst r s ε (r ^ (-ε)) (r ^ ℓ) r
      (r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ)) KY (S.image cls).card :=
    winConst_nonneg hr (Real.rpow_nonneg hr.le _) (Real.rpow_pos_of_pos hr _) hr hr26 hCY
      (Nat.cast_nonneg _)
  have hgeom : 0 ≤ windowGeomConst := by
    unfold windowGeomConst
    have := nearTubeConst_pos
    positivity
  have hcoeff := palette_coefficient_le_power (L := 320) hr hr1 hn hs0 hd
    (by positivity : 0 ≤ 20 * ε + ε₀ + ℓ * s + ν) hwin0 hgeom (by norm_num) hwin
  have hlarge : (1 : ℝ) ≤ (320 : ℝ) ^ (2 * s) := Real.one_le_rpow (by norm_num) (by linarith)
  have hBpos := palBase_pos (n := n) hr
  have hterm : 0 ≤ winConst r s ε (r ^ (-ε)) (r ^ ℓ) r
      (r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ)) KY (S.image cls).card *
      r ^ (-4 * d) * (palBase r n * 320) ^ (2 * s) := by positivity
  refine (max_le ?_ ?_).trans hcoeff
  · exact hlarge.trans (le_add_of_nonneg_right hterm)
  · rw [show (320 : ℝ) * palBase r n = palBase r n * 320 by ring]
    simpa only [neg_mul] using le_add_of_nonneg_left (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 320) (2 * s))

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.winZ, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseAContradiction.lean:34-36, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The count constant of `window_lines_card_le_avg`. -/
def winZ (r s ε c₂ CY : ℝ) (KY : ℕ) (L ρ : ℝ) : ℝ :=
  (r ^ (-ε)) ^ 2 * (quadConst r s ε (r ^ (-ε)) c₂ * L) * (nearTubeConst * pinConst ρ CY KY)

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High

end WZAdaptation
