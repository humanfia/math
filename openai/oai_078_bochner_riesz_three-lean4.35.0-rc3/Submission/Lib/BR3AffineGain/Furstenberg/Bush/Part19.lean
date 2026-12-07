-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Bush/Part19.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part18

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
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.coarse_pin_tube_incidence_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/TubeWeights.lean:78-145, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open scoped BigOperators Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The number of coarse classes at a pin in a larger tube is controlled
by the ratio of angular counts in one fixed reference bush. -/
theorem coarse_pin_tube_incidence_le {R Δ K : ℝ}
    (hR : 0 < R) (hRsmall : R ≤ 1 / 8) (hRΔ : R ≤ Δ) (hK : 0 < K)
    {D J : Finset (E2 × E2)} {cls tb : E2 × E2 → E2 × E2}
    (hJ : ∀ j ∈ J, ‖j.1‖ ≤ 4 ∧ ‖j.2‖ = 1)
    (hsep : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → StripSep R j j')
    (hcls : ∀ q ∈ D, cls q ∈ J) (hunit : ∀ q ∈ D, ‖q.2‖ = 1)
    (hgeo : ∀ q ∈ D, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 32 * R ∧
      (dist q.2 (cls q).2 < 2 * R ∨ dist q.2 (-(cls q).2) < 2 * R))
    (htb : ∀ j ∈ J, dist j.2 (tb j).2 < Δ ∨ dist j.2 (-(tb j).2) < Δ)
    (hbal : Balanced D (fun q => (q.1, cls q)) K)
    (harc : Balanced D (fun q => (q.1, arcOf Δ q.2)) K)
    (p₀ : E2) (hp₀ : ‖p₀‖ ≤ 4) (hne : (bushOf D p₀).Nonempty)
    (p : E2) (t : E2 × E2) :
    (((J.filter fun j => tb j = t).filter fun j => p ∈ pinsOf D cls j).card : ℝ) ≤
      8586240 * K ^ 2 * ((bushOf D p₀).image (arcOf R)).card /
        ((bushOf D p₀).image (arcOf Δ)).card := by
  have hΔ : 0 < Δ := hR.trans_le hRΔ
  let n : ℝ := (bushOf D p₀).card
  let A : ℝ := ((bushOf D p₀).image (arcOf R)).card
  let AΔ : ℝ := ((bushOf D p₀).image (arcOf Δ)).card
  let m := n / (67080 * K * A)
  have hn : 0 < n := Nat.cast_pos.mpr hne.card_pos
  have hA : 0 < A := Nat.cast_pos.mpr (hne.image _).card_pos
  have hAΔ : 0 < AΔ := Nat.cast_pos.mpr (hne.image _).card_pos
  have hm : 0 < m := by dsimp [m]; positivity
  let Q := (bushOf D p).filter fun e => cls (p, e) ∈ J.filter (fun j => tb j = t)
  have hmass := pin_class_mass_bound D (J.filter fun j => tb j = t) cls p
    (m := m) (fun j hj hpj => coarse_pin_class_min hR hRsmall hK hJ hsep hcls hunit hgeo
      hbal p₀ hp₀ hne hpj)
  let Q₁ := (bushOf D p).filter fun e => dist e t.2 ≤ 3 * Δ
  let Q₂ := (bushOf D p).filter fun e => dist e (-t.2) ≤ 3 * Δ
  have hsub : Q ⊆ Q₁ ∪ Q₂ := by
    intro e he
    obtain ⟨heD, heJ⟩ := Finset.mem_filter.mp he
    obtain ⟨heJ, het⟩ := Finset.mem_filter.mp heJ
    have hangle := unoriented_dist_trans
      ((hgeo (p, e) (mem_bushOf.mp heD)).2.imp le_of_lt le_of_lt)
      ((htb _ heJ).imp le_of_lt le_of_lt)
    rw [het] at hangle
    rcases hangle with ha | ha
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heD, ha.trans (by linarith)⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heD, ha.trans (by linarith)⟩)
  have hcap (u : E2) :
      (((bushOf D p).filter fun e => dist e u ≤ 3 * Δ).card : ℝ) * AΔ ≤ 64 * K * n := by
    have hh := bush_ball_global D hΔ (by positivity : 0 < 3 * Δ) hK.le harc p₀ p u
    have heq : (2 * (3 * Δ) / Δ + 2) ^ 2 = 64 := by field_simp; ring
    rw [heq] at hh
    nlinarith only [hh]
  have hQ : (Q.card : ℝ) * AΔ ≤ 128 * K * n := by
    have hcard : (Q.card : ℝ) ≤ Q₁.card + Q₂.card :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
        (by exact_mod_cast Finset.card_union_le Q₁ Q₂)
    have hh := mul_le_mul_of_nonneg_right hcard hAΔ.le
    have hh₁ := hcap t.2
    have hh₂ := hcap (-t.2)
    nlinarith only [hh, hh₁, hh₂]
  have hout : (((J.filter fun j => tb j = t).filter fun j => p ∈ pinsOf D cls j).card : ℝ) ≤
      128 * K * n / (m * AΔ) := by
    rw [le_div_iff₀ (mul_pos hm hAΔ)]
    have hh := mul_le_mul_of_nonneg_right hmass hAΔ.le
    nlinarith only [hh, hQ]
  have heq : 128 * K * n / (m * AΔ) = 8586240 * K ^ 2 * A / AΔ := by
    dsimp [m]
    field_simp
    <;> ring
  exact hout.trans_eq heq

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.palScale_antitone, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/PaletteArithmetic.lean:47-51, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
section Palette
variable {r : ℝ} {n : ℕ}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem palScale_antitone (hr : 0 < r) (hr1 : r < 1) (hn : 0 < n)
    {i j : ℕ} (hij : i ≤ j) : palScale r n j ≤ palScale r n i := by
  apply Real.rpow_le_rpow_of_exponent_le (palBase_gt_one hr hr1 hn).le
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  linarith

end Palette
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.pin_tube_incidence_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/EnergyWeights.lean:82-111, lib da2150fe199f.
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

/-- The actual incidence degree inside a larger tube is the ratio of
measured angular counts, up to the explicit balance loss. -/
theorem HighConfig.pin_tube_incidence_le
    (H : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb)
    (hr1 : r < 1) (hn : 0 < n) {h a : ℕ} (hha : h ≤ a) (han : a ≤ n)
    (hRsmall : palScale r n a ≤ 1 / 8)
    {p₀ : E2} (hp₀ : p₀ ∈ S.image Prod.fst) (p : E2) (t : E2 × E2) :
    ((((S.image (fun q => tb a (cls q))).filter (fun j => tb h j = t)).filter
      (fun j => p ∈ pinsOf S (fun q => tb a (cls q)) j)).card : ℝ) ≤
      8586240 * r ^ (-2 * ε) * cellCount (bushOf S p₀) (palScale r n a) /
        cellCount (bushOf S p₀) (palScale r n h) := by
  have hr := H.fail.r_pos
  have hhn := hha.trans han
  have hh := Columns.coarse_pin_tube_incidence_le (palScale_pos hr a) hRsmall
    (palScale_antitone hr hr1 hn hha) (Real.rpow_pos_of_pos hr (-ε))
    (fun j hj => H.coarse_classes_norm han hj)
    (fun _ hj _ hj' hne => H.coarse_classes_sep han hj hj' hne)
    (fun q hq => Finset.mem_image_of_mem _ hq)
    (fun q hq => (H.failS.D_mem q hq).2)
    (fun q hq => H.coarse_class_geo hr1 hn han hq)
    (fun j hj => (H.tube_geo h hhn j (H.tubes_sub a (H.coarse_classes_subset han hj))).2)
    (H.bal_pin_tube a han) (H.bal_pin_arc h hhn)
    p₀ (H.failS.P_norm p₀ hp₀) (H.bush_nonempty hp₀) p t
  have heq : (r ^ (-ε)) ^ (2 : ℕ) = r ^ (-2 * ε) := by
    rw [← Real.rpow_mul_natCast hr.le]
    congr 1
    norm_num
    ring
  rw [heq] at hh
  convert hh <;> rfl

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.cell_tube_incidence_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/EnergyWeights.lean:113-143, lib da2150fe199f.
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

/-- The cell weight in the cubic incidence energy, now with every input
supplied by the concrete regularized configuration. -/
theorem HighConfig.cell_tube_incidence_le
    (H : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb)
    (hr1 : r < 1) (hn : 0 < n) {h a : ℕ} (hha : h ≤ a) (han : a ≤ n)
    (hRsmall : palScale r n a ≤ 1 / 8)
    {p₀ : E2} (hp₀ : p₀ ∈ S.image Prod.fst) (c : ℤ × ℤ) (t : E2 × E2) :
    (∑ j ∈ (S.image (fun q => tb a (cls q))).filter (fun j => tb h j = t),
        ((Columns.cellPins S (fun q => tb a (cls q)) (S.image Prod.fst)
          (cellOf (palScale r n h)) j c).card : ℝ)) ≤
      8586240 * r ^ (-4 * ε) * (S.image Prod.fst).card *
        cellCount (bushOf S p₀) (palScale r n a) /
        (cellCount (S.image Prod.fst) (palScale r n h) *
          cellCount (bushOf S p₀) (palScale r n h)) := by
  have hr := H.fail.r_pos
  have hh := Columns.cell_incidence_mass_le S
    ((S.image (fun q => tb a (cls q))).filter (fun j => tb h j = t))
    (fun q => tb a (cls q)) (S.image Prod.fst) (cellOf (palScale r n h)) c
    (by positivity : 0 ≤ 8586240 * r ^ (-2 * ε) *
      cellCount (bushOf S p₀) (palScale r n a) / cellCount (bushOf S p₀) (palScale r n h))
    (Columns.balanced_cell_fiber_le (S.image Prod.fst) (cellOf (palScale r n h))
      (Real.rpow_nonneg hr.le _) H.failS.P_ne (H.pin_cell_balanced (hha.trans han)) c)
    (fun p _ => H.pin_tube_incidence_le hr1 hn hha han hRsmall hp₀ p t)
  have heq : r ^ (-2 * ε) * r ^ (-2 * ε) = r ^ (-4 * ε) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  convert hh using 1
  dsimp only [cellCount]
  rw [← heq]
  ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.far_half, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/EnergyClassCount.lean:15-33, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Full line Frostman gives a far half at any power scale whose exponent
beats its constant. No new subset or regularization is performed. -/
theorem HighConfig.far_half
    (H : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb)
    (hr1 : r ≤ 1) {ℓ : ℝ} (hℓ1 : ℓ ≤ 1)
    (hsmall : r ^ (-κ + ℓ * (1 - s)) ≤ 1 / 2) :
    ∀ q ∈ S, 2 * ((((S.filter (fun q' => cls q' = cls q)).filter
      (fun q' => dist q'.1 q.1 < r ^ ℓ)).card : ℝ)) ≤
        (S.filter (fun q' => cls q' = cls q)).card := by
  have hr := H.fail.r_pos
  have hrc : r ≤ r ^ ℓ := by
    calc r = r ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hr hr1 hℓ1
  intro q hq
  have hh := H.line_frostman q hq (r ^ ℓ) hrc
  rw [← Real.rpow_mul hr.le, ← Real.rpow_add hr] at hh
  have hh' := mul_le_mul_of_nonneg_right hsmall
    (show (0 : ℝ) ≤ (S.filter (fun q' => cls q' = cls q)).card by positivity)
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.tubeConst, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/SharedAssembly.lean:257-259, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit 5a2c82ba2c9f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Regularity
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The per-tube constant of `tube_quadratic_of_fail`. -/
noncomputable def tubeConst (r s η c K : ℝ) : ℝ :=
  2 * ((⌈4 * r ^ (-η)⌉₊ : ℕ) : ℝ) ^ 2 * K ^ 3 * (2 * r ^ (-η) * ((52 : ℝ) ^ s * c ^ (-s)))

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.tubeConst_le_power, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CoarseCount.lean:65-89, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Explicit power loss in the fine quadratic constant. -/
theorem tubeConst_le_power {r s η k ℓ : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hs1 : s ≤ 1) (hη : 0 ≤ η) :
    tubeConst r s η (r ^ ℓ) (r ^ (-k)) ≤
      5200 * r ^ (-3 * η - 3 * k - ℓ * s) := by
  have hA : 1 ≤ r ^ (-η) := by
    calc 1 = r ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hr hr1 (neg_nonpos.mpr hη)
  have hceil : ((⌈4 * r ^ (-η)⌉₊ : ℕ) : ℝ) ≤ 5 * r ^ (-η) := by
    have hh := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 4 * r ^ (-η))
    linarith
  have h52 : (52 : ℝ) ^ s ≤ 52 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 52) hs1
  unfold tubeConst
  calc
    _ ≤ 2 * (5 * r ^ (-η)) ^ 2 * (r ^ (-k)) ^ 3 *
        (2 * r ^ (-η) * (52 * (r ^ ℓ) ^ (-s))) := by gcongr
    _ = 5200 * r ^ (-3 * η - 3 * k - ℓ * s) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hr.le, ← Real.rpow_mul_natCast hr.le,
        ← Real.rpow_mul hr.le]
      ring_nf
      rw [← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_add hr]
      congr 1
      ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.coarse_count_coefficient_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CoarseCount.lean:91-108, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The complete coefficient in the coarse tube count, as one power loss. -/
theorem coarse_count_coefficient_le {r s η η' ε₀ k ℓ : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hs1 : s ≤ 1) (hη : 0 ≤ η) :
    (r ^ (-k)) ^ (4 : ℕ) * tubeConst r s η (r ^ ℓ) (r ^ (-k)) *
        r ^ (-ε₀ - 2 * η') ≤
      5200 * r ^ (-3 * η - 7 * k - ℓ * s - ε₀ - 2 * η') := by
  have hh := tubeConst_le_power (k := k) (ℓ := ℓ) hr hr1 hs1 hη
  calc
    _ ≤ (r ^ (-k)) ^ (4 : ℕ) * (5200 * r ^ (-3 * η - 3 * k - ℓ * s)) *
        r ^ (-ε₀ - 2 * η') := by gcongr
    _ = _ := by
      rw [← Real.rpow_mul_natCast hr.le]
      calc _ = 5200 * (r ^ ((-k) * (4 : ℕ)) * r ^ (-3 * η - 3 * k - ℓ * s) *
          r ^ (-ε₀ - 2 * η')) := by ring
        _ = _ := by
          rw [← Real.rpow_add hr, ← Real.rpow_add hr]
          congr 2
          ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.coarse_count_arith, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CoarseCount.lean:9-21, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The quadratic lower count inside each coarse tube gives a quadratic
upper count for the total coarse tubes, in terms of the tubes at one pin. -/
theorem coarse_count_arith {T K m C J R A : ℝ}
    (hT : 0 ≤ T) (hK : 0 < K) (hR : 0 ≤ R)
    (hcount : T * (m / K) ^ 2 ≤ C * J) (hbush : R ≤ A * (K * m)) :
    T * R ^ 2 ≤ K ^ 4 * C * J * A ^ 2 := by
  have hsquare := pow_le_pow_left₀ hR hbush 2
  calc
    _ ≤ T * (A * (K * m)) ^ 2 := mul_le_mul_of_nonneg_left hsquare hT
    _ = (K ^ 4 * A ^ 2) * (T * (m / K) ^ 2) := by field_simp
    _ ≤ (K ^ 4 * A ^ 2) * (C * J) :=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = _ := by ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.pinTubes, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/SharedAssembly.lean:211-214, lib da2150fe199f.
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

/-- The coarse tubes met by the pin `p`. -/
noncomputable def pinTubes (S : Finset (E2 × E2)) (cls tb : E2 × E2 → E2 × E2) (p : E2) :
    Finset (E2 × E2) :=
  (S.filter (fun q => q.1 = p)).image (fun q => tb (cls q))

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.mem_leafFiber', obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/AtScale.lean:121-126, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit 197726a72f30.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Membership in a fiber of a partition map. -/
theorem mem_leafFiber' {α β : Type*} [DecidableEq α] {S : Finset α} {f : α → β} {x a : α} :
    a ∈ leafFiber S f x ↔ a ∈ S ∧ f a = f x := by
  classical
  unfold leafFiber
  exact Finset.mem_filter

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.tubeConst_nonneg, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/SharedAssembly.lean:266-268, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit 5a2c82ba2c9f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Regularity
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem tubeConst_nonneg {r s η c K : ℝ} (hr : 0 < r) (hc : 0 < c) (hK : 0 ≤ K) :
    0 ≤ tubeConst r s η c K := by
  unfold tubeConst; positivity

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.tube_count, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/SharedArcs.lean:52-82, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit 5a2c82ba2c9f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A3: the occupied tubes number at most `C #lines / m ^ 2`. -/
theorem tube_count {S : Finset (E2 × E2)} {cls tb : E2 × E2 → E2 × E2} {C m : ℝ}
    (hC : 0 ≤ C)
    (hquad : ∀ q₀ ∈ S, m ^ 2 ≤
      C * ((S.filter (fun q => tb (cls q) = tb (cls q₀))).image cls).card) :
    ((S.image (fun q => tb (cls q))).card : ℝ) * m ^ 2 ≤ C * (S.image cls).card := by
  classical
  set T := S.image (fun q => tb (cls q)) with hT
  have hpart : ((S.image cls).card : ℝ) =
      ∑ j ∈ T, (((S.image cls).filter (fun ℓ => tb ℓ = j)).card : ℝ) := by
    have := Finset.card_eq_sum_card_fiberwise (f := tb) (s := S.image cls) (t := T)
      (fun ℓ hℓ => by
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hℓ
        exact Finset.mem_image.mpr ⟨q, hq, rfl⟩)
    exact_mod_cast this
  have hfib : ∀ q₀ ∈ S, ((S.filter (fun q => tb (cls q) = tb (cls q₀))).image cls) =
      (S.image cls).filter (fun ℓ => tb ℓ = tb (cls q₀)) := by
    intro q₀ _
    ext ℓ
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨q, ⟨hq, hqj⟩, rfl⟩; exact ⟨⟨q, hq, rfl⟩, hqj⟩
    · rintro ⟨⟨q, hq, rfl⟩, hqj⟩; exact ⟨q, ⟨hq, hqj⟩, rfl⟩
  calc (T.card : ℝ) * m ^ 2 = ∑ _j ∈ T, m ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ T, C * (((S.image cls).filter (fun ℓ => tb ℓ = j)).card : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hj
        have h := hquad q₀ hq₀
        rwa [hfib q₀ hq₀] at h
    _ = C * (S.image cls).card := by rw [← Finset.mul_sum, ← hpart]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.fcls_card_strip, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Classes.lean:171-211, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit dfe14ebd23a4.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem fcls_card_strip {r s ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : FailData r s ε₀ η P D) {p p' : E2} (hp : p ∈ P) (hp' : p' ∈ P) (hne : p' ≠ p) :
    (((bushOf D p).filter (fun e => |inner ℝ (p' - p) e| < 26 * r)).card : ℝ) ≤
      2 * r ^ (-η) * ((52 : ℝ) ^ s * (dist p' p) ^ (-s)) := by
  have hr := h.r_pos
  have hv0 : p' - p ≠ 0 := sub_ne_zero.mpr hne
  have hvpos : 0 < ‖p' - p‖ := norm_pos_iff.mpr hv0
  have hv8 : ‖p' - p‖ ≤ 8 := norm_le_eight_of_norm_le_four (h.P_norm _ hp') (h.P_norm _ hp)
  obtain ⟨e₀, he₀, hball⟩ := SP.unit_circle_strip_two_balls hv0 (s := 26 * r)
  set ρ := 2 * (26 * r) / ‖p' - p‖ with hρ
  have hρr : r ≤ ρ := by
    rw [hρ, le_div_iff₀ hvpos]
    nlinarith
  have hsub : (bushOf D p).filter (fun e => |inner ℝ (p' - p) e| < 26 * r) ⊆
      (bushOf D p).filter (fun e => dist e e₀ ≤ ρ) ∪
        (bushOf D p).filter (fun e => dist e (-e₀) ≤ ρ) := by
    intro e he
    rw [Finset.mem_filter] at he
    have he1 : ‖e‖ = 1 := (h.D_mem _ (mem_bushOf.mp he.1)).2
    have hin : |inner ℝ e (p' - p)| ≤ 26 * r := by rw [real_inner_comm]; exact he.2.le
    rcases hball e he1 hin with h1 | h1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he.1, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he.1, h1⟩)
  have hne₀ : ‖-e₀‖ = 1 := by rw [norm_neg, he₀]
  have h1 := h.D_kt p hp e₀ he₀ ρ hρr
  have h2 := h.D_kt p hp (-e₀) hne₀ ρ hρr
  have hρ' : (ρ / r) ^ s = (52 : ℝ) ^ s * (dist p' p) ^ (-s) := by
    have h52 : ρ / r = 52 / ‖p' - p‖ := by
      rw [hρ]; field_simp; ring
    rw [h52, Real.div_rpow (by norm_num) hvpos.le, dist_eq_norm, Real.rpow_neg hvpos.le,
      div_eq_mul_inv]
  calc (((bushOf D p).filter (fun e => |inner ℝ (p' - p) e| < 26 * r)).card : ℝ)
      ≤ (((bushOf D p).filter (fun e => dist e e₀ ≤ ρ) ∪
          (bushOf D p).filter (fun e => dist e (-e₀) ≤ ρ)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ (((bushOf D p).filter (fun e => dist e e₀ ≤ ρ)).card : ℝ) +
          (((bushOf D p).filter (fun e => dist e (-e₀) ≤ ρ)).card : ℝ) := by
        exact_mod_cast Finset.card_union_le _ _
    _ ≤ r ^ (-η) * (ρ / r) ^ s + r ^ (-η) * (ρ / r) ^ s := add_le_add h1 h2
    _ = 2 * r ^ (-η) * ((52 : ℝ) ^ s * (dist p' p) ^ (-s)) := by
        rw [hρ']; ring

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.far_pin_multiplicity, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TubeLines.lean:241-292, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit 5a2c82ba2c9f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A pin `x` at distance `d` from `p` lies on at most `2 r ^ (-η) 52 ^ s d ^ (-s)` of the
lines (classes) of a set `A` of labels of `p`: the labels of `p` in those classes have
normals `e` with `|⟪x - p, e⟫| < 26 r` (`cls_pair_geom`), and these are few by Katz--Tao
(`fcls_card_strip`). -/
theorem far_pin_multiplicity {r s ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : FailData r s ε₀ η P D) {cls : E2 × E2 → E2 × E2}
    (hgeo : ∀ q ∈ D, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
      (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r))
    {A : Finset (E2 × E2)} (hA : A ⊆ D) {p : E2} (hp : p ∈ P) (hAp : ∀ q ∈ A, q.1 = p)
    {x : E2} (hx : x ∈ P) (hxp : x ≠ p) :
    (((A.image cls).filter (fun ℓ => ∃ q' ∈ D, q'.1 = x ∧ cls q' = ℓ)).card : ℝ) ≤
      2 * r ^ (-η) * ((52 : ℝ) ^ s * (dist x p) ^ (-s)) := by
  classical
  set A' := A.filter (fun q => ∃ q' ∈ D, q'.1 = x ∧ cls q' = cls q) with hA'
  have himg : (A.image cls).filter (fun ℓ => ∃ q' ∈ D, q'.1 = x ∧ cls q' = ℓ) = A'.image cls := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_image, hA']
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hex⟩; exact ⟨q, ⟨hq, hex⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hex⟩, rfl⟩; exact ⟨⟨q, hq, rfl⟩, hex⟩
  rw [himg]
  have h1 : (A'.image cls).card ≤ A'.card := Finset.card_image_le
  have h2 : A'.card = (A'.image Prod.snd).card := by
    rw [Finset.card_image_of_injOn]
    intro a ha b hb hab
    have ha' := hAp a (Finset.mem_filter.mp ha).1
    have hb' := hAp b (Finset.mem_filter.mp hb).1
    exact Prod.ext (ha'.trans hb'.symm) hab
  have h3 : A'.image Prod.snd ⊆
      (bushOf D p).filter (fun e => |inner ℝ (x - p) e| < 26 * r) := by
    intro e he
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hqA, q', hq'D, hq'x, hq'c⟩ := Finset.mem_filter.mp hq
    have hqD := hA hqA
    have hqp := hAp q hqA
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [mem_bushOf]
      rw [show (p, q.2) = q from Prod.ext hqp.symm rfl]
      exact hqD
    · obtain ⟨g1, g2⟩ := hgeo q hqD
      obtain ⟨g3, g4⟩ := hgeo q' hq'D
      rw [hq'c] at g3 g4
      have := (cls_pair_geom (h.P_norm _ (h.D_mem q hqD).1) (h.P_norm _ (h.D_mem q' hq'D).1)
        g1 g2 g3 g4).1
      rw [hq'x, hqp] at this
      exact this
  have h4 := fcls_card_strip h hp hx hxp
  have h5 : ((A'.image cls).card : ℝ) ≤
      (((bushOf D p).filter (fun e => |inner ℝ (x - p) e| < 26 * r)).card : ℝ) := by
    have := h1.trans (h2.le.trans (Finset.card_le_card h3))
    exact_mod_cast this
  exact h5.trans h4

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.fcls_two_rpow_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Classes.lean:133-134, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit dfe14ebd23a4.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem fcls_two_rpow_le {s : ℝ} (_hs0 : 0 ≤ s) (hs1 : s ≤ 1) : (2 : ℝ) ^ s ≤ 2 := by
  simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hs1

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.fcls_card_B, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Classes.lean:136-156, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit dfe14ebd23a4.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem fcls_card_B {r s ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : FailData r s ε₀ η P D) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {p' e : E2} (hp' : p' ∈ P)
    (he : ‖e‖ = 1) :
    (((bushOf D p').filter (fun e' => dist e' e ≤ 2 * r ∨ dist e' (-e) ≤ 2 * r)).card : ℝ) ≤
      4 * r ^ (-η) := by
  have hr := h.r_pos
  have hne : ‖-e‖ = 1 := by rw [norm_neg, he]
  have h1 := h.D_kt p' hp' e he (2 * r) (by linarith)
  have h2 := h.D_kt p' hp' (-e) hne (2 * r) (by linarith)
  have h2r : 2 * r / r = 2 := by field_simp
  rw [h2r] at h1 h2
  have ha1 := fcls_two_rpow_le hs0 hs1
  have hX : 0 ≤ r ^ (-η) := Real.rpow_nonneg hr.le _
  rw [Finset.filter_or]
  calc (((bushOf D p').filter (fun e' => dist e' e ≤ 2 * r) ∪
        (bushOf D p').filter (fun e' => dist e' (-e) ≤ 2 * r)).card : ℝ)
      ≤ (((bushOf D p').filter (fun e' => dist e' e ≤ 2 * r)).card : ℝ) +
        (((bushOf D p').filter (fun e' => dist e' (-e) ≤ 2 * r)).card : ℝ) := by
        exact_mod_cast Finset.card_union_le _ _
    _ ≤ r ^ (-η) * (2 : ℝ) ^ s + r ^ (-η) * (2 : ℝ) ^ s := add_le_add h1 h2
    _ ≤ 4 * r ^ (-η) := by nlinarith

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.pin_class_labels, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TubeLines.lean:300-342, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit 5a2c82ba2c9f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A pin carries at most `4 r ^ (-η)` labels of one class: their normals are within `2 r` of
`± ℓ.2` (class geometry) and the bush is Katz--Tao at radius `2 r` (`fcls_card_B`). -/
theorem pin_class_labels {r s ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : FailData r s ε₀ η P D) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {cls : E2 × E2 → E2 × E2}
    (hcls1 : ∀ q ∈ D, ‖(cls q).2‖ = 1)
    (hgeo : ∀ q ∈ D, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
      (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r))
    {S : Finset (E2 × E2)} (hSD : S ⊆ D) (x : E2) (ℓ : E2 × E2) :
    ((S.filter (fun q => q.1 = x ∧ cls q = ℓ)).card : ℝ) ≤ 4 * r ^ (-η) := by
  classical
  by_cases hne : (S.filter (fun q => q.1 = x ∧ cls q = ℓ)).Nonempty
  · obtain ⟨q₁, hq₁⟩ := hne
    obtain ⟨hq₁S, hq₁x, hq₁c⟩ := Finset.mem_filter.mp hq₁
    have hq₁D := hSD hq₁S
    have hxP : x ∈ P := hq₁x ▸ (h.D_mem q₁ hq₁D).1
    have hℓ1 : ‖ℓ.2‖ = 1 := hq₁c ▸ hcls1 q₁ hq₁D
    have hr := h.r_pos
    have hsub : (S.filter (fun q => q.1 = x ∧ cls q = ℓ)).image Prod.snd ⊆
        (bushOf D x).filter (fun e' => dist e' ℓ.2 ≤ 2 * r ∨ dist e' (-ℓ.2) ≤ 2 * r) := by
      intro e he
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hqS, hqx, hqc⟩ := Finset.mem_filter.mp hq
      have hqD := hSD hqS
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [mem_bushOf, ← hqx]; exact hqD
      · have hg := (hgeo q hqD).2
        rw [hqc] at hg
        rcases hg with h1 | h1
        · left; linarith
        · right; linarith
    have hinj : ((S.filter (fun q => q.1 = x ∧ cls q = ℓ)).image Prod.snd).card =
        (S.filter (fun q => q.1 = x ∧ cls q = ℓ)).card := by
      apply Finset.card_image_of_injOn
      intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2.1
      have hb' := (Finset.mem_filter.mp hb).2.1
      exact Prod.ext (ha'.trans hb'.symm) hab
    have h1 := Finset.card_le_card hsub
    rw [hinj] at h1
    exact (by exact_mod_cast h1 : ((S.filter (fun q => q.1 = x ∧ cls q = ℓ)).card : ℝ) ≤ _).trans
      (fcls_card_B h hs0 hs1 hxP hℓ1)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg h.r_pos.le _)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.tube_lines_quadratic, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TubeLines.lean:26-233, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit 5a2c82ba2c9f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem tube_lines_quadratic {S : Finset (E2 × E2)} {cls tb : E2 × E2 → E2 × E2}
    {K c μ : ℝ} (hK : 0 < K) (hμ : 0 ≤ μ) (npc : ℕ) {q₀ : E2 × E2} (hq₀ : q₀ ∈ S)
    (hbal : ∀ q ∈ S,
      ((S.filter (fun q' => q'.1 = q₀.1 ∧ tb (cls q') = tb (cls q₀))).card : ℝ) ≤
        K * (S.filter (fun q' => q'.1 = q.1 ∧ tb (cls q') = tb (cls q))).card)
    (hcls : ∀ q ∈ S, ∀ q' ∈ S, ((S.filter (fun q'' => cls q'' = cls q)).card : ℝ) ≤
        K * (S.filter (fun q'' => cls q'' = cls q')).card)
    (hpc : ∀ (x : E2) (ℓ : E2 × E2), (S.filter (fun q => q.1 = x ∧ cls q = ℓ)).card ≤ npc)
    (hfar : ∀ q ∈ S, 2 * ((((S.filter (fun q' => cls q' = cls q)).filter
        (fun q' => dist q'.1 q.1 < c)).card : ℝ)) ≤ (S.filter (fun q' => cls q' = cls q)).card)
    (hmult : ∀ x : E2, c ≤ dist x q₀.1 →
      ((((S.filter (fun q => q.1 = q₀.1 ∧ tb (cls q) = tb (cls q₀))).image cls).filter
        (fun ℓ => ∃ q' ∈ S, q'.1 = x ∧ cls q' = ℓ)).card : ℝ) ≤ μ) :
    ((S.filter (fun q => q.1 = q₀.1 ∧ tb (cls q) = tb (cls q₀))).card : ℝ) ^ 2 ≤
      2 * (npc : ℝ) ^ 2 * K ^ 3 * μ *
        ((S.filter (fun q => tb (cls q) = tb (cls q₀))).image cls).card := by
  classical
  set p := q₀.1 with hp
  set j := tb (cls q₀) with hj
  set A := S.filter (fun q => q.1 = p ∧ tb (cls q) = j) with hA
  set Λp := A.image cls with hΛp
  set Λj := (S.filter (fun q => tb (cls q) = j)).image cls with hΛj
  set F : E2 × E2 → Finset (E2 × E2) := fun ℓ => S.filter (fun q'' => cls q'' = ℓ) with hF
  set k : ℝ := ((F (cls q₀)).card : ℝ) with hk
  have hkpos : 0 < k := by
    have hmem : q₀ ∈ F (cls q₀) := Finset.mem_filter.mpr ⟨hq₀, rfl⟩
    have hpos : 0 < (F (cls q₀)).card := Finset.card_pos.mpr ⟨q₀, hmem⟩
    rw [hk]
    exact_mod_cast hpos
  have hFle : ∀ q ∈ S, ((F (cls q)).card : ℝ) ≤ K * k := fun q hq => hcls q hq q₀ hq₀
  have hFge : ∀ q ∈ S, k ≤ K * (F (cls q)).card := fun q hq => hcls q₀ hq₀ q hq
  -- Step 1: m ≤ npc #Λp
  have hstep1 : (A.card : ℝ) ≤ npc * Λp.card := by
    have h := Finset.card_le_mul_card_image A npc (fun ℓ _ => by
      refine (Finset.card_le_card ?_).trans (hpc p ℓ)
      intro q hq
      simp only [Finset.mem_filter, hA] at hq ⊢
      exact ⟨hq.1.1, hq.1.2.1, hq.2⟩)
    exact_mod_cast h
  -- Step 2: the far labels of the lines of p
  set FarAll := S.filter (fun q' => cls q' ∈ Λp ∧ c ≤ dist q'.1 p) with hFarAll
  have hstep2 : (Λp.card : ℝ) * (k / (2 * K)) ≤ FarAll.card := by
    have hsum : (FarAll.card : ℝ) = ∑ ℓ ∈ Λp, ((FarAll.filter (fun q' => cls q' = ℓ)).card : ℝ) := by
      have := Finset.card_eq_sum_card_fiberwise (f := cls) (s := FarAll) (t := Λp)
        (fun q hq => (Finset.mem_filter.mp hq).2.1)
      exact_mod_cast this
    rw [hsum]
    calc (Λp.card : ℝ) * (k / (2 * K)) = ∑ _ℓ ∈ Λp, k / (2 * K) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro ℓ hℓ
        obtain ⟨q, hqA, rfl⟩ := Finset.mem_image.mp hℓ
        have hqS : q ∈ S := (Finset.mem_filter.mp hqA).1
        have hqp : q.1 = p := (Finset.mem_filter.mp hqA).2.1
        have hf := hfar q hqS
        -- the far part of the line
        have hsplit : ((F (cls q)).card : ℝ) ≤
            (((F (cls q)).filter (fun q' => dist q'.1 q.1 < c)).card : ℝ) +
              ((FarAll.filter (fun q' => cls q' = cls q)).card : ℝ) := by
          have hsub : F (cls q) ⊆ (F (cls q)).filter (fun q' => dist q'.1 q.1 < c) ∪
              FarAll.filter (fun q' => cls q' = cls q) := by
            intro q' hq'
            have hq'S : q' ∈ S := (Finset.mem_filter.mp hq').1
            have hq'c : cls q' = cls q := (Finset.mem_filter.mp hq').2
            by_cases hd : dist q'.1 q.1 < c
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq', hd⟩)
            · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, hq'c⟩)
              refine Finset.mem_filter.mpr ⟨hq'S, ?_, ?_⟩
              · rw [hq'c]; exact Finset.mem_image.mpr ⟨q, hqA, rfl⟩
              · rw [← hqp]; exact not_lt.mp hd
          have hc1 := Finset.card_le_card hsub
          have hc2 := Finset.card_union_le ((F (cls q)).filter (fun q' => dist q'.1 q.1 < c))
            (FarAll.filter (fun q' => cls q' = cls q))
          have hc3 := hc1.trans hc2
          exact_mod_cast hc3
        have hge := hFge q hqS
        have hKk : k / (2 * K) ≤ ((F (cls q)).card : ℝ) / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        have : ((F (cls q)).card : ℝ) / 2 ≤ ((FarAll.filter (fun q' => cls q' = cls q)).card : ℝ) := by
          change 2 * ((((S.filter (fun q' => cls q' = cls q)).filter
            (fun q' => dist q'.1 q.1 < c)).card : ℝ)) ≤ ((F (cls q)).card : ℝ) at hf
          linarith
        linarith
  -- Step 3: far pins
  set X := FarAll.image Prod.fst with hX
  have hstep3 : (FarAll.card : ℝ) ≤ npc * μ * X.card := by
    have hsum : (FarAll.card : ℝ) = ∑ x ∈ X, ((FarAll.filter (fun q' => q'.1 = x)).card : ℝ) := by
      have := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := FarAll) (t := X)
        (fun q hq => Finset.mem_image.mpr ⟨q, hq, rfl⟩)
      exact_mod_cast this
    rw [hsum]
    calc ∑ x ∈ X, ((FarAll.filter (fun q' => q'.1 = x)).card : ℝ) ≤ ∑ _x ∈ X, npc * μ := by
          apply Finset.sum_le_sum
          intro x hx
          obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp hx
          have hdist : c ≤ dist q₁.1 p := (Finset.mem_filter.mp hq₁).2.2
          set Λx := Λp.filter (fun ℓ => ∃ q' ∈ S, q'.1 = q₁.1 ∧ cls q' = ℓ) with hΛx
          have hfib : ((FarAll.filter (fun q' => q'.1 = q₁.1)).card : ℝ) ≤ npc * Λx.card := by
            have h := Finset.card_le_mul_card_image (FarAll.filter (fun q' => q'.1 = q₁.1)) npc
              (f := cls) (fun ℓ _ => by
                refine (Finset.card_le_card ?_).trans (hpc q₁.1 ℓ)
                intro q hq
                simp only [Finset.mem_filter] at hq ⊢
                exact ⟨(Finset.mem_filter.mp hq.1.1).1, hq.1.2, hq.2⟩)
            have hsub : (FarAll.filter (fun q' => q'.1 = q₁.1)).image cls ⊆ Λx := by
              intro ℓ hℓ
              obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hℓ
              have hq' := Finset.mem_filter.mp hq
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq'.1).2.1,
                ⟨q, (Finset.mem_filter.mp hq'.1).1, hq'.2, rfl⟩⟩
            have h2 := Finset.card_le_card hsub
            have h3 : (FarAll.filter (fun q' => q'.1 = q₁.1)).card ≤ npc * Λx.card :=
              h.trans (Nat.mul_le_mul_left npc h2)
            exact_mod_cast h3
          have hmu : (Λx.card : ℝ) ≤ μ := hmult q₁.1 hdist
          have hn0 : (0 : ℝ) ≤ npc := Nat.cast_nonneg _
          nlinarith
      _ = npc * μ * X.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- Step 4: every far pin has many labels in j
  have hstep4 : ∀ x ∈ X, (A.card : ℝ) ≤
      K * (S.filter (fun q' => q'.1 = x ∧ tb (cls q') = j)).card := by
    intro x hx
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hx
    have hq'S : q' ∈ S := (Finset.mem_filter.mp hq').1
    have hcl : cls q' ∈ Λp := (Finset.mem_filter.mp hq').2.1
    obtain ⟨q, hqA, hqc⟩ := Finset.mem_image.mp hcl
    have htb : tb (cls q') = j := by rw [← hqc]; exact (Finset.mem_filter.mp hqA).2.2
    have h := hbal q' hq'S
    rw [htb] at h
    exact h
  -- Step 5: labels of j at far pins
  set Y := S.filter (fun y => tb (cls y) = j ∧ y.1 ∈ X) with hY
  have hYlow : (X.card : ℝ) * (A.card / K) ≤ Y.card := by
    have hsum : (Y.card : ℝ) = ∑ x ∈ X, ((Y.filter (fun y => y.1 = x)).card : ℝ) := by
      have := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := Y) (t := X)
        (fun y hy => (Finset.mem_filter.mp hy).2.2)
      exact_mod_cast this
    rw [hsum]
    calc (X.card : ℝ) * (A.card / K) = ∑ _x ∈ X, (A.card : ℝ) / K := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro x hx
        have h4 := hstep4 x hx
        have heq : Y.filter (fun y => y.1 = x) = S.filter (fun q' => q'.1 = x ∧ tb (cls q') = j) := by
          ext y
          simp only [hY, Finset.mem_filter]
          constructor
          · rintro ⟨⟨hyS, hyj, _⟩, hyx⟩; exact ⟨hyS, hyx, hyj⟩
          · rintro ⟨hyS, hyx, hyj⟩; exact ⟨⟨hyS, hyj, hyx ▸ hx⟩, hyx⟩
        rw [heq, div_le_iff₀ hK]
        linarith
  have hYup : (Y.card : ℝ) ≤ Λj.card * (K * k) := by
    have hsum : (Y.card : ℝ) = ∑ ℓ ∈ Λj, ((Y.filter (fun y => cls y = ℓ)).card : ℝ) := by
      have := Finset.card_eq_sum_card_fiberwise (f := cls) (s := Y) (t := Λj)
        (fun y hy => Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2.1⟩, rfl⟩)
      exact_mod_cast this
    rw [hsum]
    calc ∑ ℓ ∈ Λj, ((Y.filter (fun y => cls y = ℓ)).card : ℝ) ≤ ∑ _ℓ ∈ Λj, K * k := by
          apply Finset.sum_le_sum
          intro ℓ hℓ
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hℓ
          have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
          have hsub : Y.filter (fun y' => cls y' = cls y) ⊆ F (cls y) := by
            intro y' hy'
            have h' := Finset.mem_filter.mp hy'
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h'.1).1, h'.2⟩
          have hc := Finset.card_le_card hsub
          have hc' : ((Y.filter (fun y' => cls y' = cls y)).card : ℝ) ≤ ((F (cls y)).card : ℝ) := by
            exact_mod_cast hc
          exact hc'.trans (hFle y hyS)
      _ = Λj.card * (K * k) := by rw [Finset.sum_const, nsmul_eq_mul]
  -- Step 6: combine
  have hm0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have hX0 : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ npc := Nat.cast_nonneg _
  -- A k / (2K) ≤ npc Λp k / (2K) ≤ npc FarAll ≤ npc^2 μ X
  have hchain : (A.card : ℝ) * k / (2 * K) ≤ (npc : ℝ) ^ 2 * μ * X.card := by
    have h1 : (A.card : ℝ) * k / (2 * K) ≤ (npc : ℝ) * ((Λp.card : ℝ) * (k / (2 * K))) := by
      rw [div_le_iff₀ (by positivity)]
      have : (npc : ℝ) * ((Λp.card : ℝ) * (k / (2 * K))) * (2 * K) = npc * Λp.card * k := by
        field_simp
      rw [this]
      nlinarith
    have h2 : (npc : ℝ) * ((Λp.card : ℝ) * (k / (2 * K))) ≤ (npc : ℝ) * FarAll.card :=
      mul_le_mul_of_nonneg_left hstep2 hn0
    have h3 : (npc : ℝ) * FarAll.card ≤ (npc : ℝ) * (npc * μ * X.card) :=
      mul_le_mul_of_nonneg_left hstep3 hn0
    calc (A.card : ℝ) * k / (2 * K) ≤ (npc : ℝ) * (npc * μ * X.card) := h1.trans (h2.trans h3)
      _ = (npc : ℝ) ^ 2 * μ * X.card := by ring
  have hfinal : (A.card : ℝ) * k / (2 * K) * (A.card / K) ≤
      (npc : ℝ) ^ 2 * μ * (Λj.card * (K * k)) := by
    calc (A.card : ℝ) * k / (2 * K) * (A.card / K) ≤ (npc : ℝ) ^ 2 * μ * X.card * (A.card / K) :=
          mul_le_mul_of_nonneg_right hchain (by positivity)
      _ = (npc : ℝ) ^ 2 * μ * ((X.card : ℝ) * (A.card / K)) := by ring
      _ ≤ (npc : ℝ) ^ 2 * μ * Y.card := mul_le_mul_of_nonneg_left hYlow (by positivity)
      _ ≤ (npc : ℝ) ^ 2 * μ * (Λj.card * (K * k)) := mul_le_mul_of_nonneg_left hYup (by positivity)
  have hrhs : (npc : ℝ) ^ 2 * μ * (Λj.card * (K * k)) * (2 * K * K) =
      (2 * (npc : ℝ) ^ 2 * K ^ 3 * μ * Λj.card) * k := by ring
  have hlhs : (A.card : ℝ) * k / (2 * K) * (A.card / K) * (2 * K * K) = (A.card : ℝ) ^ 2 * k := by
    field_simp
  have h8 : 0 < 2 * K * K := by positivity
  have hmul := mul_le_mul_of_nonneg_right hfinal h8.le
  rw [hrhs, hlhs] at hmul
  exact le_of_mul_le_mul_right hmul hkpos

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.tube_quadratic_of_fail, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/SharedAssembly.lean:24-96, lib da2150fe199f.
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

theorem tube_quadratic_of_fail {r s ε₀ η c K : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : FailData r s ε₀ η P D) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hc : 0 < c) (hK : 0 < K)
    {cls tb : E2 × E2 → E2 × E2} (hcls1 : ∀ q ∈ D, ‖(cls q).2‖ = 1)
    (hgeo : ∀ q ∈ D, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
      (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r))
    {S : Finset (E2 × E2)} (hSD : S ⊆ D)
    (hbal : Balanced S (fun q => (q.1, tb (cls q))) K) (hclsbal : Balanced S cls K)
    (hfar : ∀ q ∈ S, 2 * ((((S.filter (fun q' => cls q' = cls q)).filter
        (fun q' => dist q'.1 q.1 < c)).card : ℝ)) ≤ (S.filter (fun q' => cls q' = cls q)).card)
    {q₀ : E2 × E2} (hq₀ : q₀ ∈ S) :
    ((S.filter (fun q => q.1 = q₀.1 ∧ tb (cls q) = tb (cls q₀))).card : ℝ) ^ 2 ≤
      2 * ((⌈4 * r ^ (-η)⌉₊ : ℕ) : ℝ) ^ 2 * K ^ 3 * (2 * r ^ (-η) * ((52 : ℝ) ^ s * c ^ (-s))) *
        ((S.filter (fun q => tb (cls q) = tb (cls q₀))).image cls).card := by
  classical
  have hr := h.r_pos
  have hμ : 0 ≤ 2 * r ^ (-η) * ((52 : ℝ) ^ s * c ^ (-s)) := by positivity
  apply tube_lines_quadratic hK hμ ⌈4 * r ^ (-η)⌉₊ hq₀
  · -- labels per (pin, tube)
    intro q hq
    have hb := hbal q₀ hq₀ q hq
    have hfib : ∀ x, leafFiber S (fun q => (q.1, tb (cls q))) x =
        S.filter (fun a => a.1 = x.1 ∧ tb (cls a) = tb (cls x)) := by
      intro x; ext a; rw [mem_leafFiber', Finset.mem_filter, Prod.mk.injEq]
    rwa [hfib, hfib] at hb
  · -- labels per line
    intro q hq q' hq'
    have hb := hclsbal q hq q' hq'
    have hfib : ∀ x, leafFiber S cls x = S.filter (fun a => cls a = cls x) := by
      intro x; ext a; rw [mem_leafFiber', Finset.mem_filter]
    rwa [hfib, hfib] at hb
  · -- labels per (pin, line)
    intro x ℓ
    have h1 := pin_class_labels h hs0 hs1 hcls1 hgeo hSD x ℓ
    have h2 : ((S.filter (fun q => q.1 = x ∧ cls q = ℓ)).card : ℝ) ≤
        ((⌈4 * r ^ (-η)⌉₊ : ℕ) : ℝ) := h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  · exact hfar
  · -- far pins lie on few lines of `q₀.1`
    intro x hx
    have hq₀D := hSD hq₀
    have hpP : q₀.1 ∈ P := (h.D_mem q₀ hq₀D).1
    set A := S.filter (fun q => q.1 = q₀.1 ∧ tb (cls q) = tb (cls q₀)) with hA
    have hAD : A ⊆ D := fun q hq => hSD (Finset.mem_filter.mp hq).1
    have hAp : ∀ q ∈ A, q.1 = q₀.1 := fun q hq => (Finset.mem_filter.mp hq).2.1
    have hmono : (A.image cls).filter (fun ℓ => ∃ q' ∈ S, q'.1 = x ∧ cls q' = ℓ) ⊆
        (A.image cls).filter (fun ℓ => ∃ q' ∈ D, q'.1 = x ∧ cls q' = ℓ) := by
      intro ℓ hℓ
      obtain ⟨hℓA, q', hq'S, hq'x, hq'c⟩ := Finset.mem_filter.mp hℓ
      exact Finset.mem_filter.mpr ⟨hℓA, q', hSD hq'S, hq'x, hq'c⟩
    have hcard := (by exact_mod_cast Finset.card_le_card hmono :
      (((A.image cls).filter (fun ℓ => ∃ q' ∈ S, q'.1 = x ∧ cls q' = ℓ)).card : ℝ) ≤
        (((A.image cls).filter (fun ℓ => ∃ q' ∈ D, q'.1 = x ∧ cls q' = ℓ)).card : ℝ))
    by_cases hxP : x ∈ P
    · have hxp : x ≠ q₀.1 := by
        intro hxe
        rw [hxe, dist_self] at hx
        linarith
      have hm := far_pin_multiplicity h hgeo hAD hpP hAp hxP hxp
      have hd : (dist x q₀.1) ^ (-s) ≤ c ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos hc hx (by linarith)
      have hX : 0 ≤ 2 * r ^ (-η) := by positivity
      have h52 : 0 ≤ (52 : ℝ) ^ s := by positivity
      calc _ ≤ _ := hcard
        _ ≤ 2 * r ^ (-η) * ((52 : ℝ) ^ s * (dist x q₀.1) ^ (-s)) := hm
        _ ≤ 2 * r ^ (-η) * ((52 : ℝ) ^ s * c ^ (-s)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd h52) hX
    · -- no label has its pin at `x`
      have hempty : (A.image cls).filter (fun ℓ => ∃ q' ∈ D, q'.1 = x ∧ cls q' = ℓ) = ∅ := by
        apply Finset.filter_false_of_mem
        rintro ℓ - ⟨q', hq'D, hq'x, -⟩
        exact hxP (hq'x ▸ (h.D_mem q' hq'D).1)
      rw [hempty, Finset.card_empty, Nat.cast_zero] at hcard
      exact hcard.trans hμ

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.shared_tubes_count, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/SharedAssembly.lean:374-417, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit 5a2c82ba2c9f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Regularity
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- (a)-(c): the occupied tubes. With `m` the labels of `q`'s pin in `q`'s tube,
`#T (m / K) ^ 2 ≤ tubeConst #J₀`. -/
theorem shared_tubes_count {r s ε₀ η c K : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : FailData r s ε₀ η P D) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hc : 0 < c) (hK : 0 < K)
    {cls tb : E2 × E2 → E2 × E2} {J₀ : Finset (E2 × E2)}
    (hclsJ : ∀ q ∈ D, cls q ∈ J₀) (hJ₀D : J₀ ⊆ D)
    (hgeo : ∀ q ∈ D, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
      (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r))
    {S : Finset (E2 × E2)} (hSD : S ⊆ D)
    (hbcls : Balanced S cls K) (hbpt : Balanced S (fun q => (q.1, tb (cls q))) K)
    (hfar : ∀ q ∈ S, 2 * ((((S.filter (fun q' => cls q' = cls q)).filter
        (fun q' => dist q'.1 q.1 < c)).card : ℝ)) ≤ (S.filter (fun q' => cls q' = cls q)).card)
    {q : E2 × E2} (hq : q ∈ S) :
    ((S.image (fun a => tb (cls a))).card : ℝ) *
        (((S.filter (fun a => a.1 = q.1 ∧ tb (cls a) = tb (cls q))).card : ℝ) / K) ^ 2 ≤
      tubeConst r s η c K * J₀.card := by
  classical
  have hr := h.r_pos
  have hcls1 : ∀ a ∈ D, ‖(cls a).2‖ = 1 := fun a ha => (h.D_mem _ (hJ₀D (hclsJ a ha))).2
  have hlabfib : ∀ x, leafFiber S (fun a => (a.1, tb (cls a))) x =
      S.filter (fun a => a.1 = x.1 ∧ tb (cls a) = tb (cls x)) := by
    intro x; ext a; rw [mem_leafFiber', Finset.mem_filter, Prod.mk.injEq]
  have hCq0 : 0 ≤ tubeConst r s η c K := tubeConst_nonneg hr hc hK.le
  have hquad : ∀ q₀ ∈ S,
      (((S.filter (fun a => a.1 = q.1 ∧ tb (cls a) = tb (cls q))).card : ℝ) / K) ^ 2 ≤
      tubeConst r s η c K * ((S.filter (fun a => tb (cls a) = tb (cls q₀))).image cls).card := by
    intro q₀ hq₀
    have h1 := tube_quadratic_of_fail h hs0 hs1 hc hK hcls1 hgeo hSD hbpt hbcls hfar hq₀
    have hb := hbpt q hq q₀ hq₀
    rw [hlabfib, hlabfib] at hb
    have h2 : ((S.filter (fun a => a.1 = q.1 ∧ tb (cls a) = tb (cls q))).card : ℝ) / K ≤
        ((S.filter (fun a => a.1 = q₀.1 ∧ tb (cls a) = tb (cls q₀))).card : ℝ) := by
      rw [div_le_iff₀ hK, mul_comm]; exact hb
    have hm0 : 0 ≤ ((S.filter (fun a => a.1 = q.1 ∧ tb (cls a) = tb (cls q))).card : ℝ) / K :=
      div_nonneg (Nat.cast_nonneg _) hK.le
    exact (pow_le_pow_left₀ hm0 h2 2).trans h1
  have hTcount := tube_count hCq0 hquad
  have himgJ : ((S.image cls).card : ℝ) ≤ J₀.card := by
    have : S.image cls ⊆ J₀ := by
      intro ℓ hℓ
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hℓ
      exact hclsJ a (hSD ha)
    exact_mod_cast Finset.card_le_card this
  exact hTcount.trans (mul_le_mul_of_nonneg_left himgJ hCq0)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.card_bushOf, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/FailData.lean:91-100, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit c7aca52cd124.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The bush of `p` has the cardinality of the fiber of `Prod.fst` over `p`. -/
theorem card_bushOf (D : Finset (E2 × E2)) (p : E2) :
    (bushOf D p).card = (D.filter (fun q => q.1 = p)).card := by
  classical
  unfold bushOf
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  exact Prod.ext (ha'.trans hb'.symm) hab

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.bush_le_pinTubes, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/SharedAssembly.lean:216-245, lib da2150fe199f.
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

/-- The bush of a pin is at most (its tubes) × (the largest labels per (pin, tube)). -/
theorem bush_le_pinTubes {S : Finset (E2 × E2)} {cls tb : E2 × E2 → E2 × E2} {M : ℝ}
    (p : E2)
    (hM : ∀ q ∈ S, q.1 = p →
      ((S.filter (fun a => a.1 = p ∧ tb (cls a) = tb (cls q))).card : ℝ) ≤ M) :
    ((bushOf S p).card : ℝ) ≤ (pinTubes S cls tb p).card * M := by
  classical
  rw [card_bushOf]
  have hsum : (((S.filter (fun q => q.1 = p)).card : ℝ)) =
      ∑ j ∈ pinTubes S cls tb p,
        (((S.filter (fun q => q.1 = p)).filter (fun q => tb (cls q) = j)).card : ℝ) := by
    have := Finset.card_eq_sum_card_fiberwise (f := fun q => tb (cls q))
      (s := S.filter (fun q => q.1 = p)) (t := pinTubes S cls tb p)
      (fun q hq => Finset.mem_image.mpr ⟨q, hq, rfl⟩)
    rw [this]; push_cast; rfl
  rw [hsum]
  calc ∑ j ∈ pinTubes S cls tb p,
        (((S.filter (fun q => q.1 = p)).filter (fun q => tb (cls q) = j)).card : ℝ)
      ≤ ∑ _j ∈ pinTubes S cls tb p, M := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
        have hqS := (Finset.mem_filter.mp hq).1
        have hqp := (Finset.mem_filter.mp hq).2
        have heq : (S.filter (fun q' => q'.1 = p)).filter (fun q' => tb (cls q') = tb (cls q)) =
            S.filter (fun a => a.1 = p ∧ tb (cls a) = tb (cls q)) := by
          ext a; simp only [Finset.mem_filter]; tauto
        rw [heq]
        exact hM q hqS hqp
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.shared_tubes_pin, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/SharedAssembly.lean:419-432, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit 5a2c82ba2c9f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Regularity
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- (f): the bush of `q`'s pin is at most its tubes times `K m`. -/
theorem shared_tubes_pin {K : ℝ} {cls tb : E2 × E2 → E2 × E2} {S : Finset (E2 × E2)}
    (hbpt : Balanced S (fun q => (q.1, tb (cls q))) K) {q : E2 × E2} (hq : q ∈ S) :
    ((bushOf S q.1).card : ℝ) ≤ (pinTubes S cls tb q.1).card *
      (K * ((S.filter (fun a => a.1 = q.1 ∧ tb (cls a) = tb (cls q))).card : ℝ)) := by
  classical
  have hlabfib : ∀ x, leafFiber S (fun a => (a.1, tb (cls a))) x =
      S.filter (fun a => a.1 = x.1 ∧ tb (cls a) = tb (cls x)) := by
    intro x; ext a; rw [mem_leafFiber', Finset.mem_filter, Prod.mk.injEq]
  apply bush_le_pinTubes
  intro q₂ hq₂ hq₂p
  have hb := hbpt q₂ hq₂ q hq
  rw [hlabfib, hlabfib, hq₂p] at hb
  exact hb

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High

end WZAdaptation
