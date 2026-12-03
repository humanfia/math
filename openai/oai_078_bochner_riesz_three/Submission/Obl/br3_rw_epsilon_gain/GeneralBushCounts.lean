-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/GeneralBushCounts.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.GeneralBushTubeCount

open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high

/-! General-dimension cell, incidence and window counts. -/

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.point_ball_count, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/EnergyGeometry.lean:73-92, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open scoped BigOperators
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The concrete point-ball count required by the reflected energy
palette, expressed using the measured number of occupied cells. -/
theorem Config.point_ball_count
    (H : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb) {i : ℕ} (hi : i ≤ n)
    (x : E2) :
    (((S.image Prod.fst).filter (fun p => dist p x ≤ 2 * palScale r n i)).card : ℝ) ≤
      36 * r ^ (-2 * ε) * (S.image Prod.fst).card /
        cellCount (S.image Prod.fst) (palScale r n i) := by
  have hr := H.fail.r_pos
  have hΔ : 0 < palScale r n i := Real.rpow_pos_of_pos (palBase_pos hr) _
  have hh := Multiscale.balanced_grid_ball_count (S.image Prod.fst) H.failS.P_ne x
    hΔ (show 0 ≤ 2 * palScale r n i by positivity) (Real.rpow_nonneg hr.le _)
    (H.pin_cell_balanced hi)
  have hratio : 2 * (2 * palScale r n i) / palScale r n i + 2 = 6 := by
    field_simp
    ring
  change _ ≤ r ^ (-2 * ε) * (2 * (2 * palScale r n i) / palScale r n i + 2) ^ 2 *
    (S.image Prod.fst).card / cellCount (S.image Prod.fst) (palScale r n i) at hh
  rw [hratio] at hh
  convert hh using 1 <;> ring

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.reflected_cap_count, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/PaletteCaps.lean:60-96, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Every reflected cap count is bounded by the original fine bush mass
divided by its measured angular count at the reflected index. -/
theorem Config.reflected_cap_count
    (H : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb)
    (hr1 : r < 1) (hn : 0 < n) {a i : ℕ} (hia : i ≤ a) (han : a ≤ n)
    {p₀ : E2} (hp₀ : p₀ ∈ S.image Prod.fst) (p u : E2) :
    (((bushOf S p).filter (fun v => dist v u ≤
      Columns.paletteCapRadius (2 * palScale r n a) (fun j => 2 * palScale r n j) a i)).card : ℝ) ≤
      1000000 * (palBase r n) ^ (2 : ℕ) * r ^ (-ε) * (bushOf S p₀).card /
        cellCount (bushOf S p₀) (palScale r n (a - i)) := by
  have hr := H.fail.r_pos
  have hB := palBase_gt_one hr hr1 hn
  have hσ := palScale_pos (n := n) hr (a - i)
  have hθ := reflected_cap_radius_pos (n := n) (a := a) (i := i) hr
  have hθupper := reflected_cap_radius_le hr hr1 hn hia
  have hσn : a - i ≤ n := (Nat.sub_le a i).trans han
  have hh := Columns.bush_ball_global S hσ hθ (Real.rpow_nonneg hr.le (-ε))
    (H.bal_pin_arc (a - i) hσn) p₀ p u
  have hratio : 2 * Columns.paletteCapRadius (2 * palScale r n a)
      (fun j => 2 * palScale r n j) a i / palScale r n (a - i) ≤ 600 * palBase r n := by
    rw [div_le_iff₀ hσ]
    linarith
  have hratio0 : 0 ≤ 2 * Columns.paletteCapRadius (2 * palScale r n a)
      (fun j => 2 * palScale r n j) a i / palScale r n (a - i) := by positivity
  have hsquare : (2 * Columns.paletteCapRadius (2 * palScale r n a)
      (fun j => 2 * palScale r n j) a i / palScale r n (a - i) + 2) ^ 2 ≤
        1000000 * (palBase r n) ^ (2 : ℕ) := by
    calc
      _ ≤ (602 * palBase r n) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ ≤ _ := by nlinarith [sq_nonneg (palBase r n)]
  have hA : (0 : ℝ) < cellCount (bushOf S p₀) (palScale r n (a - i)) :=
    Nat.cast_pos.mpr (cellCount_pos (H.bush_nonempty hp₀) _)
  rw [le_div_iff₀ hA]
  have hmul := mul_le_mul_of_nonneg_left hsquare
    (show 0 ≤ r ^ (-ε) * (bushOf S p₀).card by positivity)
  convert hh.trans hmul using 1 <;> first | rfl | ring

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.cell_energy_count, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CellEnergyCount.lean:14-99, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The full coarse class/cell energy is bounded by the reflected point
and angular counts of the actual configuration. -/
theorem Config.cell_energy_count
    (H : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb)
    (hr1 : r < 1) (hn : 0 < n) {h a : ℕ} (hha : h ≤ a) (han : a ≤ n)
    (hRsmall : palScale r n a ≤ 1 / 8)
    {p₀ : E2} (hp₀ : p₀ ∈ S.image Prod.fst) :
    (∑ j ∈ S.image (fun q => tb a (cls q)),
      ∑ c ∈ (S.image Prod.fst).image (cellOf (palScale r n h)),
        ((Columns.cellPins S (fun q => tb a (cls q)) (S.image Prod.fst)
          (cellOf (palScale r n h)) j c).card : ℝ) ^ 2) ≤
      4829760000000 * (palBase r n) ^ (2 : ℕ) * r ^ (-4 * ε) *
        ((S.image Prod.fst).card : ℝ) ^ (2 : ℕ) *
        cellCount (bushOf S p₀) (palScale r n a) *
        ∑ i ∈ Finset.Icc h a,
          1 / ((cellCount (S.image Prod.fst) (palScale r n i) : ℝ) *
            cellCount (bushOf S p₀) (palScale r n (a - i))) := by
  have hr := H.fail.r_pos
  have hR := palScale_pos (n := n) hr a
  have hK := Real.rpow_pos_of_pos hr (-ε)
  let A (i : ℕ) : ℝ := cellCount (bushOf S p₀) (palScale r n i)
  let N (i : ℕ) : ℝ := cellCount (S.image Prod.fst) (palScale r n i)
  let Nb : ℝ := (bushOf S p₀).card
  let Np : ℝ := (S.image Prod.fst).card
  let m := Nb / (67080 * r ^ (-ε) * A a)
  let V (i : ℕ) := 1000000 * (palBase r n) ^ (2 : ℕ) * r ^ (-ε) * Nb / A (a - i)
  let M (i : ℕ) := 36 * r ^ (-2 * ε) * Np / N i
  have hA : ∀ i, 0 < A i := fun i =>
    Nat.cast_pos.mpr (cellCount_pos (H.bush_nonempty hp₀) _)
  have hNb : 0 < Nb := Nat.cast_pos.mpr (H.bush_nonempty hp₀).card_pos
  have hAa := hA a
  have hm : 0 < m := by dsimp [m]; positivity
  have henergy := Columns.coarse_cell_energy_le_palette
    (r := r) (R := 2 * palScale r n a) (m := m)
    ((r_le_palScale hr hr1 hn han).trans (by linarith)) (by positivity) (by linarith) hm
    S (S.image (fun q => tb a (cls q))) (fun q => tb a (cls q))
    (S.image Prod.fst) (cellOf (palScale r n h)) (fun i => 2 * palScale r n i) M V hha
    (fun q hq => (H.failS.D_mem q hq).2)
    (by
      intro q hq
      have hg := H.coarse_class_geo hr1 hn han hq
      exact ⟨hg.1.trans (by linarith), hg.2⟩)
    H.failS.P_norm (fun _ _ _ _ heq => dist_le_of_cellOf_eq (palScale_pos hr h) heq)
    (fun i _ => by dsimp [V]; positivity)
    (by
      intro p hp i hi
      have hh := H.point_ball_count ((Finset.mem_Icc.mp hi).2.trans han) p
      convert hh using 1
      congr 2
      ext q
      simp only [Finset.mem_filter, dist_comm])
    (by
      intro p hp i hi u hu
      exact H.reflected_cap_count hr1 hn (Finset.mem_Icc.mp hi).2 han hp₀ p u)
    (by
      intro p hp j hj hpj
      have hh := Columns.coarse_pin_class_min hR hRsmall hK
        (fun j hj => H.coarse_classes_norm han hj)
        (fun _ hj _ hj' hne => H.coarse_classes_sep han hj hj' hne)
        (fun q hq => Finset.mem_image_of_mem _ hq)
        (fun q hq => (H.failS.D_mem q hq).2)
        (fun q hq => H.coarse_class_geo hr1 hn han hq)
        (H.bal_pin_tube a han) p₀ (H.failS.P_norm p₀ hp₀) (H.bush_nonempty hp₀) hpj
      convert hh using 1 <;> rfl)
  have hK2 : r ^ (-ε) * r ^ (-ε) = r ^ (-2 * ε) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  have hK4 : r ^ (-2 * ε) * r ^ (-2 * ε) = r ^ (-4 * ε) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  have hVratio (i : ℕ) : 2 * V i / m =
      134160000000 * (palBase r n) ^ (2 : ℕ) * r ^ (-2 * ε) * A a / A (a - i) := by
    dsimp [V, m]
    rw [← hK2]
    field_simp
    ring
  apply henergy.trans_eq
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hVratio]
  dsimp only [M, Np, N, A]
  rw [← hK4]
  ring

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.pin_tube_incidence_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/EnergyWeights.lean:82-111, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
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
theorem Config.pin_tube_incidence_le
    (H : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb)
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

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.cell_tube_incidence_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/EnergyWeights.lean:113-143, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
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
theorem Config.cell_tube_incidence_le
    (H : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb)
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

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.far_half, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/EnergyClassCount.lean:15-33, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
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
theorem Config.far_half
    (H : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb)
    (hr1 : r ≤ 1) {ℓ : ℝ} (hℓ1 : ℓ ≤ 1)
    (hsmall : r ^ (-κ + ℓ * (θ - s)) ≤ 1 / 2) :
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

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.coarse_class_count, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/EnergyClassCount.lean:35-67, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The coarse class bound in terms of the actual reference angular
profile, with an explicit power loss. -/
theorem Config.coarse_class_count
    (H : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb)
    (hr1 : r < 1) (hn : 0 < n) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    {ℓ : ℝ} (hℓ1 : ℓ ≤ 1) (hsmall : r ^ (-κ + ℓ * (θ - s)) ≤ 1 / 2)
    {a : ℕ} (ha : a ≤ n) (hRsmall : palScale r n a ≤ 1 / 8)
    {p₀ : E2} (hp₀ : p₀ ∈ S.image Prod.fst) :
    ((S.image (fun q => tb a (cls q))).card : ℝ) ≤
      (67080 : ℝ) ^ (2 : ℕ) * 5200 * r ^ (-(12 * ε + ε₀ + ℓ * s)) *
        (cellCount (bushOf S p₀) (palScale r n a) : ℝ) ^ (2 : ℕ) := by
  have hr := H.fail.r_pos
  obtain ⟨e, he⟩ := H.bush_nonempty hp₀
  have hh := coarse_tube_count_le_arcs H.fail hs0 hs1
    (Real.rpow_pos_of_pos hr ℓ) (Real.rpow_pos_of_pos hr (-ε))
    (r_le_palScale hr hr1 hn ha) hRsmall H.cls_mem H.lines_sub
    (H.fail.few_lines J₀ H.lines_sub H.lines_sep).le H.cls_geo
    (H.tubes_sub a) (H.tubes_sep a ha) (H.tube_mem a ha) (H.tube_geo a ha)
    H.sub H.failS H.bal_cls (H.bal_pin_tube a ha)
    (H.far_half hr1.le hℓ1 hsmall) (mem_bushOf.mp he)
  have hcoef := coarse_count_coefficient_le (η := ε) (η' := ε) (ε₀ := ε₀)
    (k := ε) (ℓ := ℓ) hr hr1.le hs1 hε
  have hpow : -3 * ε - 7 * ε - ℓ * s - ε₀ - 2 * ε = -(12 * ε + ε₀ + ℓ * s) := by ring
  rw [hpow] at hcoef
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcoef (by positivity : (0 : ℝ) ≤ 67080 ^ (2 : ℕ)))
    (sq_nonneg (cellCount (bushOf S p₀) (palScale r n a) : ℝ))
  have hcount : ((bushOf S p₀).image (arcOf (palScale r n a))).card =
      cellCount (bushOf S p₀) (palScale r n a) := rfl
  dsimp only [Prod.fst] at hh
  rw [hcount] at hh
  apply hh.trans
  convert hmul using 1 <;> ring

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.coarse_incidence_lower, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/EnergyIncidence.lean:16-47, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open scoped BigOperators
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Every coarse class retains its original fine-pin incidences. The
reference bush size cancels, leaving the measured coarse angular count. -/
theorem Config.coarse_incidence_lower
    (H : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb)
    (hr1 : r < 1) (hn : 0 < n) {a : ℕ} (ha : a ≤ n)
    {p₀ : E2} (hp₀ : p₀ ∈ S.image Prod.fst) :
    (S.image Prod.fst).card * (cellCount (bushOf S p₀) (palScale r n a) : ℝ) /
        (72 * r ^ (-2 * ε)) ≤
      ∑ j ∈ S.image (fun q => tb a (cls q)),
        ((pinsOf S (fun q => tb a (cls q)) j ∩ S.image Prod.fst).card : ℝ) := by
  have hr := H.fail.r_pos
  have hh := Columns.coarse_selected_incidence_lower (lam := 1)
    (palScale_pos (n := n) hr a) (Real.rpow_pos_of_pos hr (-ε)) (by norm_num)
    (fun j hj => (H.coarse_classes_norm ha hj).2)
    (fun q hq => H.coarse_class_angle hr1 hn ha hq)
    H.bal_pin (H.bal_pin_arc a ha) p₀ (H.bush_nonempty hp₀)
    (by
      rw [Finset.filter_eq_self.mpr (fun q hq => Finset.mem_image_of_mem _ hq), one_mul])
  have hpow : (r ^ (-ε)) ^ (2 : ℕ) = r ^ (-2 * ε) := by
    rw [← Real.rpow_mul_natCast hr.le]
    congr 1
    norm_num
    ring
  rw [one_mul, hpow] at hh
  have hinter : ∀ j, pinsOf S (fun q => tb a (cls q)) j ∩ S.image Prod.fst =
      pinsOf S (fun q => tb a (cls q)) j := by
    intro j
    exact Finset.inter_eq_left.mpr (Columns.pinsOf_subset
      (fun q hq => Finset.mem_image_of_mem _ hq) _ j)
  simp_rw [hinter]
  rw [div_le_iff₀ (show 0 < 72 * r ^ (-2 * ε) by positivity)]
  convert hh using 1 <;> first | rfl | ring

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.dense_window_cells, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowCells.lean:27-154, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     copied from `energy_witness_of_coefficients` (x0651, High/EnergyProfile.lean).
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **A dense window tube in cells.** -/
theorem Config.dense_window_cells
    (H : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb)
    (hr1 : r < 1) (hn : 0 < n) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    {h a : ℕ} (hha : h ≤ a) (han : a ≤ n) (hRsmall : palScale r n a ≤ 1 / 8)
    {ℓ ν e : ℝ} (hℓ1 : ℓ ≤ 1) (hfar : r ^ (-κ + ℓ * (θ - s)) ≤ 1 / 2) (he : 0 ≤ e)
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
    {dn : ℝ}
    (hright : ∀ i : ℕ, h ≤ i → i ≤ a →
      ptProfile r n S h - s * h ≤ ptProfile r n S i - s * i)
    (hunif : ∀ t : ℕ, t ≤ n → |bushProfile r n S p₀ t - s * t| ≤ dn) :
    ∃ t ∈ (S.image (fun q => tb a (cls q))).image (tb h),
      palBase r n ^ (-(3 * dn + 9 * e)) / 8 *
          ((((S.image (fun q => tb a (cls q))).filter (fun j => tb h j = t)).card : ℝ) *
            (Columns.tubeCells S (fun q => tb a (cls q)) (S.image Prod.fst)
              (cellOf (palScale r n h)) (S.image (fun q => tb a (cls q))) (tb h) t).card) ≤
        ∑ j ∈ (S.image (fun q => tb a (cls q))).filter (fun j => tb h j = t),
          ((Columns.cellsHit S (fun q => tb a (cls q)) (S.image Prod.fst)
            (cellOf (palScale r n h)) j).card : ℝ) := by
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
  obtain ⟨t, ht, -, hdense⟩ := Columns.dense_cell_tube_of_profiles
    S J (fun q => tb a (cls q)) Q (cellOf (palScale r n h)) (tb h) F G hha hB hW hE
    (by
      intro t ht
      exact Columns.tube_mass_le_of_cell_bound S (fun q => tb a (cls q)) Q
        (cellOf (palScale r n h)) J (tb h) t
        (fun c _ => H.cell_tube_incidence_le hr1 hn hha han hRsmall hp₀ c t))
    hsecond hWprofile hEprofile hJprofile hIprofile henergy hpalette
    (fun i hi => hright i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)
    (by have := (abs_le.mp (hunif a han)).2; linarith)
    (by have := (abs_le.mp (hunif h (hha.trans han))).1; linarith)
    (fun i hi => by
      have hia := (Finset.mem_Icc.mp hi).2
      have := (abs_le.mp (hunif (a - i) ((Nat.sub_le a i).trans han))).1
      linarith)
  exact ⟨t, ht, hdense⟩

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.window_geometry, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseAObjects.lean:57-118, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **The geometry of the window objects.** -/
theorem window_geometry {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)}
    {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
    (hC : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb) {a h : ℕ} (ha : a ≤ n) (hh : h ≤ n)
    (hrδ : r ≤ palScale r n a) (T : E2 × E2) :
    (∀ j ∈ windowLines S cls tb a h T, ‖j.2‖ = 1 ∧ ‖j.1‖ ≤ 4 ∧
      |inner ℝ (j.1 - T.1) j.2| ≤ 17 * palScale r n h ∧
      (dist j.2 T.2 ≤ palScale r n h ∨ dist j.2 (-T.2) ≤ palScale r n h)) ∧
    (∀ j ∈ windowLines S cls tb a h T, ∀ j' ∈ windowLines S cls tb a h T, j ≠ j' →
      StripSep (palScale r n a) j j') ∧
    (∀ j ∈ windowLines S cls tb a h T, ∀ x ∈ windowPins S cls tb a h T,
      windowPin S cls tb a h T j x → |inner ℝ (x - j.1) j.2| ≤ 27 * palScale r n a) ∧
    (∀ x ∈ windowPins S cls tb a h T, ‖x‖ ≤ 4) := by
  set δ := palScale r n a with hδ
  set ρ := palScale r n h with hρ
  have hr0 : 0 < r := hC.fail.r_pos
  -- norms of labels of `D`
  have hDn : ∀ q ∈ D, ‖q.1‖ ≤ 4 ∧ ‖q.2‖ = 1 := fun q hq =>
    ⟨hC.fail.P_norm _ (hC.fail.D_mem q hq).1, (hC.fail.D_mem q hq).2⟩
  have hJ₀n : ∀ ℓ ∈ J₀, ‖ℓ.1‖ ≤ 4 ∧ ‖ℓ.2‖ = 1 := fun ℓ hℓ => hDn ℓ (hC.lines_sub hℓ)
  -- the lines of the window are `δ`-tubes in `J₀` whose `ρ`-tube is `T`
  have hline : ∀ j ∈ windowLines S cls tb a h T, j ∈ J₁ a ∧ j ∈ J₀ ∧ tb h j = T := by
    intro j hj
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hqS, hqT⟩ := mem_windowLabels.mp hq
    have hcl : cls q ∈ J₀ := hC.cls_mem q (hC.sub hqS)
    have hj1 : tb a (cls q) ∈ J₁ a := hC.tube_mem a ha (cls q) hcl
    exact ⟨hj1, hC.tubes_sub a hj1, hqT⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨-, hj0, hjT⟩ := hline j hj
    obtain ⟨hj4, hj1⟩ := hJ₀n j hj0
    have hg := hC.tube_geo h hh j hj0
    rw [hjT] at hg
    have hT0 : T ∈ J₀ := by
      rw [← hjT]; exact hC.tubes_sub h (hC.tube_mem h hh j hj0)
    obtain ⟨hT4, -⟩ := hJ₀n T hT0
    have hv8 : ‖j.1 - T.1‖ ≤ 8 := by
      calc ‖j.1 - T.1‖ ≤ ‖j.1‖ + ‖T.1‖ := norm_sub_le _ _
        _ ≤ 8 := by linarith
    have hoff : |inner ℝ (j.1 - T.1) j.2| < 9 * ρ + 8 * ρ := by
      have h1 : |inner ℝ (j.1 - T.1) T.2| < 9 * ρ := hg.1
      exact inner_le_of_close hv8 h1 hg.2
    refine ⟨hj1, hj4, by linarith, ?_⟩
    rcases hg.2 with h2 | h2
    · exact Or.inl h2.le
    · exact Or.inr h2.le
  · intro j hj j' hj' hne
    exact hC.tubes_sep a ha j (hline j hj).1 j' (hline j' hj').1 hne
  · intro j _ x _ hpin
    obtain ⟨q, hq, rfl, rfl⟩ := hpin
    obtain ⟨hqS, -⟩ := mem_windowLabels.mp hq
    have hqD := hC.sub hqS
    have hcl : cls q ∈ J₀ := hC.cls_mem q hqD
    have hj0 : tb a (cls q) ∈ J₀ := hC.tubes_sub a (hC.tube_mem a ha (cls q) hcl)
    have hg := coarse_cls_geom (r := r) (ρ := δ) hr0.le hrδ (q := q) (ℓ := cls q)
      (j := tb a (cls q)) (hDn q hqD).1 (hJ₀n _ hcl).1 (hJ₀n _ hcl).2 (hJ₀n _ hj0).2
      (hC.cls_geo q hqD) (hC.tube_geo a ha (cls q) hcl)
    linarith [hg.1]
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    exact (hDn q (hC.sub (mem_windowLabels.mp hq).1)).1

end
end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.line_cells_le_cols, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowColumns.lean:145-205, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open scoped BigOperators
section Transfer
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The pins of one window line meet at most `121` times as many `ρ`-cells as columns. -/
theorem line_cells_le_cols (hC : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb) {a h : ℕ}
    (ha : a ≤ n) (hh : h ≤ n) (hrδ : r ≤ palScale r n a) (hρ : palScale r n h ≤ 1 / 2)
    (h108 : 108 * palScale r n a ≤ palScale r n h) {T j : E2 × E2}
    (hj : j ∈ windowLines S cls tb a h T) :
    (((pinsOf S (fun q => tb a (cls q)) j ∩ S.image Prod.fst).image
        (cellOf (palScale r n h))).card : ℝ) ≤
      121 * (((pinsOf S (fun q => tb a (cls q)) j ∩ S.image Prod.fst).image
        (tubeCol (tubeAxis T) (palScale r n h / 2))).card : ℝ) := by
  classical
  obtain ⟨hgeo, -, hwidth, -⟩ := window_geometry hC ha hh hrδ T
  set ρ := palScale r n h with hρdef
  have hρpos : 0 < ρ := palScale_pos hC.fail.r_pos h
  set Pj := pinsOf S (fun q => tb a (cls q)) j ∩ S.image Prod.fst with hPj
  set col := tubeCol (tubeAxis T) (ρ / 2) with hcol
  have hjgeo := hgeo j hj
  -- the tube label is a line of `J₀`
  have hjJ : j ∈ J₀ := by
    rw [windowLines_eq_filter] at hj
    exact hC.window_line_mem ha (Finset.mem_filter.mp hj).1
  have hT2 : ‖T.2‖ = 1 := by
    have := (hC.line_norms (hC.tubes_sub h (hC.tube_mem h hh j hjJ))).1
    rwa [tb_eq_of_mem_windowLines hj] at this
  have hv : ‖tubeAxis T‖ = 1 := tubeAxis_norm hT2
  have htr : 1 / 2 ≤ |inner ℝ j.2 (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp (tubeAxis T))| :=
    transverse_of_close hT2 hρ hjgeo.2.2.2
  have hpw : ∀ x ∈ Pj, |inner ℝ (x - j.1) j.2| ≤ 27 * palScale r n a := by
    intro x hx
    have hxj := (Finset.mem_inter.mp hx).1
    exact hwidth j hj x (mem_windowPins_iff.mpr ⟨j, hj, hxj⟩) ((windowPin_iff hj).mpr hxj)
  have hsub : Pj.image (cellOf ρ) ⊆ (Pj.image col).biUnion
      (fun c => (Pj.filter (fun x => col x = c)).image (cellOf ρ)) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_biUnion.mpr ⟨col x, Finset.mem_image_of_mem _ hx,
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, rfl⟩)⟩
  have hgroup : ∀ c ∈ Pj.image col,
      (((Pj.filter (fun x => col x = c)).image (cellOf ρ)).card : ℝ) ≤ 121 := by
    intro c hc
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hc
    set L := 6 * (ρ / 2) + 4 * (27 * palScale r n a) with hL
    have hL0 : 0 ≤ L := by have := palScale_pos hC.fail.r_pos (n := n) a; positivity
    have hclose : ∀ x ∈ Pj.filter (fun x => col x = col x₀), dist x x₀ ≤ L := by
      intro x hx
      obtain ⟨hxP, hxc⟩ := Finset.mem_filter.mp hx
      exact dist_le_of_same_tubeCol' hv (by positivity) hjgeo.1 htr (hpw x hxP) (hpw x₀ hx₀) hxc
    have h1 := cellOf_image_card_le hρpos hL0 x₀ _ hclose
    have hL4 : L + ρ ≤ 5 * ρ := by rw [hL]; linarith
    have h2 : 2 * (L + ρ) / ρ + 1 ≤ 11 := by
      rw [div_add_one hρpos.ne', div_le_iff₀ hρpos]; linarith
    have h3 : 0 ≤ 2 * (L + ρ) / ρ + 1 := by positivity
    have h4 : (2 * (L + ρ) / ρ + 1) ^ 2 ≤ 121 := by nlinarith
    linarith
  calc ((Pj.image (cellOf ρ)).card : ℝ)
      ≤ (((Pj.image col).biUnion
          (fun c => (Pj.filter (fun x => col x = c)).image (cellOf ρ))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ c ∈ Pj.image col, (((Pj.filter (fun x => col x = c)).image (cellOf ρ)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ Pj.image col, (121 : ℝ) := Finset.sum_le_sum hgroup
    _ = 121 * (Pj.image col).card := by rw [Finset.sum_const, nsmul_eq_mul]; ring

end Transfer
end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.window_column_density_of_cells, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowColumns.lean:207-292, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open scoped BigOperators
section Transfer
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Column density of a window tube from its cell density**, in the form of the `hdens`
hypothesis of `caseA_window_contradiction`. -/
theorem window_column_density_of_cells (hC : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb)
    {a h : ℕ} (ha : a ≤ n) (hh : h ≤ n) (hrδ : r ≤ palScale r n a)
    (hρ : palScale r n h ≤ 1 / 2) (h108 : 108 * palScale r n a ≤ palScale r n h)
    {T : E2 × E2} {dc : ℝ} (hdc : 0 ≤ dc)
    (hcell : dc * ((((S.image (fun q => tb a (cls q))).filter (fun j => tb h j = T)).card : ℝ) *
        (Columns.tubeCells S (fun q => tb a (cls q)) (S.image Prod.fst)
          (cellOf (palScale r n h)) (S.image (fun q => tb a (cls q))) (tb h) T).card) ≤
      ∑ j ∈ (S.image (fun q => tb a (cls q))).filter (fun j => tb h j = T),
        ((Columns.cellsHit S (fun q => tb a (cls q)) (S.image Prod.fst)
          (cellOf (palScale r n h)) j).card : ℝ)) :
    dc / 1331 * (((windowPins S cls tb a h T).image
        (tubeCol (tubeAxis T) (palScale r n h / 2))).card : ℝ) *
        (windowLines S cls tb a h T).card ≤
      ((((windowPins S cls tb a h T).image (tubeCol (tubeAxis T) (palScale r n h / 2))) ×ˢ
        (windowLines S cls tb a h T)).filter (fun p : ℝ × (E2 × E2) =>
          ∃ x ∈ windowPins S cls tb a h T, windowPin S cls tb a h T p.2 x ∧
            tubeCol (tubeAxis T) (palScale r n h / 2) x = p.1)).card := by
  classical
  set ρ := palScale r n h with hρdef
  have hρpos : 0 < ρ := palScale_pos hC.fail.r_pos h
  set col := tubeCol (tubeAxis T) (ρ / 2) with hcol
  set W := windowPins S cls tb a h T with hW
  set L := windowLines S cls tb a h T with hLdef
  have hL : L = (S.image (fun q => tb a (cls q))).filter (fun j => tb h j = T) :=
    windowLines_eq_filter T
  have htc := tubeCells_eq_windowPins (S := S) (cls := cls) (tb := tb) (a := a) (h := h) ρ T
  rw [← hL, htc] at hcell
  -- the right side, line by line
  have hrow : ∀ j ∈ L, ((W.image col).filter (fun c => ∃ x ∈ W,
      windowPin S cls tb a h T j x ∧ col x = c)) =
      (pinsOf S (fun q => tb a (cls q)) j ∩ S.image Prod.fst).image col := by
    intro j hj
    ext c
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_inter]
    constructor
    · rintro ⟨-, x, hxW, hxj, rfl⟩
      have hxp := (windowPin_iff hj).mp hxj
      exact ⟨x, ⟨hxp, Finset.mem_image.mp (pins_subset_image_fst hxp)⟩, rfl⟩
    · rintro ⟨x, ⟨hxp, -⟩, rfl⟩
      have hxW : x ∈ W := mem_windowPins_iff.mpr ⟨j, hj, hxp⟩
      exact ⟨⟨x, hxW, rfl⟩, x, hxW, (windowPin_iff hj).mpr hxp, rfl⟩
  have hRHS : ((((W.image col) ×ˢ L).filter (fun p : ℝ × (E2 × E2) =>
      ∃ x ∈ W, windowPin S cls tb a h T p.2 x ∧ col x = p.1)).card : ℝ) =
      ∑ j ∈ L, (((pinsOf S (fun q => tb a (cls q)) j ∩ S.image Prod.fst).image col).card : ℝ) := by
    rw [Finset.card_filter, Finset.sum_product_right]
    push_cast
    apply Finset.sum_congr rfl
    intro j hj
    rw [← hrow j hj, Finset.card_filter]
    push_cast
    rfl
  rw [hRHS]
  -- each line: cells ≤ 121 columns
  have hlines : ∑ j ∈ L, ((Columns.cellsHit S (fun q => tb a (cls q)) (S.image Prod.fst)
      (cellOf ρ) j).card : ℝ) ≤ 121 * ∑ j ∈ L,
        (((pinsOf S (fun q => tb a (cls q)) j ∩ S.image Prod.fst).image col).card : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j hj => line_cells_le_cols hC ha hh hrδ hρ h108 hj)
  -- the tube: columns ≤ 11 cells
  have hT2 : ‖(tubeAxis T)‖ = 1 ∨ L = ∅ := by
    by_cases hLe : L = ∅
    · exact Or.inr hLe
    · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hLe
      have hjJ : j ∈ J₀ := by
        rw [hL] at hj
        exact hC.window_line_mem ha (Finset.mem_filter.mp hj).1
      have h2 := (hC.line_norms (hC.tubes_sub h (hC.tube_mem h hh j hjJ))).1
      have hjW : j ∈ windowLines S cls tb a h T := hj
      rw [tb_eq_of_mem_windowLines hjW] at h2
      exact Or.inl (tubeAxis_norm h2)
  rcases hT2 with hv | hLe
  · have hcols := tube_cols_le_cells hρpos hv W
    have hLc : (0 : ℝ) ≤ L.card := Nat.cast_nonneg _
    calc dc / 1331 * ((W.image col).card : ℝ) * L.card
        ≤ dc / 1331 * (11 * (W.image (cellOf ρ)).card) * L.card := by
          gcongr
      _ = (1 / 121) * (dc * ((L.card : ℝ) * (W.image (cellOf ρ)).card)) := by ring
      _ ≤ (1 / 121) * ∑ j ∈ L, ((Columns.cellsHit S (fun q => tb a (cls q)) (S.image Prod.fst)
            (cellOf ρ) j).card : ℝ) := by gcongr
      _ ≤ (1 / 121) * (121 * ∑ j ∈ L,
            (((pinsOf S (fun q => tb a (cls q)) j ∩ S.image Prod.fst).image col).card : ℝ)) := by
          gcongr
      _ = _ := by ring
  · rw [hLe]; simp

end Transfer
end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.dense_window_columns, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowColumns.lean:294-336, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open scoped BigOperators
section Transfer
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **A dense window tube in columns**, from the premise counts and the window conditions of
`CaseALeaf`: the `hT`/`hdens` input of `caseA_window_contradiction` with
`dens = B^-(3 dn + 9 e) / 8 / 1331`. -/
theorem Config.dense_window_columns
    (H : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb)
    (hr1 : r < 1) (hn : 0 < n) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    {h a : ℕ} (hha : h ≤ a) (han : a ≤ n) (hRsmall : palScale r n a ≤ 1 / 8)
    {ℓ ν e : ℝ} (hℓ1 : ℓ ≤ 1) (hfar : r ^ (-κ + ℓ * (θ - s)) ≤ 1 / 2) (he : 0 ≤ e)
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
    {dn : ℝ}
    (hright : ∀ i : ℕ, h ≤ i → i ≤ a →
      ptProfile r n S h - s * h ≤ ptProfile r n S i - s * i)
    (hunif : ∀ t : ℕ, t ≤ n → |bushProfile r n S p₀ t - s * t| ≤ dn)
    (hhn : h ≤ n) (hrδ : r ≤ palScale r n a) (hρ : palScale r n h ≤ 1 / 2)
    (h108 : 108 * palScale r n a ≤ palScale r n h) :
    ∃ T ∈ S.image (fun q => tb h (tb a (cls q))),
      palBase r n ^ (-(3 * dn + 9 * e)) / 8 / 1331 *
          (((windowPins S cls tb a h T).image
            (tubeCol (tubeAxis T) (palScale r n h / 2))).card : ℝ) *
          (windowLines S cls tb a h T).card ≤
        ((((windowPins S cls tb a h T).image (tubeCol (tubeAxis T) (palScale r n h / 2))) ×ˢ
          (windowLines S cls tb a h T)).filter (fun p : ℝ × (E2 × E2) =>
            ∃ x ∈ windowPins S cls tb a h T, windowPin S cls tb a h T p.2 x ∧
              tubeCol (tubeAxis T) (palScale r n h / 2) x = p.1)).card := by
  obtain ⟨t, ht, hdense⟩ := H.dense_window_cells hr1 hn hs0 hs1 hε hha han hRsmall hℓ1 hfar he
    hp₀ hsecond hWcoef hEcoef hJcoef hIcoef hUcoef hpalette hright hunif
  have hB0 : 0 < palBase r n := palBase_pos H.fail.r_pos
  refine ⟨t, ?_, window_column_density_of_cells H han hhn hrδ hρ h108
    (by positivity) hdense⟩
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
  exact Finset.mem_image_of_mem _ hq

end Transfer
end Submission.Obl.br3_rw_epsilon_gain.GeneralBush
