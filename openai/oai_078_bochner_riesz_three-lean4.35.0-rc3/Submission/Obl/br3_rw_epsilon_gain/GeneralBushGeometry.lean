-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/GeneralBushGeometry.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.GeneralBushConfig

open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high

/-! Coarse strip geometry for general point-dimension configurations. -/

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.bush_nonempty, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/EnergyWeights.lean:74-80, lib da2150fe199f.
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

theorem Config.bush_nonempty
    (H : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb)
    {p₀ : E2} (hp₀ : p₀ ∈ S.image Prod.fst) : (bushOf S p₀).Nonempty := by
  obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hp₀
  refine ⟨q.2, ?_⟩
  rw [mem_bushOf, ← hqp]
  exact hq

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.coarse_class_angle, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/EnergyWeights.lean:40-60, lib da2150fe199f.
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

/-- Angular errors in the fine and coarse assignments add, with either
orientation allowed at each step. -/
theorem Config.coarse_class_angle
    (H : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb)
    (hr1 : r < 1) (hn : 0 < n) {a : ℕ} (ha : a ≤ n)
    {q : E2 × E2} (hq : q ∈ S) :
    dist q.2 (tb a (cls q)).2 < 2 * palScale r n a ∨
      dist q.2 (-(tb a (cls q)).2) < 2 * palScale r n a := by
  have hf := (H.cls_geo q (H.sub hq)).2
  have hc := (H.tube_geo a ha (cls q) (H.cls_mem q (H.sub hq))).2
  have hrR := r_le_palScale H.fail.r_pos hr1 hn ha
  have hb : r + palScale r n a ≤ 2 * palScale r n a := by linarith
  rcases hf with hf | hf <;> rcases hc with hc | hc
  · exact Or.inl (((dist_triangle _ _ _).trans_lt (add_lt_add hf hc)).trans_le hb)
  · exact Or.inr (((dist_triangle _ _ _).trans_lt (add_lt_add hf hc)).trans_le hb)
  · exact Or.inr (((dist_triangle _ _ _).trans_lt
      (add_lt_add hf (by simpa only [dist_neg_neg] using hc))).trans_le hb)
  · exact Or.inl (((dist_triangle _ _ _).trans_lt
      (add_lt_add hf (by simpa only [dist_neg_neg, neg_neg] using
        (show dist (-(cls q).2) (-(-(tb a (cls q)).2)) < palScale r n a by
          rwa [dist_neg_neg])))).trans_le hb)

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.coarse_class_incidence, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/EnergyGeometry.lean:101-116, lib da2150fe199f.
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

/-- The two assignments, first to a fine line and then to an `a`-tube,
give width `26 palScale a` on the original pins. -/
theorem Config.coarse_class_incidence
    (H : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb)
    (hr1 : r < 1) (hn : 0 < n) {a : ℕ} (ha : a ≤ n)
    {q : E2 × E2} (hq : q ∈ S) :
    |inner ℝ (q.1 - (tb a (cls q)).1) (tb a (cls q)).2| < 26 * palScale r n a := by
  have hqD := H.sub hq
  have hc := H.cls_mem q hqD
  have hgeo := H.tube_geo a ha (cls q) hc
  have hh := Columns.assigned_tube_incidence
    (H.fail.P_norm q.1 (H.fail.D_mem q hqD).1)
    (H.fail.P_norm (cls q).1 (H.fail.D_mem (cls q) (H.lines_sub hc)).1)
    (H.cls_geo q hqD).1 hgeo.1 hgeo.2
  have hrR := r_le_palScale H.fail.r_pos hr1 hn ha
  linarith

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.coarse_class_geo, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/EnergyWeights.lean:62-72, lib da2150fe199f.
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

theorem Config.coarse_class_geo
    (H : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb)
    (hr1 : r < 1) (hn : 0 < n) {a : ℕ} (ha : a ≤ n)
    {q : E2 × E2} (hq : q ∈ S) :
    |inner ℝ (q.1 - (tb a (cls q)).1) (tb a (cls q)).2| < 32 * palScale r n a ∧
    (dist q.2 (tb a (cls q)).2 < 2 * palScale r n a ∨
      dist q.2 (-(tb a (cls q)).2) < 2 * palScale r n a) := by
  refine ⟨?_, H.coarse_class_angle hr1 hn ha hq⟩
  have hh := H.coarse_class_incidence hr1 hn ha hq
  have hR := palScale_pos (n := n) H.fail.r_pos a
  linarith

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.coarse_classes_subset, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/EnergyWeights.lean:16-23, lib da2150fe199f.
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

/-- The actual coarse representative family lies in the separated family
chosen at that palette scale. -/
theorem Config.coarse_classes_subset
    (H : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb) {a : ℕ} (ha : a ≤ n) :
    S.image (fun q => tb a (cls q)) ⊆ J₁ a := by
  intro j hj
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
  exact H.tube_mem a ha (cls q) (H.cls_mem q (H.sub hq))

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.coarse_classes_norm, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/EnergyWeights.lean:25-30, lib da2150fe199f.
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

theorem Config.coarse_classes_norm
    (H : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb) {a : ℕ} (ha : a ≤ n)
    {j : E2 × E2} (hj : j ∈ S.image (fun q => tb a (cls q))) :
    ‖j.1‖ ≤ 4 ∧ ‖j.2‖ = 1 := by
  have hjD := H.lines_sub (H.tubes_sub a (H.coarse_classes_subset ha hj))
  exact ⟨H.fail.P_norm j.1 (H.fail.D_mem j hjD).1, (H.fail.D_mem j hjD).2⟩

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.coarse_classes_sep, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/EnergyWeights.lean:32-38, lib da2150fe199f.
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

theorem Config.coarse_classes_sep
    (H : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb) {a : ℕ} (ha : a ≤ n)
    {j j' : E2 × E2} (hj : j ∈ S.image (fun q => tb a (cls q)))
    (hj' : j' ∈ S.image (fun q => tb a (cls q))) (hne : j ≠ j') :
    StripSep (palScale r n a) j j' :=
  H.tubes_sep a ha j (H.coarse_classes_subset ha hj) j'
    (H.coarse_classes_subset ha hj') hne

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.pin_cell_balanced, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/EnergyGeometry.lean:17-29, lib da2150fe199f.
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

/-- Label balance in bushes and cells gives balance of the distinct pins. -/
theorem Config.pin_cell_balanced
    (H : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb) {i : ℕ} (hi : i ≤ n) :
    Balanced (S.image Prod.fst) (cellOf (palScale r n i)) (r ^ (-2 * ε)) := by
  have hr := H.fail.r_pos
  have hh := Multiscale.balanced_image S Prod.fst (cellOf (palScale r n i))
    (Real.rpow_nonneg hr.le _) H.bal_pin (H.bal_cell i hi)
  have heq : (r ^ (-ε)) ^ (2 : ℕ) = r ^ (-2 * ε) := by
    rw [← Real.rpow_mul_natCast hr.le]
    congr 1
    norm_num
    ring
  rwa [heq] at hh

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.line_norms, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowDensity.lean:30-34, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open scoped BigOperators
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Lines of `J₀` have unit normals and base points of norm at most `4`. -/
theorem Config.line_norms (H : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb) {j : E2 × E2}
    (hj : j ∈ J₀) : ‖j.2‖ = 1 ∧ ‖j.1‖ ≤ 4 := by
  have hjD := H.lines_sub hj
  exact ⟨(H.fail.D_mem j hjD).2, H.fail.P_norm j.1 (H.fail.D_mem j hjD).1⟩

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.coarse_class_mem, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/EnergyGeometry.lean:94-99, lib da2150fe199f.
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

/-- Coarse representatives are still members of the original fine family. -/
theorem Config.coarse_class_mem
    (H : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb)
    {a : ℕ} (ha : a ≤ n) {q : E2 × E2} (hq : q ∈ S) :
    tb a (cls q) ∈ J₀ :=
  H.tubes_sub a (H.tube_mem a ha (cls q) (H.cls_mem q (H.sub hq)))

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.window_line_mem, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowDensity.lean:36-40, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open scoped BigOperators
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The window lines are lines of `J₀`. -/
theorem Config.window_line_mem (H : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb) {a : ℕ}
    (ha : a ≤ n) {j : E2 × E2} (hj : j ∈ S.image (fun q => tb a (cls q))) : j ∈ J₀ := by
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
  exact H.coarse_class_mem ha hq

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.pin_card_le_cube, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/EnergyGeometry.lean:53-71, lib da2150fe199f.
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

/-- Polynomial cardinality bound needed only to absorb the dyadic
second-moment logarithm. -/
theorem Config.pin_card_le_cube
    (H : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb)
    (hr4 : r ≤ 1 / 4) (hε : ε ≤ 1) (hθ : θ ≤ 1) :
    ((S.image Prod.fst).card : ℝ) ≤ r ^ (-3 : ℝ) := by
  have hr := H.fail.r_pos
  have hr1 : r ≤ 1 := by linarith
  have hpow : r ^ (-ε) ≤ r⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
  have h4 : 4 ≤ r⁻¹ := by rw [inv_eq_one_div, le_div_iff₀ hr]; linarith
  calc
    _ ≤ r ^ (-ε) * (4 / r) ^ θ := H.failS.P_card_le (by linarith)
    _ ≤ r ^ (-ε) * (4 / r) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_self_of_one_le (by rw [le_div_iff₀ hr]; linarith) hθ) (by positivity)
    _ ≤ r⁻¹ * (r⁻¹ / r) := by gcongr
    _ = r ^ (-3 : ℝ) := by
      rw [show (-3 : ℝ) = -1 + -1 + -1 by norm_num,
        Real.rpow_add hr, Real.rpow_add hr, Real.rpow_neg_one]
      ring

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.arc_avg_bounds, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowCounts.lean:98-132, lib da2150fe199f.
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

/-- **Arc counts against the average of a reference pin** (`bal_pin_arc`): every occupied
(pin, `palScale j`-arc) holds between `avg / K` and `K · avg` normals, `K = r^(-ε)`. -/
theorem Config.arc_avg_bounds (hC : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb)
    {j : ℕ} (hj : j ≤ n) {p₀ : E2} (hp₀ : p₀ ∈ S.image Prod.fst) :
    ∀ q ∈ S, ((arcNormals (palScale r n j) S q.1 q.2).card : ℝ) ≤
        r ^ (-ε) * arcAvg (palScale r n j) S p₀ ∧
      arcAvg (palScale r n j) S p₀ ≤ r ^ (-ε) * (arcNormals (palScale r n j) S q.1 q.2).card := by
  classical
  intro q hq
  set ρ := palScale r n j with hρ
  have hbal := hC.bal_pin_arc j hj
  obtain ⟨q₀, hq₀S, hq₀p⟩ := Finset.mem_image.mp hp₀
  have hne : (bushOf S p₀).Nonempty := ⟨q₀.2, by rw [mem_bushOf, ← hq₀p]; exact hq₀S⟩
  obtain ⟨⟨e₁, he₁, hle⟩, ⟨e₂, he₂, hge⟩⟩ := exists_arc_le_avg ρ hne
  -- the fiber of a label `(p, e)` of the (pin, arc) map has the size of `arcNormals ρ S p e`
  have hfib : ∀ x ∈ S, ((leafFiber S (fun q => (q.1, arcOf ρ q.2)) x).card : ℝ) =
      (arcNormals ρ S x.1 x.2).card := by
    intro x _
    have := card_arc_fiber ρ S x.1 x.2
    have heq : leafFiber S (fun q => (q.1, arcOf ρ q.2)) x =
        S.filter (fun a => a.1 = x.1 ∧ arcOf ρ a.2 = arcOf ρ x.2) := by
      ext a; simp [leafFiber, Prod.ext_iff]
    rw [heq]; exact_mod_cast this
  have hm₁ : (p₀, e₁) ∈ S := by rw [← mem_bushOf]; exact he₁
  have hm₂ : (p₀, e₂) ∈ S := by rw [← mem_bushOf]; exact he₂
  have h1 := hbal q hq (p₀, e₁) hm₁
  have h2 := hbal (p₀, e₂) hm₂ q hq
  rw [hfib q hq, hfib _ hm₁] at h1
  rw [hfib q hq, hfib _ hm₂] at h2
  have hK : 0 ≤ r ^ (-ε) := Real.rpow_nonneg hC.fail.r_pos.le _
  constructor
  · calc ((arcNormals ρ S q.1 q.2).card : ℝ) ≤ r ^ (-ε) * (arcNormals ρ S p₀ e₁).card := h1
      _ ≤ r ^ (-ε) * arcAvg ρ S p₀ := mul_le_mul_of_nonneg_left hle hK
  · calc arcAvg ρ S p₀ ≤ (arcNormals ρ S p₀ e₂).card := hge
      _ ≤ r ^ (-ε) * (arcNormals ρ S q.1 q.2).card := h2

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.label_facts, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowCounts.lean:26-36, lib da2150fe199f.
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

/-- Norms, memberships and the class geometry of the labels of `S`. -/
theorem Config.label_facts (hC : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb)
    {q : E2 × E2} (hq : q ∈ S) :
    q ∈ D ∧ ‖q.1‖ ≤ 4 ∧ ‖q.2‖ = 1 ∧ cls q ∈ J₀ ∧ ‖(cls q).1‖ ≤ 4 ∧ ‖(cls q).2‖ = 1 ∧
      (|inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
        (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r)) := by
  have hqD := hC.sub hq
  have hcl := hC.cls_mem q hqD
  have hclD := hC.lines_sub hcl
  exact ⟨hqD, hC.fail.P_norm _ (hC.fail.D_mem q hqD).1, (hC.fail.D_mem q hqD).2, hcl,
    hC.fail.P_norm _ (hC.fail.D_mem _ hclD).1, (hC.fail.D_mem _ hclD).2, hC.cls_geo q hqD⟩

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.tube_facts, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowCounts.lean:38-52, lib da2150fe199f.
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

/-- Norms, memberships and geometry of the tubes at a palette index `j ≤ n`. -/
theorem Config.tube_facts (hC : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb)
    {j : ℕ} (hj : j ≤ n) :
    (∀ ℓ ∈ J₀, tb j ℓ ∈ J₁ j) ∧ (∀ ℓ ∈ J₀, tb j ℓ ∈ J₀) ∧ (∀ ℓ ∈ J₀, ‖ℓ.1‖ ≤ 4) ∧
      (∀ k ∈ J₁ j, ‖k.1‖ ≤ 4 ∧ ‖k.2‖ = 1) ∧
      (∀ x ∈ J₁ j, ∀ y ∈ J₁ j, x ≠ y → StripSep (palScale r n j) x y) ∧
      (∀ ℓ ∈ J₀, |inner ℝ (ℓ.1 - (tb j ℓ).1) (tb j ℓ).2| < 9 * palScale r n j ∧
        (dist ℓ.2 (tb j ℓ).2 < palScale r n j ∨ dist ℓ.2 (-(tb j ℓ).2) < palScale r n j)) := by
  have hDn : ∀ q ∈ D, ‖q.1‖ ≤ 4 ∧ ‖q.2‖ = 1 := fun q hq =>
    ⟨hC.fail.P_norm _ (hC.fail.D_mem q hq).1, (hC.fail.D_mem q hq).2⟩
  refine ⟨fun ℓ hℓ => hC.tube_mem j hj ℓ hℓ,
    fun ℓ hℓ => hC.tubes_sub j (hC.tube_mem j hj ℓ hℓ),
    fun ℓ hℓ => (hDn ℓ (hC.lines_sub hℓ)).1,
    fun k hk => hDn k (hC.lines_sub (hC.tubes_sub j hk)),
    hC.tubes_sep j hj, hC.tube_geo j hj⟩

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush
