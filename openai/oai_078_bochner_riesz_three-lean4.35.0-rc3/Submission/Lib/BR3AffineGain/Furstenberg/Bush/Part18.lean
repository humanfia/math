-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Bush/Part18.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part17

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
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.palScale_pos, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/PaletteArithmetic.lean:44-45, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
section Palette
variable {r : ℝ} {n : ℕ}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem palScale_pos (hr : 0 < r) (i : ℕ) : 0 < palScale r n i :=
  Real.rpow_pos_of_pos (palBase_pos hr) _

end Palette
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.coarse_class_geo, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/EnergyWeights.lean:62-72, lib da2150fe199f.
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

theorem HighConfig.coarse_class_geo
    (H : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb)
    (hr1 : r < 1) (hn : 0 < n) {a : ℕ} (ha : a ≤ n)
    {q : E2 × E2} (hq : q ∈ S) :
    |inner ℝ (q.1 - (tb a (cls q)).1) (tb a (cls q)).2| < 32 * palScale r n a ∧
    (dist q.2 (tb a (cls q)).2 < 2 * palScale r n a ∨
      dist q.2 (-(tb a (cls q)).2) < 2 * palScale r n a) := by
  refine ⟨?_, H.coarse_class_angle hr1 hn ha hq⟩
  have hh := H.coarse_class_incidence hr1 hn ha hq
  have hR := palScale_pos (n := n) H.fail.r_pos a
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.coarse_classes_subset, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/EnergyWeights.lean:16-23, lib da2150fe199f.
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

/-- The actual coarse representative family lies in the separated family
chosen at that palette scale. -/
theorem HighConfig.coarse_classes_subset
    (H : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb) {a : ℕ} (ha : a ≤ n) :
    S.image (fun q => tb a (cls q)) ⊆ J₁ a := by
  intro j hj
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
  exact H.tube_mem a ha (cls q) (H.cls_mem q (H.sub hq))

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.coarse_classes_norm, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/EnergyWeights.lean:25-30, lib da2150fe199f.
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

theorem HighConfig.coarse_classes_norm
    (H : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb) {a : ℕ} (ha : a ≤ n)
    {j : E2 × E2} (hj : j ∈ S.image (fun q => tb a (cls q))) :
    ‖j.1‖ ≤ 4 ∧ ‖j.2‖ = 1 := by
  have hjD := H.lines_sub (H.tubes_sub a (H.coarse_classes_subset ha hj))
  exact ⟨H.fail.P_norm j.1 (H.fail.D_mem j hjD).1, (H.fail.D_mem j hjD).2⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.coarse_classes_sep, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/EnergyWeights.lean:32-38, lib da2150fe199f.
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

theorem HighConfig.coarse_classes_sep
    (H : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb) {a : ℕ} (ha : a ≤ n)
    {j j' : E2 × E2} (hj : j ∈ S.image (fun q => tb a (cls q)))
    (hj' : j' ∈ S.image (fun q => tb a (cls q))) (hne : j ≠ j') :
    StripSep (palScale r n a) j j' :=
  H.tubes_sep a ha j (H.coarse_classes_subset ha hj) j'
    (H.coarse_classes_subset ha hj') hne

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nsp_full_counted_hierarchy.branchFiber, obligation o058, Submission/Obl/wz_nsp_full_counted_hierarchy/BranchBalance.lean:8-11, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_nsp_full_counted_hierarchy
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open scoped BigOperators ENNReal
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The occupied children of the parent containing a leaf. -/
noncomputable def branchFiber {α β γ : Type*} [DecidableEq α] [DecidableEq γ]
    (S : Finset α) (p : α → β) (q : α → γ) (i : α) : Finset γ :=
  (leafFiber S p i).image q

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_nsp_full_counted_hierarchy


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nsp_full_counted_hierarchy.leaf_card_eq_sum_child_cards, obligation o058, Submission/Obl/wz_nsp_full_counted_hierarchy/BranchBalance.lean:13-36, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_nsp_full_counted_hierarchy
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open scoped BigOperators ENNReal
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Partition a parent leaf fiber into its occupied child fibers. -/
theorem leaf_card_eq_sum_child_cards {α β γ : Type*} [DecidableEq α] [DecidableEq γ]
    (S : Finset α) (p : α → β) (q : α → γ)
    (hpq : ∀ a b, q a = q b → p a = p b) (i : α) :
    (leafFiber S p i).card =
      ∑ b ∈ branchFiber S p q i, (S.filter fun a => q a = b).card := by
  classical
  have hmaps : ∀ a ∈ leafFiber S p i, q a ∈ branchFiber S p q i := by
    intro a ha
    exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
  have hs := Finset.card_eq_sum_card_fiberwise hmaps
  apply hs.trans
  apply Finset.sum_congr rfl
  intro b hb
  apply congrArg Finset.card
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨haS, hpa⟩ := Finset.mem_filter.mp ha
  ext c
  simp only [Finset.mem_filter, leafFiber]
  constructor
  · rintro ⟨⟨hc, _⟩, hq⟩
    exact ⟨hc, hq⟩
  · rintro ⟨hc, hq⟩
    exact ⟨⟨hc, (hpq c a hq).trans hpa⟩, hq⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_nsp_full_counted_hierarchy


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_tower_balanced_refinement.leafFiber_pos, obligation o036, Submission/Obl/wz_tower_balanced_refinement/Regularize.lean:44-47, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open scoped ENNReal
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma leafFiber_pos {α β : Type*} [DecidableEq α]
    {S : Finset α} (p : α → β) {i : α} (hi : i ∈ S) : 0 < (leafFiber S p i).card := by
  apply Finset.card_pos.mpr
  exact ⟨i, by simp [leafFiber, hi]⟩

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nsp_full_counted_hierarchy.branch_balance_of_leaf_balance, obligation o058, Submission/Obl/wz_nsp_full_counted_hierarchy/BranchBalance.lean:38-95, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_nsp_full_counted_hierarchy
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open scoped BigOperators ENNReal
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Balancing leaf counts at two consecutive levels balances immediate
branching, with the square of the leaf-count ratio. -/
theorem branch_balance_of_leaf_balance {α β γ : Type*} [DecidableEq α] [DecidableEq γ]
    (S : Finset α) (p : α → β) (q : α → γ) {R : ℝ} (hR : 0 ≤ R)
    (hpq : ∀ a b, q a = q b → p a = p b)
    (hp : Balanced S p R) (hq : Balanced S q R) :
    ∀ i ∈ S, ∀ j ∈ S,
      ((branchFiber S p q i).card : ℝ) ≤ R ^ 2 * (branchFiber S p q j).card := by
  classical
  intro i hi j hj
  obtain ⟨t, ht, htmin⟩ := Finset.exists_min_image S (fun a => (leafFiber S q a).card) ⟨i, hi⟩
  let d : ℝ := (leafFiber S q t).card
  have hd : 0 < d := by
    dsimp only [d]
    exact_mod_cast leafFiber_pos q ht
  have hb (i : α) (hi : i ∈ S) :
      ((branchFiber S p q i).card : ℝ) * d ≤ (leafFiber S p i).card ∧
      (leafFiber S p i).card ≤ R * ((branchFiber S p q i).card * d) := by
    have he := leaf_card_eq_sum_child_cards S p q hpq i
    have hlow : ∀ b ∈ branchFiber S p q i,
        d ≤ ((S.filter fun a => q a = b).card : ℝ) := by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      have hh : (leafFiber S q t).card ≤ (leafFiber S q a).card :=
        htmin a (Finset.mem_filter.mp ha).1
      have hf : (S.filter fun b => q b = q a) = leafFiber S q a := by
        ext b
        simp [leafFiber]
      rw [hf]
      exact Nat.cast_le.mpr hh
    have hhigh : ∀ b ∈ branchFiber S p q i,
        ((S.filter fun a => q a = b).card : ℝ) ≤ R * d := by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      have hf : (S.filter fun b => q b = q a) = leafFiber S q a := by
        ext b
        simp [leafFiber]
      rw [hf]
      exact hq a (Finset.mem_filter.mp ha).1 t ht
    have hel : ((leafFiber S p i).card : ℝ) =
        ∑ b ∈ branchFiber S p q i, ((S.filter fun a => q a = b).card : ℝ) := by
      exact_mod_cast he
    constructor
    · rw [hel]
      simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hlow
    · rw [hel]
      have hh := Finset.sum_le_sum hhigh
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_left_comm] using hh
  have hi' := hb i hi
  have hj' := hb j hj
  have hparent := hp i hi j hj
  apply le_of_mul_le_mul_right (a := d)
  · calc
      ((branchFiber S p q i).card : ℝ) * d ≤ (leafFiber S p i).card := hi'.1
      _ ≤ R * (leafFiber S p j).card := hparent
      _ ≤ R * (R * ((branchFiber S p q j).card * d)) := mul_le_mul_of_nonneg_left hj'.2 hR
      _ = (R ^ 2 * (branchFiber S p q j).card) * d := by ring
  · exact hd

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_nsp_full_counted_hierarchy


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Multiscale.balanced_image, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Multiscale/BalancedQuotients.lean:11-30, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_nsp_full_counted_hierarchy
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Balancing both levels of a quotient balances the resulting coarse fibers. -/
theorem balanced_image {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (S : Finset α) (q : α → β) (p : β → γ) {K : ℝ} (hK : 0 ≤ K)
    (hq : Balanced S q K) (hp : Balanced S (p ∘ q) K) :
    Balanced (S.image q) p (K ^ 2) := by
  classical
  have heq (x : α) : branchFiber S (p ∘ q) q x = leafFiber (S.image q) p (q x) := by
    ext b
    simp only [branchFiber, leafFiber, Finset.mem_image, Finset.mem_filter, Function.comp_apply]
    constructor
    · rintro ⟨a, ⟨ha, hap⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, hap⟩
    · rintro ⟨⟨a, ha, rfl⟩, hap⟩
      exact ⟨a, ⟨ha, hap⟩, rfl⟩
  intro a ha b hb
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  rw [← heq x, ← heq y]
  exact branch_balance_of_leaf_balance S (p ∘ q) q hK
    (fun _ _ h => congrArg p h) hp hq x hx y hy

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.pin_cell_balanced, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/EnergyGeometry.lean:17-29, lib da2150fe199f.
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

/-- Label balance in bushes and cells gives balance of the distinct pins. -/
theorem HighConfig.pin_cell_balanced
    (H : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb) {i : ℕ} (hi : i ≤ n) :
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

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_normalized_projection_coarse_fine.balanced_fiber_card_bounds, obligation o052, Submission/Obl/wz_normalized_projection_coarse_fine/UniformFibers.lean:9-42, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine
open Finset
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Balanced fibers compare each occupied cell with the total count. -/
lemma balanced_fiber_card_bounds {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (p : α → β) {R : ℝ} (hbal : Balanced S p R)
    {i : α} (hi : i ∈ S) :
    ((S.image p).card : ℝ) * (leafFiber S p i).card ≤ R * S.card ∧
      (S.card : ℝ) ≤ R * (S.image p).card * (leafFiber S p i).card := by
  classical
  have hsum : (S.card : ℝ) = ∑ y ∈ S.image p, ((S.filter (fun j => p j = y)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image p S
  constructor
  · calc
      _ = ∑ _y ∈ S.image p, ((leafFiber S p i).card : ℝ) := by simp
      _ ≤ ∑ y ∈ S.image p, R * ((S.filter (fun j => p j = y)).card : ℝ) := by
        apply Finset.sum_le_sum
        intro y hy
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
        have hfiber : S.filter (fun a => p a = p j) = leafFiber S p j := by
          ext a
          simp [leafFiber]
        rw [hfiber]
        exact hbal i hi j hj
      _ = R * S.card := by rw [← Finset.mul_sum, ← hsum]
  · calc
      (S.card : ℝ) = ∑ y ∈ S.image p, ((S.filter (fun j => p j = y)).card : ℝ) := hsum
      _ ≤ ∑ _y ∈ S.image p, R * ((leafFiber S p i).card : ℝ) := by
        apply Finset.sum_le_sum
        intro y hy
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
        have hfiber : S.filter (fun a => p a = p j) = leafFiber S p j := by
          ext a
          simp [leafFiber]
        rw [hfiber]
        exact hbal j hj i hi
      _ = _ := by simp; ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Multiscale.balanced_image_filter_counts, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Multiscale/BalancedQuotients.lean:32-88, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_nsp_full_counted_hierarchy
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A balanced quotient preserves the relative size of every union of fibers,
up to the balancing factor. Both inequalities avoid division. -/
theorem balanced_image_filter_counts {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (q : α → β) {K : ℝ} (hbal : Balanced S q K)
    (P : β → Prop) [DecidablePred P] :
    (S.card : ℝ) * ((S.image q).filter P).card ≤
      K * (S.image q).card * (S.filter (fun a => P (q a))).card ∧
    ((S.image q).card : ℝ) * (S.filter (fun a => P (q a))).card ≤
      K * S.card * ((S.image q).filter P).card := by
  classical
  let U := (S.image q).filter P
  let V := S.filter (fun a => P (q a))
  have hvimage : V.image q = U := by
    ext b
    simp only [V, U, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨a, ⟨ha, hp⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, hp⟩
    · rintro ⟨⟨a, ha, rfl⟩, hp⟩
      exact ⟨a, ⟨ha, hp⟩, rfl⟩
  have hsum : (V.card : ℝ) = ∑ b ∈ U, ((S.filter (fun a => q a = b)).card : ℝ) := by
    have hh : (V.card : ℝ) = ∑ b ∈ V.image q, ((V.filter (fun a => q a = b)).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_image q V
    rw [hvimage] at hh
    rw [hh]
    apply Finset.sum_congr rfl
    intro b hb
    have hPb := (Finset.mem_filter.mp hb).2
    congr 2
    ext a
    simp only [V, Finset.mem_filter]
    constructor
    · rintro ⟨⟨ha, _⟩, heq⟩
      exact ⟨ha, heq⟩
    · rintro ⟨ha, heq⟩
      exact ⟨⟨ha, by rwa [heq]⟩, heq⟩
  have hbounds (b : β) (hb : b ∈ U) :
      ((S.image q).card : ℝ) * (S.filter (fun a => q a = b)).card ≤ K * S.card ∧
      (S.card : ℝ) ≤ K * (S.image q).card * (S.filter (fun a => q a = b)).card := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hb).1
    have heq : S.filter (fun x => q x = q a) = leafFiber S q a := by
      ext x
      simp [leafFiber]
    rw [heq]
    exact balanced_fiber_card_bounds S q hbal ha
  constructor
  · calc
      (S.card : ℝ) * U.card = ∑ _b ∈ U, (S.card : ℝ) := by simp [mul_comm]
      _ ≤ ∑ b ∈ U, K * (S.image q).card * ((S.filter (fun a => q a = b)).card : ℝ) :=
        Finset.sum_le_sum fun b hb => (hbounds b hb).2
      _ = K * (S.image q).card * V.card := by rw [hsum, Finset.mul_sum]
  · calc
      ((S.image q).card : ℝ) * V.card =
          ∑ b ∈ U, ((S.image q).card : ℝ) * (S.filter (fun a => q a = b)).card := by
        rw [hsum, Finset.mul_sum]
      _ ≤ ∑ _b ∈ U, K * (S.card : ℝ) := Finset.sum_le_sum fun b hb => (hbounds b hb).1
      _ = K * S.card * U.card := by simp [mul_comm, mul_left_comm]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Multiscale.balanced_subset_card_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Multiscale/BalancedCells.lean:11-28, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A subset of a balanced family is bounded by the number of fibers it
meets, with the normalized original mass as its unit. -/
theorem balanced_subset_card_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S U : Finset α) (q : α → β) {K : ℝ}
    (hUS : U ⊆ S) (hbal : Balanced S q K) :
    ((S.image q).card : ℝ) * U.card ≤ K * S.card * (U.image q).card := by
  classical
  have hsub : U ⊆ S.filter (fun a => q a ∈ U.image q) := by
    intro a ha
    exact Finset.mem_filter.mpr ⟨hUS ha, Finset.mem_image_of_mem q ha⟩
  have heq : (S.image q).filter (fun b => b ∈ U.image q) = U.image q := by
    ext b
    simp only [Finset.mem_filter]
    exact and_iff_right_of_imp (fun hb => Finset.image_subset_image hUS hb)
  have hh := (balanced_image_filter_counts S q hbal (fun b => b ∈ U.image q)).2
  rw [heq] at hh
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card hsub))
    (Nat.cast_nonneg _)).trans hh

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Multiscale.gridCell, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Multiscale/BalancedCells.lean:30-31, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The square cell map used by the regularized configuration. -/
noncomputable def gridCell (Δ : ℝ) (p : E2) : ℤ × ℤ := (⌊p 0 / Δ⌋, ⌊p 1 / Δ⌋)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Multiscale.floor_interval_card, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Multiscale/BalancedCells.lean:34-44, lib da2150fe199f.
-- Adapted from workspace o157/x0675 High/Profiles.lean, floor_range_card.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Floor labels of an interval cost at most its length plus two. -/
theorem floor_interval_card {a b : ℝ} (hab : a ≤ b) :
    ((Finset.Icc ⌊a⌋ ⌊b⌋).card : ℝ) ≤ b - a + 2 := by
  have hmono : ⌊a⌋ ≤ ⌊b⌋ := Int.floor_le_floor hab
  rw [Int.card_Icc]
  have hnn : (0 : ℤ) ≤ ⌊b⌋ + 1 - ⌊a⌋ := by omega
  have heq : (((⌊b⌋ + 1 - ⌊a⌋).toNat : ℕ) : ℝ) =
      ((⌊b⌋ + 1 - ⌊a⌋ : ℤ) : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnn
  rw [heq]
  push_cast
  linarith [Int.floor_le b, Int.lt_floor_add_one a]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Multiscale.gridCell_ball_card, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Multiscale/BalancedCells.lean:46-79, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A Euclidean ball meets only the expected number of square-grid cells. -/
theorem gridCell_ball_card (P : Finset E2) (x : E2) {Δ ρ : ℝ}
    (hΔ : 0 < Δ) (hρ : 0 ≤ ρ) :
    (((P.filter (fun p => dist p x ≤ ρ)).image (gridCell Δ)).card : ℝ) ≤
      (2 * ρ / Δ + 2) ^ 2 := by
  classical
  let I (i : Fin 2) := Finset.Icc ⌊(x i - ρ) / Δ⌋ ⌊(x i + ρ) / Δ⌋
  have hsub : (P.filter (fun p => dist p x ≤ ρ)).image (gridCell Δ) ⊆ I 0 ×ˢ I 1 := by
    intro c hc
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
    have hpρ := (Finset.mem_filter.mp hp).2
    have hcoord : ∀ i : Fin 2, x i - ρ ≤ p i ∧ p i ≤ x i + ρ := by
      intro i
      have hh := PiLp.norm_apply_le (p - x) i
      simp only [PiLp.sub_apply, Real.norm_eq_abs] at hh
      have hdist : ‖p - x‖ ≤ ρ := by simpa only [dist_eq_norm] using hpρ
      have habs : |p i - x i| ≤ ρ := hh.trans hdist
      constructor <;> linarith [(abs_le.mp habs).1, (abs_le.mp habs).2]
    apply Finset.mem_product.mpr
    constructor <;> apply Finset.mem_Icc.mpr
    · exact ⟨Int.floor_le_floor (div_le_div_of_nonneg_right (hcoord 0).1 hΔ.le),
        Int.floor_le_floor (div_le_div_of_nonneg_right (hcoord 0).2 hΔ.le)⟩
    · exact ⟨Int.floor_le_floor (div_le_div_of_nonneg_right (hcoord 1).1 hΔ.le),
        Int.floor_le_floor (div_le_div_of_nonneg_right (hcoord 1).2 hΔ.le)⟩
  have hI : ∀ i : Fin 2, ((I i).card : ℝ) ≤ 2 * ρ / Δ + 2 := by
    intro i
    have hh := floor_interval_card (show (x i - ρ) / Δ ≤ (x i + ρ) / Δ by gcongr; linarith)
    convert hh using 1 <;> dsimp [I] <;> ring
  calc
    _ ≤ ((I 0 ×ˢ I 1).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ = ((I 0).card : ℝ) * (I 1).card := by rw [Finset.card_product, Nat.cast_mul]
    _ ≤ (2 * ρ / Δ + 2) * (2 * ρ / Δ + 2) :=
      mul_le_mul (hI 0) (hI 1) (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Multiscale.balanced_grid_ball_count, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Multiscale/BalancedCells.lean:81-97, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Balance converts the number of occupied grid cells into an upper
bound on every point-ball count. This is the point-profile energy input. -/
theorem balanced_grid_ball_count (P : Finset E2) (hP : P.Nonempty) (x : E2)
    {Δ ρ K : ℝ} (hΔ : 0 < Δ) (hρ : 0 ≤ ρ) (hK : 0 ≤ K)
    (hbal : Balanced P (gridCell Δ) K) :
    ((P.filter (fun p => dist p x ≤ ρ)).card : ℝ) ≤
      K * (2 * ρ / Δ + 2) ^ 2 * P.card / (P.image (gridCell Δ)).card := by
  have hpos : (0 : ℝ) < (P.image (gridCell Δ)).card :=
    Nat.cast_pos.mpr (hP.image _).card_pos
  rw [le_div_iff₀ hpos, mul_comm]
  have hh := balanced_subset_card_le P (P.filter (fun p => dist p x ≤ ρ)) (gridCell Δ)
    (Finset.filter_subset _ _) hbal
  calc
    _ ≤ K * P.card * ((P.filter (fun p => dist p x ≤ ρ)).image (gridCell Δ)).card := hh
    _ ≤ K * P.card * (2 * ρ / Δ + 2) ^ 2 :=
      mul_le_mul_of_nonneg_left (gridCell_ball_card P x hΔ hρ) (by positivity)
    _ = _ := by ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.point_ball_count, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/EnergyGeometry.lean:73-92, lib da2150fe199f.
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

/-- The concrete point-ball count required by the reflected energy
palette, expressed using the measured number of occupied cells. -/
theorem HighConfig.point_ball_count
    (H : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb) {i : ℕ} (hi : i ≤ n)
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

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.bush_subset_mass_global, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/AngularMass.lean:13-42, lib da2150fe199f.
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

/-- Joint pin/map balance bounds a subset of any bush using the fiber
average in a single reference bush. -/
theorem bush_subset_mass_global {Y : Type*} [DecidableEq Y]
    (D : Finset (E2 × E2)) (f : E2 × E2 → Y) {K : ℝ}
    (hbal : Balanced D (fun q => (q.1, f q)) K)
    (p₀ p : E2) (Q : Finset E2) (hQ : Q ⊆ bushOf D p) :
    (Q.card : ℝ) * ((bushOf D p₀).image fun e => f (p₀, e)).card ≤
      K * (bushOf D p₀).card * (Q.image fun e => f (p, e)).card := by
  have hsum : (Q.card : ℝ) = ∑ y ∈ Q.image (fun e => f (p, e)),
      ((Q.filter fun e => f (p, e) = y).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image (fun e => f (p, e)) Q
  rw [hsum, Finset.sum_mul]
  calc
    _ ≤ ∑ _y ∈ Q.image (fun e => f (p, e)), K * ((bushOf D p₀).card : ℝ) := by
      apply Finset.sum_le_sum
      intro y hy
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
      have hpe : (p, e) ∈ D := mem_bushOf.mp (hQ he)
      have hb := (pin_fiber_global_bounds D f hbal p₀ hpe).1
      have hfib : (leafFiber D (fun q => (q.1, f q)) (p, e)).card =
          ((bushOf D p).filter fun u => f (p, u) = f (p, e)).card := by
        simp only [leafFiber, Prod.mk.injEq]
        convert pin_map_fiber_card D f p (f (p, e)) using 1 <;>
          congr 1 <;> ext z <;> simp only [Finset.mem_filter]
      rw [hfib] at hb
      have hc : ((Q.filter fun u => f (p, u) = f (p, e)).card : ℝ) ≤
          (((bushOf D p).filter fun u => f (p, u) = f (p, e)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.monotone_filter_left _ hQ))
      exact (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)).trans (by nlinarith only [hb])
    _ = _ := by simp [mul_comm, mul_left_comm]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.floor_range_card, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Profiles.lean:26-48, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Integer points of an interval of length `L` (in units of `ρ'`). -/
theorem floor_range_card {a ρ ρ' : ℝ} (hρ' : 0 < ρ') (hρ : 0 < ρ) :
    ((Finset.Icc ⌊a / ρ'⌋ ⌊(a + ρ) / ρ'⌋).card : ℝ) ≤ ρ / ρ' + 2 := by
  rw [Int.card_Icc]
  have h1 := Int.floor_le (a / ρ')
  have h2 := Int.lt_floor_add_one (a / ρ')
  have h3 := Int.floor_le ((a + ρ) / ρ')
  have h4 := Int.lt_floor_add_one ((a + ρ) / ρ')
  have hdiv : (a + ρ) / ρ' = a / ρ' + ρ / ρ' := by rw [add_div]
  have hcast : ((⌊(a + ρ) / ρ'⌋ + 1 - ⌊a / ρ'⌋).toNat : ℝ) ≤
      ((⌊(a + ρ) / ρ'⌋ + 1 - ⌊a / ρ'⌋ : ℤ) : ℝ) + 0 := by
    rw [add_zero]
    have hnn : (0 : ℤ) ≤ ⌊(a + ρ) / ρ'⌋ + 1 - ⌊a / ρ'⌋ := by
      have : ⌊a / ρ'⌋ ≤ ⌊(a + ρ) / ρ'⌋ := Int.floor_le_floor (by
        rw [hdiv]; have : 0 < ρ / ρ' := div_pos hρ hρ'; linarith)
      omega
    exact_mod_cast (Int.toNat_of_nonneg hnn).le
  calc ((⌊(a + ρ) / ρ'⌋ + 1 - ⌊a / ρ'⌋).toNat : ℝ)
      ≤ ((⌊(a + ρ) / ρ'⌋ + 1 - ⌊a / ρ'⌋ : ℤ) : ℝ) := by linarith
    _ = (⌊(a + ρ) / ρ'⌋ : ℝ) + 1 - ⌊a / ρ'⌋ := by push_cast; ring
    _ ≤ ρ / ρ' + 2 := by
        have h3' : (⌊(a + ρ) / ρ'⌋ : ℝ) ≤ a / ρ' + ρ / ρ' := by rw [← hdiv]; exact Int.floor_le _
        linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.cell_count_ball, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/GridCounts.lean:12-42, lib da2150fe199f.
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

/-- A Euclidean ball meets only a bounded number of grid squares. -/
theorem cell_count_ball (Q : Finset E2) {σ θ : ℝ} (hσ : 0 < σ) (hθ : 0 < θ)
    (x : E2) (hQ : ∀ q ∈ Q, dist q x ≤ θ) :
    ((Q.image (cellOf σ)).card : ℝ) ≤ (2 * θ / σ + 2) ^ 2 := by
  let I (i : Fin 2) := Finset.Icc ⌊(x i - θ) / σ⌋ ⌊(x i - θ + 2 * θ) / σ⌋
  have hsub : Q.image (cellOf σ) ⊆ I 0 ×ˢ I 1 := by
    intro c hc
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hc
    have hcoord (i : Fin 2) : |q i - x i| ≤ θ := by
      have hh := PiLp.norm_apply_le (q - x) i
      change |q i - x i| ≤ ‖q - x‖ at hh
      exact hh.trans (by simpa only [dist_eq_norm] using hQ q hq)
    have hi (i : Fin 2) : ⌊q i / σ⌋ ∈ I i := by
      apply Finset.mem_Icc.mpr
      constructor
      · apply Int.floor_le_floor
        apply div_le_div_of_nonneg_right _ hσ.le
        linarith [(abs_le.mp (hcoord i)).1]
      · apply Int.floor_le_floor
        apply div_le_div_of_nonneg_right _ hσ.le
        linarith [(abs_le.mp (hcoord i)).2]
    exact Finset.mem_product.mpr ⟨hi 0, hi 1⟩
  have hi (i : Fin 2) : ((I i).card : ℝ) ≤ 2 * θ / σ + 2 :=
    floor_range_card hσ (by positivity : 0 < 2 * θ)
  calc
    ((Q.image (cellOf σ)).card : ℝ) ≤ ((I 0 ×ˢ I 1).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ = ((I 0).card : ℝ) * (I 1).card := by rw [Finset.card_product, Nat.cast_mul]
    _ ≤ (2 * θ / σ + 2) * (2 * θ / σ + 2) :=
      mul_le_mul (hi 0) (hi 1) (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.bush_ball_global, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/AngularMass.lean:44-55, lib da2150fe199f.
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

/-- Arbitrary-radius cap counts from one reference angular profile. -/
theorem bush_ball_global (D : Finset (E2 × E2)) {σ θ K : ℝ}
    (hσ : 0 < σ) (hθ : 0 < θ) (hK : 0 ≤ K)
    (hbal : Balanced D (fun q => (q.1, arcOf σ q.2)) K) (p₀ p u : E2) :
    (((bushOf D p).filter fun e => dist e u ≤ θ).card : ℝ) *
      ((bushOf D p₀).image (arcOf σ)).card ≤
        K * (bushOf D p₀).card * (2 * θ / σ + 2) ^ 2 := by
  let Q := (bushOf D p).filter fun e => dist e u ≤ θ
  have hmass := bush_subset_mass_global D (fun q => arcOf σ q.2) hbal p₀ p Q
    (Finset.filter_subset _ _)
  have hgrid := cell_count_ball Q hσ hθ u (fun e he => (Finset.mem_filter.mp he).2)
  exact hmass.trans (mul_le_mul_of_nonneg_left hgrid (mul_nonneg hK (Nat.cast_nonneg _)))

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.cellCount_pos, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Profiles.lean:190-192, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem cellCount_pos {Q : Finset E2} (hQ : Q.Nonempty) (ρ : ℝ) : 0 < cellCount Q ρ := by
  unfold cellCount
  exact Finset.card_pos.mpr (hQ.image _)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.palScale_reflection, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/PaletteCaps.lean:10-23, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Reflection of palette indices is exact up to one factor of the base. -/
theorem palScale_reflection {r : ℝ} {n a i : ℕ} (hr : 0 < r) (hi : i ≤ a) :
    palScale r n a / palScale r n (i + 1) = palBase r n * palScale r n (a - i) := by
  have hB := palBase_pos (n := n) hr
  unfold palScale
  rw [← Real.rpow_sub hB]
  calc
    _ = palBase r n ^ ((1 : ℝ) + -((a - i : ℕ) : ℝ)) := by
      congr 1
      push_cast [Nat.cast_sub hi]
      ring
    _ = palBase r n ^ (1 : ℝ) * palBase r n ^ (-((a - i : ℕ) : ℝ)) :=
      Real.rpow_add hB _ _
    _ = _ := by rw [Real.rpow_one]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.reflected_cap_radius_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/PaletteCaps.lean:25-45, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The angular radius in the distance-shell estimate is no larger than
a fixed constant times the next reflected palette scale. -/
theorem reflected_cap_radius_le {r : ℝ} {n a i : ℕ}
    (hr : 0 < r) (hr1 : r < 1) (hn : 0 < n) (hi : i ≤ a) :
    Columns.paletteCapRadius (2 * palScale r n a) (fun j => 2 * palScale r n j) a i ≤
      300 * palBase r n * palScale r n (a - i) := by
  have hB := palBase_gt_one hr hr1 hn
  have hR := palScale_pos (n := n) hr a
  have hσ := palScale_pos (n := n) hr (a - i)
  unfold Columns.paletteCapRadius
  split_ifs with hia
  · subst i
    simp only [Nat.sub_self, palScale, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one]
    linarith
  · have hρ := palScale_pos (n := n) hr (i + 1)
    calc
      _ ≤ 288 * (2 * palScale r n a) / (2 * palScale r n (i + 1)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (le_max_left _ _)
      _ = 288 * (palScale r n a / palScale r n (i + 1)) := by ring
      _ = 288 * (palBase r n * palScale r n (a - i)) := by rw [palScale_reflection hr hi]
      _ ≤ _ := by nlinarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.reflected_cap_radius_pos, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/PaletteCaps.lean:47-54, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem reflected_cap_radius_pos {r : ℝ} {n a i : ℕ} (hr : 0 < r) :
    0 < Columns.paletteCapRadius (2 * palScale r n a) (fun j => 2 * palScale r n j) a i := by
  have hR := palScale_pos (n := n) hr a
  unfold Columns.paletteCapRadius
  split_ifs
  · norm_num
  · apply div_pos (by positivity)
    exact lt_of_lt_of_le (by positivity) (le_max_right _ _)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.reflected_cap_count, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/PaletteCaps.lean:60-96, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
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
theorem HighConfig.reflected_cap_count
    (H : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb)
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

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.cell_energy_count, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CellEnergyCount.lean:14-99, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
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
theorem HighConfig.cell_energy_count
    (H : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb)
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

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.balanced_cell_fiber_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/TubeWeights.lean:147-169, lib da2150fe199f.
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

/-- Every fiber of a balanced partition has at most its average times K. -/
theorem balanced_cell_fiber_le {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (P : Finset X) (f : X → Y) {K : ℝ} (hK : 0 ≤ K)
    (hP : P.Nonempty) (hbal : Balanced P f K) (c : Y) :
    ((P.filter fun p => f p = c).card : ℝ) ≤ K * P.card / (P.image f).card := by
  have hN : (0 : ℝ) < (P.image f).card := Nat.cast_pos.mpr (hP.image f).card_pos
  by_cases hc : c ∈ P.image f
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
    have hh := (Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine.balanced_fiber_card_bounds
      P f hbal hp).1
    rw [le_div_iff₀ hN]
    have heq : leafFiber P f p = P.filter (fun x => f x = f p) := by
      ext x
      simp only [leafFiber, Finset.mem_filter]
    rw [heq] at hh
    nlinarith only [hh]
  · have he : P.filter (fun p => f p = c) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp, hpc⟩ := Finset.mem_filter.mp hp
      exact hc (Finset.mem_image.mpr ⟨p, hp, hpc⟩)
    rw [he, Finset.card_empty, Nat.cast_zero]
    positivity

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.cell_incidence_mass_eq, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/PrunedEnergy.lean:9-25, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open scoped BigOperators
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Count the incidences in one cell by their pins instead of their classes. -/
theorem cell_incidence_mass_eq {ι : Type*} [DecidableEq ι]
    (D J : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2)
    (U : Finset E2) (cell : E2 → ι) (c : ι) :
    (∑ j ∈ J, ((cellPins D cls U cell j c).card : ℝ)) =
      ∑ p ∈ U.filter (fun p => cell p = c),
        ((J.filter (fun j => p ∈ pinsOf D cls j)).card : ℝ) := by
  classical
  have heq : ∀ j, cellPins D cls U cell j c =
      (U.filter (fun p => cell p = c)).filter (fun p => p ∈ pinsOf D cls j) := by
    intro j
    ext p
    simp only [cellPins, Finset.mem_filter, Finset.mem_inter]
    tauto
  simp_rw [heq, Finset.card_filter]
  push_cast
  exact Finset.sum_comm

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.cell_incidence_mass_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/PrunedEnergy.lean:27-41, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open scoped BigOperators
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A cell has at most its pin count times the largest degree of a pin. -/
theorem cell_incidence_mass_le {ι : Type*} [DecidableEq ι]
    (D J : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2)
    (U : Finset E2) (cell : E2 → ι) (c : ι) {n M : ℝ} (hM : 0 ≤ M)
    (hn : ((U.filter (fun p => cell p = c)).card : ℝ) ≤ n)
    (hpin : ∀ p ∈ U.filter (fun p => cell p = c),
      ((J.filter (fun j => p ∈ pinsOf D cls j)).card : ℝ) ≤ M) :
    (∑ j ∈ J, ((cellPins D cls U cell j c).card : ℝ)) ≤ n * M := by
  rw [cell_incidence_mass_eq]
  calc
    (∑ p ∈ U.filter (fun p => cell p = c),
        ((J.filter (fun j => p ∈ pinsOf D cls j)).card : ℝ)) ≤
        ∑ _p ∈ U.filter (fun p => cell p = c), M := Finset.sum_le_sum hpin
    _ = ((U.filter (fun p => cell p = c)).card : ℝ) * M := by simp
    _ ≤ n * M := mul_le_mul_of_nonneg_right hn hM

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.pin_class_mass_bound, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/TubeWeights.lean:26-50, lib da2150fe199f.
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

/-- Counting classes from below by the disjoint normal fibers over a pin. -/
theorem pin_class_mass_bound (D J : Finset (E2 × E2))
    (cls : E2 × E2 → E2 × E2) (p : E2) {m : ℝ}
    (hmin : ∀ j ∈ J, p ∈ pinsOf D cls j →
      m ≤ (((bushOf D p).filter fun e => cls (p, e) = j).card : ℝ)) :
    m * ((J.filter fun j => p ∈ pinsOf D cls j).card : ℝ) ≤
      ((bushOf D p).filter fun e => cls (p, e) ∈ J).card := by
  let C := J.filter fun j => p ∈ pinsOf D cls j
  let F (j : E2 × E2) := (bushOf D p).filter fun e => cls (p, e) = j
  have hdisj : (C : Set (E2 × E2)).PairwiseDisjoint F := by
    intro j hj j' hj' hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro e he he'
    exact hne ((Finset.mem_filter.mp he).2.symm.trans (Finset.mem_filter.mp he').2)
  have hsub : C.biUnion F ⊆ (bushOf D p).filter fun e => cls (p, e) ∈ J := by
    intro e he
    obtain ⟨j, hj, he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨heD, hec⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨heD, hec ▸ (Finset.mem_filter.mp hj).1⟩
  calc
    m * (C.card : ℝ) = ∑ _j ∈ C, m := by simp [mul_comm]
    _ ≤ ∑ j ∈ C, ((F j).card : ℝ) :=
      Finset.sum_le_sum fun j hj => hmin j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
    _ = ((C.biUnion F).card : ℝ) := by rw [Finset.card_biUnion hdisj, Nat.cast_sum]
    _ ≤ _ := Nat.cast_le.mpr (Finset.card_le_card hsub)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.unoriented_dist_trans, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/TubeWeights.lean:12-24, lib da2150fe199f.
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

/-- Angular closeness up to orientation composes. -/
theorem unoriented_dist_trans {e f g : E2} {a b : ℝ}
    (hef : dist e f ≤ a ∨ dist e (-f) ≤ a)
    (hfg : dist f g ≤ b ∨ dist f (-g) ≤ b) :
    dist e g ≤ a + b ∨ dist e (-g) ≤ a + b := by
  rcases hef with hef | hef <;> rcases hfg with hfg | hfg
  · exact Or.inl ((dist_triangle e f g).trans (add_le_add hef hfg))
  · exact Or.inr ((dist_triangle e f (-g)).trans (add_le_add hef hfg))
  · exact Or.inr ((dist_triangle e (-f) (-g)).trans
      (add_le_add hef (by simpa only [dist_neg_neg] using hfg)))
  · exact Or.inl ((dist_triangle e (-f) g).trans
      (add_le_add hef (by simpa only [dist_neg_neg, neg_neg] using
        (show dist (-f) (-(-g)) ≤ b by rwa [dist_neg_neg]))))

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns

end WZAdaptation
