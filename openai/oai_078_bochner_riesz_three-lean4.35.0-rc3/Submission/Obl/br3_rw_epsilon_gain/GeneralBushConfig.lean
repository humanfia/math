-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/GeneralBushConfig.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.GeneralBushRegularize

/-! Balanced bush configurations for a point exponent above the direction exponent. -/

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Leaves.lean:50-95, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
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

/-- One regularized failed configuration: `S ⊆ D` with `|S| ≥ r ^ ε |D|`, both failed
(`Data` with `η = ε`); the lines `J₀ ⊆ D` (a maximal `StripSep r` family, so
`|J₀| < r ^ (-2 s - ε₀)`) with the class map `cls` (9r/r geometry); the pins of every line
are `(1 - s)`-Frostman along it (constant `r ^ (-κ)`); tubes `J₁ j ⊆ J₀` at every palette
scale `j ≤ n` with the map `tb j` (9ρ/ρ geometry, `StripSep ρ`); and every map used at the
palette scales is balanced with ratio `r ^ (-ε)`. -/
structure Config (r s θ ε₀ ε κ : ℝ) (n : ℕ) (P : Finset E2) (D S J₀ : Finset (E2 × E2))
    (cls : E2 × E2 → E2 × E2) (J₁ : ℕ → Finset (E2 × E2))
    (tb : ℕ → E2 × E2 → E2 × E2) : Prop where
  fail : Data r s θ ε₀ ε P D
  sub : S ⊆ D
  mass : r ^ ε * (D.card : ℝ) ≤ S.card
  failS : Data r s θ ε₀ ε (S.image Prod.fst) S
  lines_sub : J₀ ⊆ D
  lines_sep : ∀ x ∈ J₀, ∀ y ∈ J₀, x ≠ y → StripSep r x y
  cls_mem : ∀ q ∈ D, cls q ∈ J₀
  cls_geo : ∀ q ∈ D, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
    (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r)
  line_frostman : ∀ q ∈ S, ∀ c : ℝ, r ≤ c →
    (((S.filter (fun q' => cls q' = cls q)).filter (fun q' => dist q'.1 q.1 < c)).card : ℝ) ≤
      r ^ (-κ) * c ^ (θ - s) * (S.filter (fun q' => cls q' = cls q)).card
  tubes_sub : ∀ j, J₁ j ⊆ J₀
  tubes_sep : ∀ j ≤ n, ∀ x ∈ J₁ j, ∀ y ∈ J₁ j, x ≠ y → StripSep (palScale r n j) x y
  tube_mem : ∀ j ≤ n, ∀ ℓ ∈ J₀, tb j ℓ ∈ J₁ j
  tube_geo : ∀ j ≤ n, ∀ ℓ ∈ J₀,
    |inner ℝ (ℓ.1 - (tb j ℓ).1) (tb j ℓ).2| < 9 * palScale r n j ∧
      (dist ℓ.2 (tb j ℓ).2 < palScale r n j ∨ dist ℓ.2 (-(tb j ℓ).2) < palScale r n j)
  bal_pin : Balanced S Prod.fst (r ^ (-ε))
  bal_cls : Balanced S cls (r ^ (-ε))
  bal_cell : ∀ i ≤ n, Balanced S (fun q => cellOf (palScale r n i) q.1) (r ^ (-ε))
  bal_arc : ∀ j ≤ n, Balanced S (fun q => arcOf (palScale r n j) q.2) (r ^ (-ε))
  bal_tube : ∀ j ≤ n, Balanced S (fun q => tb j (cls q)) (r ^ (-ε))
  bal_pin_arc : ∀ j ≤ n, Balanced S (fun q => (q.1, arcOf (palScale r n j) q.2)) (r ^ (-ε))
  bal_pin_tube : ∀ j ≤ n, Balanced S (fun q => (q.1, tb j (cls q))) (r ^ (-ε))
  bal_cell_cls : ∀ i ≤ n,
    Balanced S (fun q => (cellOf (palScale r n i) q.1, cls q)) (r ^ (-ε))
  bal_cell_arc : ∀ i ≤ n, ∀ j ≤ n,
    Balanced S (fun q => (cellOf (palScale r n i) q.1, arcOf (palScale r n j) q.2)) (r ^ (-ε))
  bal_cell_tube : ∀ i ≤ n, ∀ j ≤ n,
    Balanced S (fun q => (cellOf (palScale r n i) q.1, tb j (cls q))) (r ^ (-ε))
  bal_tube2 : ∀ h ≤ n, ∀ a ≤ n,
    Balanced S (fun q => tb h (tb a (cls q))) (r ^ (-ε))
  bal_pin_tube2 : ∀ h ≤ n, ∀ a ≤ n,
    Balanced S (fun q => (q.1, tb h (tb a (cls q)))) (r ^ (-ε))
  bal_cell_tube2 : ∀ i ≤ n, ∀ h ≤ n, ∀ a ≤ n,
    Balanced S (fun q => (cellOf (palScale r n i) q.1, tb h (tb a (cls q)))) (r ^ (-ε))

end
end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.fcls_card_D_ge, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Classes.lean:72-85, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit dfe14ebd23a4.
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

theorem fcls_card_D_ge {r s ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : Data r s θ ε₀ η P D) : r ^ (2 * η - θ - s) ≤ (D.card : ℝ) := by
  have hr := h.r_pos
  have h2 : (D.card : ℝ) = ∑ p ∈ P, ((bushOf D p).card : ℝ) :=
    card_eq_sum_bushOf (fun q hq => (h.D_mem q hq).1)
  have h3 : ∑ _p ∈ P, r ^ (η - s) ≤ ∑ p ∈ P, ((bushOf D p).card : ℝ) :=
    Finset.sum_le_sum (fun p hp => h.D_card p hp)
  rw [Finset.sum_const, nsmul_eq_mul] at h3
  have h4 : r ^ (η - θ) * r ^ (η - s) ≤ (P.card : ℝ) * r ^ (η - s) :=
    mul_le_mul_of_nonneg_right h.P_card (Real.rpow_nonneg hr.le _)
  have h5 : r ^ (2 * η - θ - s) = r ^ (η - θ) * r ^ (η - s) := by
    rw [← Real.rpow_add hr]; ring_nf
  rw [h5, h2]
  linarith

end
end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.kept_failData, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/ConfigLeaf.lean:61-134, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The pruned family is again a failed configuration, with `η₂ = 5 η + 4 δ`. -/
theorem kept_failData {r s ε₀ η δ : ℝ} {S₁ Bad : Finset (E2 × E2)}
    (hfail₁ : Data r s θ ε₀ (3 * η + 2 * δ) (S₁.image Prod.fst) S₁)
    (hr1 : r ≤ 1) (hs1 : s ≤ 1) (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hrδ : r ^ δ ≤ 1 / 8)
    (hS₁lb : r ^ δ * r ^ (2 * η - θ - s) ≤ (S₁.card : ℝ))
    (hS₂card : (S₁.card : ℝ) ≤ 4 * (keptLabels S₁ Bad).card)
    (hne : (keptLabels S₁ Bad).Nonempty) :
    Data r s θ ε₀ (5 * η + 4 * δ) ((keptLabels S₁ Bad).image Prod.fst)
      (keptLabels S₁ Bad) := by
  have hr := hfail₁.r_pos
  have hS₂S₁ : keptLabels S₁ Bad ⊆ S₁ := keptLabels_subset S₁ Bad
  apply Data.prune hfail₁ hS₂S₁ hne (by linarith) hr1
  · -- the pin count
    have hM : ∀ p ∈ (keptLabels S₁ Bad).image Prod.fst,
        ((bushOf (keptLabels S₁ Bad) p).card : ℝ) ≤ 2 * r ^ (-(3 * η + 2 * δ) - s) := by
      intro p hp
      have hp1 : p ∈ S₁.image Prod.fst := Finset.image_subset_image hS₂S₁ hp
      have h1 : bushOf (keptLabels S₁ Bad) p ⊆ bushOf S₁ p := by
        intro e he; exact mem_bushOf.mpr (hS₂S₁ (mem_bushOf.mp he))
      have h2 := hfail₁.bush_le (by linarith) hp1
      have h4 : (2 : ℝ) ^ s ≤ 2 := by
        rcases le_or_gt 0 s with hs0 | hs0
        · calc (2 : ℝ) ^ s ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
            _ = 2 := Real.rpow_one 2
        · have : (2 : ℝ) ^ s ≤ 2 ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hs0.le
          rw [Real.rpow_zero] at this; linarith
      have h3 : r ^ (-(3 * η + 2 * δ)) * (2 / r) ^ s ≤ 2 * r ^ (-(3 * η + 2 * δ) - s) := by
        have e : r ^ (-(3 * η + 2 * δ)) * (2 / r) ^ s =
            (2 : ℝ) ^ s * r ^ (-(3 * η + 2 * δ) - s) := by
          rw [Real.div_rpow (by norm_num) hr.le, Real.rpow_sub hr]
          ring
        rw [e]
        exact mul_le_mul_of_nonneg_right h4 (Real.rpow_pos_of_pos hr _).le
      calc ((bushOf (keptLabels S₁ Bad) p).card : ℝ) ≤ (bushOf S₁ p).card := by
            exact_mod_cast Finset.card_le_card h1
        _ ≤ r ^ (-(3 * η + 2 * δ)) * (2 / r) ^ s := h2
        _ ≤ 2 * r ^ (-(3 * η + 2 * δ) - s) := h3
    have hsum : ((keptLabels S₁ Bad).card : ℝ) ≤
        (((keptLabels S₁ Bad).image Prod.fst).card : ℝ) * (2 * r ^ (-(3 * η + 2 * δ) - s)) := by
      rw [card_eq_sum_bushOf (fun q hq => Finset.mem_image_of_mem Prod.fst hq)]
      calc ∑ p ∈ (keptLabels S₁ Bad).image Prod.fst, ((bushOf (keptLabels S₁ Bad) p).card : ℝ)
          ≤ ∑ _p ∈ (keptLabels S₁ Bad).image Prod.fst, 2 * r ^ (-(3 * η + 2 * δ) - s) :=
            Finset.sum_le_sum hM
        _ = (((keptLabels S₁ Bad).image Prod.fst).card : ℝ) *
              (2 * r ^ (-(3 * η + 2 * δ) - s)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have e1 : r ^ (5 * η + 4 * δ - θ) * r ^ (-(3 * η + 2 * δ) - s) =
        r ^ δ * (r ^ δ * r ^ (2 * η - θ - s)) := by
      rw [← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_add hr]; ring_nf
    have hpos : 0 < r ^ (-(3 * η + 2 * δ) - s) := Real.rpow_pos_of_pos hr _
    have hX0 : 0 ≤ r ^ δ * r ^ (2 * η - θ - s) := by positivity
    have h1 : r ^ (5 * η + 4 * δ - θ) * r ^ (-(3 * η + 2 * δ) - s) ≤
        (((keptLabels S₁ Bad).image Prod.fst).card : ℝ) * r ^ (-(3 * η + 2 * δ) - s) := by
      rw [e1]
      have h2 : r ^ δ * (r ^ δ * r ^ (2 * η - θ - s)) ≤ 1 / 8 * (r ^ δ * r ^ (2 * η - θ - s)) :=
        mul_le_mul_of_nonneg_right hrδ hX0
      linarith
    exact le_of_mul_le_mul_right h1 hpos
  · -- the bushes
    intro p hp
    have h1 := kept_bush hp
    have hp1 : p ∈ S₁.image Prod.fst := Finset.image_subset_image hS₂S₁ hp
    have h2 := hfail₁.D_card p hp1
    have h3 : r ^ (5 * η + 4 * δ - s) = r ^ (3 * η + 2 * δ - s) * r ^ (2 * η + 2 * δ) := by
      rw [← Real.rpow_add hr]; ring_nf
    have h4 : r ^ (2 * η + 2 * δ) ≤ r ^ δ :=
      Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
    have h5 : 0 ≤ r ^ (3 * η + 2 * δ - s) := (Real.rpow_pos_of_pos hr _).le
    have h6 : r ^ (3 * η + 2 * δ - s) * r ^ (2 * η + 2 * δ) ≤ r ^ (3 * η + 2 * δ - s) * (1 / 8) :=
      mul_le_mul_of_nonneg_left (h4.trans hrδ) h5
    rw [h3]
    linarith

end
end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.lines_exist, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/ConfigTools.lean:45-69, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The lines: a maximal `StripSep r`-separated `J₀ ⊆ D` and a class map with the 9r/r
geometry (x0538's `cls_exists`, keeping the separation). -/
theorem lines_exist {r s ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : Data r s θ ε₀ η P D) :
    ∃ (J₀ : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2),
      J₀ ⊆ D ∧ (∀ x ∈ J₀, ∀ y ∈ J₀, x ≠ y → StripSep r x y) ∧ (∀ q ∈ D, cls q ∈ J₀) ∧
      (∀ q ∈ D, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
        (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r)) := by
  obtain ⟨J, hJD, hJpair, hJmax⟩ := exists_maximal_pairwise D (StripSep r)
  have hch : ∀ q : E2 × E2, ∃ j : E2 × E2,
      q ∈ D → j ∈ J ∧ (q = j ∨ ¬ StripSep r q j ∨ ¬ StripSep r j q) := by
    intro q
    by_cases hq : q ∈ D
    · by_cases hqJ : q ∈ J
      · exact ⟨q, fun _ => ⟨hqJ, Or.inl rfl⟩⟩
      · obtain ⟨j, hj, hj'⟩ := hJmax q hq hqJ
        exact ⟨j, fun _ => ⟨hj, Or.inr hj'⟩⟩
    · exact ⟨q, fun h' => absurd h' hq⟩
  choose cls hcls using hch
  refine ⟨J, cls, hJD, hJpair, fun q hq => (hcls q hq).1, ?_⟩
  intro q hq
  have hj := hcls q hq
  have hq4 : ‖q.1‖ ≤ 4 := h.P_norm _ (h.D_mem q hq).1
  have hj4 : ‖(cls q).1‖ ≤ 4 := h.P_norm _ (h.D_mem _ (hJD hj.1)).1
  exact near_of_not_stripSep hq4 hj4 hj.2 h.r_pos

end
end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.ConfigLeaf, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Leaves.lean:97-106, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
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

/-- Leaf (C): every failed configuration contains a `Config`. Given the line-Frostman
exponent `κ`, the leaf chooses the regularization exponent `ε ≤ κ` and the admissible
`η, ε₀ ≤ η₀`, then (for each palette size `n`) the admissible scales `r ≤ r₁`. -/
def ConfigLeaf (s θ : ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ ε : ℝ, 0 < ε ∧ ε ≤ κ ∧ ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ n : ℕ, 0 < n →
    ∃ r₁ : ℝ, 0 < r₁ ∧
      ∀ (r ε₀ η : ℝ) (P : Finset E2) (D : Finset (E2 × E2)), 0 < r → r ≤ r₁ →
        0 < ε₀ → ε₀ ≤ η₀ → 0 < η → η ≤ η₀ → Data r s θ ε₀ η P D →
        ∃ (S J₀ : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2) (J₁ : ℕ → Finset (E2 × E2))
          (tb : ℕ → E2 × E2 → E2 × E2), Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb

end
end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.configLeaf, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/ConfigLeaf.lean:180-342, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **The configuration leaf.** -/
theorem configLeaf {s θ : ℝ} (hs0 : 0 < s) (hsθ : s < θ) (hθ : θ ≤ 1) :
    ConfigLeaf s θ := by
  have hs1 : s < 1 := hsθ.trans_le hθ
  have hβ : 1 - (1 - θ + s) = θ - s := by ring
  have hsEff0 : 0 ≤ 1 - θ + s := by linarith
  have hsEff1 : 1 - θ + s ≤ 1 := by linarith
  intro κ hκ
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (κ / 100) (1 / 100) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min (by positivity) (by norm_num)
  have hδκ : 100 * δ ≤ κ := by
    have : δ ≤ κ / 100 := by rw [hδ]; exact min_le_left _ _
    linarith
  have hδ1 : δ ≤ 1 / 100 := by rw [hδ]; exact min_le_right _ _
  refine ⟨κ, hκ, le_rfl, δ, hδ0, ?_⟩
  intro n _
  obtain ⟨rA, hrA, _, hregA⟩ := Data.regularize s θ δ hs0.le hs1.le hθ hδ0 1
  obtain ⟨rB, hrB, _, hregB⟩ :=
    Data.regularize s θ δ hs0.le hs1.le hθ hδ0 (12 * (n + 1) * (n + 1) * (n + 1))
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 10000 * (1 + Submission.Lib.BR3Incidence.energyConstant θ s) := ⟨_, rfl⟩
  have hA0 : 0 < A := by
    rw [hA]
    have := Submission.Lib.BR3Incidence.energyConstant_pos hsθ
    positivity
  obtain ⟨rL, hrL, hlog⟩ := ceil_logb_le (C := 4 * A) (δ := 13 * δ) (by positivity)
    (by positivity) (by linarith)
  obtain ⟨r8, hr8, h8⟩ := Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_slab_local_linearity.exists_small_rpow
    (a := δ) (B := 1 / 8) hδ0 (by norm_num)
  refine ⟨min (min (min rA rB) (min rL r8)) (1 / 100),
    lt_min (lt_min (lt_min hrA hrB) (lt_min hrL hr8)) (by norm_num), ?_⟩
  intro r ε₀ η P D hr hrr hε₀ hε₀δ hη hηδ h
  have hrA' : r ≤ rA := hrr.trans ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _)))
  have hrB' : r ≤ rB := hrr.trans ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _)))
  have hrL' : r ≤ rL := hrr.trans ((min_le_left _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have hr8' : r ≤ r8 := hrr.trans ((min_le_left _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _)))
  have hr100 : r ≤ 1 / 100 := hrr.trans (min_le_right _ _)
  have hr1 : r ≤ 1 := by linarith
  have hrδ : r ^ δ ≤ 1 / 8 := h8 r hr hr8'
  have h8δ : 8 ≤ r ^ (-δ) := eight_le_rpow_neg hr hrδ
  have hlogr := hlog r hr hrL'
  -- lines and tubes
  obtain ⟨J₀, cls, hJD, hJsep, hcls, hgeo⟩ := lines_exist h
  have hJ4 : ∀ ℓ ∈ J₀, ‖ℓ.1‖ ≤ 4 := fun ℓ hℓ => h.P_norm _ (h.D_mem ℓ (hJD hℓ)).1
  have htubes : ∀ j : ℕ, ∃ (J₁ : Finset (E2 × E2)) (tb : E2 × E2 → E2 × E2), J₁ ⊆ J₀ ∧
      (∀ x ∈ J₁, ∀ y ∈ J₁, x ≠ y → StripSep (palScale r n j) x y) ∧
      (∀ ℓ ∈ J₀, tb ℓ ∈ J₁) ∧
      (∀ ℓ ∈ J₀, |inner ℝ (ℓ.1 - (tb ℓ).1) (tb ℓ).2| < 9 * palScale r n j ∧
        (dist ℓ.2 (tb ℓ).2 < palScale r n j ∨ dist ℓ.2 (-(tb ℓ).2) < palScale r n j)) :=
    fun j => exists_coarse_tubes J₀ hJ4 (palScale_pos' hr n j)
  choose J₁ tb hJ₁sub hJ₁sep htbmem htbgeo using htubes
  -- first regularization: balanced classes
  obtain ⟨S₁, hS₁D, hmass₁, hfail₁, _, hbal₁⟩ := hregA r ε₀ η hrA' hη.le (by linarith) P D h
    (I := Unit) (Y := fun _ => E2 × E2) (by simp) (fun _ => cls)
  have hcls₁ : Balanced S₁ cls (r ^ (-δ)) := hbal₁ ()
  have hK0 : 0 < r ^ (-δ) := Real.rpow_pos_of_pos hr _
  -- the bad labels are at most a quarter
  obtain ⟨K₀, hK₀def⟩ : ∃ K₀ : ℕ, K₀ = ⌈Real.logb 2 (8 / r)⌉₊ := ⟨_, rfl⟩
  have hK₀ : Real.logb 2 (8 / r) ≤ K₀ := by rw [hK₀def]; exact Nat.le_ceil _
  rw [← hK₀def] at hlogr
  have hBt0 : 0 < r ^ (-(25 * δ)) := Real.rpow_pos_of_pos hr _
  have hBadsub : badLabels S₁ cls r (1 - θ + s) (r ^ (-(25 * δ))) K₀ ⊆ S₁ := Finset.filter_subset _ _
  have hbadc := bad_labels_card h hs0.le hsθ hθ hr100 hη cls hS₁D
    (fun q hq => hgeo q (hS₁D hq)) hcls₁ hK0.le hBt0 K₀
  rw [← hA] at hbadc
  have hD := fcls_card_D_ge h
  have hS₁lb : r ^ δ * r ^ (2 * η - θ - s) ≤ (S₁.card : ℝ) :=
    (mul_le_mul_of_nonneg_left hD (Real.rpow_pos_of_pos hr _).le).trans hmass₁
  have hN : ((S₁.image cls).card : ℝ) ≤ r ^ (-(2 * s) - ε₀) := by
    have h1 : S₁.image cls ⊆ J₀ := by
      intro ℓ hℓ
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hℓ
      exact hcls q (hS₁D hq)
    have h2 := h.few_lines J₀ hJD hJsep
    have h3 : ((S₁.image cls).card : ℝ) ≤ J₀.card := by exact_mod_cast Finset.card_le_card h1
    linarith
  have hfour := bad_arith hr hr1 hηδ hε₀δ hA0.le (by positivity : (0 : ℝ) ≤ (K₀ : ℝ) + 1)
    (Nat.cast_nonneg _) hS₁lb hN hlogr
  have hS₁ne : S₁.Nonempty := by
    obtain ⟨p, hp⟩ := hfail₁.P_ne
    obtain ⟨q, hq, _⟩ := Finset.mem_image.mp hp
    exact ⟨q, hq⟩
  have hS₁pos : (0 : ℝ) < S₁.card := by exact_mod_cast hS₁ne.card_pos
  have hBad4 : 4 * ((badLabels S₁ cls r (1 - θ + s) (r ^ (-(25 * δ))) K₀).card : ℝ) ≤ S₁.card := by
    have h1 : 4 * ((badLabels S₁ cls r (1 - θ + s) (r ^ (-(25 * δ))) K₀).card : ℝ) * S₁.card ≤
        S₁.card * S₁.card := by linarith
    exact le_of_mul_le_mul_right h1 hS₁pos
  -- pruning
  set Bad := badLabels S₁ cls r (1 - θ + s) (r ^ (-(25 * δ))) K₀ with hBad
  set S₂ := keptLabels S₁ Bad with hS₂
  have hS₂S₁ : S₂ ⊆ S₁ := keptLabels_subset S₁ Bad
  have hS₂card : (S₁.card : ℝ) ≤ 4 * S₂.card := by
    have := prune_card S₁ Bad hBadsub
    linarith
  have hS₂ne : S₂.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < S₂.card := by linarith
    exact_mod_cast this
  have hfail₂ : Data r s θ ε₀ (5 * η + 4 * δ) (S₂.image Prod.fst) S₂ :=
    kept_failData hfail₁ hr1 hs1.le hη.le hδ0.le hrδ hS₁lb hS₂card hS₂ne
  -- second regularization: every palette map
  obtain ⟨S₃, hS₃S₂, hmass₃, hfail₃, hfst₃, hbal₃⟩ := hregB r ε₀ (5 * η + 4 * δ) hrB'
    (by positivity) (by linarith) _ _ hfail₂
    (I := Fin 12 × Fin (n + 1) × Fin (n + 1) × Fin (n + 1))
    (Y := cfgY n) (le_of_eq (by simp only [Fintype.card_prod, Fintype.card_fin]; ring))
    (cfgMaps r n cls tb)
  have hS₃S₁ : S₃ ⊆ S₁ := hS₃S₂.trans hS₂S₁
  have hS₃D : S₃ ⊆ D := hS₃S₁.trans hS₁D
  have hKκ : r ^ (-δ) ≤ r ^ (-κ) := Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
  have hcls₃ : Balanced S₃ cls (r ^ (-δ)) := hbal₃ (0, 0, 0, 0)
  -- sizes
  have hS₃lb : r ^ δ * (S₂.card : ℝ) ≤ S₃.card := hmass₃
  have hsize : (S₁.card : ℝ) ≤ 4 * r ^ (-δ) * S₃.card := by
    have h1 : r ^ (-δ) * r ^ δ = 1 := by rw [← Real.rpow_add hr]; simp
    have h2 : (S₂.card : ℝ) ≤ r ^ (-δ) * S₃.card := by
      calc (S₂.card : ℝ) = r ^ (-δ) * (r ^ δ * S₂.card) := by rw [← mul_assoc, h1, one_mul]
        _ ≤ r ^ (-δ) * S₃.card := mul_le_mul_of_nonneg_left hS₃lb hK0.le
    linarith
  refine ⟨S₃, J₀, cls, J₁, tb, ?_⟩
  exact {
    fail := h.mono_eta (by linarith) hr1
    sub := hS₃D
    mass := config_mass hr hr1 hδκ hδ0 hrδ (Nat.cast_nonneg _) hmass₁ hS₂card hS₃lb
    failS := hfail₃.mono_eta (by linarith) hr1
    lines_sub := hJD
    lines_sep := hJsep
    cls_mem := hcls
    cls_geo := hgeo
    line_frostman := by
      intro q hq c hc
      have hq2 : q ∈ S₂ := hS₃S₂ hq
      have hq1 : q ∈ S₁ := hS₂S₁ hq2
      have hnb : q ∉ Bad := not_mem_bad_of_kept hq2
      have hgood : ∀ k ≤ K₀, ((nearClass S₁ cls q (r * 2 ^ k)).card : ℝ) ≤
          r ^ (-(25 * δ)) * (r * 2 ^ k) ^ (θ - s) * (classSize S₁ cls q : ℝ) := by
        intro k hk
        by_contra hlt
        push Not at hlt
        exact hnb (Finset.mem_filter.mpr ⟨hq1, k, hk, by simpa only [hβ] using hlt⟩)
      have hconst := config_const hr hr1 hδκ hδ0 h8δ
      have hκ1 : 1 ≤ r ^ (-κ) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1 (by linarith)
      simpa only [hβ] using near_le_of_good (s := 1 - θ + s)
        hr hsEff0 hsEff1 hS₃S₁ hq (by simpa only [hβ] using hgood)
        hK₀ (classSize_mul_le hcls₁ hq1) (card_le_balanced hcls₃ hq)
        hsize hBt0.le (by positivity) hK0.le hK0.le hconst hκ1 hc
    tubes_sub := hJ₁sub
    tubes_sep := fun j _ => hJ₁sep j
    tube_mem := fun j _ => htbmem j
    tube_geo := fun j _ => htbgeo j
    bal_pin := Balanced.mono hfst₃ hKκ
    bal_cls := Balanced.mono hcls₃ hKκ
    bal_cell := fun i hi => Balanced.mono (hbal₃ (1, ⟨i, Nat.lt_succ_of_le hi⟩, 0, 0)) hKκ
    bal_arc := fun j hj => Balanced.mono (hbal₃ (2, 0, ⟨j, Nat.lt_succ_of_le hj⟩, 0)) hKκ
    bal_tube := fun j hj => Balanced.mono (hbal₃ (3, 0, ⟨j, Nat.lt_succ_of_le hj⟩, 0)) hKκ
    bal_pin_arc := fun j hj => Balanced.mono (hbal₃ (4, 0, ⟨j, Nat.lt_succ_of_le hj⟩, 0)) hKκ
    bal_pin_tube := fun j hj => Balanced.mono (hbal₃ (5, 0, ⟨j, Nat.lt_succ_of_le hj⟩, 0)) hKκ
    bal_cell_cls := fun i hi => Balanced.mono (hbal₃ (6, ⟨i, Nat.lt_succ_of_le hi⟩, 0, 0)) hKκ
    bal_cell_arc := fun i hi j hj =>
      Balanced.mono (hbal₃ (7, ⟨i, Nat.lt_succ_of_le hi⟩, ⟨j, Nat.lt_succ_of_le hj⟩, 0)) hKκ
    bal_cell_tube := fun i hi j hj =>
      Balanced.mono (hbal₃ (8, ⟨i, Nat.lt_succ_of_le hi⟩, ⟨j, Nat.lt_succ_of_le hj⟩, 0)) hKκ
    bal_tube2 := fun h hh a ha =>
      Balanced.mono (hbal₃ (9, ⟨h, Nat.lt_succ_of_le hh⟩, ⟨a, Nat.lt_succ_of_le ha⟩, 0)) hKκ
    bal_pin_tube2 := fun h hh a ha =>
      Balanced.mono (hbal₃ (10, ⟨h, Nat.lt_succ_of_le hh⟩, ⟨a, Nat.lt_succ_of_le ha⟩, 0)) hKκ
    bal_cell_tube2 := fun i hi h hh a ha =>
      Balanced.mono (hbal₃ (11, ⟨h, Nat.lt_succ_of_le hh⟩, ⟨a, Nat.lt_succ_of_le ha⟩,
        ⟨i, Nat.lt_succ_of_le hi⟩)) hKκ }

end
end Submission.Obl.br3_rw_epsilon_gain.GeneralBush
