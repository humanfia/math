-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/GeneralBushUpper.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.LocalPointPotential
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part33

/-! Upper point and direction counts with a genuine point-dimension parameter. -/

namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush

open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped Classical

-- Generalized from the existing own WZ adaptation, preserving its provenance:
-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.FailData, obligation o214,
--   Submission/Obl/wz_furstenberg_katz_tao_high/High/FailData.lean:28-44, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit c7aca52cd124.
structure Data (r s θ ε₀ η : ℝ) (P : Finset E2) (D : Finset (E2 × E2)) : Prop where
  r_pos : 0 < r
  P_ne : P.Nonempty
  P_norm : ∀ p ∈ P, ‖p‖ ≤ 4
  P_sep : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → r ≤ dist p p'
  P_card : r ^ (η - θ) ≤ (P.card : ℝ)
  P_kt : ∀ (x : E2) (ρ : ℝ), r ≤ ρ →
    ((P.filter (fun p => dist p x ≤ ρ)).card : ℝ) ≤ r ^ (-η) * (ρ / r) ^ θ
  D_mem : ∀ q ∈ D, q.1 ∈ P ∧ ‖q.2‖ = 1
  D_card : ∀ p ∈ P, r ^ (η - s) ≤ ((bushOf D p).card : ℝ)
  D_sep : ∀ p e e', (p, e) ∈ D → (p, e') ∈ D → e ≠ e' → r ≤ dist e e'
  D_kt : ∀ p ∈ P, ∀ u : E2, ‖u‖ = 1 → ∀ ρ : ℝ, r ≤ ρ →
    (((bushOf D p).filter (fun e => dist e u ≤ ρ)).card : ℝ) ≤ r ^ (-η) * (ρ / r) ^ s
  few_lines : ∀ J ⊆ D, (∀ q ∈ J, ∀ q' ∈ J, q ≠ q' → StripSep r q q') →
    (J.card : ℝ) < r ^ (-(2 * s) - ε₀)

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush

open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped Classical

/-- The point potential retains the gap between the point and bush dimensions. -/
theorem fcls_energy {r s θ ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : Data r s θ ε₀ η P D) (hs0 : 0 ≤ s) (hsθ : s < θ)
    {p : E2} (hp : p ∈ P) {d : ℝ} (hd : r ≤ d) :
    ∑ p' ∈ (P.filter (fun p' => dist p p' < d)).erase p, dist p' p ^ (-s) ≤
      (r ^ (-η) / r ^ θ) * d ^ θ * (d / 2) ^ (-s) /
        (1 - (1 / 2 : ℝ) ^ (θ - s)) := by
  have hr := h.r_pos
  have hd0 : 0 < d := hr.trans_le hd
  have hcount (z : E2) (ρ : ℝ) (hρ : r ≤ ρ) :
      ((P.filter (fun y => dist y z ≤ ρ)).card : ℝ) ≤
        (r ^ (-η) / r ^ θ) * ρ ^ θ := by
    have hρ0 : 0 < ρ := hr.trans_le hρ
    have hc := h.P_kt z ρ hρ
    calc
      _ ≤ r ^ (-η) * (ρ / r) ^ θ := hc
      _ = _ := by rw [Real.div_rpow hρ0.le hr.le]; ring
  have henergy := Submission.Obl.br3_rw_epsilon_gain.GeneralPointMoments.local_point_potential
    P hr (show 0 ≤ r ^ (-η) / r ^ θ by positivity) hd0 hs0 hsθ h.P_sep hcount hp
  have hsum : (∑ p' ∈ (P.filter (fun p' => dist p p' < d)).erase p, dist p' p ^ (-s)) ≤
      (r ^ (-η) / r ^ θ) * d ^ (θ - s) * Submission.Lib.BR3Incidence.energyConstant θ s := by
    simpa only [dist_comm] using henergy
  have hprod : d ^ θ * d ^ (-s) = d ^ (θ - s) := by
    rw [← Real.rpow_add hd0]
    congr 1
  have hsplit : (d / 2) ^ (-s) = d ^ (-s) * (1 / 2 : ℝ) ^ (-s) := by
    rw [show d / 2 = d * (1 / 2 : ℝ) by ring,
      Real.mul_rpow hd0.le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine hsum.trans_eq ?_
  rw [hsplit, ← hprod]
  unfold Submission.Lib.BR3Incidence.energyConstant
  ring

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.fcls_card_P, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Classes.lean:213-222, lib da2150fe199f.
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

theorem fcls_card_P {r s ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : Data r s θ ε₀ η P D) (hr8 : r ≤ 8) : (P.card : ℝ) ≤ r ^ (-η) * (8 / r) ^ θ := by
  have h1 := h.P_kt 0 8 hr8
  have h2 : P.filter (fun p => dist p 0 ≤ 8) = P := by
    apply Finset.filter_true_of_mem
    intro p hp
    rw [dist_zero_right]
    linarith [h.P_norm p hp]
  rw [h2] at h1
  exact h1

end
end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.fcls_card_B, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Classes.lean:136-156, lib da2150fe199f.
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

theorem fcls_card_B {r s ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : Data r s θ ε₀ η P D) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {p' e : E2} (hp' : p' ∈ P)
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
end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.fcls_card_bush, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Classes.lean:158-169, lib da2150fe199f.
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

theorem fcls_card_bush {r s ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : Data r s θ ε₀ η P D) (hr : r ≤ 1 / 100) {p : E2} (hp : p ∈ P) :
    ((bushOf D p).card : ℝ) ≤ r ^ (-η) * (2 / r) ^ s := by
  have h1 := h.D_kt p hp ax0 norm_ax0 2 (by linarith)
  have hsub : (bushOf D p).filter (fun e => dist e ax0 ≤ 2) = bushOf D p := by
    apply Finset.filter_true_of_mem
    intro e he
    have he1 : ‖e‖ = 1 := (h.D_mem _ (mem_bushOf.mp he)).2
    calc dist e ax0 ≤ ‖e‖ + ‖ax0‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
      _ = 2 := by rw [he1, norm_ax0]; norm_num
  rw [hsub] at h1
  exact h1

end
end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.fcls_card_strip, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Classes.lean:171-211, lib da2150fe199f.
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

theorem fcls_card_strip {r s ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : Data r s θ ε₀ η P D) {p p' : E2} (hp : p ∈ P) (hp' : p' ∈ P) (hne : p' ≠ p) :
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
end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.fcls_cell, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Classes.lean:283-332, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit dfe14ebd23a4.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
section Upper
variable {r s ε₀ η d : ℝ} {P : Finset E2} {D : Finset (E2 × E2)} {G : Finset ((E2 × E2) × (E2 × E2))}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The pairs of a fixed pair of points `(p, p')`. -/
theorem fcls_cell (h : Data r s θ ε₀ η P D) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hG : ∀ qq ∈ G, qq.1 ∈ D ∧ qq.2 ∈ D ∧ dist qq.1.1 qq.2.1 < d ∧
      |inner ℝ (qq.2.1 - qq.1.1) qq.1.2| < 26 * r ∧
      (dist qq.2.2 qq.1.2 ≤ 2 * r ∨ dist qq.2.2 (-qq.1.2) ≤ 2 * r))
    {p p' : E2} (hp' : p' ∈ P) :
    (((G.filter (fun qq => qq.1.1 = p)).filter (fun qq => qq.2.1 = p')).card : ℝ) ≤
      4 * r ^ (-η) *
        (((bushOf D p).filter (fun e => |inner ℝ (p' - p) e| < 26 * r)).card : ℝ) := by
  have h1 : (((G.filter (fun qq => qq.1.1 = p)).filter (fun qq => qq.2.1 = p')).card : ℝ) ≤
      ∑ _e ∈ (bushOf D p).filter (fun e => |inner ℝ (p' - p) e| < 26 * r), 4 * r ^ (-η) := by
    apply cls_card_le_sum (g := fun qq => qq.1.2)
    · intro qq hqq
      simp only [Finset.mem_filter] at hqq
      obtain ⟨⟨hqG, hqp⟩, hqp'⟩ := hqq
      obtain ⟨hq1, -, -, hin, -⟩ := hG qq hqG
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [mem_bushOf, ← hqp]
        exact hq1
      · rw [← hqp, ← hqp']
        exact hin
    · intro e he
      have he1 : ‖e‖ = 1 := (h.D_mem _ (mem_bushOf.mp (Finset.mem_filter.mp he).1)).2
      refine le_trans ?_ (fcls_card_B h hs0 hs1 hp' he1)
      have hcard : ((((G.filter (fun qq => qq.1.1 = p)).filter
            (fun qq => qq.2.1 = p')).filter (fun qq => qq.1.2 = e)).card) ≤
          ((bushOf D p').filter
            (fun e' => dist e' e ≤ 2 * r ∨ dist e' (-e) ≤ 2 * r)).card := by
        apply Finset.card_le_card_of_injOn (fun qq => qq.2.2)
        · intro qq hqq
          rw [Finset.mem_coe] at hqq
          simp only [Finset.mem_filter] at hqq
          obtain ⟨⟨⟨hqG, hqp⟩, hqp'⟩, hqe⟩ := hqq
          obtain ⟨-, hq2, -, -, hcl⟩ := hG qq hqG
          rw [Finset.mem_coe, Finset.mem_filter]
          refine ⟨?_, ?_⟩
          · rw [mem_bushOf, ← hqp']
            exact hq2
          · rw [← hqe]
            exact hcl
        · intro qq hqq qq' hqq' heq
          rw [Finset.mem_coe] at hqq hqq'
          simp only [Finset.mem_filter] at hqq hqq'
          obtain ⟨⟨⟨-, hqp⟩, hqp'⟩, hqe⟩ := hqq
          obtain ⟨⟨⟨-, hqp2⟩, hqp2'⟩, hqe2⟩ := hqq'
          exact Prod.ext (Prod.ext (hqp.trans hqp2.symm) (hqe.trans hqe2.symm))
            (Prod.ext (hqp'.trans hqp2'.symm) heq)
      exact_mod_cast hcard
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  linarith

end Upper
end
end Submission.Obl.br3_rw_epsilon_gain.GeneralBush



-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.fcls_row, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Classes.lean:334-386, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit dfe14ebd23a4.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
section Upper
variable {r s ε₀ η d : ℝ} {P : Finset E2} {D : Finset (E2 × E2)} {G : Finset ((E2 × E2) × (E2 × E2))}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The pairs whose first point is `p`. -/
theorem fcls_row (h : Data r s θ ε₀ η P D) (hs0 : 0 ≤ s) (hs1 : s < 1) (hsθ : s < θ) (hr : r ≤ 1 / 100)
    (hd : r ≤ d)
    (hG : ∀ qq ∈ G, qq.1 ∈ D ∧ qq.2 ∈ D ∧ dist qq.1.1 qq.2.1 < d ∧
      |inner ℝ (qq.2.1 - qq.1.1) qq.1.2| < 26 * r ∧
      (dist qq.2.2 qq.1.2 ≤ 2 * r ∨ dist qq.2.2 (-qq.1.2) ≤ 2 * r))
    {p : E2} (hp : p ∈ P) :
    ((G.filter (fun qq => qq.1.1 = p)).card : ℝ) ≤
      4 * r ^ (-η) * (r ^ (-η) * (2 / r) ^ s +
        2 * r ^ (-η) * ((52 : ℝ) ^ s *
          ((r ^ (-η) / r ^ θ) * d ^ θ * (d / 2) ^ (-s) / (1 - (1 / 2 : ℝ) ^ (θ - s))))) := by
  have hr0 := h.r_pos
  have hX : 0 ≤ r ^ (-η) := Real.rpow_nonneg hr0.le _
  have hb : 0 ≤ (52 : ℝ) ^ s := Real.rpow_nonneg (by norm_num) _
  set N := P.filter (fun p' => dist p p' < d) with hN
  have hpN : p ∈ N := Finset.mem_filter.mpr ⟨hp, by rw [dist_self]; linarith⟩
  have h1 : ((G.filter (fun qq => qq.1.1 = p)).card : ℝ) ≤
      ∑ p' ∈ N, 4 * r ^ (-η) *
        (((bushOf D p).filter (fun e => |inner ℝ (p' - p) e| < 26 * r)).card : ℝ) := by
    apply cls_card_le_sum (g := fun qq => qq.2.1)
    · intro qq hqq
      rw [Finset.mem_filter] at hqq
      obtain ⟨-, hq2, hdist, -, -⟩ := hG qq hqq.1
      refine Finset.mem_filter.mpr ⟨(h.D_mem _ hq2).1, ?_⟩
      rw [← hqq.2]
      exact hdist
    · intro p' hp'
      exact fcls_cell h hs0 hs1.le hG (Finset.mem_filter.mp hp').1
  rw [← Finset.add_sum_erase N _ hpN] at h1
  have hdiag : 4 * r ^ (-η) *
      (((bushOf D p).filter (fun e => |inner ℝ (p - p) e| < 26 * r)).card : ℝ) ≤
      4 * r ^ (-η) * (r ^ (-η) * (2 / r) ^ s) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans (fcls_card_bush h hr hp)
  have hoff : ∑ p' ∈ N.erase p, 4 * r ^ (-η) *
        (((bushOf D p).filter (fun e => |inner ℝ (p' - p) e| < 26 * r)).card : ℝ) ≤
      4 * r ^ (-η) * (2 * r ^ (-η) * ((52 : ℝ) ^ s *
        ∑ p' ∈ N.erase p, (dist p' p) ^ (-s))) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p' hp'
    have hp'P : p' ∈ P := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp')).1
    exact mul_le_mul_of_nonneg_left (fcls_card_strip h hp hp'P (Finset.ne_of_mem_erase hp'))
      (by positivity)
  have hen := fcls_energy h hs0 hsθ hp hd
  have hen' : 4 * r ^ (-η) * (2 * r ^ (-η) * ((52 : ℝ) ^ s *
        ∑ p' ∈ N.erase p, (dist p' p) ^ (-s))) ≤
      4 * r ^ (-η) * (2 * r ^ (-η) * ((52 : ℝ) ^ s *
        ((r ^ (-η) / r ^ θ) * d ^ θ * (d / 2) ^ (-s) / (1 - (1 / 2 : ℝ) ^ (θ - s))))) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_left hen hb
  linarith

end Upper
end
end Submission.Obl.br3_rw_epsilon_gain.GeneralBush
