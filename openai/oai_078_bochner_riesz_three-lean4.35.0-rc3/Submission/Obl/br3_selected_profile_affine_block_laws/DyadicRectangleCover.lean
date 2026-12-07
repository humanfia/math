/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/DyadicRectangleCover.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 4a383b99e1e74ce3684d77a3eb25d0f4e324031b.
Source: Submission/Obl/br3_transport_of_cap_bounds/DyadicRectangleCover.lean. Written in this workspace by x0145.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Lib.BR3Transport

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport

/-- An exact rectangle center specified by `N` successive four-cover tags. -/
noncomputable def dyadicRectangleCenter (N : ℕ) (z R : ℂ) (B A : ℝ)
    (tag : Fin N → Bool × Bool) : ℂ :=
  z + (∑ k : Fin N, Complex.mk
    (if (tag k).1 then (2 : ℝ) ^ (k : ℕ) * B else -((2 : ℝ) ^ (k : ℕ) * B))
    (if (tag k).2 then (2 : ℝ) ^ (k : ℕ) * A else -((2 : ℝ) ^ (k : ℕ) * A))) / R

/-- A fixed dyadic enlargement is covered without any change in widths or
depths. Its cover alphabet depends only on the enlargement. -/
theorem rectangle_dyadic_cover (N : ℕ) {v z R : ℂ} {B A : ℝ} (hR : R ≠ 0)
    (hv : InRectangle v z R ((2 : ℝ) ^ N * B) ((2 : ℝ) ^ N * A)) :
    ∃ tag : Fin N → Bool × Bool,
      InRectangle v (dyadicRectangleCenter N z R B A tag) R B A := by
  induction N generalizing z with
  | zero =>
      refine ⟨fun k => Fin.elim0 k, ?_⟩
      simpa only [dyadicRectangleCenter, Finset.univ_eq_empty, sum_empty,
        zero_div, add_zero, pow_zero, one_mul] using hv
  | succ N ih =>
      have hh : InRectangle v z R (2 * ((2 : ℝ) ^ N * B)) (2 * ((2 : ℝ) ^ N * A)) := by
        simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hv
      obtain ⟨s, hs⟩ := rectangle_four_cover hR hh
      obtain ⟨tag, htag⟩ := ih hs
      refine ⟨Fin.snoc tag s, ?_⟩
      have hc : dyadicRectangleCenter (N + 1) z R B A (Fin.snoc tag s) =
          dyadicRectangleCenter N
            (z + Complex.mk (if s.1 then (2 : ℝ) ^ N * B else -((2 : ℝ) ^ N * B))
              (if s.2 then (2 : ℝ) ^ N * A else -((2 : ℝ) ^ N * A)) / R) R B A tag := by
        unfold dyadicRectangleCenter
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, Fin.snoc_castSucc, Fin.snoc_last]
        ring
      rw [hc]
      exact htag

lemma dyadicRectangleCover_card (N : ℕ) :
    Fintype.card ((Fin N → Bool × Bool) × (Fin N → Bool × Bool)) = 16 ^ N := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← mul_pow]
  norm_num

end Submission.Obl.br3_selected_profile_affine_block_laws
