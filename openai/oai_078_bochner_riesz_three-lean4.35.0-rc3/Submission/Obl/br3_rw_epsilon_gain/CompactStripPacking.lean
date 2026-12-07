-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/CompactStripPacking.lean.
-- Original source attributions are retained below.
import Submission.Lib.BR3AffineGain.SamplingCore.Packing
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part23

namespace Submission.Obl.br3_rw_epsilon_gain.GeneralPointMoments

open Finset
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open scoped Classical

private theorem unit_box_of_norm_le {x : E2} (hx : ‖x‖ ≤ 1) :
    |x 0| ≤ 1 ∧ |x 1| ≤ 1 := by
  constructor
  · exact (show |x 0| ≤ ‖x‖ by simpa using PiLp.norm_apply_le x (0 : Fin 2)).trans hx
  · exact (show |x 1| ≤ ‖x‖ by simpa using PiLp.norm_apply_le x (1 : Fin 2)).trans hx

/-- A compact family of separated strip labels has polynomial cardinality.
The ambient four-coordinate bound suffices at the largest coarse scales. -/
theorem strip_labels_card_le {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (J : Finset (E2 × E2))
    (hJ : ∀ j ∈ J, ‖j.1‖ ≤ 4 ∧ ‖j.2‖ = 1)
    (hsep : (J : Set (E2 × E2)).Pairwise (StripSep w)) :
    (J.card : ℝ) ≤ 16777216 / w ^ 4 := by
  let δ := w / 16
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by dsimp [δ]; linarith
  let f : E2 × E2 → (Fin 2 → ℤ) × (Fin 2 → ℤ) := fun q =>
    (Submission.Lib.BR3AffineGain.SamplingCore.pointCell δ ((1 / 4 : ℝ) • q.1),
      Submission.Lib.BR3AffineGain.SamplingCore.pointCell δ q.2)
  have hinj : Set.InjOn f (J : Set (E2 × E2)) := by
    intro q hq k hk heq
    by_contra hne
    have hp := Submission.Lib.BR3AffineGain.SamplingCore.pointCell_close hδ
      (congrArg Prod.fst heq)
    have hn := Submission.Lib.BR3AffineGain.SamplingCore.pointCell_close hδ
      (congrArg Prod.snd heq)
    have hscale : dist ((1 / 4 : ℝ) • q.1) ((1 / 4 : ℝ) • k.1) =
        (1 / 4 : ℝ) * dist q.1 k.1 := by rw [dist_smul₀]; norm_num
    change dist ((1 / 4 : ℝ) • q.1) ((1 / 4 : ℝ) • k.1) < 2 * δ at hp
    change dist q.2 k.2 < 2 * δ at hn
    rw [hscale] at hp
    have hi : |inner ℝ (q.1 - k.1) q.2| ≤ dist q.1 k.1 := by
      calc
        _ ≤ ‖q.1 - k.1‖ * ‖q.2‖ := abs_real_inner_le_norm _ _
        _ = _ := by rw [(hJ q hq).2, mul_one, ← dist_eq_norm]
    rcases hsep hq hk hne with hnormal | hoffset
    · dsimp [δ] at hn
      linarith [hnormal.1]
    · dsimp [δ] at hp
      linarith
  let A := J.image (fun q => (f q).1)
  let B := J.image (fun q => (f q).2)
  have hA : (A.card : ℝ) ≤ 16 / δ ^ 2 := by
    have hb : ∀ x ∈ J.image (fun q => (1 / 4 : ℝ) • q.1),
        |x 0| ≤ 1 ∧ |x 1| ≤ 1 := by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
      apply unit_box_of_norm_le
      rw [norm_smul, Real.norm_eq_abs]
      norm_num
      linarith [(hJ q hq).1]
    simpa only [A, f, image_image, Function.comp_def] using
      Submission.Lib.BR3AffineGain.SamplingCore.pointCell_card hδ hδ1
        (J.image (fun q => (1 / 4 : ℝ) • q.1)) hb
  have hB : (B.card : ℝ) ≤ 16 / δ ^ 2 := by
    have hb : ∀ x ∈ J.image Prod.snd, |x 0| ≤ 1 ∧ |x 1| ≤ 1 := by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
      exact unit_box_of_norm_le (hJ q hq).2.le
    simpa only [B, f, image_image, Function.comp_def] using
      Submission.Lib.BR3AffineGain.SamplingCore.pointCell_card hδ hδ1
        (J.image Prod.snd) hb
  have hsub : J.image f ⊆ A ×ˢ B := by
    intro c hc
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hc
    exact mem_product.mpr ⟨mem_image_of_mem _ hq, mem_image_of_mem _ hq⟩
  calc
    (J.card : ℝ) = (J.image f).card := by rw [card_image_of_injOn hinj]
    _ ≤ (A.card : ℝ) * B.card := by
      exact_mod_cast (card_le_card hsub).trans_eq (card_product A B)
    _ ≤ (16 / δ ^ 2) * (16 / δ ^ 2) :=
      mul_le_mul hA hB (Nat.cast_nonneg _) (by positivity)
    _ = _ := by dsimp [δ]; ring

/-- At sufficiently coarse resolution, compact packing alone bounds every
assigned-cell second moment. -/
theorem strip_cell_moment_trivial {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (J : Finset (E2 × E2))
    (hJ : ∀ j ∈ J, ‖j.1‖ ≤ 4 ∧ ‖j.2‖ = 1)
    (hsep : (J : Set (E2 × E2)).Pairwise (StripSep w))
    {B : Type*} [DecidableEq B] (Y : Finset B) (Q : E2 × E2 → Finset B)
    (hQ : ∀ j ∈ J, Q j ⊆ Y) :
    (∑ j ∈ J, ((Q j).card : ℝ) ^ 2) ≤
      (16777216 / w ^ 4) * (Y.card : ℝ) ^ 2 := by
  calc
    _ ≤ ∑ _j ∈ J, (Y.card : ℝ) ^ 2 := sum_le_sum (fun j hj =>
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card (hQ j hj))) 2)
    _ = (J.card : ℝ) * (Y.card : ℝ) ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (strip_labels_card_le hw hw1 J hJ hsep) (sq_nonneg _)

end Submission.Obl.br3_rw_epsilon_gain.GeneralPointMoments
