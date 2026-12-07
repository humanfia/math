-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/RegularConfiguration.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.RegularGraph
import Submission.Obl.br3_ren_wang.WeightedChart.Nonconcentration
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.Frozen

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3Incidence (Plane Nonconcentrated)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

/-- Weighted original atoms in an actual separated chart admit a genuine
natural-degree, exactly regular geometric configuration. Both the normalized
point and conditional-pencil upper laws lose only the prescribed power.
The multiplicity certificate also gives domination on the ORIGINAL atom
space once the uniform geometric pair law is lifted over its old fibres. -/
theorem exists_weighted_chart_regularization {C τ : ℝ} (hC : 0 < C) (hτ : 0 < τ) :
    ∃ J : ℕ, 0 < J ∧ ∃ D : ℝ, 0 < D ∧ D ≤ 1 ∧
      ∀ δ : ℝ, 0 < δ → δ < D → ∃ n : ℕ,
        mesh J n ≤ δ / 4 ∧ δ / 4 < mesh J (n - 1) ∧
      ∀ {X : Type} [DecidableEq X] (H : Finset X) (pt ln : X → Plane)
        (η s d : ℝ), H.Nonempty → (H.card : ℝ) ≤ δ ^ (-C) →
        (∀ y ∈ H.image pt, |y 0| ≤ 1 ∧ |y 1| ≤ 1) →
        (∀ y ∈ H.image pt, ∀ y' ∈ H.image pt, y ≠ y' → δ ≤ dist y y') →
        (∀ y ∈ H.image pt, ∀ l ∈ row (H.image (fun x => (pt x, ln x))) y,
          |l 0| ≤ 1 ∧ |l 1| ≤ 1) →
        (∀ y ∈ H.image pt, ∀ l ∈ row (H.image (fun x => (pt x, ln x))) y,
          ∀ l' ∈ row (H.image (fun x => (pt x, ln x))) y,
          l ≠ l' → δ ≤ dist l l') →
        (∀ x ∈ H, |(pt x) 1 - (ln x) 0 * (pt x) 0 - (ln x) 1| ≤ δ) →
        (∀ (z : Plane) (r : ℝ), δ ≤ r → r ≤ 1 →
          ((H.filter (fun x => dist (pt x) z ≤ r)).card : ℝ) ≤
            δ ^ (-η) * r ^ d * H.card) →
        (∀ y ∈ H.image pt, ∀ (z : Plane) (r : ℝ), δ ≤ r → r ≤ 1 →
          ((H.filter (fun x => pt x = y ∧ dist (ln x) z ≤ r)).card : ℝ) ≤
            δ ^ (-η) * r ^ s * (H.filter (fun x => pt x = y)).card) →
      ∃ (Q : Finset Plane) (m K : ℕ) (W : Plane → Finset Plane),
        0 < m ∧ 0 < K ∧ Configuration δ (η + τ) s d m Q W ∧
        Q ⊆ H.image pt ∧
        (∀ y ∈ Q, ∀ l ∈ W y, (y, l) ∈ H.image (fun x => (pt x, ln x)) ∧
          K ≤ (H.filter (fun x => (pt x, ln x) = (y, l))).card) ∧
        δ ^ τ * H.card ≤ K * m * (Q.card : ℝ) ∧
        (∀ k : ℕ, k ≤ n → ∀ x ∈ Q, ∀ y ∈ Q,
          (Q.filter (fun z => blockGrid J k z = blockGrid J k x)).card =
            (Q.filter (fun z => blockGrid J k z = blockGrid J k y)).card) ∧
        (∀ k : ℕ, k ≤ n → ∀ x ∈ Q, ∀ y ∈ Q, ∀ l ∈ W x, ∀ l' ∈ W y,
          ((W x).filter (fun z => blockGrid J k z = blockGrid J k l)).card =
            ((W y).filter (fun z => blockGrid J k z = blockGrid J k l')).card) := by
  classical
  let ε := τ / 10
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨J, hJ, D₁, hD₁, hD₁1, hreg⟩ := exists_regular_chart_graph hC hε
  obtain ⟨D₂, hD₂, hsmall⟩ :=
    Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_slab_local_linearity.exists_small_rpow
      (a := τ / 2) (B := 3 / 16) (by positivity) (by norm_num)
  refine ⟨J, hJ, min D₁ D₂, lt_min hD₁ hD₂,
    (min_le_left _ _).trans hD₁1, ?_⟩
  intro δ hδ hδD
  obtain ⟨n, hscale, hprev, hchoice⟩ := hreg δ hδ (hδD.trans_le (min_le_left _ _))
  refine ⟨n, hscale, hprev, ?_⟩
  intro X _ H pt ln η s d hH hcap hbox hsep hlbox hlsep hinc hpoint hline
  obtain ⟨Q, m, K, W, hQ, hQH, hm, hK, hW, hret, hspread, hregQ, hregW⟩ :=
    hchoice H pt ln hH hcap hbox hsep hlbox hlsep
  have hpow : δ ^ (τ / 2) ≤ 3 / 16 :=
    hsmall δ hδ (hδD.le.trans (min_le_right _ _))
  have hexp : 5 * ε = τ / 2 := by dsimp [ε]; ring
  rw [hexp] at hret
  let θ := δ ^ (τ / 2) / 4
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hretθ : θ * H.card ≤ K * m * (Q.card : ℝ) := by
    dsimp [θ]
    nlinarith
  have hθτ : δ ^ τ ≤ θ := by
    have he : δ ^ τ = δ ^ (τ / 2) * δ ^ (τ / 2) := by
      rw [← Real.rpow_add hδ]
      congr 1
      ring
    rw [he]
    dsimp [θ]
    nlinarith [Real.rpow_nonneg hδ.le (τ / 2)]
  have hcoeff : (4 / 3 : ℝ) * δ ^ (-η) / θ ≤ δ ^ (-(η + τ)) := by
    calc
      _ = (16 / 3 : ℝ) * (δ ^ (-η) * δ ^ (-(τ / 2))) := by
        dsimp [θ]
        simp only [Real.rpow_neg hδ.le]
        field_simp <;> norm_num
      _ = ((16 / 3 : ℝ) * δ ^ (τ / 2)) * δ ^ (-(η + τ)) := by
        rw [mul_assoc, ← Real.rpow_add hδ, ← Real.rpow_add hδ]
        congr 2
        ring
      _ ≤ 1 * δ ^ (-(η + τ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hδ.le _)
      _ = _ := one_mul _
  have hnc := weighted_counts_nonconcentrated H pt ln Q W m K hδ
    (Real.rpow_nonneg hδ.le (-η)) (by norm_num : (1 : ℝ) ≤ 4 / 3) hθ
    hQ hm hK hQH (fun y hy => (hW y hy).1)
    (fun y hy l hl => ((hW y hy).2 l hl).2) hretθ hspread hpoint hline
  have hpoint' : Nonconcentrated δ d (δ ^ (-(η + τ))) Q := by
    intro z r hδr hr1
    exact (hnc.1 z r hδr hr1).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg (hδ.le.trans hδr) _))
        (Nat.cast_nonneg _))
  have hline' : ∀ y ∈ Q, Nonconcentrated δ s (δ ^ (-(η + τ))) (W y) := by
    intro y hy z r hδr hr1
    exact (hnc.2 y hy z r hδr hr1).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg (hδ.le.trans hδr) _))
        (Nat.cast_nonneg _))
  refine ⟨Q, m, K, W, hm, hK, ?_, hQH,
    (fun y hy l hl => (hW y hy).2 l hl),
    (mul_le_mul_of_nonneg_right hθτ (Nat.cast_nonneg _)).trans hretθ,
    hregQ, hregW⟩
  apply Configuration.of_frozen hQ
    (fun y hy => hbox y (hQH hy))
    (fun y hy y' hy' hne => hsep y (hQH hy) y' (hQH hy') hne) hpoint'
  intro y hy
  have hrow : W y ⊆ row (H.image (fun x => (pt x, ln x))) y := by
    intro l hl
    exact (mem_row _ _ _).mpr ((hW y hy).2 l hl).1
  refine ⟨(hW y hy).1, (fun l hl => hlbox y (hQH hy) l (hrow hl)),
    (fun l hl l' hl' hne => hlsep y (hQH hy) l (hrow hl) l' (hrow hl') hne),
    hline' y hy, ?_⟩
  intro l hl
  obtain ⟨x, hx, he⟩ := mem_image.mp ((hW y hy).2 l hl).1
  have hpt : pt x = y := congrArg Prod.fst he
  have hln : ln x = l := congrArg Prod.snd he
  simpa only [hpt, hln] using hinc x hx

end Submission.Obl.br3_ren_wang.WeightedChart
