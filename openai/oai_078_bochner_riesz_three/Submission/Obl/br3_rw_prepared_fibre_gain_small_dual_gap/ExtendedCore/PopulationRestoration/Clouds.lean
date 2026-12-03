-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/PopulationRestoration/Clouds.lean.
-- Existing source and provenance comments are retained below.
-- Adapted from this LOT tree o146, x0738 at 004053fd399b0d2830d12b4885796b81522adfa6, Submission/Obl/br3_rw_fibre_prefix_excess_gain/PopulationRestoration/Clouds.lean.
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.PopulationRestoration.Finite
import Submission.Lib.BR3AffineGain.SamplingCore.Boxes
import Submission.Lib.BR3Incidence

/-!
# A single sample controls every ball of a translated cloud

Sampling acts on whole copies. Four endpoint tags suffice to test all
rectangles, and hence every metric ball, of the resulting tagged population.
-/

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.PopulationRestoration

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3AffineGain.SamplingCore

/-- Count a product event one copy at a time. -/
theorem card_product_filter {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (W : Finset X) (S : Finset Y) (p : X → Y → Prop) [∀ x, DecidablePred (p x)] :
    (((W ×ˢ S).filter (fun a => p a.1 a.2)).card : ℝ) =
      ∑ v ∈ W, ((S.filter (p v)).card : ℝ) := by
  calc
    _ = ∑ a ∈ W ×ˢ S, if p a.1 a.2 then (1 : ℝ) else 0 := (sum_boole _ _).symm
    _ = _ := by rw [sum_product]; simp only [sum_boole]

/-- Weighted upper bounds for four-endpoint rectangles give all-ball upper
bounds for the same sampled copies, together with their close-pair budget. -/
theorem exists_cloud_sample {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (V : Finset X) (S : Finset Y) (q : X → Y → Plane)
    {δ d B₀ H₀ p C E : ℝ} (hδ : 0 < δ) (hd : 0 ≤ d)
    (hB₀ : 0 < B₀) (hH₀ : 0 ≤ H₀) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hC : 0 < C)
    (cost : Finset X → ℝ) (hcost : ∀ W ⊆ V, 0 ≤ cost W)
    (hmeanCost : (∑ W ∈ V.powerset, weight V p W * cost W) ≤ E)
    (hcap : ∀ u ∈ V ×ˢ S, ∀ v ∈ V ×ˢ S, ∀ w ∈ V ×ˢ S, ∀ t ∈ V ×ˢ S,
      ∀ z ∈ V,
        ((S.filter (fun x => q u.1 u.2 0 ≤ q z x 0 ∧ q z x 0 ≤ q v.1 v.2 0 ∧
          q w.1 w.2 1 ≤ q z x 1 ∧ q z x 1 ≤ q t.1 t.2 1)).card : ℝ) ≤
        B₀ * (max δ (rectangleWidth (fun a => q a.1 a.2 0)
          (fun a => q a.1 a.2 1) u v w t)) ^ d)
    (hmean : ∀ u ∈ V ×ˢ S, ∀ v ∈ V ×ˢ S, ∀ w ∈ V ×ˢ S, ∀ t ∈ V ×ˢ S,
      4 * p * (∑ z ∈ V,
        ((S.filter (fun x => q u.1 u.2 0 ≤ q z x 0 ∧ q z x 0 ≤ q v.1 v.2 0 ∧
          q w.1 w.2 1 ≤ q z x 1 ∧ q z x 1 ≤ q t.1 t.2 1)).card : ℝ)) ≤
        H₀ * (max δ (rectangleWidth (fun a => q a.1 a.2 0)
          (fun a => q a.1 a.2 1) u v w t)) ^ d)
    (hbudget : Real.exp (-(p * V.card) / 4) + Real.exp (-2 * p * V.card) +
      ((V.card : ℝ) * S.card) ^ 4 * Real.exp (-H₀ / (2 * B₀)) + E / C < 1) :
    ∃ W ⊆ V, p * V.card / 4 ≤ (W.card : ℝ) ∧ (W.card : ℝ) ≤ 4 * p * V.card ∧
      cost W < C ∧ ∀ z : Plane, ∀ r : ℝ, δ ≤ r →
        (((W ×ˢ S).filter (fun a => dist (q a.1 a.2) z ≤ r)).card : ℝ) ≤
          H₀ * (2 * r) ^ d := by
  classical
  let U := V ×ˢ S
  let a₀ (a : X × Y) := q a.1 a.2 0
  let a₁ (a : X × Y) := q a.1 a.2 1
  let K := U ×ˢ (U ×ˢ (U ×ˢ U))
  let R (j : (X × Y) × ((X × Y) × ((X × Y) × (X × Y)))) :=
    max δ (rectangleWidth a₀ a₁ j.1 j.2.1 j.2.2.1 j.2.2.2)
  let a (j : (X × Y) × ((X × Y) × ((X × Y) × (X × Y)))) (z : X) : ℝ :=
    ((S.filter (fun x => a₀ j.1 ≤ q z x 0 ∧ q z x 0 ≤ a₀ j.2.1 ∧
      a₁ j.2.2.1 ≤ q z x 1 ∧ q z x 1 ≤ a₁ j.2.2.2)).card : ℝ)
  have hR (j) : 0 < R j := hδ.trans_le (le_max_left _ _)
  have hmembers (j) (hj : j ∈ K) :
      j.1 ∈ U ∧ j.2.1 ∈ U ∧ j.2.2.1 ∈ U ∧ j.2.2.2 ∈ U := by
    simpa only [K, mem_product] using hj
  have hcap' : ∀ j ∈ K, ∀ z ∈ V, 0 ≤ a j z ∧ a j z ≤ B₀ * (R j) ^ d := by
    intro j hj z hz
    obtain ⟨hu, hv, hw, ht⟩ := hmembers j hj
    exact ⟨Nat.cast_nonneg _, hcap j.1 hu j.2.1 hv j.2.2.1 hw j.2.2.2 ht z hz⟩
  have hmean' : ∀ j ∈ K, 4 * p * (∑ z ∈ V, a j z) ≤ H₀ * (R j) ^ d := by
    intro j hj
    obtain ⟨hu, hv, hw, ht⟩ := hmembers j hj
    exact hmean j.1 hu j.2.1 hv j.2.2.1 hw j.2.2.2 ht
  have hbudget' : Real.exp (-(p * V.card) / 4) + Real.exp (-2 * p * V.card) +
      (∑ j ∈ K, Real.exp (-(H₀ * (R j) ^ d) / (2 * (B₀ * (R j) ^ d)))) + E / C < 1 := by
    have heq : (∑ j ∈ K, Real.exp (-(H₀ * (R j) ^ d) / (2 * (B₀ * (R j) ^ d)))) =
        ((V.card : ℝ) * S.card) ^ 4 * Real.exp (-H₀ / (2 * B₀)) := by
      calc
        _ = ∑ _j ∈ K, Real.exp (-H₀ / (2 * B₀)) := by
          apply sum_congr rfl
          intro j _
          congr 1
          have hn : (R j) ^ d ≠ 0 := (Real.rpow_pos_of_pos (hR j) d).ne'
          field_simp
        _ = _ := by
          simp only [sum_const, nsmul_eq_mul, K, U, card_product, Nat.cast_mul]
          ring
    simpa only [heq] using hbudget
  obtain ⟨W, hWV, hWlow, hWupper, hWcap, hWcost⟩ :=
    exists_weighted_sample_with_cost V K a (fun j => B₀ * (R j) ^ d)
      (fun j => H₀ * (R j) ^ d) cost hp hp1 hC
      (fun j _ => by positivity) hcap' hmean' hcost hmeanCost hbudget'
  refine ⟨W, hWV, hWlow, hWupper, hWcost, ?_⟩
  intro z r hr
  have hsub : W ×ˢ S ⊆ U := product_subset_product hWV Subset.rfl
  have hrect : ∀ u ∈ U, ∀ v ∈ U, ∀ w ∈ U, ∀ t ∈ U,
      (((W ×ˢ S) ∩ rectangleTrace U a₀ a₁ u v w t).card : ℝ) ≤
        H₀ * (max δ (rectangleWidth a₀ a₁ u v w t)) ^ d := by
    intro u hu v hv w hw t ht
    have hj : (u, v, w, t) ∈ K := by simp only [K, mem_product]; exact ⟨hu, hv, hw, ht⟩
    have hset : (W ×ˢ S) ∩ rectangleTrace U a₀ a₁ u v w t =
        (W ×ˢ S).filter (fun b => a₀ u ≤ a₀ b ∧ a₀ b ≤ a₀ v ∧
          a₁ w ≤ a₁ b ∧ a₁ b ≤ a₁ t) := by
      ext b
      simp only [mem_inter, rectangleTrace, mem_filter]
      constructor
      · rintro ⟨hb, _, h⟩
        exact ⟨hb, h⟩
      · rintro ⟨hb, h⟩
        exact ⟨hb, hsub hb, h⟩
    rw [hset]
    change (((W ×ˢ S).filter (fun b => a₀ u ≤ q b.1 b.2 0 ∧ q b.1 b.2 0 ≤ a₀ v ∧
      a₁ w ≤ q b.1 b.2 1 ∧ q b.1 b.2 1 ≤ a₁ t)).card : ℝ) ≤ _
    rw [card_product_filter W S (fun z x => a₀ u ≤ q z x 0 ∧ q z x 0 ≤ a₀ v ∧
      a₁ w ≤ q z x 1 ∧ q z x 1 ≤ a₁ t)]
    exact hWcap (u, v, w, t) hj
  have hbox := box_count_of_endpoints U U (W ×ˢ S) a₀ a₁ hδ hd hH₀ hsub hrect
    (z 0) (z 1) r hr
  rw [inter_eq_left.mpr hsub] at hbox
  apply le_trans _ hbox
  apply Nat.cast_le.mpr
  apply card_le_card
  intro b hb
  obtain ⟨hbU, hbz⟩ := mem_filter.mp hb
  have hc (i : Fin 2) : |q b.1 b.2 i - z i| ≤ dist (q b.1 b.2) z := by
    simpa [dist_eq_norm] using PiLp.norm_apply_le (q b.1 b.2 - z) i
  exact mem_filter.mpr ⟨hbU, (hc 0).trans hbz, (hc 1).trans hbz⟩

end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.PopulationRestoration
