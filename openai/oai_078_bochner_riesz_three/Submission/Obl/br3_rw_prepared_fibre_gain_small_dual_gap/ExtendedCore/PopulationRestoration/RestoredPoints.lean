-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/PopulationRestoration/RestoredPoints.lean.
-- Existing source and provenance comments are retained below.
-- Adapted from this LOT tree o146, x0738 at 004053fd399b0d2830d12b4885796b81522adfa6, Submission/Obl/br3_rw_fibre_prefix_excess_gain/PopulationRestoration/RestoredPoints.lean.
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.PopulationRestoration.RectangleBounds
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.PopulationRestoration.Separated

/-!
# Restoring the point normalization by translated copies

The source nonconcentration constant occurs in the exponential budget, rather
than in the normalized ball bound of the resulting separated population. The
actual source tag and translation of each retained point are recorded.
-/

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.PopulationRestoration

open Finset
open Submission.Lib.BR3Incidence (Plane Nonconcentrated)
open Submission.Lib.BR3AffineGain.SamplingCore

/-- All finite conditions for translated point restoration, with the
separation loss charged to the actual cross-pair mean. -/
theorem exists_restored_points_with_budget (V S : Finset Plane)
    {δ d A p H : ℝ} (hδ : 0 < δ) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (hA : 1 ≤ A) (hVne : V.Nonempty) (hSne : S.Nonempty)
    (hp : 0 < p) (hp1 : p ≤ 1)
    (hS : Nonconcentrated δ d A S)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y)
    (hV : ∀ z : Plane, ∀ r : ℝ, δ ≤ r →
      ((V.filter (fun v => dist v z ≤ r)).card : ℝ) ≤ 100 * r ^ 2 * V.card)
    (hH : 1600 * p * V.card * S.card ≤ H)
    (hbudget : Real.exp (-(p * V.card) / 4) + Real.exp (-2 * p * V.card) +
      ((V.card : ℝ) * S.card) ^ 4 * Real.exp (-H / (8 * A * S.card)) +
      800 * δ ^ 2 * p * V.card * S.card < 1) :
    ∃ (W Q : Finset Plane) (tag : Plane → Plane × Plane), W ⊆ V ∧
      (W.card : ℝ) ≤ 4 * p * V.card ∧ Q.Nonempty ∧
      p * V.card * S.card / 8 ≤ (Q.card : ℝ) ∧
      (∀ x ∈ Q, (tag x).1 ∈ W ∧ (tag x).2 ∈ S ∧ x = (tag x).2 + (tag x).1) ∧
      Nonconcentrated δ d (32 * H / (p * V.card * S.card)) Q ∧
      ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → δ ≤ dist x y := by
  classical
  have hVp : (0 : ℝ) < V.card := Nat.cast_pos.mpr hVne.card_pos
  have hSp : (0 : ℝ) < S.card := Nat.cast_pos.mpr hSne.card_pos
  have hmass : 0 < p * V.card * S.card := by positivity
  have hHpos : 0 < H := (by positivity : 0 < 1600 * p * V.card * S.card).trans_le hH
  let cost (W : Finset Plane) := ∑ v ∈ W, ∑ w ∈ W.erase v, closePairs S δ v w
  let E := p ^ 2 * (100 * δ ^ 2 * (V.card : ℝ) ^ 2 * (S.card : ℝ) ^ 2)
  have hcost : ∀ W ⊆ V, 0 ≤ cost W := by
    intro W _
    exact sum_nonneg fun v hv => sum_nonneg fun w hw => closePairs_nonneg S δ v w
  have hmeanCost : (∑ W ∈ V.powerset, weight V p W * cost W) ≤ E :=
    weighted_closePairs_le V S hV le_rfl
  have hbudget' : Real.exp (-(p * V.card) / 4) + Real.exp (-2 * p * V.card) +
      ((V.card : ℝ) * S.card) ^ 4 * Real.exp (-H / (2 * (4 * A * S.card))) +
        E / (p * V.card * S.card / 8) < 1 := by
    have heq : E / (p * V.card * S.card / 8) = 800 * δ ^ 2 * p * V.card * S.card := by
      dsimp [E]
      field_simp
      ring
    simpa only [heq, show 2 * (4 * A * (S.card : ℝ)) = 8 * A * S.card by ring] using hbudget
  obtain ⟨W, hWV, hWlow, hWupper, hWcost, hWballs⟩ :=
    exists_cloud_sample V S (fun v x => x + v) hδ hd
      (by positivity : 0 < 4 * A * (S.card : ℝ)) hHpos.le hp.le hp1
      (by positivity : 0 < p * (V.card : ℝ) * S.card / 8) cost hcost hmeanCost
      (by
        intro u hu v hv w hw t ht z hz
        exact translated_rectangle_cap hδ hd hd2 hA hS z (u.2 + u.1) (v.2 + v.1)
          (w.2 + w.1) (t.2 + t.1))
      (by
        intro u hu v hv w hw t ht
        exact translated_rectangle_mean hδ hd hd2 hp.le V S hV hH
          (u.2 + u.1) (v.2 + v.1) (w.2 + w.1) (t.2 + t.1)) hbudget'
  obtain ⟨R, hRsub, hRmass, hRsep⟩ := separated_translated_tags W S hsep
  have hRlower : p * V.card * S.card / 8 ≤ (R.card : ℝ) := by
    have hWmass := mul_le_mul_of_nonneg_right hWlow hSp.le
    dsimp only [cost] at hWcost
    linarith
  let f (a : Plane × Plane) := a.2 + a.1
  have hfinj : Set.InjOn f (R : Set (Plane × Plane)) := by
    intro a ha b hb hab
    by_contra hne
    have h := hRsep a ha b hb hne
    change δ ≤ dist (f a) (f b) at h
    rw [hab, dist_self] at h
    exact (not_le_of_gt hδ) h
  let Q := R.image f
  have hQcard : Q.card = R.card := card_image_of_injOn hfinj
  have hQlower : p * V.card * S.card / 8 ≤ (Q.card : ℝ) := by rw [hQcard]; exact hRlower
  have hQne : Q.Nonempty := card_pos.mp (by
    have hpos : (0 : ℝ) < Q.card := (by positivity : 0 < p * (V.card : ℝ) * S.card / 8).trans_le hQlower
    exact_mod_cast hpos)
  have htag : ∀ x : Plane, ∃ a : Plane × Plane, x ∈ Q → a ∈ R ∧ f a = x := by
    intro x
    by_cases hx : x ∈ Q
    · obtain ⟨a, ha, hax⟩ := mem_image.mp hx
      exact ⟨a, fun _ => ⟨ha, hax⟩⟩
    · exact ⟨(0, 0), fun h => (hx h).elim⟩
  choose tag htag using htag
  have htagR (x : Plane) (hx : x ∈ Q) : tag x ∈ R := (htag x hx).1
  have htagEq (x : Plane) (hx : x ∈ Q) : f (tag x) = x := (htag x hx).2
  refine ⟨W, Q, tag, hWV, hWupper, hQne, hQlower, ?_, ?_, ?_⟩
  · intro x hx
    have hWS := mem_product.mp (hRsub (htagR x hx))
    exact ⟨hWS.1, hWS.2, (htagEq x hx).symm⟩
  · intro z r hr hr1
    have hrpos := hδ.trans_le hr
    have hQcount : ((Q.filter (fun x => dist x z ≤ r)).card : ℝ) ≤
        (((W ×ˢ S).filter (fun a => dist (f a) z ≤ r)).card : ℝ) := by
      have hsub : Q.filter (fun x => dist x z ≤ r) ⊆
          ((W ×ˢ S).filter (fun a => dist (f a) z ≤ r)).image f := by
        intro x hx
        obtain ⟨hxQ, hxd⟩ := mem_filter.mp hx
        exact mem_image.mpr ⟨tag x, mem_filter.mpr ⟨hRsub (htagR x hxQ), by
          rw [htagEq x hxQ]; exact hxd⟩, htagEq x hxQ⟩
      exact_mod_cast (card_le_card hsub).trans card_image_le
    have h2 : (2 : ℝ) ^ d ≤ 4 := by
      calc
        _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hd2
        _ = 4 := by norm_num
    have hcoef : 4 * H ≤ (32 * H / (p * V.card * S.card)) * Q.card := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hmass).mpr
      have hmul := mul_le_mul_of_nonneg_left hQlower hHpos.le
      nlinarith
    calc
      _ ≤ H * (2 * r) ^ d := hQcount.trans (hWballs z r hr)
      _ ≤ (4 * H) * r ^ d := by
        rw [Real.mul_rpow (by norm_num) hrpos.le]
        nlinarith [mul_le_mul_of_nonneg_right h2 (mul_nonneg hHpos.le (Real.rpow_nonneg hrpos.le d))]
      _ ≤ ((32 * H / (p * V.card * S.card)) * Q.card) * r ^ d :=
        mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hrpos.le _)
      _ = _ := by ring
  · intro x hx y hy hxy
    have hneq : tag x ≠ tag y := fun h => hxy ((htagEq x hx).symm.trans
      ((congrArg f h).trans (htagEq y hy)))
    have h := hRsep (tag x) (htagR x hx) (tag y) (htagR y hy) hneq
    change δ ≤ dist (f (tag x)) (f (tag y)) at h
    simpa only [htagEq x hx, htagEq y hy] using h

end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.PopulationRestoration
