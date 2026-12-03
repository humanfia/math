-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/CoarseMass.lean.
-- Existing source and provenance comments are retained below.
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.CoarseMixture

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.CoarseMass

open Finset
open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI (νbar)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PointWindow.Weighted
  (sum_mixture_pushforward_filter)
open CoarseMixture

theorem weight_zero (P : Finset Plane) (T : Plane → Finset Plane)
    (f : Plane → Plane) (m : ℕ) (y L : Plane) (hL : L ∉ lines P T f y) :
    weight P T f m y L = 0 := by
  classical
  unfold weight
  have hzero : ∀ x ∈ fibre P f y, (T x).filter (fun l => f l = L) = ∅ := by
    intro x hx
    apply Finset.filter_eq_empty_iff.mpr
    intro l hl hfl
    exact hL (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨l, hl, hfl⟩⟩)
  have hsum : (∑ x ∈ fibre P f y, (((T x).filter (fun l => f l = L)).card : ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [hzero x hx]
    simp
  rw [hsum, zero_div]

/-- The mean coarse line law is exactly the pushforward of all original
incidences. It is not the uniform law on the coarse union. -/
theorem mean_eq_original (P : Finset Plane) (T : Plane → Finset Plane)
    (f : Plane → Plane) (m π : ℕ)
    (hpop : ∀ y ∈ P.image f, (fibre P f y).card = π) (L : Plane) :
    νbar (P.image f) (lines P T f) (weight P T f m) L =
      (∑ x ∈ P, (((T x).filter (fun l => f l = L)).card : ℝ)) /
        ((P.card : ℝ) * m) := by
  classical
  have hcard : P.card = (P.image f).card * π :=
    Submission.Lib.BR3TwoSided.Finite.image_card_mul P f π hpop
  have hterm (y : Plane) (hy : y ∈ P.image f) :
      (if L ∈ lines P T f y then weight P T f m y L else 0) =
      (∑ x ∈ fibre P f y, (((T x).filter (fun l => f l = L)).card : ℝ)) /
        ((π : ℝ) * m) := by
    have heq : (if L ∈ lines P T f y then weight P T f m y L else 0) =
        weight P T f m y L := by
      split_ifs with hL
      · rfl
      · exact (weight_zero P T f m y L hL).symm
    rw [heq]
    unfold weight
    rw [hpop y hy]
  unfold νbar
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have hpartition : (∑ y ∈ P.image f, ∑ x ∈ fibre P f y,
      (((T x).filter (fun l => f l = L)).card : ℝ)) =
      ∑ x ∈ P, (((T x).filter (fun l => f l = L)).card : ℝ) := by
    exact Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem f hx) _
  rw [hpartition, div_div, hcard]
  push_cast
  congr 1
  ring

/-- Every event in the coarse weighted model counts its actual original
incidences, with the original common point-cell population as denominator. -/
theorem event_mass_eq_original (P : Finset Plane) (T : Plane → Finset Plane)
    (f : Plane → Plane) (m π : ℕ)
    (hpop : ∀ y ∈ P.image f, (fibre P f y).card = π)
    (E : Plane → Plane → Prop) [DecidableRel E] :
    (∑ y ∈ P.image f, ∑ L ∈ (lines P T f y).filter (E y), weight P T f m y L) =
      (∑ x ∈ P, (((T x).filter (fun l => E (f x) (f l))).card : ℝ)) /
        ((π : ℝ) * m) := by
  classical
  have hinner (y : Plane) (hy : y ∈ P.image f) :
      (∑ L ∈ (lines P T f y).filter (E y), weight P T f m y L) =
      (∑ x ∈ fibre P f y, (((T x).filter (fun l => E y (f l))).card : ℝ)) /
        ((π : ℝ) * m) := by
    unfold weight
    simp_rw [hpop y hy]
    rw [← Finset.sum_div]
    congr 1
    have hmaps : ∀ x ∈ fibre P f y, ∀ l ∈ T x, f l ∈ lines P T f y := by
      intro x hx l hl
      exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem _ hl⟩
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] using
      sum_mixture_pushforward_filter (fibre P f y) T (lines P T f y)
        (fun _ => (1 : ℝ)) (fun _ => f) (fun _ _ => (1 : ℝ)) hmaps (E y)
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_div]
  congr 1
  calc
    _ = ∑ y ∈ P.image f, ∑ x ∈ fibre P f y,
        (((T x).filter (fun l => E (f x) (f l))).card : ℝ) := by
      apply Finset.sum_congr rfl
      intro y hy
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem f hx) _

end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.CoarseMass
