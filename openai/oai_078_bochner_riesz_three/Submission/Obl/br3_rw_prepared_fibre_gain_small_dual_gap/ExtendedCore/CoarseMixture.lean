-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/CoarseMixture.lean.
-- Existing source and provenance comments are retained below.
import Submission.Lib.BR3TwoSided.Finite
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Robust
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.WeightedCharts

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.CoarseMixture

open Finset
open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane Nonconcentrated)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI (WCfg)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PointWindow.Weighted
  (sum_mixture_pushforward_filter)

noncomputable def fibre (P : Finset Plane) (f : Plane → Plane) (y : Plane) : Finset Plane :=
  P.filter (fun x => f x = y)

/-- Uniform original point populations turn an approximate grid image into
a normalized Frostman population at the coarse precision. -/
theorem uniform_close_image {ρ h d C : ℝ} (hρ : 0 < ρ) (hρh : ρ ≤ h)
    (hd : 0 ≤ d) (hd2 : d ≤ 2) (hC : 1 ≤ C)
    (P : Finset Plane) (f : Plane → Plane) (π : ℕ) (hπ : 0 < π)
    (hpop : ∀ y ∈ P.image f, (fibre P f y).card = π)
    (hclose : ∀ x ∈ P, dist (f x) x ≤ 2 * h)
    (hNC : Nonconcentrated ρ d C P) : Nonconcentrated h d (9 * C) (P.image f) := by
  classical
  have hp : 0 < (π : ℝ) := Nat.cast_pos.mpr hπ
  have hcard : P.card = (P.image f).card * π :=
    Submission.Lib.BR3TwoSided.Finite.image_card_mul P f π hpop
  intro z r hhr hr1
  have hr : 0 < r := hρ.trans_le (hρh.trans hhr)
  let Y := (P.image f).filter (fun y => dist y z ≤ r)
  let Q := P.filter (fun x => f x ∈ Y)
  have hQcard : Q.card = Y.card * π := by
    rw [Finset.card_eq_sum_card_fiberwise (s := Q) (t := Y) (f := f)
      (fun x hx => (Finset.mem_filter.mp hx).2)]
    have hcell (y : Plane) (hy : y ∈ Y) : (Q.filter (fun x => f x = y)).card = π := by
      have heq : Q.filter (fun x => f x = y) = fibre P f y := by
        ext x
        simp only [Q, fibre, Finset.mem_filter]
        constructor
        · exact fun hh => ⟨hh.1.1, hh.2⟩
        · exact fun hh => ⟨⟨hh.1, hh.2 ▸ hy⟩, hh.2⟩
      rw [heq]
      exact hpop y (Finset.mem_filter.mp hy).1
    rw [Finset.sum_congr rfl hcell]
    simp
  have hQsub : Q ⊆ P.filter (fun x => dist x z ≤ 3 * r) := by
    intro x hx
    obtain ⟨hxP, hxy⟩ := Finset.mem_filter.mp hx
    have hdist := (Finset.mem_filter.mp hxy).2
    refine Finset.mem_filter.mpr ⟨hxP, ?_⟩
    have htri := dist_triangle x (f x) z
    have hc := hclose x hxP
    rw [dist_comm (f x) x] at hc
    linarith
  have hpower : (3 * r) ^ d ≤ 9 * r ^ d := by
    rw [Real.mul_rpow (by norm_num) hr.le]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      (3 : ℝ) ^ d ≤ (3 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hd2
      _ = 9 := by norm_num
  have hbound : (Y.card : ℝ) * π ≤ ((9 * C) * r ^ d * (P.image f).card) * π := by
    calc
      _ = (Q.card : ℝ) := by exact_mod_cast hQcard.symm
      _ ≤ ((P.filter (fun x => dist x z ≤ 3 * r)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hQsub)
      _ ≤ C * (3 * r) ^ d * P.card := hNC.count_le hC hd z (3 * r) (by linarith)
      _ ≤ C * (9 * r ^ d) * P.card :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpower (by linarith))
          (Nat.cast_nonneg _)
      _ = _ := by rw [hcard]; push_cast; ring
  exact (mul_le_mul_iff_left₀ hp).mp (by simpa [Y] using hbound)

noncomputable def lines (P : Finset Plane) (T : Plane → Finset Plane)
    (f : Plane → Plane) (y : Plane) : Finset Plane :=
  (fibre P f y).biUnion (fun x => (T x).image f)

noncomputable def weight (P : Finset Plane) (T : Plane → Finset Plane)
    (f : Plane → Plane) (m : ℕ) (y L : Plane) : ℝ :=
  (∑ x ∈ fibre P f y, (((T x).filter (fun l => f l = L)).card : ℝ)) /
    ((fibre P f y).card * m)

set_option maxHeartbeats 1000000 in
/-- The global coarse model averages the ORIGINAL pencil laws within a point
cell. It does not replace their occupied supports by a common support. -/
theorem configuration {ρ h C K s d : ℝ} (hρ : 0 < ρ) (hρh : ρ ≤ h)
    (hC : 1 ≤ C) (hs : 0 ≤ s) (hs2 : s ≤ 2) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (P : Finset Plane) (T : Plane → Finset Plane) (f : Plane → Plane) (m π : ℕ)
    (hP : P.Nonempty) (hm : 0 < m) (hπ : 0 < π)
    (hpop : ∀ y ∈ P.image f, (fibre P f y).card = π)
    (hcard : ∀ x ∈ P, (T x).card = m)
    (hPclose : ∀ x ∈ P, dist (f x) x ≤ 2 * h)
    (hTclose : ∀ x ∈ P, ∀ l ∈ T x, dist (f l) l ≤ 2 * h)
    (hPb : ∀ x ∈ P, |f x 0| ≤ 1 ∧ |f x 1| ≤ 1)
    (hTb : ∀ x ∈ P, ∀ l ∈ T x, |f l 0| ≤ 1 ∧ |f l 1| ≤ 1)
    (hsep : ∀ x y : Plane, f x ≠ f y → h ≤ dist (f x) (f y))
    (hPNC : Nonconcentrated ρ d C P)
    (hTNC : ∀ x ∈ P, Nonconcentrated ρ s C (T x))
    (hinc : ∀ x ∈ P, ∀ l ∈ T x,
      |f x 1 - f l 0 * f x 0 - f l 1| ≤ K * h) :
    WCfg h (9 * C) K s d (P.image f) (lines P T f) (weight P T f m) := by
  classical
  have hh : 0 < h := hρ.trans_le hρh
  have hp : 0 < (π : ℝ) := Nat.cast_pos.mpr hπ
  have hmp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hFP (y : Plane) : fibre P f y ⊆ P := Finset.filter_subset _ _
  have hFne (y : Plane) (hy : y ∈ P.image f) : (fibre P f y).Nonempty := by
    apply Finset.card_pos.mp
    rw [hpop y hy]
    exact hπ
  have hmaps (y : Plane) (x : Plane) (hx : x ∈ fibre P f y) (l : Plane) (hl : l ∈ T x) :
      f l ∈ lines P T f y := Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem _ hl⟩
  have hpush (y : Plane) (pred : Plane → Prop) [DecidablePred pred] :
      (∑ L ∈ (lines P T f y).filter pred,
        ∑ x ∈ fibre P f y, (((T x).filter (fun l => f l = L)).card : ℝ)) =
      ∑ x ∈ fibre P f y, (((T x).filter (fun l => pred (f l))).card : ℝ) := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] using
      sum_mixture_pushforward_filter (fibre P f y) T (lines P T f y)
        (fun _ => (1 : ℝ)) (fun _ => f) (fun _ _ => (1 : ℝ)) (hmaps y) pred
  refine ⟨by linarith, hP.image f, ?_, ?_,
    uniform_close_image hρ hρh hd hd2 hC P f π hπ hpop hPclose hPNC,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact hPb x hx
  · intro y hy y' hy' hne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hy'
    exact hsep x x' hne
  · intro y hy L
    unfold weight
    exact div_nonneg (Finset.sum_nonneg (fun x _ => Nat.cast_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · intro y hy
    have hden : (0 : ℝ) < (fibre P f y).card * m := by rw [hpop y hy]; positivity
    unfold weight
    rw [← Finset.sum_div, div_eq_one_iff_eq hden.ne']
    have heq := hpush y (fun _ => True)
    simp only [Finset.filter_const, ite_true] at heq
    rw [heq]
    calc
      _ = ∑ _x ∈ fibre P f y, (m : ℝ) :=
        Finset.sum_congr rfl (fun x hx => by rw [hcard x (hFP y hx)])
      _ = _ := by simp
  · intro y hy L hL
    obtain ⟨x, hx, hxL⟩ := Finset.mem_biUnion.mp hL
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hxL
    exact hTb x (hFP y hx) l hl
  · intro y hy L hL L' hL' hne
    obtain ⟨x, hx, hxL⟩ := Finset.mem_biUnion.mp hL
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hxL
    obtain ⟨x', hx', hxL'⟩ := Finset.mem_biUnion.mp hL'
    obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp hxL'
    exact hsep l l' hne
  · intro y hy L hL
    obtain ⟨x, hx, hxL⟩ := Finset.mem_biUnion.mp hL
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hxL
    have hxy : f x = y := (Finset.mem_filter.mp hx).2
    simpa only [hxy] using hinc x (hFP y hx) l hl
  · intro y hy z r hhr hr1
    have hr : 0 < r := hh.trans_le hhr
    have hden : (0 : ℝ) < (fibre P f y).card * m := by rw [hpop y hy]; positivity
    have hline (x : Plane) (hx : x ∈ fibre P f y) :
        (((T x).filter (fun l => dist (f l) z ≤ r)).card : ℝ) ≤
        (9 * C) * r ^ s * m := by
      have hsub : (T x).filter (fun l => dist (f l) z ≤ r) ⊆
          (T x).filter (fun l => dist l z ≤ 3 * r) := by
        intro l hl
        obtain ⟨hlT, hld⟩ := Finset.mem_filter.mp hl
        refine Finset.mem_filter.mpr ⟨hlT, ?_⟩
        have hc := hTclose x (hFP y hx) l hlT
        rw [dist_comm (f l) l] at hc
        have htri := dist_triangle l (f l) z
        linarith
      calc
        _ ≤ (((T x).filter (fun l => dist l z ≤ 3 * r)).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
        _ ≤ C * (3 * r) ^ s * (T x).card :=
          (hTNC x (hFP y hx)).count_le hC hs z (3 * r) (by linarith)
        _ ≤ C * (9 * r ^ s) * (T x).card := by
          rw [Real.mul_rpow (by norm_num) hr.le]
          have h3 : (3 : ℝ) ^ s ≤ 9 := by
            calc
              _ ≤ (3 : ℝ) ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hs2
              _ = 9 := by norm_num
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hr.le s))
            (by linarith)) (Nat.cast_nonneg _)
        _ = _ := by rw [hcard x (hFP y hx)]; ring
    unfold weight
    rw [← Finset.sum_div, hpush y (fun L => dist L z ≤ r)]
    apply (div_le_iff₀ hden).mpr
    calc
      _ ≤ ∑ _x ∈ fibre P f y, (9 * C) * r ^ s * m :=
        Finset.sum_le_sum (fun x hx => hline x hx)
      _ = _ := by simp; ring

end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.CoarseMixture
