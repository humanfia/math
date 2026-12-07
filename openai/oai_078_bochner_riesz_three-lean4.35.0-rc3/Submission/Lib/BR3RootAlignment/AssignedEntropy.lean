/-
Adapted from: here:o139
General finite entropy and normal-strip helpers developed by x0595.
Original LOT source provenance is preserved at the adapted proof.
-/

import Submission.Lib.BR3PacketScore.ListBound
import Submission.Lib.BR3PacketFinite.CoarseLabels

namespace Submission.Lib.BR3RootAlignment

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information

namespace Cut

/-- Count assigned labels by their WHOLE original fibers, even when only
an arbitrary retained subset is sampled. The bound is independent of the
biased sample probabilities on that subset. -/
theorem log_assigned_labels_le_of_whole_fibers
    {T A : Type*} [DecidableEq T] [DecidableEq A]
    (whole retained : Finset T) (assign : T → A) (hsub : retained ⊆ whole)
    (hne : retained.Nonempty) {ℓ value : ℝ}
    (hfloor : ∀ t ∈ retained,
      value * ℓ ≤ Real.log ((whole.filter (fun s => assign s = assign t)).card : ℝ)) :
    Real.log ((retained.image assign).card : ℝ) ≤ Real.log (whole.card : ℝ) - value * ℓ := by
  classical
  let labels := retained.image assign
  have hlpos : (0 : ℝ) < labels.card := Nat.cast_pos.mpr (Finset.card_pos.mpr (hne.image assign))
  have hlabels : labels ⊆ whole.image assign := Finset.image_subset_image hsub
  have hsum : (∑ a ∈ labels, ((whole.filter (fun s => assign s = a)).card : ℝ)) ≤ whole.card := by
    have hcard : whole.card = ∑ a ∈ whole.image assign, (whole.filter (fun s => assign s = a)).card :=
      Finset.card_eq_sum_card_fiberwise (fun s hs => Finset.mem_image_of_mem assign hs)
    rw [hcard]
    push_cast
    exact Finset.sum_le_sum_of_subset_of_nonneg hlabels (fun _ _ _ => Nat.cast_nonneg _)
  have hlow (a : A) (ha : a ∈ labels) : Real.exp (value * ℓ) ≤
      ((whole.filter (fun s => assign s = a)).card : ℝ) := by
    obtain ⟨t, ht, hta⟩ := Finset.mem_image.mp ha
    have hmin := hfloor t ht
    rw [hta] at hmin
    have hfpos : (0 : ℝ) < (whole.filter (fun s => assign s = a)).card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨hsub ht, hta⟩⟩)
    exact (Real.exp_le_exp.mpr hmin).trans_eq (Real.exp_log hfpos)
  have hcount : (labels.card : ℝ) * Real.exp (value * ℓ) ≤ whole.card := by
    calc
      _ = ∑ _a ∈ labels, Real.exp (value * ℓ) := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ labels, ((whole.filter (fun s => assign s = a)).card : ℝ) := Finset.sum_le_sum hlow
      _ ≤ _ := hsum
  have hl := Real.log_le_log (mul_pos hlpos (Real.exp_pos _)) hcount
  rw [Real.log_mul hlpos.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
  linarith

/-- Biased assigned-fiber entropy from an actual whole-fiber count and
an entropy lower bound for the retained source population. The exact
retention loss is log(#whole/#retained), not a missing uniform-law premise. -/
theorem biased_assigned_entropy_of_whole_fibers
    {Ω T A : Type*} [Fintype Ω] [Fintype T] [Fintype A] [DecidableEq T] [DecidableEq A]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace T] [MeasurableSingletonClass T]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (atom : Ω → T) (assign : T → A) (whole retained : Finset T)
    (hsub : retained ⊆ whole) (hsupp : ∀ ω, 0 < p ω → atom ω ∈ retained)
    {ℓ value deficit : ℝ}
    (hfloor : ∀ t ∈ retained,
      value * ℓ ≤ Real.log ((whole.filter (fun s => assign s = assign t)).card : ℝ))
    (hatom : Real.log (retained.card : ℝ) - deficit * ℓ ≤ entropy (tableMeasure p) atom) :
    value * ℓ - Real.log ((whole.card : ℝ) / retained.card) - deficit * ℓ ≤
      conditional (tableMeasure p) atom (fun ω => assign (atom ω)) := by
  classical
  haveI : MeasureTheory.IsProbabilityMeasure (tableMeasure p) := tableMeasure_probability p hp hsum
  have hpPositive : 0 < ∑ ω, p ω := by rw [hsum]; norm_num
  obtain ⟨ω₀, -, hω₀⟩ := (Finset.sum_pos_iff_of_nonneg (fun ω _ => hp ω)).mp hpPositive
  have hretained : retained.Nonempty := ⟨atom ω₀, hsupp ω₀ hω₀⟩
  have hwhole : whole.Nonempty := hretained.mono hsub
  have hretpos : (0 : ℝ) < retained.card := Nat.cast_pos.mpr hretained.card_pos
  have hwholepos : (0 : ℝ) < whole.card := Nat.cast_pos.mpr hwhole.card_pos
  have hlabels := log_assigned_labels_le_of_whole_fibers whole retained assign hsub hretained hfloor
  have hbound := Submission.Lib.BR3PacketScore.conditional_le_mean_log_lists
    p hp hsum (fun ω => assign (atom ω)) (fun _ => ()) (fun _ => retained.image assign)
    (fun ω hω => Finset.mem_image_of_mem assign (hsupp ω hω))
  have hpairConst : entropy (tableMeasure p) (fun ω => (assign (atom ω), ())) =
      entropy (tableMeasure p) (fun ω => assign (atom ω)) := by
    exact entropy_comp_injective (tableMeasure p) Measurable.of_discrete
      (fun a : A => (a, ())) (fun _ _ hh => congrArg Prod.fst hh)
  have hassigned : entropy (tableMeasure p) (fun ω => assign (atom ω)) ≤
      Real.log ((retained.image assign).card : ℝ) := by
    unfold conditional at hbound
    rw [hpairConst, entropy_const, sub_zero, ← Finset.sum_mul, hsum, one_mul] at hbound
    exact hbound
  have hpair : entropy (tableMeasure p) (fun ω => (atom ω, assign (atom ω))) =
      entropy (tableMeasure p) atom := by
    exact entropy_comp_injective (tableMeasure p) Measurable.of_discrete
      (fun t : T => (t, assign t)) (fun _ _ hh => congrArg Prod.fst hh)
  unfold conditional
  rw [hpair, Real.log_div hwholepos.ne' hretpos.ne']
  linarith

end Cut

end Submission.Lib.BR3RootAlignment
