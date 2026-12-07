import Submission.Lib.BR3Incidence

namespace Submission.Obl.br3_rw_multiscale_of_expansion

open Finset

/-- Restricting to a fraction `θ` of a normalized Frostman set loses `θ⁻¹`
in the ball-count constant. -/
theorem nonconcentrated_subset_fraction {X : Type*} [PseudoMetricSpace X]
    {δ u C θ : ℝ} {P Q : Finset X}
    (h : Submission.Lib.BR3Incidence.Nonconcentrated δ u C P)
    (hδ : 0 < δ) (hC : 0 ≤ C) (hθ : 0 < θ) (hQP : Q ⊆ P)
    (hmass : θ * P.card ≤ (Q.card : ℝ)) :
    Submission.Lib.BR3Incidence.Nonconcentrated δ u (C / θ) Q := by
  classical
  have hcard : (P.card : ℝ) ≤ Q.card / θ :=
    (le_div_iff₀ hθ).mpr (by simpa only [mul_comm] using hmass)
  intro z r hδr hr
  calc
    _ ≤ ((P.filter (fun x => dist x z ≤ r)).card : ℝ) := by
      exact_mod_cast card_le_card (fun x hx =>
        mem_filter.mpr ⟨hQP (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩)
    _ ≤ C * r ^ u * P.card := h z r hδr hr
    _ ≤ C * r ^ u * (Q.card / θ) :=
      mul_le_mul_of_nonneg_left hcard
        (mul_nonneg hC (Real.rpow_nonneg (hδ.trans_le hδr).le u))
    _ = _ := by ring

/-- A subset of relative size `δ^ε` adds only `ε` to the input loss. -/
theorem nonconcentrated_subset_rpow {X : Type*} [PseudoMetricSpace X]
    {δ u h ε : ℝ} {P Q : Finset X}
    (hnc : Submission.Lib.BR3Incidence.Nonconcentrated δ u (δ ^ (-h)) P)
    (hδ : 0 < δ) (hQP : Q ⊆ P) (hmass : δ ^ ε * P.card ≤ (Q.card : ℝ)) :
    Submission.Lib.BR3Incidence.Nonconcentrated δ u (δ ^ (-(h + ε))) Q := by
  have hh := nonconcentrated_subset_fraction hnc hδ (Real.rpow_nonneg hδ.le _)
    (Real.rpow_pos_of_pos hδ ε) hQP hmass
  have heq : δ ^ (-h) / δ ^ ε = δ ^ (-(h + ε)) := by
    rw [← Real.rpow_sub hδ]
    congr 1
    ring
  rwa [heq] at hh

/-- Robust existence in every sufficiently large coefficient subset implies
that almost every coefficient is good. This is the finite counting step used
with either expansion input after transferring its Frostman hypothesis. -/
theorem card_bad_lt_of_exists_in_large_subset {X : Type*} [DecidableEq X]
    (S : Finset X) (Good : X → Prop) [DecidablePred Good] {θ : ℝ}
    (hS : S.Nonempty) (hθ : 0 < θ)
    (hex : ∀ Q : Finset X, Q ⊆ S → Q.Nonempty →
      θ * S.card ≤ (Q.card : ℝ) → ∃ x ∈ Q, Good x) :
    ((S.filter (fun x => ¬ Good x)).card : ℝ) < θ * S.card := by
  classical
  by_contra hbad
  have hmass : θ * S.card ≤ ((S.filter (fun x => ¬ Good x)).card : ℝ) :=
    le_of_not_gt hbad
  have hpos : (0 : ℝ) < (S.filter (fun x => ¬ Good x)).card :=
    (mul_pos hθ (Nat.cast_pos.mpr hS.card_pos)).trans_le hmass
  obtain ⟨x, hx, hgood⟩ := hex (S.filter (fun x => ¬ Good x)) (filter_subset _ _)
    (card_pos.mp (Nat.cast_pos.mp hpos)) hmass
  exact (mem_filter.mp hx).2 hgood

theorem card_good_gt_of_exists_in_large_subset {X : Type*} [DecidableEq X]
    (S : Finset X) (Good : X → Prop) [DecidablePred Good] {θ : ℝ}
    (hS : S.Nonempty) (hθ : 0 < θ)
    (hex : ∀ Q : Finset X, Q ⊆ S → Q.Nonempty →
      θ * S.card ≤ (Q.card : ℝ) → ∃ x ∈ Q, Good x) :
    (1 - θ) * S.card < ((S.filter Good).card : ℝ) := by
  have hbad := card_bad_lt_of_exists_in_large_subset S Good hS hθ hex
  have hsplit : ((S.filter Good).card : ℝ) +
      ((S.filter (fun x => ¬ Good x)).card : ℝ) = S.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := S) Good
  nlinarith

/-- A robust selector on Frostman subsets gives a quantitative abundance of
good coefficients. The unused input loss pays for restricting the coefficient
set; this applies to either the ABC or the projection selector. -/
theorem card_good_gt_of_frostman_selection {X : Type*} [PseudoMetricSpace X]
    [DecidableEq X] (S : Finset X) (Good : X → Prop) [DecidablePred Good]
    {δ u h₀ h ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hS : S.Nonempty)
    (hnc : Submission.Lib.BR3Incidence.Nonconcentrated δ u (δ ^ (-h₀)) S)
    (hloss : h₀ + ε ≤ h)
    (hselect : ∀ Q : Finset X, Q ⊆ S → Q.Nonempty →
      Submission.Lib.BR3Incidence.Nonconcentrated δ u (δ ^ (-h)) Q →
        ∃ x ∈ Q, Good x) :
    (1 - δ ^ ε) * S.card < ((S.filter Good).card : ℝ) := by
  apply card_good_gt_of_exists_in_large_subset S Good hS (Real.rpow_pos_of_pos hδ ε)
  intro Q hQS hQ hmass
  apply hselect Q hQS hQ
  exact (nonconcentrated_subset_rpow hnc hδ hQS hmass).mono_constant hδ
    (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))

end Submission.Obl.br3_rw_multiscale_of_expansion
