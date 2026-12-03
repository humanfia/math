-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/RefinementLikelihood.lean.
-- Existing source and provenance comments are retained below.
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Pointwise

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.RefinementLikelihood

open Finset
open Submission.Lib.BR3PacketFinite.Information (fiberMass)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
  (fm fm_nonneg fm_pos sum_inverse_ratio_le sum_fiberMass_pair)

variable {Ω S T U : Type*} [Fintype Ω] [Fintype S] [Fintype T] [Fintype U]

/-- A conditional likelihood ratio is smaller than `epsilon` on mass at most
`epsilon`. The inverse-ratio estimate is the accepted finite information
inequality; no independence is assumed. -/
theorem small_ratio_mass (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hsum : ∑ ω, p ω = 1) (A : Ω → S) (B : Ω → T) (C : Ω → U)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (∑ ω, if fm p (fun v => (A v, B v, C v)) ω * fm p C ω <
        ε * (fm p (fun v => (A v, C v)) ω * fm p (fun v => (B v, C v)) ω)
      then p ω else 0) ≤ ε := by
  classical
  letI : MeasurableSpace Ω := ⊤
  letI : MeasurableSpace S := ⊤
  letI : MeasurableSpace T := ⊤
  letI : MeasurableSpace U := ⊤
  let r : Ω → ℝ := fun ω =>
    fm p (fun v => (A v, C v)) ω * fm p (fun v => (B v, C v)) ω /
      (fm p (fun v => (A v, B v, C v)) ω * fm p C ω)
  have hr (ω : Ω) : 0 ≤ r ω := by
    exact div_nonneg (mul_nonneg (fm_nonneg hp _ _) (fm_nonneg hp _ _))
      (mul_nonneg (fm_nonneg hp _ _) (fm_nonneg hp _ _))
  calc
    _ ≤ ∑ ω, ε * (p ω * r ω) := by
      apply Finset.sum_le_sum
      intro ω _
      split_ifs with hbad
      · rcases (hp ω).eq_or_lt with hzero | hpos
        · simp [← hzero]
        · have hden : 0 < fm p (fun v => (A v, B v, C v)) ω * fm p C ω :=
            mul_pos (fm_pos hp _ hpos) (fm_pos hp _ hpos)
          have hratio : 1 ≤ ε * r ω := by
            dsimp [r]
            rw [← mul_div_assoc, le_div_iff₀ hden, one_mul]
            exact hbad.le
          calc
            _ = p ω * 1 := (mul_one _).symm
            _ ≤ p ω * (ε * r ω) := mul_le_mul_of_nonneg_left hratio (hp ω)
            _ = _ := by ring
      · exact mul_nonneg hε (mul_nonneg (hp ω) (hr ω))
    _ = ε * ∑ ω, p ω * r ω := (Finset.mul_sum _ _ _).symm
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left (sum_inverse_ratio_le p hp hsum A B C) hε
    _ = ε := mul_one _

omit [Fintype T] [Fintype U] in
/-- Adjoining a function of a label does not change any of its fibre masses. -/
theorem pair_mass_of_refinement (p : Ω → ℝ) (B : Ω → T) (C : Ω → U)
    (f : T → U) (hf : ∀ ω, C ω = f (B ω)) (ω : Ω) :
    fm p (fun v => (B v, C v)) ω = fm p B ω := by
  classical
  unfold fm fiberMass
  apply Finset.sum_congr rfl
  intro v _
  have heq : (B v = B ω ∧ C v = C ω) ↔ B v = B ω := by
    constructor
    · exact And.left
    · intro h
      exact ⟨h, by rw [hf v, hf ω, h]⟩
  simp only [Prod.mk.injEq, heq]

omit [Fintype S] [Fintype T] [Fintype U] in
theorem triple_mass_of_refinement (p : Ω → ℝ) (A : Ω → S) (B : Ω → T)
    (C : Ω → U) (f : T → U) (hf : ∀ ω, C ω = f (B ω)) (ω : Ω) :
    fm p (fun v => (A v, B v, C v)) ω = fm p (fun v => (A v, B v)) ω := by
  classical
  unfold fm fiberMass
  apply Finset.sum_congr rfl
  intro v _
  have heq : (A v = A ω ∧ B v = B ω ∧ C v = C ω) ↔
      (A v = A ω ∧ B v = B ω) := by
    constructor
    · exact fun h => ⟨h.1, h.2.1⟩
    · intro h
      exact ⟨h.1, h.2, by rw [hf v, hf ω, h.2]⟩
  simp only [Prod.mk.injEq, heq]

/-- A lower conditional atom bound on a coarse line label transfers to the
fine line label after deleting at most an additional `epsilon` of the
incidence mass. This is a statement about the original law, before any edge
deletion, so its populations can later pay for all retained occupied cells. -/
theorem fine_small_mass_le (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hsum : ∑ ω, p ω = 1) (A : Ω → S) (B : Ω → T) (C : Ω → U)
    (f : T → U) (hf : ∀ ω, C ω = f (B ω))
    {ε q β : ℝ} (hε : 0 ≤ ε)
    (hcoarse : (∑ ω, if fm p (fun v => (A v, C v)) ω < q * fm p C ω
      then p ω else 0) ≤ β) :
    (∑ ω, if fm p (fun v => (A v, B v)) ω < ε * q * fm p B ω
      then p ω else 0) ≤ β + ε := by
  classical
  have hratio := small_ratio_mass p hp hsum A B C hε
  simp_rw [pair_mass_of_refinement p B C f hf,
    triple_mass_of_refinement p A B C f hf] at hratio
  have hpoint (ω : Ω) :
      (if fm p (fun v => (A v, B v)) ω < ε * q * fm p B ω then p ω else 0) ≤
      (if fm p (fun v => (A v, C v)) ω < q * fm p C ω then p ω else 0) +
      (if fm p (fun v => (A v, B v)) ω * fm p C ω <
        ε * (fm p (fun v => (A v, C v)) ω * fm p B ω) then p ω else 0) := by
    by_cases hsmall : fm p (fun v => (A v, B v)) ω < ε * q * fm p B ω
    · rw [if_pos hsmall]
      by_cases hcb : fm p (fun v => (A v, C v)) ω < q * fm p C ω
      · rw [if_pos hcb]
        split_ifs <;> linarith [hp ω]
      · rw [if_neg hcb, zero_add]
        by_cases hrb : fm p (fun v => (A v, B v)) ω * fm p C ω <
            ε * (fm p (fun v => (A v, C v)) ω * fm p B ω)
        · rw [if_pos hrb]
        · rcases (hp ω).eq_or_lt with hzero | hpos
          · simp [← hzero]
          · have hCpos : 0 < fm p C ω := fm_pos hp _ hpos
            have h1 := mul_le_mul_of_nonneg_right (le_of_not_gt hcb)
              (mul_nonneg hε (fm_nonneg hp B ω))
            have h2 := le_of_not_gt hrb
            have h3 := mul_lt_mul_of_pos_right hsmall hCpos
            exfalso
            nlinarith
    · rw [if_neg hsmall]
      exact add_nonneg (by split_ifs <;> linarith [hp ω])
        (by split_ifs <;> linarith [hp ω])
  calc
    _ ≤ ∑ ω, (
        (if fm p (fun v => (A v, C v)) ω < q * fm p C ω then p ω else 0) +
        (if fm p (fun v => (A v, B v)) ω * fm p C ω <
          ε * (fm p (fun v => (A v, C v)) ω * fm p B ω) then p ω else 0)) :=
      Finset.sum_le_sum (fun ω _ => hpoint ω)
    _ = _ := Finset.sum_add_distrib
    _ ≤ β + ε := add_le_add hcoarse hratio

/-- Retaining sufficiently large ORIGINAL conditional atoms gives a uniform
upper bound for the occupied point labels of every fine line label. It costs
at most `beta + epsilon` of the original incidence law. -/
theorem prune_fine_atoms [DecidableEq S] [DecidableEq T]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hsum : ∑ ω, p ω = 1) (A : Ω → S) (B : Ω → T) (C : Ω → U)
    (f : T → U) (hf : ∀ ω, C ω = f (B ω))
    {ε q β : ℝ} (hε : 0 < ε) (hq : 0 < q)
    (hcoarse : (∑ ω, if fm p (fun v => (A v, C v)) ω < q * fm p C ω
      then p ω else 0) ≤ β) :
    ∃ V : Finset Ω, 1 - β - ε ≤ ∑ ω ∈ V, p ω ∧
      (∀ ω ∈ V, 0 < p ω ∧
        ε * q * fm p B ω ≤ fm p (fun v => (A v, B v)) ω) ∧
      ∀ b : T, ε * q * (((V.filter (fun ω => B ω = b)).image A).card : ℝ) ≤ 1 := by
  classical
  have htail := fine_small_mass_le p hp hsum A B C f hf hε.le hcoarse
  let bad : Ω → Prop := fun ω => fm p (fun v => (A v, B v)) ω < ε * q * fm p B ω
  let V : Finset Ω := Finset.univ.filter (fun ω => 0 < p ω ∧ ¬bad ω)
  have hmass : (∑ ω ∈ V, p ω) = 1 - ∑ ω, if bad ω then p ω else 0 := by
    have hsplit : (∑ ω ∈ V, p ω) + (∑ ω, if bad ω then p ω else 0) = ∑ ω, p ω := by
      rw [Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro ω _
      by_cases hpos : 0 < p ω
      · by_cases hb : bad ω <;> simp [hpos, hb]
      · have hz : p ω = 0 := le_antisymm (le_of_not_gt hpos) (hp ω)
        simp [hz]
    linarith
  have hmem (ω : Ω) (hω : ω ∈ V) : 0 < p ω ∧
      ε * q * fm p B ω ≤ fm p (fun v => (A v, B v)) ω := by
    obtain ⟨_, hpos, hgood⟩ := Finset.mem_filter.mp hω
    exact ⟨hpos, le_of_not_gt hgood⟩
  refine ⟨V, by rw [hmass]; linarith, hmem, ?_⟩
  intro b
  let W := (V.filter (fun ω => B ω = b)).image A
  by_cases hW : W.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hW
    obtain ⟨ω₀, hω₀, _⟩ := Finset.mem_image.mp ha₀
    obtain ⟨hω₀V, hω₀b⟩ := Finset.mem_filter.mp hω₀
    have hbpos : 0 < fiberMass p B b := by
      have := fm_pos hp B (hmem ω₀ hω₀V).1
      simpa only [fm, hω₀b] using this
    have hcell (a : S) (ha : a ∈ W) :
        ε * q * fiberMass p B b ≤ fiberMass p (fun v => (A v, B v)) (a, b) := by
      obtain ⟨ω, hω, hωa⟩ := Finset.mem_image.mp ha
      obtain ⟨hωV, hωb⟩ := Finset.mem_filter.mp hω
      have := (hmem ω hωV).2
      simpa only [fm, hωa, hωb] using this
    have hbound : (ε * q * (W.card : ℝ)) * fiberMass p B b ≤ fiberMass p B b := by
      calc
        _ = ∑ _a ∈ W, ε * q * fiberMass p B b := by simp; ring
        _ ≤ ∑ a ∈ W, fiberMass p (fun v => (A v, B v)) (a, b) :=
          Finset.sum_le_sum (fun a ha => hcell a ha)
        _ ≤ ∑ a : S, fiberMass p (fun v => (A v, B v)) (a, b) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
            intro a _ _
            unfold fiberMass
            exact Finset.sum_nonneg (fun ω _ => by split_ifs <;> linarith [hp ω]))
        _ = fiberMass p B b := sum_fiberMass_pair p A B b
    exact (mul_le_mul_iff_left₀ hbpos).mp (by simpa using hbound)
  · have hW0 : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hW
    change ε * q * (W.card : ℝ) ≤ 1
    simp [hW0]

end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.RefinementLikelihood
