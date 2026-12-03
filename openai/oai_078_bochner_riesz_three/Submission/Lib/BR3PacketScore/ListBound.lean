/-
Adapted from: here:o044

Finite packet-score calculus of Sections 9-10, developed by x0159 on o044 branch x0159.
-/

import Mathlib
import Submission.Lib.BR3PacketFinite.Information
import Submission.Lib.BR3Packet.LogSum

/-!
# Conditional entropy is at most the mean log-size of variable lists

If, on the support of a finite law, `X` lies in a finite list `list (Y)`
determined by `Y`, then `H(X | Y) ≤ 𝔼 log #list(Y)`.  The list size may depend on
`Y`; this is the form needed for the cap counts of Proposition 9.6, where the
contributors compatible with an aperture label `D` number at most
`ε^(w(D) - g)`, so that `H(T | D) + ℓ 𝔼 w(D) ≤ ℓ g`.
-/

open MeasureTheory Submission.Lib.BR3PacketFinite.Information

namespace Submission.Lib.BR3PacketScore

variable {Ω S T : Type*} [Fintype Ω] [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
  [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass S] [MeasurableSingletonClass T]

omit [Fintype S] [Fintype T] [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass S] [MeasurableSingletonClass T] in
/-- The pair mass of a finite law. -/
theorem pairMass_nonneg (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (X : Ω → S) (Y : Ω → T) (x : S) (y : T) :
    0 ≤ ∑ ω, (if X ω = x ∧ Y ω = y then p ω else 0) :=
  Finset.sum_nonneg fun ω _ => by split_ifs <;> simp [hp ω]

/-- **Variable list bound.** `H(X | Y) ≤ 𝔼 log #list(Y)` when `X ∈ list(Y)` on the
support. -/
theorem conditional_le_mean_log_lists (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hsum : ∑ ω, p ω = 1) (X : Ω → S) (Y : Ω → T) (list : T → Finset S)
    (hmem : ∀ ω, 0 < p ω → X ω ∈ list (Y ω)) :
    conditional (tableMeasure p) X Y ≤
      ∑ ω, p ω * Real.log ((list (Y ω)).card : ℝ) := by
  rw [conditional_table_eq_sum p hp hsum]
  -- pair and single masses
  set F : S → T → ℝ := fun x y => ∑ ω, (if X ω = x ∧ Y ω = y then p ω else 0) with hFdef
  set G : T → ℝ := fun y => ∑ ω, (if Y ω = y then p ω else 0) with hGdef
  have hFxy : ∀ ω, fiberMass p (fun v => (X v, Y v)) (X ω, Y ω) = F (X ω) (Y ω) := by
    intro ω
    unfold fiberMass
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> simp_all
  have hFy : ∀ ω, fiberMass p Y (Y ω) = G (Y ω) := by
    intro ω
    unfold fiberMass
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> simp_all
  have hle_F : ∀ ω, p ω ≤ F (X ω) (Y ω) := by
    intro ω
    simp only [hFdef]
    calc
      p ω = if X ω = X ω ∧ Y ω = Y ω then p ω else 0 := by simp
      _ ≤ _ := Finset.single_le_sum (f := fun v => if X v = X ω ∧ Y v = Y ω then p v else 0)
        (fun v _ => by split_ifs <;> simp [hp v]) (Finset.mem_univ ω)
  have hle_G : ∀ ω, p ω ≤ G (Y ω) := by
    intro ω
    simp only [hGdef]
    calc
      p ω = if Y ω = Y ω then p ω else 0 := by simp
      _ ≤ _ := Finset.single_le_sum (f := fun v => if Y v = Y ω then p v else 0)
        (fun v _ => by split_ifs <;> simp [hp v]) (Finset.mem_univ ω)
  -- positive pair mass forces membership in the list
  have hmemF : ∀ x y, 0 < F x y → x ∈ list y := by
    intro x y hxy
    obtain ⟨ω, -, hω⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
      (f := fun _ => (0 : ℝ)) (g := fun ω => if X ω = x ∧ Y ω = y then p ω else 0)
      (by simpa using hxy)
    split_ifs at hω with h
    · rw [← h.1, ← h.2]
      exact hmem ω hω
    · exact absurd hω (lt_irrefl 0)
  -- Step A: on each `Y`-fiber, `∑ p / F ≤ #list`
  have hA : ∀ y, ∑ ω, (if Y ω = y then p ω / F (X ω) y else 0) ≤ ((list y).card : ℝ) := by
    intro y
    have hregroup : ∑ ω, (if Y ω = y then p ω / F (X ω) y else 0) =
        ∑ x, (∑ ω, (if X ω = x ∧ Y ω = y then p ω else 0)) / F x y := by
      simp_rw [Finset.sum_div]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ω _
      by_cases hy : Y ω = y
      · rw [Finset.sum_eq_single (X ω)]
        · simp [hy]
        · intro x _ hx
          simp [Ne.symm hx]
        · simp
      · simp [hy]
    rw [hregroup]
    calc
      _ = ∑ x, (if 0 < F x y then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        show F x y / F x y = _
        split_ifs with h
        · exact div_self h.ne'
        · have : F x y = 0 := le_antisymm (not_lt.mp h) (pairMass_nonneg p hp X Y x y)
          simp [this]
      _ ≤ ∑ x, (if x ∈ list y then (1 : ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro x _
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (hmemF x y h1) h2
        · exact zero_le_one
        · exact le_rfl
      _ = ((list y).card : ℝ) := by
        rw [Finset.sum_boole]
        simp
  -- Step B: the Gibbs weights
  set w : Ω → ℝ := fun ω => p ω * G (Y ω) / (F (X ω) (Y ω) * ((list (Y ω)).card : ℝ))
    with hwdef
  have hG_nn : ∀ y, 0 ≤ G y := fun y => Finset.sum_nonneg fun ω _ => by
    split_ifs <;> simp [hp ω]
  have hw : ∀ ω, 0 ≤ w ω := fun ω =>
    div_nonneg (mul_nonneg (hp ω) (hG_nn _))
      (mul_nonneg (pairMass_nonneg p hp X Y _ _) (Nat.cast_nonneg _))
  have hcard_pos : ∀ ω, 0 < p ω → (0 : ℝ) < (list (Y ω)).card := fun ω hω =>
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨X ω, hmem ω hω⟩)
  have hwpos : ∀ ω, 0 < p ω → 0 < w ω := fun ω hω =>
    div_pos (mul_pos hω (lt_of_lt_of_le hω (hle_G ω)))
      (mul_pos (lt_of_lt_of_le hω (hle_F ω)) (hcard_pos ω hω))
  have hwsum : ∑ ω, w ω ≤ 1 := by
    -- regroup by `Y`
    have hregroup : ∑ ω, w ω = ∑ y, G y / ((list y).card : ℝ) *
        ∑ ω, (if Y ω = y then p ω / F (X ω) y else 0) := by
      rw [← Finset.sum_fiberwise Finset.univ Y w]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro ω _
      split_ifs with hy
      · simp only [hwdef, hy]
        ring
      · ring
    rw [hregroup]
    calc
      _ ≤ ∑ y, G y := by
        apply Finset.sum_le_sum
        intro y _
        rcases (Nat.cast_nonneg (list y).card : (0 : ℝ) ≤ _).eq_or_lt with h0 | hpos
        · rw [← h0, div_zero, zero_mul]
          exact hG_nn y
        · calc
            G y / ((list y).card : ℝ) * ∑ ω, (if Y ω = y then p ω / F (X ω) y else 0)
                ≤ G y / ((list y).card : ℝ) * ((list y).card : ℝ) :=
              mul_le_mul_of_nonneg_left (hA y) (div_nonneg (hG_nn y) hpos.le)
            _ = G y := div_mul_cancel₀ _ hpos.ne'
      _ = 1 := by
        simp only [hGdef]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_ite_eq]
        simpa using hsum
  have hG := Submission.Lib.BR3Packet.finite_log_sum_le_log_bound Finset.univ p w
    (fun ω _ => hp ω) hsum (fun ω _ => hw ω) (fun ω _ hω => hwpos ω hω) hwsum
  rw [Real.log_one] at hG
  -- compare termwise
  have hterm : ∀ ω, p ω * (Real.log (fiberMass p Y (Y ω)) -
      Real.log (fiberMass p (fun v => (X v, Y v)) (X ω, Y ω))) =
      p ω * (Real.log (w ω) - Real.log (p ω)) + p ω * Real.log ((list (Y ω)).card : ℝ) := by
    intro ω
    rcases (hp ω).eq_or_lt with h0 | hω
    · rw [← h0]
      ring
    · rw [hFxy, hFy]
      have hGp := lt_of_lt_of_le hω (hle_G ω)
      have hFp := lt_of_lt_of_le hω (hle_F ω)
      have hLp := hcard_pos ω hω
      simp only [hwdef]
      rw [Real.log_div (mul_pos hω hGp).ne' (mul_pos hFp hLp).ne',
        Real.log_mul hω.ne' hGp.ne', Real.log_mul hFp.ne' hLp.ne']
      ring
  rw [Finset.sum_congr rfl (fun ω _ => hterm ω), Finset.sum_add_distrib]
  linarith

end Submission.Lib.BR3PacketScore
