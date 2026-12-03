/- Adapted from: here:o161

Own o161/x0586 proofs, commits 5e7d0c8, d3c7ceb, 04eebc0, fe805bc, 1d8e738;
promoted from `Submission/Obl/br3_rw_saturated_small_slope_normalization/Basic.lean`.
-/

import Mathlib
import ChallengeDeps
import Submission.Lib.BR3Incidence
import Submission.Lib.BR3TwoSided.Packing
import Submission.Lib.BR3AffineGain.SamplingCore.Scales

namespace Submission.Lib.BR3TwoSided

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def Upper (ρ η d : ℝ) (P : Finset Plane) : Prop :=
  ∀ z r, ρ ≤ r → r ≤ 1 →
    ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ d * P.card

def Lower (ρ η d : ℝ) (P : Finset Plane) : Prop :=
  ∀ x ∈ P, ∀ r, ρ ≤ r → r ≤ 1 →
    ρ ^ η * r ^ d * P.card ≤ ((P.filter (fun y => dist y x ≤ r)).card : ℝ)

def Configuration (ρ η s d : ℝ) (P : Finset Plane) (m : ℕ)
    (T : Plane → Finset Plane) : Prop :=
  P.Nonempty ∧
  (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) ∧
  (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) ∧
  Upper ρ η d P ∧ 0 < m ∧
  (∀ x ∈ P, (T x).card = m ∧
    (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
    (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧
    Upper ρ η s (T x) ∧
    (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ))

def Rate (s d b : ℝ) : Prop :=
  ∀ α, 0 < α → ∃ η D c, 0 < η ∧ 0 < D ∧ 0 < c ∧
    ∀ ρ, 0 < ρ → ρ < D → ∀ P m T,
      Configuration ρ η s d P m T →
      c * ρ ^ (-b + α) * m ≤ ((P.biUnion T).card : ℝ)

def FixedGain (s d t : ℝ) : Prop :=
  ∃ e η D, 0 < e ∧ 0 < η ∧ 0 < D ∧
    ∀ ρ, 0 < ρ → ρ < D → ρ < 1 → ∀ P m T,
      Configuration ρ η s d P m T → Lower ρ η d P →
      (∀ x ∈ P, Lower ρ η s (T x)) →
      ρ ^ (-(t + e)) * m ≤ ((P.biUnion T).card : ℝ)

def SmallSlopeWitness (s d t ξ η D : ℝ) : Prop :=
  ∃ ρ, 0 < ρ ∧ ρ < D ∧ ρ < 1 ∧ ∃ P m T,
    Configuration ρ η s d P m T ∧ Lower ρ η d P ∧
    (∀ x ∈ P, Lower ρ η s (T x)) ∧
    ((P.biUnion T).card : ℝ) < ρ ^ (-(t + ξ)) * m ∧
    (((P.biUnion T).image (fun l => ⌊l 0 / ρ⌋)).card : ℝ) ≤ ρ ^ (-s - ξ)

def SmallSlope (s d t : ℝ) : Prop :=
  ∀ ξ η D, 0 < ξ → 0 < η → 0 < D → SmallSlopeWitness s d t ξ η D

theorem Upper.weaken {ρ η η' d : ℝ} {P : Finset Plane} (h : Upper ρ η d P)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : η ≤ η') : Upper ρ η' d P :=
  Submission.Lib.BR3Incidence.Nonconcentrated.mono_constant h hρ
    (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (neg_le_neg hη))

theorem Lower.weaken {ρ η η' d : ℝ} {P : Finset Plane} (h : Lower ρ η d P)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : η ≤ η') : Lower ρ η' d P := by
  intro x hx r hρr hr1
  refine le_trans ?_ (h x hx r hρr hr1)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 hη)
      (Real.rpow_nonneg (hρ.le.trans hρr) d)) (Nat.cast_nonneg _)

theorem Upper.restrict {ρ η ζ d : ℝ} {P Q : Finset Plane} (h : Upper ρ η d P)
    (hρ : 0 < ρ) (hQP : Q ⊆ P) (hret : ρ ^ ζ * P.card ≤ (Q.card : ℝ)) :
    Upper ρ (η + ζ) d Q := by
  classical
  intro z r hρr hr1
  calc
    ((Q.filter (fun x => dist x z ≤ r)).card : ℝ) ≤
        ((P.filter (fun x => dist x z ≤ r)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hQP))
    _ ≤ ρ ^ (-η) * r ^ d * P.card := h z r hρr hr1
    _ = (ρ ^ (-(η + ζ)) * r ^ d) * (ρ ^ ζ * P.card) := by
      calc
        _ = (ρ ^ (-(η + ζ)) * ρ ^ ζ) * r ^ d * P.card := by
          rw [← Real.rpow_add hρ, show -(η + ζ) + ζ = -η by ring]
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hret
      (mul_nonneg (Real.rpow_nonneg hρ.le _) (Real.rpow_nonneg (hρ.le.trans hρr) _))

theorem Configuration.toIncidence {ρ η s d : ℝ} {P : Finset Plane} {m : ℕ}
    {T : Plane → Finset Plane} (h : Configuration ρ η s d P m T) :
    Submission.Lib.BR3Incidence.Configuration ρ η s d m P T := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact_mod_cast (h.2.2.2.2.2 x hx).1.ge
  · intro x hx
    have hc := (h.2.2.2.2.2 x hx).1
    rw [hc]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  · exact fun x hx => (h.2.2.2.2.2 x hx).2.1
  · exact fun x hx => (h.2.2.2.2.2 x hx).2.2.1
  · exact fun x hx => (h.2.2.2.2.2 x hx).2.2.2.1
  · exact fun x hx => (h.2.2.2.2.2 x hx).2.2.2.2

theorem Configuration.weaken {ρ η η' s d : ℝ} {P : Finset Plane} {m : ℕ}
    {T : Plane → Finset Plane} (h : Configuration ρ η s d P m T)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : η ≤ η') : Configuration ρ η' s d P m T := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.weaken hρ hρ1 hη, h.2.2.2.2.1, ?_⟩
  intro x hx
  have hc := h.2.2.2.2.2 x hx
  exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1.weaken hρ hρ1 hη, hc.2.2.2.2⟩

/-- Negating the precise gain assertion preserves every actual geometric
hypothesis, including both centered lower bounds and the exact row size. -/
theorem exists_bad_configuration {s d t : ℝ} (h : ¬ FixedGain s d t)
    {ξ η D : ℝ} (hξ : 0 < ξ) (hη : 0 < η) (hD : 0 < D) :
    ∃ ρ, 0 < ρ ∧ ρ < D ∧ ρ < 1 ∧ ∃ P m T,
      Configuration ρ η s d P m T ∧ Lower ρ η d P ∧
      (∀ x ∈ P, Lower ρ η s (T x)) ∧
      ((P.biUnion T).card : ℝ) < ρ ^ (-(t + ξ)) * m := by
  classical
  by_contra hn
  apply h
  refine ⟨ξ, η, D, hξ, hη, hD, ?_⟩
  intro ρ hρ hρD hρ1 P m T hC hLP hLT
  apply le_of_not_gt
  intro hbad
  exact hn ⟨ρ, hρ, hρD, hρ1, P, m, T, hC, hLP, hLT, hbad⟩

/-- A strict improvement in an incidence rate gives the coefficient-one
gain in the frozen statement, after absorbing its fixed constant. -/
theorem Rate.fixedGain {s d b t : ℝ} (h : Rate s d b) (htb : t < b) :
    FixedGain s d t := by
  let e := (b - t) / 4
  have he : 0 < e := by dsimp [e]; linarith
  obtain ⟨η, D, c, hη, hD, hc, hbound⟩ := h e he
  obtain ⟨D₀, hD₀, hsmall⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
      (t := e) (C := c⁻¹) he (inv_pos.mpr hc)
  refine ⟨e, η, min D D₀, he, hη, lt_min hD hD₀, ?_⟩
  intro ρ hρ hρD hρ1 P m T hC _ _
  have hρD' := hρD.trans_le (min_le_left D D₀)
  have hρD₀ := hρD.trans_le (min_le_right D D₀)
  have hpow : ρ ^ e ≤ c := by
    have hh := hsmall ρ hρ hρD₀
    have hmul := mul_le_mul_of_nonneg_left hh hc.le
    simpa [mul_assoc, hc.ne'] using hmul
  have hshift : ρ ^ (-(t + e)) ≤ c * ρ ^ (-b + e) := by
    calc
      ρ ^ (-(t + e)) ≤ ρ ^ e * ρ ^ (-b + e) := by
        rw [← Real.rpow_add hρ]
        apply Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le
        dsimp [e]
        linarith
      _ ≤ c * ρ ^ (-b + e) := mul_le_mul_of_nonneg_right hpow (by positivity)
  exact (mul_le_mul_of_nonneg_right hshift (Nat.cast_nonneg m)).trans
    (hbound ρ hρ hρD' P m T hC)

/-- The two-sided populations bound a separated planar population from both
sides without modifying it. -/
theorem population_bounds {ρ η d : ℝ} {P : Finset Plane}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hP : P.Nonempty)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y)
    (hU : Upper ρ η d P) (hL : Lower ρ η d P) :
    ρ ^ (η - d) ≤ (P.card : ℝ) ∧ (P.card : ℝ) ≤ 100 * ρ ^ (-d - η) := by
  refine ⟨Submission.Lib.BR3Incidence.Nonconcentrated.card_lower hU hρ hρ1 hP, ?_⟩
  obtain ⟨x, hx⟩ := hP
  have hlow := hL x hx ρ le_rfl hρ1
  have hpack := Submission.Lib.BR3TwoSided.Packing.separated_ball_card
    hρ le_rfl P hsep x
  have hmul : ρ ^ η * ρ ^ d * P.card ≤ 100 := by
    simpa [div_self hρ.ne'] using hlow.trans hpack
  have hpos : 0 < ρ ^ η * ρ ^ d := by positivity
  apply (mul_le_mul_iff_right₀ hpos).mp
  calc
    (ρ ^ η * ρ ^ d) * (P.card : ℝ) ≤ 100 := hmul
    _ = (ρ ^ η * ρ ^ d) * (100 * ρ ^ (-d - η)) := by
      calc
        100 = 100 * ρ ^ (η + d + (-d - η)) := by ring_nf; simp
        _ = (ρ ^ η * ρ ^ d) * (100 * ρ ^ (-d - η)) := by
          rw [Real.rpow_add hρ, Real.rpow_add hρ]
          ring

end Submission.Lib.BR3TwoSided
