/-
Adapted from: here:o071

Finite pair cap helpers written by session x0270 on o071;
PairInformation was written by session x0303 (commit d13489b).
The library form has no dependency on any obligation module.
-/

import Submission.Lib.BR3Transport
import Submission.Lib.BR3RateModel

namespace Submission.Obl.br3_pair_intersection_information

open Finset
open Submission.Lib.BR3Transport
open Submission.Lib.BR3RateModel
open scoped Classical

noncomputable def rectangleShift (B A : ℝ) (r z : ℂ) (s : Bool × Bool) : ℂ :=
  z + Complex.mk (if s.1 then B else -B) (if s.2 then A else -A) / r

/-- Centers of a simultaneous covering of the velocity and intercept
rectangles, obtained by repeatedly using the four-rectangle cover. -/
noncomputable def dyadicCenters (B A : ℝ) (r : ℂ) : ℕ → ℂ → ℂ → Finset (ℂ × ℂ)
  | 0, z, w => {(z, w)}
  | N + 1, z, w => univ.biUnion fun s : (Bool × Bool) × (Bool × Bool) =>
      dyadicCenters B A r N
        (rectangleShift ((2 : ℝ) ^ N * B) ((2 : ℝ) ^ N * A) r z s.1)
        (rectangleShift ((2 : ℝ) ^ N * B) ((2 : ℝ) ^ N * A) r w s.2)

lemma dyadicCenters_card (B A : ℝ) (r : ℂ) (N : ℕ) (z w : ℂ) :
    (dyadicCenters B A r N z w).card ≤ 16 ^ N := by
  induction N generalizing z w with
  | zero => simp [dyadicCenters]
  | succ N ih =>
    calc
      _ ≤ ∑ s : (Bool × Bool) × (Bool × Bool),
          (dyadicCenters B A r N
            (rectangleShift ((2 : ℝ) ^ N * B) ((2 : ℝ) ^ N * A) r z s.1)
            (rectangleShift ((2 : ℝ) ^ N * B) ((2 : ℝ) ^ N * A) r w s.2)).card :=
        card_biUnion_le
      _ ≤ ∑ _s : (Bool × Bool) × (Bool × Bool), 16 ^ N :=
        sum_le_sum fun _ _ => ih _ _
      _ = 16 ^ (N + 1) := by simp [pow_succ, Nat.mul_comm]

lemma mem_dyadic_cover {B A : ℝ} {r : ℂ} (hr : r ≠ 0) (N : ℕ)
    {v x z w : ℂ}
    (hv : InRectangle v z r ((2 : ℝ) ^ N * B) ((2 : ℝ) ^ N * A))
    (hx : InRectangle x w r ((2 : ℝ) ^ N * B) ((2 : ℝ) ^ N * A)) :
    ∃ q ∈ dyadicCenters B A r N z w,
      InRectangle v q.1 r B A ∧ InRectangle x q.2 r B A := by
  induction N generalizing z w with
  | zero => exact ⟨(z, w), by simp [dyadicCenters], by simpa using hv, by simpa using hx⟩
  | succ N ih =>
    have hpow (b : ℝ) : (2 : ℝ) ^ (N + 1) * b = 2 * ((2 : ℝ) ^ N * b) := by
      rw [pow_succ]
      ring
    rw [hpow B, hpow A] at hv hx
    obtain ⟨s, hs⟩ := rectangle_four_cover hr hv
    obtain ⟨t, ht⟩ := rectangle_four_cover hr hx
    obtain ⟨q, hq, hqv, hqx⟩ := ih hs ht
    refine ⟨q, ?_, hqv, hqx⟩
    exact mem_biUnion.mpr ⟨(s, t), mem_univ _, hq⟩

/-- A fixed enlargement of a cap costs only its fixed covering constant.
The subset and the particle alphabet may have arbitrary finite sizes. -/
theorem capMassBound_enlarged {n : ℕ} {ρ γ L h B A : ℝ}
    {μ : Fin n → ℝ} {V A₀ : Fin n → ℂ}
    (hρ : 0 ≤ ρ) (hμ : ∀ i, 0 ≤ μ i) (hcap : CapMassBound ρ γ L μ V A₀ h)
    (hB : 0 ≤ B) (hBA : B ≤ A) (hAL : A ≤ L)
    (r z w : ℂ) (hr : ‖r‖ = 1) (N : ℕ) (S : Finset (Fin n))
    (hS : ∀ i ∈ S,
      InRectangle (V i) z r ((2 : ℝ) ^ N * ρ ^ B) ((2 : ℝ) ^ N * ρ ^ A) ∧
      InRectangle (A₀ i) w r ((2 : ℝ) ^ N * ρ ^ B) ((2 : ℝ) ^ N * ρ ^ A)) :
    ∑ i ∈ S, μ i ≤ (16 : ℝ) ^ N * ρ ^ ((1 + γ) * B + (1 - γ) * A - h) := by
  have hr0 : r ≠ 0 := by intro hh; simp [hh] at hr
  let centers := dyadicCenters (ρ ^ B) (ρ ^ A) r N z w
  let inside (q : ℂ × ℂ) (i : Fin n) : Prop :=
    InRectangle (V i) q.1 r (ρ ^ B) (ρ ^ A) ∧
      InRectangle (A₀ i) q.2 r (ρ ^ B) (ρ ^ A)
  have hc (q : ℂ × ℂ) : (∑ i, if inside q i then μ i else 0) ≤
      ρ ^ ((1 + γ) * B + (1 - γ) * A - h) := by
    have hh := hcap B A r q.1 q.2 hB hBA hAL hr
    simpa only [inside, InRectangle, and_assoc, sum_filter] using hh
  have hpoint (i : Fin n) (hi : i ∈ S) :
      μ i ≤ ∑ q ∈ centers, if inside q i then μ i else 0 := by
    obtain ⟨q, hq, hqv, hqx⟩ := mem_dyadic_cover hr0 N (hS i hi).1 (hS i hi).2
    have hh := single_le_sum (s := centers) (f := fun q => if inside q i then μ i else 0)
      (fun _ _ => by split_ifs <;> first | exact hμ i | exact le_rfl) hq
    simpa only [ite_eq_left (show inside q i from ⟨hqv, hqx⟩)] using hh
  have hrpow : 0 ≤ ρ ^ ((1 + γ) * B + (1 - γ) * A - h) := Real.rpow_nonneg hρ _
  calc
    _ ≤ ∑ i ∈ S, ∑ q ∈ centers, if inside q i then μ i else 0 :=
      sum_le_sum hpoint
    _ = ∑ q ∈ centers, ∑ i ∈ S, if inside q i then μ i else 0 := sum_comm
    _ ≤ ∑ q ∈ centers, ∑ i, if inside q i then μ i else 0 := by
      apply sum_le_sum
      intro q _
      exact sum_le_sum_of_subset_of_nonneg (subset_univ S)
        (fun i _ _ => by split_ifs <;> first | exact hμ i | exact le_rfl)
    _ ≤ ∑ _q ∈ centers, ρ ^ ((1 + γ) * B + (1 - γ) * A - h) :=
      sum_le_sum fun q _ => hc q
    _ = (centers.card : ℝ) * ρ ^ ((1 + γ) * B + (1 - γ) * A - h) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ (16 : ℝ) ^ N * ρ ^ ((1 + γ) * B + (1 - γ) * A - h) := by
      apply mul_le_mul_of_nonneg_right _ hrpow
      exact_mod_cast dyadicCenters_card (ρ ^ B) (ρ ^ A) r N z w

end Submission.Obl.br3_pair_intersection_information
