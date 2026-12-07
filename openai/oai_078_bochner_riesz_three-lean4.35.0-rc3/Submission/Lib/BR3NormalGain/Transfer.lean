/-
Adapted from: here:o144
Own proofs by x0527: NormalPreparation.lean (1e2738e) and NormalGain.lean
(c660bc9). Uses accepted sampling, normal-net, pair-count and line-assignment
lemmas by importing BR3AffineGain; those proofs are not copied here.
-/

import Submission.Lib.BR3NormalGain.Preparation
import Submission.Lib.BR3AffineGain.Affine.EpsilonRanges

namespace Submission.Lib.BR3NormalGain

open Submission.Lib.BR3Incidence
open Submission.Lib.BR3AffineGain.Affine.NormalChart

/-- The finite normal-bush interface with the actual point exponent `d`. -/
def FiniteNormalGainAt (R s d κ e : ℝ) : Prop := by
  classical
  exact ∀ (P : Finset Plane) (B : Finset (Plane × Plane)),
    P.Nonempty → (∀ x ∈ P, ‖x‖ ≤ 4) →
    (∀ (z : Plane) (r : ℝ), R ≤ r →
      ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ R ^ (-κ) * r ^ d * P.card) →
    (∀ q ∈ B, q.1 ∈ P ∧ ‖q.2‖ = 1) →
    (∀ x ∈ P, R ^ (κ - s) ≤ ((B.filter (fun q => q.1 = x)).card : ℝ)) →
    (∀ p u v, (p, u) ∈ B → (p, v) ∈ B → u ≠ v → R ≤ dist u v) →
    (∀ x ∈ P, ∀ (z : Plane) (r : ℝ), ‖z‖ = 1 → R ≤ r →
      ((B.filter (fun q => q.1 = x ∧ dist q.2 z ≤ r)).card : ℝ) ≤
        R ^ (-κ) * (r / R) ^ s) →
    ∃ J ⊆ B, (∀ q ∈ J, ∀ q' ∈ J, q ≠ q' →
      (R ≤ dist q.2 q'.2 ∧ R ≤ dist q.2 (-q'.2)) ∨
        R ≤ |inner ℝ (q.1 - q'.1) q.2|) ∧ R ^ (-2 * s - e) ≤ (J.card : ℝ)

/-- Quantitative normal-bush gain, with the losses fixed before the mesh. -/
def FiniteNormalGain (s d : ℝ) : Prop :=
  ∃ e κ D : ℝ, 0 < e ∧ 0 < κ ∧ 0 < D ∧
    ∀ R : ℝ, 0 < R → R < D → FiniteNormalGainAt R s d κ e

/-- A general-dimensional finite normal-bush gain gives an affine gain for
arbitrary fiber mass, retaining the original union/fiber ratio. -/
theorem dimension_gain_of_finite_normal_gain {s d : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hd : 0 ≤ d) (H : FiniteNormalGain s d) :
    ∃ e : ℝ, 0 < e ∧ DimensionGain s d e := by
  classical
  obtain ⟨e, κ, D0, he, hκ, hD0, Hgain⟩ := H
  obtain ⟨D1, hD1, Hprepare⟩ := prepare_general_normal_bush hs hs1
    (show 0 < κ / 2 by positivity)
  obtain ⟨D2, hD2, Hsmall⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
      (show 0 < κ / 2 by positivity)
      (show 0 < (4 : ℝ) ^ (κ + 1) by positivity)
  let c : ℝ := (4 : ℝ) ^ (-2 * s - e) / 4
  refine ⟨e, he, κ / 128, min D1 (min D2 (min (D0 / 4) 1)), c,
    by positivity, by positivity, by dsimp [c]; positivity, ?_⟩
  intro ρ hρ hρD M P T cfg
  by_cases hm : 0 < M
  case neg =>
    exact (mul_nonpos_of_nonneg_of_nonpos (by dsimp [c]; positivity)
      (not_lt.mp hm)).trans (Nat.cast_nonneg _)
  have hρ1 : ρ ≤ 1 := (hρD.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))).le
  have hR : 0 < 4 * ρ := by positivity
  have hRD : 4 * ρ < D0 := by
    have := hρD.trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have hsmall := Hsmall ρ hρ
    (hρD.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hcoef {t : ℝ} (ht : t ≤ κ + 1) : (4 : ℝ) ^ t * ρ ^ (κ / 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) ht) (by positivity)).trans hsmall
  obtain ⟨b⟩ := Hprepare ρ (κ / 128) d M hρ
    (hρD.trans_le (min_le_left _ _)) (by positivity) (by linarith) hd
    hm P T cfg
  have hrhopow : ρ ^ (κ / 2) * ρ ^ (-κ) = ρ ^ (-(κ / 2)) := by
    rw [← Real.rpow_add hρ]
    congr 1
    ring
  have hmass (x : P) : (4 * ρ) ^ (κ - s) ≤ ((b.directions x).card : ℝ) := by
    have hp : ρ ^ (κ / 2) * ρ ^ (κ / 2 - s) = ρ ^ (κ - s) := by
      rw [← Real.rpow_add hρ]
      congr 1
      ring
    calc
      _ = ((4 : ℝ) ^ (κ - s) * ρ ^ (κ / 2)) * ρ ^ (κ / 2 - s) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hρ.le, ← hp]
        ring
      _ ≤ ρ ^ (κ / 2 - s) := mul_le_of_le_one_left (by positivity)
        (hcoef (by linarith))
      _ ≤ _ := b.mass x
  have hcount (x : P) (z : Plane) (r : ℝ) (hr : 4 * ρ ≤ r) :
      (((b.directions x).filter (fun e => dist e z ≤ r)).card : ℝ) ≤
        (4 * ρ) ^ (-κ) * (r / (4 * ρ)) ^ s := by
    have hr0 : 0 < r := hR.trans_le hr
    have hratio : (r / (4 * ρ)) ^ s = (4 : ℝ) ^ (-s) * (r / ρ) ^ s := by
      rw [show r / (4 * ρ) = (r / ρ) / 4 by field_simp]
      rw [Real.div_rpow (div_pos hr0 hρ).le (by norm_num : (0 : ℝ) ≤ 4),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
      ring
    have hfour : (4 : ℝ) ^ (κ + s) * (4 : ℝ) ^ (-κ) * (4 : ℝ) ^ (-s) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
      have hh : κ + s + -κ + -s = 0 := by ring
      rw [hh, Real.rpow_zero]
    have hidentity : ((4 : ℝ) ^ (κ + s) * ρ ^ (κ / 2)) *
        ((4 * ρ) ^ (-κ) * (r / (4 * ρ)) ^ s) =
          ρ ^ (-(κ / 2)) * (r / ρ) ^ s := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hρ.le, hratio]
      calc
        _ = ((4 : ℝ) ^ (κ + s) * (4 : ℝ) ^ (-κ) * (4 : ℝ) ^ (-s)) *
            (ρ ^ (κ / 2) * ρ ^ (-κ)) * (r / ρ) ^ s := by ring
        _ = _ := by rw [hfour, hrhopow, one_mul]
    calc
      _ ≤ ρ ^ (-(κ / 2)) * (r / ρ) ^ s := b.count x z r hr
      _ = _ := hidentity.symm
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (hcoef (by linarith))
  have hpoint (z : Plane) (r : ℝ) (hr : 4 * ρ ≤ r) :
      ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤
        (4 * ρ) ^ (-κ) * r ^ d * P.card := by
    have hr0 : 0 < r := hR.trans_le hr
    have hfour : (4 : ℝ) ^ κ * (4 : ℝ) ^ (-κ) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4), add_neg_cancel, Real.rpow_zero]
    have hidentity : ((4 : ℝ) ^ κ * ρ ^ (κ / 2)) * (4 * ρ) ^ (-κ) =
        ρ ^ (-(κ / 2)) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hρ.le]
      calc
        _ = ((4 : ℝ) ^ κ * (4 : ℝ) ^ (-κ)) * (ρ ^ (κ / 2) * ρ ^ (-κ)) := by ring
        _ = _ := by rw [hfour, hrhopow, one_mul]
    have hC : ρ ^ (-(κ / 2)) ≤ (4 * ρ) ^ (-κ) := by
      rw [← hidentity]
      exact mul_le_of_le_one_left (by positivity) (hcoef (by linarith))
    exact (b.point_count z r (by linarith)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ r ^ d)) (Nat.cast_nonneg _))
  let B := pairs P b.directions
  have hunit : ∀ q ∈ B, q.1 ∈ P ∧ ‖q.2‖ = 1 := by
    intro q hq
    obtain ⟨hqP, hqe⟩ := mem_pairs.mp hq
    exact ⟨hqP, b.unit ⟨q.1, hqP⟩ q.2 hqe⟩
  have hpairmass : ∀ x ∈ P, (4 * ρ) ^ (κ - s) ≤
      ((B.filter (fun q => q.1 = x)).card : ℝ) := by
    intro x hx
    simpa only [B, pairs_fiber_card b.directions ⟨x, hx⟩] using hmass ⟨x, hx⟩
  have hsep : ∀ p u v, (p, u) ∈ B → (p, v) ∈ B → u ≠ v → 4 * ρ ≤ dist u v := by
    intro p u v hu hv hne
    obtain ⟨hp, hu⟩ := mem_pairs.mp hu
    obtain ⟨hp', hv⟩ := mem_pairs.mp hv
    exact b.separated ⟨p, hp⟩ u hu v hv hne
  have hpaircount : ∀ x ∈ P, ∀ (z : Plane) (r : ℝ), ‖z‖ = 1 → 4 * ρ ≤ r →
      ((B.filter (fun q => q.1 = x ∧ dist q.2 z ≤ r)).card : ℝ) ≤
        (4 * ρ) ^ (-κ) * (r / (4 * ρ)) ^ s := by
    intro x hx z r hz hr
    simpa only [B, pairs_fiber_ball_card b.directions ⟨x, hx⟩ z r] using hcount ⟨x, hx⟩ z r hr
  obtain ⟨J, hJB, hJs, hJmass⟩ := Hgain (4 * ρ) hR hRD P B cfg.nonempty
    (by
      intro x hx
      have hh : ‖x‖ ≤ |x 0| + |x 1| := by simpa using plane_dist_le x 0
      exact hh.trans (by linarith [(cfg.point_bound x hx).1,
        (cfg.point_bound x hx).2])) hpoint hunit hpairmass hsep hpaircount
  have hex (q : Plane × Plane) (hq : q ∈ J) : ∃ l ∈ b.sample,
      q.2 = normal (l 0) ∧ |residual q.1 l| ≤ ρ := by
    obtain ⟨hqP, hqe⟩ := mem_pairs.mp (hJB hq)
    obtain ⟨l, hl, heq⟩ := b.represented ⟨q.1, hqP⟩ q.2 hqe
    exact ⟨l, (Finset.mem_inter.mp hl).1, heq,
      cfg.incident q.1 hqP l (Finset.mem_inter.mp hl).2⟩
  let f (q : Plane × Plane) : Plane := if hq : q ∈ J then Classical.choose (hex q hq) else 0
  have hf (q : Plane × Plane) (hq : q ∈ J) :
      f q ∈ b.sample ∧ q.2 = normal (f q 0) ∧ |residual q.1 (f q)| ≤ ρ := by
    simpa only [f, dite_eq_left hq] using Classical.choose_spec (hex q hq)
  have hcard := card_le_line_union (by linarith : 2 * ρ < 4 * ρ) f
    (fun q hq => (hf q hq).1) (fun q hq => (hf q hq).2.1)
    (fun q hq => (hf q hq).2.2) hJs
  have hsample : (4 * ρ) ^ (-2 * s - e) ≤ (b.sample.card : ℝ) :=
    hJmass.trans (Nat.cast_le.mpr hcard)
  apply (mul_le_mul_iff_left₀ (show 0 < 4 * ρ ^ (-s) by positivity)).mp
  calc
    _ = (4 * ρ) ^ (-2 * s - e) * M := by
      dsimp [c]
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hρ.le]
      have hp : ρ ^ (-s) * ρ ^ (-s - e) = ρ ^ (-2 * s - e) := by
        rw [← Real.rpow_add hρ]
        congr 1
        ring
      calc
        _ = (4 : ℝ) ^ (-2 * s - e) * (ρ ^ (-s) * ρ ^ (-s - e)) * M := by ring
        _ = _ := by rw [hp]
    _ ≤ (b.sample.card : ℝ) * M := mul_le_mul_of_nonneg_right hsample hm.le
    _ ≤ ((4 * ρ ^ (-s) / M) * (P.biUnion T).card) * M :=
      mul_le_mul_of_nonneg_right b.sample_card hm.le
    _ = _ := by field_simp [hm.ne']

end Submission.Lib.BR3NormalGain
