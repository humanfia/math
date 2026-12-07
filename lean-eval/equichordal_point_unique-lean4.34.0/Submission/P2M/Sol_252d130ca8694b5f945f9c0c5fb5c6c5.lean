import Submission.P2M.Context_2c5dcadfe4234903b48b57b53ec907b9
import Submission.Definitions.Def_Geometry_Equichordal_FanTrajectories
import Submission.Theorems.Thm_Geometry_Equichordal_fanPredecessor_complete_fiber
import Mathlib.Tactic
                                                           
                                                                      
                     

open Geometry.Equichordal

private theorem trajectory_length (b : ℂ) (μ : ℝ) (φ : ℂ → ℂ × ℂ)
    (w : List Bool) (z : ℂ) :
    (fanWordTrajectory b μ φ w z).length = w.length + 1 := by
  induction w generalizing z with
  | nil => rfl
  | cons s w ih => simp only [fanWordTrajectory, List.length_cons, ih]

private theorem trajectory_head (b : ℂ) (μ : ℝ) (φ : ℂ → ℂ × ℂ)
    (w : List Bool) (z : ℂ) :
    ∃ tail, fanWordTrajectory b μ φ w z =
      semiProjectivePoint b (fanWordCurve b μ φ w z).1
        (fanWordCurve b μ φ w z).2 :: tail := by
  cases w with
  | nil => exact ⟨[], rfl⟩
  | cons s w => exact ⟨fanWordTrajectory b μ φ w ((μ : ℂ) * z), rfl⟩

private theorem scale_mem_disk (μ r : ℝ) (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (z : ℂ) (hz : ‖z‖ < r) : ‖(μ : ℂ) * z‖ < r := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ]
  exact (mul_le_of_le_one_left (norm_nonneg z) hμ1).trans_lt hz

private theorem trajectory_valid (b : ℂ) (μ : ℝ) (φ : ℂ → ℂ × ℂ) (r : ℝ)
    (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hdom : ∀ w : List Bool, ∀ z : ℂ, ‖z‖ < r →
      fanWordCurve b μ φ w ((μ : ℂ) * z) ∈ fanPredecessorDomain b)
    (w : List Bool) (z : ℂ) (hz : ‖z‖ < r) :
    IsFiniteAffineTrajectory b
      (semiProjectivePoint b (φ ((μ : ℂ) ^ w.length * z)).1
        (φ ((μ : ℂ) ^ w.length * z)).2)
      (fanWordTrajectory b μ φ w z) := by
  induction w generalizing z with
  | nil => simp [fanWordTrajectory, IsFiniteAffineTrajectory]
  | cons s w ih =>
    have hzμ := scale_mem_disk μ r hμ hμ1 z hz
    have H := ih ((μ : ℂ) * z) hzμ
    obtain ⟨tail, htail⟩ := trajectory_head b μ φ w ((μ : ℂ) * z)
    rw [htail] at H
    rw [fanWordTrajectory, htail]
    change CartesianAffineRelation b
      (semiProjectivePoint b (fanWordCurve b μ φ (s :: w) z).1
        (fanWordCurve b μ φ (s :: w) z).2)
      (semiProjectivePoint b (fanWordCurve b μ φ w ((μ : ℂ) * z)).1
        (fanWordCurve b μ φ w ((μ : ℂ) * z)).2) ∧ _
    constructor
    · exact (fanPredecessor_complete_fiber b
        (fanWordCurve b μ φ w ((μ : ℂ) * z)) (hdom w z hz)).1 s
    · simpa only [List.length_cons, pow_succ, mul_assoc] using H

theorem _root_.P2M_Sol_252d130ca8694b5f945f9c0c5fb5c6c5.solution (b : ℂ) (μ : ℝ) (φ : ℂ → ℂ × ℂ) (r : ℝ)
    (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hdom : ∀ w : List Bool, ∀ z : ℂ, ‖z‖ < r →
      fanWordCurve b μ φ w ((μ : ℂ) * z) ∈ fanPredecessorDomain b)
    (n : ℕ) (z : ℂ) (hz : ‖z‖ < r) :
    (∀ w : List Bool, w.length = n →
      (fanWordTrajectory b μ φ w z).length = n + 1 ∧
      IsFiniteAffineTrajectory b
        (semiProjectivePoint b (φ ((μ : ℂ) ^ n * z)).1 (φ ((μ : ℂ) ^ n * z)).2)
        (fanWordTrajectory b μ φ w z)) ∧
    ∀ L : List (ℂ × ℂ),
      (L.length = n + 1 ∧ IsFiniteAffineTrajectory b
        (semiProjectivePoint b (φ ((μ : ℂ) ^ n * z)).1 (φ ((μ : ℂ) ^ n * z)).2) L) ↔
        ∃! w : List Bool, w.length = n ∧ fanWordTrajectory b μ φ w z = L := by
  refine ⟨?_, ?_⟩
  · intro w hw
    refine ⟨by rw [trajectory_length, hw], ?_⟩
    simpa only [hw] using trajectory_valid b μ φ r hμ hμ1 hdom w z hz
  intro L
  induction n generalizing z L with
  | zero =>
    constructor
    · rintro ⟨hL, hvalid⟩
      obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp hL
      have hp : p = semiProjectivePoint b (φ z).1 (φ z).2 := by
        simpa only [IsFiniteAffineTrajectory, pow_zero, one_mul] using hvalid
      refine ⟨[], ⟨rfl, ?_⟩, ?_⟩
      · simpa only [fanWordTrajectory, hp]
      · intro w hw
        exact List.length_eq_zero_iff.mp hw.1
    · rintro ⟨w, ⟨hw, hL⟩, _⟩
      have hw0 : w = [] := List.length_eq_zero_iff.mp hw
      subst w
      rw [← hL]
      simp [fanWordTrajectory, IsFiniteAffineTrajectory]
  | succ n ih =>
    constructor
    · rintro ⟨hL, hvalid⟩
      cases L with
      | nil => simp at hL
      | cons p L =>
        cases L with
        | nil => simp at hL
        | cons q L =>
          have hzμ := scale_mem_disk μ r hμ hμ1 z hz
          have htailLen : (q :: L).length = n + 1 := by simpa using Nat.succ.inj hL
          have htailValid : IsFiniteAffineTrajectory b
              (semiProjectivePoint b (φ ((μ : ℂ) ^ n * ((μ : ℂ) * z))).1
                (φ ((μ : ℂ) ^ n * ((μ : ℂ) * z))).2) (q :: L) := by
            simpa only [pow_succ, mul_assoc] using hvalid.2
          obtain ⟨w, ⟨hwlen, hwtraj⟩, hwuniq⟩ :=
            (ih ((μ : ℂ) * z) hzμ (q :: L)).mp ⟨htailLen, htailValid⟩
          obtain ⟨tail, htail⟩ := trajectory_head b μ φ w ((μ : ℂ) * z)
          have hq : q = semiProjectivePoint b
              (fanWordCurve b μ φ w ((μ : ℂ) * z)).1
              (fanWordCurve b μ φ w ((μ : ℂ) * z)).2 := by
            rw [htail] at hwtraj
            exact (List.cons.inj hwtraj).1.symm
          have hrel : CartesianAffineRelation b p
              (semiProjectivePoint b (fanWordCurve b μ φ w ((μ : ℂ) * z)).1
                (fanWordCurve b μ φ w ((μ : ℂ) * z)).2) := by
            rw [← hq]
            exact hvalid.1
          obtain ⟨s, hs, hsuniq⟩ :=
            ((fanPredecessor_complete_fiber b
              (fanWordCurve b μ φ w ((μ : ℂ) * z)) (hdom w z hz)).2.2 p).mp hrel
          have hp : p = semiProjectivePoint b (fanWordCurve b μ φ (s :: w) z).1
              (fanWordCurve b μ φ (s :: w) z).2 := hs
          refine ⟨s :: w, ⟨by simpa only [List.length_cons, hwlen], ?_⟩, ?_⟩
          · rw [fanWordTrajectory, hwtraj, ← hp]
          · intro v hv
            cases v with
            | nil => simp at hv
            | cons t v =>
              have hvlen : v.length = n := Nat.succ.inj hv.1
              have Hv := List.cons.inj hv.2
              have hvw : v = w := hwuniq v ⟨hvlen, Hv.2⟩
              subst v
              have ht : p = semiProjectivePoint b
                  (fanPredecessor b t (fanWordCurve b μ φ w ((μ : ℂ) * z))).1
                  (fanPredecessor b t (fanWordCurve b μ φ w ((μ : ℂ) * z))).2 := Hv.1.symm
              have hts : t = s := hsuniq t ht
              rw [hts]
    · rintro ⟨w, ⟨hwlen, hwtraj⟩, _⟩
      rw [← hwtraj]
      refine ⟨by rw [trajectory_length, hwlen], ?_⟩
      simpa only [hwlen] using trajectory_valid b μ φ r hμ hμ1 hdom w z hz

