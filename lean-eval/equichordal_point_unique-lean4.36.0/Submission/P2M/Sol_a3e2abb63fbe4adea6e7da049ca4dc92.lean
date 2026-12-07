import Submission.P2M.Context_c384c0625abf4b57950326a2397940ef
import Submission.Theorems.Thm_Geometry_Equichordal_fanPredecessor_projective_complete_fiber
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_homogeneous_reversal_iff
import Mathlib.Tactic
                                                                                 
                                                                           
                     

open Geometry.Equichordal Set

theorem _root_.P2M_Sol_a3e2abb63fbe4adea6e7da049ca4dc92.solution (b : ℂ) (q : ℂ × ℂ) (hq : q ∈ fanPredecessorDomain b) :
    ∀ p : CP2,
      CartesianProjectiveRelation b
        (affineToCP2 (-semiProjectivePoint b q.1 q.2)) p ↔
      ∃! s : Bool, p = affineToCP2
        (-semiProjectivePoint b (fanPredecessor b s q).1 (fanPredecessor b s q).2) := by
  let qm : ℂ × ℂ := (-q.1, q.2)
  have hratio : fanSlopeTransfer (-b) (-q.1) = fanSlopeTransfer b q.1 := by
    dsimp [fanSlopeTransfer]
    rw [show -q.1 - -b = -(q.1 - b) by ring,
      show -q.1 + -b = -(q.1 + b) by ring, neg_div_neg_eq]
  have hqm : qm ∈ fanPredecessorDomain (-b) := by
    constructor
    · change -q.1 + -b ≠ 0
      rw [show -q.1 + -b = -(q.1 + b) by ring]
      exact neg_ne_zero.mpr hq.1
    · change ‖fanSlopeTransfer (-b) (-q.1) * q.2‖ < 1
      rw [hratio]
      exact hq.2
  have hphase : semiProjectivePoint (-b) qm.1 qm.2 =
      -semiProjectivePoint b q.1 q.2 := by
    dsimp [qm, semiProjectivePoint]
    ext <;> simp <;> ring
  have hpred (s : Bool) :
      semiProjectivePoint (-b) (fanPredecessor (-b) s qm).1
        (fanPredecessor (-b) s qm).2 =
      -semiProjectivePoint b (fanPredecessor b (!s) q).1 (fanPredecessor b (!s) q).2 := by
    dsimp [fanPredecessor, qm, semiProjectivePoint]
    rw [hratio]
    cases s <;> apply Prod.ext <;> simp <;> ring
  have hrev (p₁ p₂ : CP2) : CartesianProjectiveRelation b p₁ p₂ ↔
      CartesianProjectiveRelation (-b) p₂ p₁ := by
    constructor
    · rintro ⟨u, v, hu, hv, h⟩
      exact ⟨v, u, hv, hu, (cartesian_homogeneous_reversal_iff b u.val v.val).mp h⟩
    · rintro ⟨u, v, hu, hv, h⟩
      exact ⟨v, u, hv, hu, (cartesian_homogeneous_reversal_iff b v.val u.val).mpr h⟩
  intro p
  rw [hrev, ← hphase]
  have hf := fanPredecessor_projective_complete_fiber (-b) qm hqm
  constructor
  · intro h
    obtain ⟨s, hs, huniq⟩ := (hf.2.2 p).mp h
    refine ⟨!s, hs.trans (congrArg affineToCP2 (hpred s)), ?_⟩
    intro t ht
    have ht' : p = affineToCP2
        (semiProjectivePoint (-b) (fanPredecessor (-b) (!t) qm).1
          (fanPredecessor (-b) (!t) qm).2) := by
      simpa only [hpred, Bool.not_not] using ht
    have hh := congrArg Bool.not (huniq (!t) ht')
    simpa only [Bool.not_not] using hh
  · rintro ⟨s, hs, _⟩
    have hh := hf.1 (!s)
    simpa only [hpred, Bool.not_not, ← hs] using hh

