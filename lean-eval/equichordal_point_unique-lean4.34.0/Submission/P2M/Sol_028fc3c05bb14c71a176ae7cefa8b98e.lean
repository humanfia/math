import Submission.P2M.Context_6b33f18f9e7a40c9bb5c2873fab0b630
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_affine_iff_unique_radial
import Mathlib.Tactic
                                                                           
                     

open Geometry.Equichordal

theorem _root_.P2M_Sol_028fc3c05bb14c71a176ae7cefa8b98e.solution (b : ℂ) (p q : ℂ × ℂ)
    (hp : (p.1 - b) ^ 2 + p.2 ^ 2 = 0) :
    CartesianAffineRelation b p q ↔
      p = (b, 0) ∧ (q.1 + b) ^ 2 + q.2 ^ 2 = 1 := by
  constructor
  · intro h
    obtain ⟨hd, r, ⟨hs, _⟩, _⟩ :=
      (cartesian_affine_iff_unique_radial b p q).mp h
    have hr : r ^ 2 = 0 := by
      rw [hs] at hp
      dsimp [signedAffineSource] at hp
      linear_combination hp - r ^ 2 * hd
    have hr0 : r = 0 := (sq_eq_zero_iff).mp hr
    have hp0 : p = (b, 0) := by simpa [signedAffineSource, hr0] using hs
    refine ⟨hp0, ?_⟩
    simpa [hp0, add_comm] using hd
  · rintro ⟨rfl, hq⟩
    constructor
    · simpa [add_comm] using hq
    · dsimp
      ring

