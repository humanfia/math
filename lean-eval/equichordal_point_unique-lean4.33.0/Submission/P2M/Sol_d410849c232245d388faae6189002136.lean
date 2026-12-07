import Submission.P2M.Context_c39bfed7318e4055a2a27ac6e399ef43
import Submission.Definitions.Def_Geometry_Equichordal_CartesianAffine
import Mathlib.Tactic
                                                           
                     

open Geometry.Equichordal

theorem _root_.P2M_Sol_d410849c232245d388faae6189002136.solution (b : ℂ) (p q : ℂ × ℂ) :
    CartesianAffineRelation b p q ↔
      (p.1 + q.1)^2 + (p.2 + q.2)^2 = 1 ∧
      ∃! r : ℂ,
        p = signedAffineSource b r (p.1 + q.1, p.2 + q.2) ∧
        q = signedAffineTarget b r (p.1 + q.1, p.2 + q.2) := by
  constructor
  · rintro ⟨hc, hx⟩
    let r : ℂ := (p.1 - b) * (p.1 + q.1) + p.2 * (p.2 + q.2)
    have hcross : (p.1 - b) * (p.2 + q.2) - p.2 * (p.1 + q.1) = 0 := by
      linear_combination hx
    have hrx : r * (p.1 + q.1) = p.1 - b := by
      dsimp [r]
      linear_combination (p.1 - b) * hc - (p.2 + q.2) * hcross
    have hry : r * (p.2 + q.2) = p.2 := by
      dsimp [r]
      linear_combination p.2 * hc + (p.1 + q.1) * hcross
    refine ⟨hc, r, ⟨?_, ?_⟩, ?_⟩
    · apply Prod.ext <;> dsimp [signedAffineSource]
      · linear_combination -hrx
      · exact hry.symm
    · apply Prod.ext <;> dsimp [signedAffineTarget]
      · linear_combination hrx
      · linear_combination hry
    · intro s hs
      have hsx := congrArg Prod.fst hs.1
      have hsy := congrArg Prod.snd hs.1
      dsimp [signedAffineSource] at hsx hsy
      dsimp [r]
      linear_combination -s * hc - (p.1 + q.1) * hsx - (p.2 + q.2) * hsy
  · rintro ⟨hc, r, ⟨hp, hq⟩, _⟩
    refine ⟨hc, ?_⟩
    have hp1 := congrArg Prod.fst hp
    have hp2 := congrArg Prod.snd hp
    dsimp [signedAffineSource] at hp1 hp2
    linear_combination (p.2 + q.2) * hp1 - (p.1 + q.1) * hp2

