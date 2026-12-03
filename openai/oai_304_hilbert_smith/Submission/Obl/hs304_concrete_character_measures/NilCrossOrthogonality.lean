-- Source: internal o166 session x1210 (branch x0899), commit 2f3c282f.
import Submission.Obl.hs304_concrete_character_measures.NilKernelStar
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

namespace Submission.Obl.hs304_concrete_character_measures.NilKernelStar

variable {R S : Type*} [Ring R] [Ring S] [StarRing R] (φ : R →+* S)

/-- One vanishing off-diagonal term suffices for evaluated self-adjointness.
There is no assumed exact self-adjoint approximation. -/
theorem quotientMap_selfAdjoint_of_cross_zero (e : R)
    (h : φ ((1 - star e) * e) = 0) :
    quotientMap φ (star e) = quotientMap φ e := by
  let x := (1 - star e) * e
  have heval : φ x = φ 0 := h.trans (map_zero φ).symm
  have hx : quotientMap φ x = 0 := by
    simpa only [map_zero] using quotientMap_eq_of_evaluation φ heval
  have hsx : quotientMap φ (star x) = 0 := by
    simpa only [star_zero, map_zero] using quotientMap_star_eq_of_evaluation φ heval
  have he : e - star e = x - star x := by
    dsimp only [x]
    simp only [star_mul, star_sub, star_one, star_star]
    noncomm_ring
  have hz : quotientMap φ (e - star e) = 0 := by
    rw [he, map_sub, hx, hsx, sub_self]
  rw [map_sub] at hz
  exact (sub_eq_zero.mp hz).symm

/-- The same single off-diagonal error makes the literal adjoint defect nilpotent. -/
theorem adjoint_defect_nilpotent_of_cross_zero
    (hn : ∀ x : R, φ x = 0 → IsNilpotent x) (e : R)
    (h : φ ((1 - star e) * e) = 0) : IsNilpotent (e - star e) := by
  apply quotientMap_nilpotent_ker φ hn
  rw [map_sub, quotientMap_selfAdjoint_of_cross_zero φ e h, sub_self]

end Submission.Obl.hs304_concrete_character_measures.NilKernelStar
