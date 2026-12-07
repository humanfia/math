import Submission.Port.RealIrreducible
import Submission.Obl.transit_gate_passage.Residues

/-!
# The phase for conjugate multipliers

Symmetric branch normalization makes the logarithmic phase real exactly.
The incoming and outgoing normalizations differ by this phase.
-/

open Complex
open scoped ComplexConjugate

namespace Submission.Obl.transit_gate_passage

noncomputable def symmetricPhase (As At : ℂ) : ℂ :=
  -(Real.pi : ℂ) * Complex.I * (As - At)

theorem residueWeight_conj (lam : ℂ) : residueWeight (conj lam) = conj (residueWeight lam) := by
  simp only [residueWeight, map_add, map_div₀, map_sub, map_one, map_ofNat]

theorem symmetricPhase_eq_of_conj {As At : ℂ} (h : At = conj As) :
    symmetricPhase As At = ((2 * Real.pi * As.im : ℝ) : ℂ) := by
  subst At
  apply Complex.ext
  · simp [symmetricPhase, Complex.mul_re, Complex.mul_im]
    ring
  · simp [symmetricPhase, Complex.mul_re, Complex.mul_im]

theorem symmetricPhase_im_of_conj {As At : ℂ} (h : At = conj As) :
    (symmetricPhase As At).im = 0 := by
  rw [symmetricPhase_eq_of_conj h]
  simp

theorem symmetricPhase_residue_im {lam₁ lam₂ : ℂ} (h : lam₂ = conj lam₁) :
    (symmetricPhase (residueWeight lam₁) (residueWeight lam₂)).im = 0 := by
  apply symmetricPhase_im_of_conj
  rw [h, residueWeight_conj]

/-- The normalization used for two logarithms rotated in opposite directions. -/
noncomputable def symmetricCoordinate (As At q s t w : ℂ) : ℂ :=
  As * Complex.log (Complex.I * q * (w - s)) +
    At * Complex.log (-Complex.I * q * (w - t)) +
    (Real.pi : ℂ) * Complex.I / 2 * (As - At)

/-- In an incoming region the imaginary rotations cancel the normalization. -/
theorem symmetricCoordinate_incoming {As At q s t w : ℂ}
    (hs : Complex.log (Complex.I * q * (w - s)) =
      Complex.log (-q * (w - s)) - (Real.pi : ℂ) * Complex.I / 2)
    (ht : Complex.log (-Complex.I * q * (w - t)) =
      Complex.log (-q * (w - t)) + (Real.pi : ℂ) * Complex.I / 2) :
    symmetricCoordinate As At q s t w =
      As * Complex.log (-q * (w - s)) + At * Complex.log (-q * (w - t)) := by
  unfold symmetricCoordinate
  rw [hs, ht]
  ring

/-- In an outgoing region the same normalization produces the real transit phase. -/
theorem symmetricCoordinate_outgoing {As At q s t w : ℂ}
    (hs : Complex.log (Complex.I * q * (w - s)) =
      Complex.log (q * (w - s)) + (Real.pi : ℂ) * Complex.I / 2)
    (ht : Complex.log (-Complex.I * q * (w - t)) =
      Complex.log (q * (w - t)) - (Real.pi : ℂ) * Complex.I / 2) :
    symmetricCoordinate As At q s t w =
      As * Complex.log (q * (w - s)) + At * Complex.log (q * (w - t)) -
        symmetricPhase As At := by
  unfold symmetricCoordinate symmetricPhase
  rw [hs, ht]
  ring

end Submission.Obl.transit_gate_passage
