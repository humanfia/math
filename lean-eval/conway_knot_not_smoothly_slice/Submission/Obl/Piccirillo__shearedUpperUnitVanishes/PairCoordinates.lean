-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/PairCoordinates.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Coordinates

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ColorBundle

open Matrix Submission.Lib.LeeCancellation
open scoped Classical
noncomputable section
attribute [local instance] finiteGen fiberFinite

variable {B : Type} {X K : ColorBundle B}

/-- The two removed vertices have the same open matching and quantum shift.
The equivalence allows the surviving generators to retain their table IDs. -/
structure PairSites (X K : ColorBundle B) where
  numbering : K.Gen ⊕ Unit ⊕ Unit ≃ X.Gen
  keep_mate : ∀ k, X.mate (keep numbering k) = K.mate k
  keep_h : ∀ k, X.h (keep numbering k) = K.h k
  keep_q : ∀ k, X.q (keep numbering k) = K.q k
  pair_mate : X.mate (lower numbering ()) = X.mate (upper numbering ())
  pair_q : X.q (lower numbering ()) = X.q (upper numbering ())
  weight : ℚ
  weight_ne : weight ≠ 0

namespace PairSites
variable (s : PairSites X K)

abbrev low := lower s.numbering ()
abbrev high := upper s.numbering ()
abbrev old := keep s.numbering

theorem distinct : s.low ≠ s.high := by
  intro h
  have he := s.numbering.injective h
  cases he

def forward : Matrix X.Gen X.Gen ℚ := Matrix.single s.high s.low s.weight
def backward : Matrix X.Gen X.Gen ℚ := Matrix.single s.low s.high s.weight⁻¹

private def scalar (v : ℚ) : Matrix Unit Unit ℚ := fun _ _ => v

private theorem block : s.forward.submatrix (upper s.numbering) (lower s.numbering) = scalar s.weight := by
  ext i j
  cases i; cases j
  simp [forward,scalar,Matrix.submatrix_apply]

private theorem scalar_mul (v w : ℚ) : scalar v * scalar w = scalar (v*w) := by
  ext i j
  simp [scalar,Matrix.mul_apply]

private theorem scalar_one : scalar 1 = 1 := by ext i j; cases i; cases j; simp [scalar]

private def dummyMatching : Matching (A := K.Gen) s.forward :=
  matchBlocks s.numbering s.forward (scalar s.weight⁻¹)
    (by rw [s.block,scalar_mul,inv_mul_cancel₀ s.weight_ne,scalar_one])
    (by rw [s.block,scalar_mul,mul_inv_cancel₀ s.weight_ne,scalar_one])

private theorem singleton_coords {I : Type*} [DecidableEq I] (u v : Unit → I) (w : ℚ) :
    coord u * scalar w * (coord v).transpose = Matrix.single (u ()) (v ()) w := by
  ext i j
  by_cases hu : i = u () <;> by_cases hv : j = v () <;>
    simp [Matrix.mul_apply,coord,Matrix.submatrix_apply,scalar,Matrix.one_apply,
      hu,hv,eq_comm]

private theorem dummy_H : s.dummyMatching.homotopy = s.backward :=
  singleton_coords (lower s.numbering) (upper s.numbering) s.weight⁻¹

private theorem dummy_V : s.dummyMatching.reverse = s.forward := by
  change coord (upper s.numbering) * s.forward.submatrix _ _ * (coord (lower s.numbering)).transpose = _
  rw [s.block]
  exact singleton_coords _ _ _

abbrev E : Matrix X.Gen K.Gen ℚ := coord s.old
abbrev R : Matrix K.Gen X.Gen ℚ := s.E.transpose

theorem re : s.R * s.E = 1 := s.dummyMatching.read_embed

theorem decomposition : s.E * s.R + s.backward * s.forward + s.forward * s.backward = 1 := by
  have h := s.dummyMatching.decomposition
  rw [s.dummy_H,s.dummy_V] at h
  exact h

theorem rH : s.R * s.backward = 0 := by rw [← s.dummy_H]; exact s.dummyMatching.read_homotopy

theorem He : s.backward * s.E = 0 := by rw [← s.dummy_H]; exact s.dummyMatching.homotopy_embed

theorem HH : s.backward * s.backward = 0 := by rw [← s.dummy_H]; exact s.dummyMatching.homotopy_sq

theorem e_keeps : Keeps K X s.E := by
  intro z k h
  have hz : z = s.old k := by simpa [E,coord,Matrix.one_apply] using h
  subst z
  exact ⟨s.keep_mate _,s.keep_q _⟩

theorem r_keeps : Keeps X K s.R := fun k z h =>
  ⟨(s.e_keeps z k h).1.symm,(s.e_keeps z k h).2.symm⟩

theorem h_keeps : Keeps X X s.backward := by
  intro z a h
  obtain ⟨rfl,rfl⟩ : s.low = z ∧ s.high = a :=
    of_not_not fun hn => h (Matrix.single_apply_of_ne _ _ _ _ _ hn)
  exact ⟨s.pair_mate,s.pair_q⟩

theorem v_keeps : Keeps X X s.forward := by
  intro z a h
  obtain ⟨rfl,rfl⟩ : s.high = z ∧ s.low = a :=
    of_not_not fun hn => h (Matrix.single_apply_of_ne _ _ _ _ _ hn)
  exact ⟨s.pair_mate.symm,s.pair_q.symm⟩

theorem parity_e : ratParity X * s.E = s.E * ratParity K := by
  ext i k
  rw [ratParity,ratParity, Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases h : i = s.old k
  · subst i
    rw [s.keep_h]
    ring
  · simp [E,coord,h]

theorem r_parity : s.R * ratParity X = ratParity K * s.R := by
  have h := congrArg Matrix.transpose s.parity_e
  simpa only [Matrix.transpose_mul,ratParity,Matrix.diagonal_transpose] using h

/-- The parity operator is diagonal, so it cannot connect the two disjoint
supports of the partial inverse. -/
theorem h_parity_h : s.backward * ratParity X * s.backward = 0 := by
  rw [backward,Matrix.single_mul_mul_single,ratParity,Matrix.diagonal_apply_ne _ s.distinct.symm]
  simp

def kept {φ : B → Bool} (k : K.Fiber φ) : X.Fiber φ :=
  ⟨s.old k.val, fun b => by rw [s.keep_mate]; exact k.property b⟩

theorem valid_high {φ : B → Bool} (h : X.valid s.low φ) : X.valid s.high φ := by
  intro b
  rw [← s.pair_mate]
  exact h b

end PairSites
end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ColorBundle
