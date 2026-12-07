import Mathlib
import Submission.Lib.TetrahedronDegree

/-!
# Exceptional edge directions

The imaginary part of a quaternion power is parallel to the imaginary part
of the input. For three powers of the chords around a triangle, the three
imaginary vectors therefore have zero determinant. This relation survives
limits, including limits in which the chords have very different lengths.
-/

namespace Submission.Obl.Surgery__sphericalTetrahedronSignedCount

open Submission.Lib.TetrahedronDegree Submission.Lib.TetrahedronIntegral
open NormedSpace Set Filter Topology

noncomputable section

/-- Oriented volume of the three imaginary parts in the coordinates i,j,k. -/
def triangleDet (u v w : E) : ℝ :=
  (u 1 * v 2 - u 2 * v 1) * w 3 +
  (u 3 * v 1 - u 1 * v 3) * w 2 +
  (u 2 * v 3 - u 3 * v 2) * w 1

theorem continuous_triangleDet {X : Type*} [TopologicalSpace X] {u v w : X → E}
    (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun x ↦ triangleDet (u x) (v x) (w x)) := by
  unfold triangleDet
  fun_prop

private theorem imaginary_pow (q : Quaternion ℝ) (d : ℕ) :
    ∃ c : ℝ, (q ^ d).imI = c * q.imI ∧ (q ^ d).imJ = c * q.imJ ∧
      (q ^ d).imK = c * q.imK := by
  induction d with
  | zero => exact ⟨0, by simp, by simp, by simp⟩
  | succ d ih =>
    obtain ⟨c, hi, hj, hk⟩ := ih
    refine ⟨(q ^ d).re + c * q.re, ?_⟩
    simp only [pow_succ, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, hi, hj, hk]
    constructor
    · ring
    constructor <;> ring

/-- A single scalar multiplies all three imaginary coordinates, even at a
pole of the power map or for a zero input. -/
theorem imaginary_poweredDirection (d : ℕ) (u : E) :
    ∃ c : ℝ, poweredDirection d u 1 = c * u 1 ∧
      poweredDirection d u 2 = c * u 2 ∧ poweredDirection d u 3 = c * u 3 := by
  let v := normalize u
  let q : Quaternion ℝ := ⟨v 0, v 1, v 2, v 3⟩
  obtain ⟨c, hi, hj, hk⟩ := imaginary_pow q d
  refine ⟨c * ‖u‖⁻¹, ?_⟩
  change (q ^ d).imI = _ ∧ (q ^ d).imJ = _ ∧ (q ^ d).imK = _
  rw [hi, hj, hk]
  change c * (‖u‖⁻¹ * u 1) = _ ∧ c * (‖u‖⁻¹ * u 2) = _ ∧ c * (‖u‖⁻¹ * u 3) = _
  simp only [mul_assoc, and_self]

/-- On an ordinary triangle the imaginary parts of its three powered chords
lie in the span of two differences. -/
theorem triangleDet_powered_chords (d : ℕ) (x y z : E) :
    triangleDet (poweredDirection d (y - x)) (poweredDirection d (z - x))
      (poweredDirection d (z - y)) = 0 := by
  obtain ⟨a, ha1, ha2, ha3⟩ := imaginary_poweredDirection d (y - x)
  obtain ⟨b, hb1, hb2, hb3⟩ := imaginary_poweredDirection d (z - x)
  obtain ⟨c, hc1, hc2, hc3⟩ := imaginary_poweredDirection d (z - y)
  simp only [triangleDet, ha1, ha2, ha3, hb1, hb2, hb3, hc1, hc2, hc3, PiLp.sub_apply]
  ring

/-- Positive rescaling of a chord preserves its powered direction. -/
theorem poweredDirection_smul (d : ℕ) {r : ℝ} (hr : 0 < r) (x : E) :
    poweredDirection d (r • x) = poweredDirection d x := by
  simp [poweredDirection, normalize_smul_of_pos hr]

theorem continuousAt_poweredDirection (d : ℕ) {x : E} (hx : x ≠ 0) :
    ContinuousAt (poweredDirection d) x := by
  let Q := Quaternion.linearIsometryEquivTuple
  change ContinuousAt (fun z : E ↦ Q (Q.symm (normalize z) ^ d)) x
  have hn : ContinuousAt NormedSpace.normalize x :=
    (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hx)).smul continuousAt_id
  exact Q.continuous.continuousAt.comp ((Q.symm.continuous.continuousAt.comp hn).pow d)

abbrev firstVertex : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
abbrev lastVertex : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

/-- Six powered ordinary chords in the order used by the Jacobian. -/
def chordTuple (d : ℕ) (x : Fin 4 → E) (e : Fin 6) : E :=
  poweredDirection d (x (lastVertex e) - x (firstVertex e))

/-- Two independent triangle tests (012 and 013), apart from the common
edge 01. Every ordinary tetrahedron satisfies both. -/
def triangleLocus : Set (Fin 6 → E) :=
  {y | triangleDet (y 0) (y 1) (y 3) = 0 ∧ triangleDet (y 0) (y 2) (y 4) = 0}

theorem isClosed_triangleLocus : IsClosed triangleLocus := by
  change IsClosed ({y : Fin 6 → E | triangleDet (y 0) (y 1) (y 3) = 0} ∩
    {y : Fin 6 → E | triangleDet (y 0) (y 2) (y 4) = 0})
  apply IsClosed.inter <;> exact isClosed_eq
    (continuous_triangleDet (continuous_apply _) (continuous_apply _) (continuous_apply _))
    continuous_const

theorem chordTuple_mem_triangleLocus (d : ℕ) (x : Fin 4 → E) :
    chordTuple d x ∈ triangleLocus :=
  ⟨triangleDet_powered_chords d (x 0) (x 1) (x 2),
   triangleDet_powered_chords d (x 0) (x 1) (x 3)⟩

/-- This closed set also contains the repeated outputs of a proper collision. -/
def exceptional : Set (Fin 6 → E) := triangleLocus ∪ {y | ¬Function.Injective y}

theorem isClosed_exceptional : IsClosed exceptional := by
  apply isClosed_triangleLocus.union
  have h : {y : Fin 6 → E | ¬Function.Injective y} =
      ⋃ i : Fin 6, ⋃ j : Fin 6, ⋃ (_ : i ≠ j), {y | y i = y j} := by
    ext y
    simp [Function.Injective]
    grind
  rw [h]
  exact isClosed_iUnion_of_finite fun i ↦ isClosed_iUnion_of_finite fun j ↦
    isClosed_iUnion_of_finite fun _ ↦ isClosed_eq (continuous_apply i) (continuous_apply j)

end

end Submission.Obl.Surgery__sphericalTetrahedronSignedCount
