import Mathlib
import Submission.ConcreteConfigurationSignedFramedActualGaugeBridgeEntry
import Submission.IntrinsicOrbitParam

/-!
# Canonical Cartesian representatives of intrinsic orbit-frame classes

The actual-gauge bridge only needs, for every orbit, a circle-local
`SO(m+2)` loop whose stable class is the intrinsic orbit-frame class.  Since
that class is `ZMod 2`, the constant loop and the standard rotation loop give
canonical representatives.  This file supplies a Cartesian formula for the
rotation loop and packages the resulting choice for every signed/framed orbit
matching.
-/

set_option autoImplicit false

noncomputable section

open Set Function
open scoped unitInterval ContDiff Topology

namespace Submission
namespace LocallySmoothCartesianSOLoop

/-! ## A Cartesian formula for the standard rotation loop -/

/-- Normalize a nonzero Cartesian pair and use `(1,0)` at the origin. -/
def unitPair (z : ℝ × ℝ) : ℝ × ℝ :=
  if _hz : z = 0 then (1, 0) else normalizedCartesian z

theorem unitPair_sq_add_sq (z : ℝ × ℝ) :
    (unitPair z).1 ^ 2 + (unitPair z).2 ^ 2 = 1 := by
  by_cases hz : z = 0
  · simp [unitPair, hz]
  · rw [unitPair, dite_eq_right hz, normalizedCartesian]
    change (z.1 / pairRadius z) ^ 2 + (z.2 / pairRadius z) ^ 2 = 1
    rw [div_pow, div_pow, ← add_div, ← pairRadius_sq]
    field_simp [pairRadius_eq_zero_iff.not.mpr hz]

theorem unitPair_eq_self_of_sq {z : ℝ × ℝ}
    (hz : z.1 ^ 2 + z.2 ^ 2 = 1) : unitPair z = z := by
  have hz0 : z ≠ 0 := by
    intro h
    subst z
    norm_num at hz
  rw [unitPair, dite_eq_right hz0, normalizedCartesian,
    pairRadius_eq_one_of_sq hz]
  simp

theorem contDiffAt_unitPair_of_sq {z : ℝ × ℝ}
    (hz : z.1 ^ 2 + z.2 ^ 2 = 1) :
    ContDiffAt ℝ ∞ unitPair z := by
  have hz0 : z ≠ 0 := by
    intro h
    subst z
    norm_num at hz
  have hevent : ∀ᶠ w in 𝓝 z, unitPair w = normalizedCartesian w := by
    filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
    rw [unitPair, dite_eq_right hw]
  exact (contDiffAt_normalizedCartesian hz0).congr_of_eventuallyEq hevent

/-- The usual `2×2` rotation block written using its cosine/sine pair,
stabilized by identity blocks in higher dimensions. -/
def pairRotBlock : ∀ r : ℕ, ℝ × ℝ → Matrix (Fin r) (Fin r) ℝ
  | 0, _ => 1
  | 1, _ => 1
  | 2, z => !![z.1, -z.2; z.2, z.1]
  | k + 3, z => incMatrix (pairRotBlock (k + 2) z)

theorem pairRotBlock_mem : ∀ (r : ℕ) (z : ℝ × ℝ),
    z.1 ^ 2 + z.2 ^ 2 = 1 →
      pairRotBlock r z ∈ Matrix.specialOrthogonalGroup (Fin r) ℝ
  | 0, _, _ => one_mem_specialOrthogonalGroup 0
  | 1, _, _ => one_mem_specialOrthogonalGroup 1
  | 2, z, hz => by
      rw [Matrix.mem_specialOrthogonalGroup_iff]
      constructor
      · rw [Matrix.mem_orthogonalGroup_iff]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [pairRotBlock, Matrix.mul_apply, Fin.sum_univ_two,
            Matrix.transpose_apply] <;> nlinarith
      · change (!![z.1, -z.2; z.2, z.1] : Matrix (Fin 2) (Fin 2) ℝ).det = 1
        rw [Matrix.det_fin_two_of]
        simpa [pow_two] using hz
  | k + 3, z, hz => incMatrix_mem_specialOrthogonalGroup
      (pairRotBlock_mem (k + 2) z hz)

theorem pairRotBlock_cos_sin : ∀ (r : ℕ) (theta : ℝ),
    pairRotBlock r (Real.cos theta, Real.sin theta) = rotBlock r theta
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | k + 3, theta => by
      change incMatrix (pairRotBlock (k + 2)
        (Real.cos theta, Real.sin theta)) =
        incMatrix (rotBlock (k + 2) theta)
      rw [pairRotBlock_cos_sin (k + 2) theta]

theorem contDiff_pairRotBlock_entry : ∀ (r : ℕ)
    (i j : Fin r),
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => pairRotBlock r z i j)
  | 0, i, _ => i.elim0
  | 1, _, _ => by
      simp only [pairRotBlock]
      exact contDiff_const
  | 2, i, j => by
      fin_cases i <;> fin_cases j <;> simp only [pairRotBlock]
      · exact contDiff_fst
      · exact contDiff_snd.neg
      · exact contDiff_snd
      · exact contDiff_fst
  | k + 3, i, j => by
      induction i using Fin.lastCases with
      | last =>
          induction j using Fin.lastCases with
          | last =>
              simp only [pairRotBlock, incMatrix_apply_last_last]
              exact contDiff_const
          | cast j =>
              simp only [pairRotBlock, incMatrix_apply_last_castSucc]
              exact contDiff_const
      | cast i =>
          induction j using Fin.lastCases with
          | last =>
              simp only [pairRotBlock, incMatrix_apply_castSucc_last]
              exact contDiff_const
          | cast j =>
              simpa only [pairRotBlock, incMatrix_apply_castSucc_castSucc] using
                contDiff_pairRotBlock_entry (k + 2) i j

theorem contDiff_pairRotBlock (r : ℕ) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => matrixToEuclidean
      (pairRotBlock r z)) := by
  rw [contDiff_piLp]
  intro ij
  exact contDiff_pairRotBlock_entry r ij.1 ij.2

/-- The total Cartesian `SO(r)` rotation.  On the unit circle it is the
standard generator formula; at the origin its arbitrary value is harmless. -/
def rotationCartesian (r : ℕ) (z : ℝ × ℝ) : SOGroup r :=
  ⟨pairRotBlock r (unitPair z),
    pairRotBlock_mem r (unitPair z) (unitPair_sq_add_sq z)⟩

theorem rotationCartesian_smoothAt_circle (r : ℕ) (z : ℝ × ℝ)
    (hz : z.1 ^ 2 + z.2 ^ 2 = 1) :
    ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => matrixToEuclidean
      (((rotationCartesian r w : SOGroup r) :
        Matrix (Fin r) (Fin r) ℝ))) z := by
  exact (contDiff_pairRotBlock r).contDiffAt.comp z
    (contDiffAt_unitPair_of_sq hz)

private theorem addCircleCartesian_coe (u : I) :
    addCircleCartesian (((u : ℝ) : AddCircle (1 : ℝ))) =
      (Real.cos (2 * Real.pi * (u : ℝ)),
        Real.sin (2 * Real.pi * (u : ℝ))) := by
  apply Prod.ext
  · change (((AddCircle.homeomorphCircle one_ne_zero
        (((u : ℝ) : AddCircle (1 : ℝ))) : Circle) : ℂ).re) = _
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
      Circle.coe_exp, Complex.exp_mul_I]
    norm_num
    have harg : (2 : ℂ) * (Real.pi : ℂ) * ((u : ℝ) : ℂ) =
        ((2 * Real.pi * (u : ℝ) : ℝ) : ℂ) := by norm_num
    rw [harg, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    simp
  · change (((AddCircle.homeomorphCircle one_ne_zero
        (((u : ℝ) : AddCircle (1 : ℝ))) : Circle) : ℂ).im) = _
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
      Circle.coe_exp, Complex.exp_mul_I]
    norm_num
    have harg : (2 : ℂ) * (Real.pi : ℂ) * ((u : ℝ) : ℂ) =
        ((2 * Real.pi * (u : ℝ) : ℝ) : ℂ) := by norm_num
    rw [harg, Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    simp

/-- Circle-local Cartesian packaging of the standard generator. -/
def rotationRepresentative (r : ℕ) : LocallySmoothCartesianSOLoop r where
  loop := (rotationLoop r).toContinuousMap
  closed := based_loop_closed _
  cartesian := rotationCartesian r
  loop_eq_cartesian := by
    intro u
    apply Subtype.ext
    change rotBlock r (2 * Real.pi * (u : ℝ)) =
      pairRotBlock r (unitPair
        (addCircleCartesian (((u : ℝ) : AddCircle (1 : ℝ)))))
    rw [addCircleCartesian_coe, unitPair_eq_self_of_sq
      (Real.cos_sq_add_sin_sq (2 * Real.pi * (u : ℝ))),
      pairRotBlock_cos_sin]
  cartesian_smoothAt_circle := rotationCartesian_smoothAt_circle r

theorem rotationRepresentative_class {r : ℕ} (hr : 3 ≤ r) :
    loopClassZ2 (rotationRepresentative r).loop
      (rotationRepresentative r).closed = 1 := by
  exact loopClassZ2_rotationLoop hr

/-! ## The two stable classes and intrinsic orbit families -/

/-- The constant circle-local representative. -/
def constantRepresentative (r : ℕ) : LocallySmoothCartesianSOLoop r where
  loop := ContinuousMap.const I 1
  closed := rfl
  cartesian := fun _ => 1
  loop_eq_cartesian := fun _ => rfl
  cartesian_smoothAt_circle := by
    intro z _
    exact contDiffAt_const

theorem constantRepresentative_class (r : ℕ) :
    loopClassZ2 (constantRepresentative r).loop
      (constantRepresentative r).closed = 0 := by
  exact loopClassZ2_const 1

/-- Canonical circle-local representative of `b : ZMod 2`. -/
def classRepresentative (r : ℕ) (b : ZMod 2) :
    LocallySmoothCartesianSOLoop r :=
  if b = 0 then constantRepresentative r else rotationRepresentative r

theorem classRepresentative_class {r : ℕ} (hr : 3 ≤ r) (b : ZMod 2) :
    loopClassZ2 (classRepresentative r b).loop
      (classRepresentative r b).closed = b := by
  by_cases hb : b = 0
  · subst b
    simp [classRepresentative, constantRepresentative_class]
  · have hb1 : b = 1 := by
      fin_cases b
      · exact (hb rfl).elim
      · rfl
    subst b
    simp [classRepresentative, rotationRepresentative_class hr]

variable {n : ℕ} {X : FramedLevelSet n}

/-- The automatic representative of one intrinsic orbit-frame class. -/
def intrinsicClassRepresentative (V : TamedField X) (O : V.OrbitIndex) :
    LocallySmoothCartesianSOLoop (n + 1) :=
  classRepresentative (n + 1) (V.orbitFrameClass O)

theorem intrinsicClassRepresentative_class
    (V : TamedField X) (h : 3 ≤ n + 1) (O : V.OrbitIndex) :
    loopClassZ2 (intrinsicClassRepresentative V O).loop
      (intrinsicClassRepresentative V O).closed = V.orbitFrameClass O := by
  exact classRepresentative_class h (V.orbitFrameClass O)

/-- The same identification, expressed directly against the canonical
once-around intrinsic parametrization. -/
theorem intrinsicClassRepresentative_class_eq_param
    (V : TamedField X) (h : 3 ≤ n + 1) (O : V.OrbitIndex) :
    loopClassZ2 (intrinsicClassRepresentative V O).loop
        (intrinsicClassRepresentative V O).closed =
      loopClassZ2 (V.intrinsicSimpleClosedOrbitParam O).paramFrameLoop
        (V.intrinsicSimpleClosedOrbitParam O).paramFrameLoop_closed := by
  rw [intrinsicClassRepresentative_class V h O,
    V.intrinsicParamFrameClass O]

variable {m : ℕ} {Y : FramedLevelSet (m + 2)}

/-- Stable normal-dimensional representative for an orbit of an
`(m+2)`-component framed level set.  Its values lie in `SO(m+2)`, whereas the
intrinsic full frame lies in `SO(m+3)`; both compute the same stable `ZMod 2`
class. -/
def intrinsicNormalClassRepresentative
    (V : TamedField Y) (O : V.OrbitIndex) :
    LocallySmoothCartesianSOLoop (m + 2) :=
  classRepresentative (m + 2) (V.orbitFrameClass O)

theorem intrinsicNormalClassRepresentative_class
    (V : TamedField Y) (hm : 0 < m) (O : V.OrbitIndex) :
    loopClassZ2 (intrinsicNormalClassRepresentative V O).loop
      (intrinsicNormalClassRepresentative V O).closed =
        V.orbitFrameClass O := by
  exact classRepresentative_class (by omega) (V.orbitFrameClass O)

/-- Direct stable identification with the full intrinsic once-around frame
loop, crossing the single stabilization dimension implicitly through the
common `ZMod 2` invariant. -/
theorem intrinsicNormalClassRepresentative_class_eq_param
    (V : TamedField Y) (hm : 0 < m) (O : V.OrbitIndex) :
    loopClassZ2 (intrinsicNormalClassRepresentative V O).loop
        (intrinsicNormalClassRepresentative V O).closed =
      loopClassZ2 (V.intrinsicSimpleClosedOrbitParam O).paramFrameLoop
        (V.intrinsicSimpleClosedOrbitParam O).paramFrameLoop_closed := by
  rw [intrinsicNormalClassRepresentative_class V hm O,
    V.intrinsicParamFrameClass O]

end LocallySmoothCartesianSOLoop

/-! ## Automatic `ActualFrameLoopMatch` supply -/

namespace SignedFramedOrbitEquiv

variable {m : ℕ}
variable {X Y : FramedLevelSet (m + 2)}
variable {V : TamedField X} {W : TamedField Y}
variable {S : FiberSign X} {T : FiberSign Y}

/-- Every signed/frame-preserving orbit matching automatically receives the
canonical class representatives required by the actual-gauge bridge. -/
def intrinsicClassFrameLoopMatch
    (M : SignedFramedOrbitEquiv V W S T) (hm : 0 < m) :
    M.ActualFrameLoopMatch where
  source := fun O =>
    LocallySmoothCartesianSOLoop.intrinsicNormalClassRepresentative V O
  target := fun P =>
    LocallySmoothCartesianSOLoop.intrinsicNormalClassRepresentative W P
  source_class := fun O =>
    LocallySmoothCartesianSOLoop.intrinsicNormalClassRepresentative_class
      V hm O
  target_class := fun P =>
    LocallySmoothCartesianSOLoop.intrinsicNormalClassRepresentative_class
      W hm P

end SignedFramedOrbitEquiv
end Submission
