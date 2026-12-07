import Mathlib
import Submission.Delta
import Submission.MorsePosition

/-!
# Endpoint identification for signed cobordism invariants

The regular-slab machinery works with `sliceFLSAt`, whereas the forward bridge is
stated using the endpoint framed level sets.  This file discharges that dependent
type bookkeeping: collar slices are the endpoint presentations, and their signs
are the endpoint signs.
-/

noncomputable section

namespace Submission

variable {n : ℕ}

lemma cobSpaceTime_eq_spaceTime (x : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) :
    cobSpaceTime x t = spaceTime x t :=
  rfl

namespace FramedLevelSet

/-- A framed level-set structure is determined by its defining map; its remaining
fields are propositions. -/
theorem eq_of_g_eq {X Y : FramedLevelSet n} (h : X.g = Y.g) : X = Y := by
  cases X with
  | mk g hs hb hr =>
    cases Y with
    | mk g' hs' hb' hr' =>
      dsimp at h
      cases h
      rfl

end FramedLevelSet

namespace FiberSign

/-- A fiber sign over a fixed presentation is determined by its function. -/
theorem eq_of_toFun_eq {X : FramedLevelSet n} {S T : FiberSign X}
    (h : S.toFun = T.toFun) : S = T := by
  cases S with
  | mk f hc hn =>
    cases T with
    | mk f' hc' hn' =>
      dsimp at h
      cases h
      rfl

/-- A fiber sign may be compared across equal presentations by comparing its
underlying sign function.  Keeping the presentation equality as an explicit
argument avoids dependent elimination on the ambient cobordism. -/
theorem heq_of_eq_toFun {X Y : FramedLevelSet n} (hXY : X = Y)
    {S : FiberSign X} {T : FiberSign Y} (hfun : HEq S.toFun T.toFun) : HEq S T := by
  subst Y
  exact heq_of_eq (eq_of_toFun_eq (eq_of_heq hfun))

/-- The positive framed invariant with the tamed-field choice fixed canonically. -/
def positiveDelta {X : FramedLevelSet n} (S : FiberSign X) : ZMod 2 :=
  S.positiveFramedDelta (X.exists_tamedField.some)

/-- Any tamed extension computes the canonical positive invariant. -/
theorem positiveDelta_eq {X : FramedLevelSet n} (S : FiberSign X)
    (V : TamedField X) :
    S.positiveDelta = S.positiveFramedDelta V :=
  S.positiveFramedDelta_eq_of_tamedField X.exists_tamedField.some V

/-- The canonical positive invariant respects heterogeneous equality of signed
presentations. -/
theorem positiveDelta_eq_of_heq {X Y : FramedLevelSet n} (hXY : X = Y)
    {S : FiberSign X} {T : FiberSign Y} (h : HEq S T) :
    S.positiveDelta = T.positiveDelta := by
  subst Y
  have hST : S = T := eq_of_heq h
  subst T
  rfl

end FiberSign

namespace SignedFramedLevelCobordism

variable {X₀ X₁ : FramedLevelSet n} {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
  (C : SignedFramedLevelCobordism S₀ S₁)

/-- The time-zero slice presentation is the source framed level set. -/
theorem sliceFLSAt_zero_eq :
    SlabTamedField.sliceFLSAt C.cobordism.toLevelCobordismData 0
      (C.cobordism.sliceRegular_of_le_quarter (by norm_num)) = X₀ := by
  apply FramedLevelSet.eq_of_g_eq
  funext x
  change C.cobordism.G (cobSpaceTime x 0) = X₀.g x
  rw [cobSpaceTime_eq_spaceTime,
    C.cobordism.collar_zero x 0 (by norm_num), C.source_eq]

/-- The time-one slice presentation is the target framed level set. -/
theorem sliceFLSAt_one_eq :
    SlabTamedField.sliceFLSAt C.cobordism.toLevelCobordismData 1
      (C.cobordism.sliceRegular_of_three_quarter_le (by norm_num)) = X₁ := by
  apply FramedLevelSet.eq_of_g_eq
  funext x
  change C.cobordism.G (cobSpaceTime x 1) = X₁.g x
  rw [cobSpaceTime_eq_spaceTime,
    C.cobordism.collar_one x 1 (by norm_num), C.target_eq]

/-- The slice sign at time zero is the source sign, including its dependent fiber
presentation. -/
theorem sliceSign_zero_heq :
    HEq (C.sliceSign 0
      (C.cobordism.sliceRegular_of_le_quarter (by norm_num))) S₀ := by
  apply FiberSign.heq_of_eq_toFun C.sliceFLSAt_zero_eq
  apply heq_of_eq
  funext x
  change C (cobSpaceTime x 0) = S₀ x
  rw [cobSpaceTime_eq_spaceTime]
  exact C.collar_zero x 0 (by norm_num)

/-- The slice sign at time one is the target sign. -/
theorem sliceSign_one_heq :
    HEq (C.sliceSign 1
      (C.cobordism.sliceRegular_of_three_quarter_le (by norm_num))) S₁ := by
  apply FiberSign.heq_of_eq_toFun C.sliceFLSAt_one_eq
  apply heq_of_eq
  funext x
  change C (cobSpaceTime x 1) = S₁ x
  rw [cobSpaceTime_eq_spaceTime]
  exact C.collar_one x 1 (by norm_num)

/-- The canonical positive invariant of the initial collar slice is the source
invariant. -/
theorem sliceSign_zero_positiveDelta :
    (C.sliceSign 0
      (C.cobordism.sliceRegular_of_le_quarter (by norm_num))).positiveDelta =
      S₀.positiveDelta :=
  FiberSign.positiveDelta_eq_of_heq C.sliceFLSAt_zero_eq C.sliceSign_zero_heq

/-- The canonical positive invariant of the final collar slice is the target
invariant. -/
theorem sliceSign_one_positiveDelta :
    (C.sliceSign 1
      (C.cobordism.sliceRegular_of_three_quarter_le (by norm_num))).positiveDelta =
      S₁.positiveDelta :=
  FiberSign.positiveDelta_eq_of_heq C.sliceFLSAt_one_eq C.sliceSign_one_heq

end SignedFramedLevelCobordism

end Submission
