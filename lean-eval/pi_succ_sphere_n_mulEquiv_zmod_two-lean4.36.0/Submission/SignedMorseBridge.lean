import Mathlib
import Submission.BridgeSign
import Submission.MorsePosition

/-!
# From signed bridge cobordisms to labelled Morse position

This file is the interface between the completed signed forward bridge and the
Morse-event pipeline.  It forgets no geometric information: the continuous
nonvanishing sign becomes the `FiberSide` used by `LabeledMorsePosition`, and the
two collar slices recover exactly the positive parts of the endpoint signs.
-/

noncomputable section

namespace Submission

open Set
open scoped RealInnerProductSpace

variable {n : ℕ}
variable {X₀ X₁ : FramedLevelSet n} {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}

namespace SignedFramedLevelCobordism

/-- The nonvanishing sign of a signed cobordism, in the form consumed by the
Morse-position API. -/
def toFiberSide (C : SignedFramedLevelCobordism S₀ S₁) : FiberSide C.cobordism where
  side := C.toFun
  continuous := C.continuous
  nonzero_on_fiber := C.nonzero

@[simp]
theorem toFiberSide_side (C : SignedFramedLevelCobordism S₀ S₁)
    (v : EuclideanSpace ℝ (Fin (n + 1 + 1))) :
    C.toFiberSide.side v = C v :=
  rfl

/-- The two notions of positive zero fiber agree definitionally after passing to
the Morse-position interface. -/
theorem toFiberSide_positiveFiber (C : SignedFramedLevelCobordism S₀ S₁) :
    C.toFiberSide.positiveFiber = C.positiveFiber :=
  rfl

/-- A Morse position on the underlying cobordism is canonically labelled by the
signed bridge datum. -/
def labelMorsePosition (C : SignedFramedLevelCobordism S₀ S₁)
    (P : MorsePosition C.cobordism) : LabeledMorsePosition C.cobordism where
  position := P
  sideLabel := C.toFiberSide

/-- At the zero collar, the positive space-time fiber is exactly the positive
part of the source sign. -/
theorem spaceTime_zero_mem_positiveFiber_iff
    (C : SignedFramedLevelCobordism S₀ S₁)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    spaceTime x 0 ∈ C.toFiberSide.positiveFiber ↔ x ∈ S₀.positivePart := by
  change C.cobordism.G (spaceTime x 0) = 0 ∧ 0 < C (spaceTime x 0) ↔
    X₀.g x = 0 ∧ 0 < S₀ x
  rw [C.cobordism.collar_zero x 0 (by norm_num), C.collar_zero x 0 (by norm_num),
    C.source_eq]

/-- At the one collar, the positive space-time fiber is exactly the positive
part of the target sign. -/
theorem spaceTime_one_mem_positiveFiber_iff
    (C : SignedFramedLevelCobordism S₀ S₁)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    spaceTime x 1 ∈ C.toFiberSide.positiveFiber ↔ x ∈ S₁.positivePart := by
  change C.cobordism.G (spaceTime x 1) = 0 ∧ 0 < C (spaceTime x 1) ↔
    X₁.g x = 0 ∧ 0 < S₁ x
  rw [C.cobordism.collar_one x 1 (by norm_num), C.collar_one x 1 (by norm_num),
    C.target_eq]

end SignedFramedLevelCobordism

/-- The signed bridge theorem, exposed directly in the form required by the
labelled Morse-event analysis. -/
theorem exists_bridgeFiberSide (hn : 0 < n)
    {z : HomotopyGroup (Fin (n + 1))
      (UnitSphere (EuclideanSpace ℝ (Fin (n + 1)))) (southPole n)}
    (B₁ B₂ : BridgeData n z) :
    ∃ C : FramedLevelCobordism n, C.X₀ = B₁.fls ∧ C.X₁ = B₂.fls ∧
      Nonempty (FiberSide C) := by
  obtain ⟨C⟩ := exists_signedBridgeCobordism hn B₁ B₂
  exact ⟨C.cobordism, C.source_eq, C.target_eq, ⟨C.toFiberSide⟩⟩

end Submission
