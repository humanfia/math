import Submission.Compat.Completion

/-!
# Compatibility for the former `NumberField.LiesOver.completionMap` interface
-/

set_option autoImplicit false

noncomputable section

namespace NumberField.LiesOverCompat

open InfinitePlace

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {v : InfinitePlace K}
  {w : InfinitePlace L} [w.LiesOver v]

/-- The ring homomorphism `v.Completion →+* w.Completion` induced by `algebraMap K L`, when `w`
lies over `v`. -/
noncomputable abbrev completionMap : v.UCompletion →+* w.UCompletion :=
  AbsoluteValue.Completion.map v.1 w.1

theorem continuous_completionMap : Continuous (completionMap (v := v) (w := w)) :=
  AbsoluteValue.Completion.continuous_map v.1 w.1

theorem completionMap_coe (x : WithAbs v.1) :
    completionMap (x : v.UCompletion) =
      ((algebraMap (WithAbs v.1) (WithAbs w.1) x : WithAbs w.1) : w.UCompletion) :=
  AbsoluteValue.Completion.map_coe v.1 w.1 x

end NumberField.LiesOverCompat
