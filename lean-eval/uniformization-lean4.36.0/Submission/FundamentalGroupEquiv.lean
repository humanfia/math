/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.CategoryTheory.Endomorphism

/-!
# Fundamental-group equivalences induced by homotopy equivalences

Mathlib packages a homotopy equivalence as an equivalence of fundamental groupoids.  Its
fully-faithful functor therefore gives a multiplicative equivalence on endomorphism groups at
each object.  This small bridge keeps the induced-map direction and basepoint literal.

The corresponding homeomorphism/basepoint bookkeeping in TauCeti's
`AlgebraicTopology/FundamentalGroup/Homeomorph.lean` informed this formulation; the proof below
uses the more general homotopy-equivalence API already present in pinned mathlib.
-/

open CategoryTheory
open scoped ContinuousMap FundamentalGroupoid

namespace Submission.FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homotopy equivalence induces an isomorphism between the fundamental groups at `x` and at
its literal image.  The forward function is the map of the equivalence's forward continuous
map. -/
noncomputable def homotopyEquivMulEquiv (e : X ≃ₕ Y) (x : X) :
    _root_.FundamentalGroup X x ≃*
      _root_.FundamentalGroup Y (e x) :=
  (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).fullyFaithfulFunctor.mulEquivEnd
    (FundamentalGroupoid.mk x)

@[simp]
theorem homotopyEquivMulEquiv_apply (e : X ≃ₕ Y) (x : X)
    (p : _root_.FundamentalGroup X x) :
    homotopyEquivMulEquiv e x p =
      _root_.FundamentalGroup.map e.toFun x p :=
  rfl

/-- A homeomorphism specialization of `homotopyEquivMulEquiv`. -/
noncomputable def homeomorphMulEquiv (e : X ≃ₜ Y) (x : X) :
    _root_.FundamentalGroup X x ≃*
      _root_.FundamentalGroup Y (e x) :=
  homotopyEquivMulEquiv e.toHomotopyEquiv x

@[simp]
theorem homeomorphMulEquiv_apply (e : X ≃ₜ Y) (x : X)
    (p : _root_.FundamentalGroup X x) :
    homeomorphMulEquiv e x p =
      _root_.FundamentalGroup.map ⟨e, e.continuous⟩ x p :=
  rfl

end Submission.FundamentalGroup
