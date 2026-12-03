/- Adapted from this LOT tree, obligation o094, session x0425,
commit cdba01f93eacaa382271890191555ff68638bc42, Submission/Obl/hs304_relative_dress_fiber_model/FiberTransport.lean.
This helper was shared before gate acceptance and is checked as part of o152.
The original file and its provenance comments are retained below. -/

import Submission.Obl.hs304_relative_dress_lower_e2_rows.Lifting
import Mathlib.Topology.Homotopy.Path

namespace Submission.Obl.hs304_relative_dress_lower_e2_rows

open ContinuousMap

noncomputable section

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B]

/-- The actual strict fiber, with its subspace topology. -/
abbrev Fiber (p : C(E, B)) (b : B) := {e : E // p e = b}

/-- Pulling back along a point, represented as a map out of `Unit`, gives
the strict fiber without changing its topology. -/
def fiberPullbackHomeomorph (p : C(E, B)) (b : B) :
    PullbackSpace p (ContinuousMap.const Unit b) ≃ₜ Fiber p b where
  toFun ze := ⟨ze.val.2, ze.property⟩
  invFun e := ⟨((), e.val), e.property⟩
  left_inv ze := by
    rcases ze with ⟨⟨⟨⟩, e⟩, he⟩
    rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.snd.subtype_mk _
  continuous_invFun := (continuous_const.prodMk continuous_subtype_val).subtype_mk _

/-- A path viewed as a homotopy between maps from a point. -/
def pathAsHomotopy {b₀ b₁ : B} (γ : Path b₀ b₁) :
    (ContinuousMap.const Unit b₀).Homotopy (ContinuousMap.const Unit b₁) where
  toFun tu := γ tu.1
  continuous_toFun := γ.continuous.comp continuous_fst
  map_zero_left _ := γ.source
  map_one_left _ := γ.target

namespace PathLifting

variable {p : C(E, B)} (P : PathLifting p) {b₀ b₁ : B}

/-- Continuous initial data for lifting a fixed base path from every point
of its starting fiber. -/
def pathLiftData (γ : Path b₀ b₁) : C(Fiber p b₀, LiftData p) where
  toFun e := ⟨(e.val, γ.toContinuousMap), e.property.trans γ.source.symm⟩
  continuous_toFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _

/-- A path in the base induces a homotopy equivalence of its strict fibers. -/
def fiberHomotopyEquiv (γ : Path b₀ b₁) : Fiber p b₀ ≃ₕ Fiber p b₁ :=
  ((fiberPullbackHomeomorph p b₀).symm.toHomotopyEquiv.trans
    (P.pullbackHomotopyEquiv (pathAsHomotopy γ))).trans
      (fiberPullbackHomeomorph p b₁).toHomotopyEquiv

/-- The forward map of fiber transport. -/
def fiberTransport (γ : Path b₀ b₁) : C(Fiber p b₀, Fiber p b₁) :=
  (P.fiberHomotopyEquiv γ).toFun

@[simp]
theorem fiberTransport_val (γ : Path b₀ b₁) (e : Fiber p b₀) :
    (P.fiberTransport γ e).val = P.lift (1, pathLiftData γ e) := rfl

/-- The lifting data associated to a homotopy of base paths. -/
def pathHomotopyLiftData {γ δ : Path b₀ b₁} (J : γ.Homotopy δ) :
    C(unitInterval × Fiber p b₀, LiftData p) where
  toFun se := ⟨(se.2.val, J.toHomotopy.curry se.1),
    se.2.property.trans (Path.Homotopy.source J se.1).symm⟩
  continuous_toFun := ((continuous_subtype_val.comp continuous_snd).prodMk
    (J.toHomotopy.curry.continuous.comp continuous_fst)).subtype_mk _

@[simp]
theorem pathHomotopyLiftData_zero {γ δ : Path b₀ b₁} (J : γ.Homotopy δ)
    (e : Fiber p b₀) : pathHomotopyLiftData J (0, e) = pathLiftData γ e := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact J.toHomotopy.curry_zero

@[simp]
theorem pathHomotopyLiftData_one {γ δ : Path b₀ b₁} (J : γ.Homotopy δ)
    (e : Fiber p b₀) : pathHomotopyLiftData J (1, e) = pathLiftData δ e := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact J.toHomotopy.curry_one

/-- Homotopic base paths induce homotopic maps of strict fibers. -/
def fiberTransportHomotopy {γ δ : Path b₀ b₁} (J : γ.Homotopy δ) :
    (P.fiberTransport γ).Homotopy (P.fiberTransport δ) where
  toFun se := ⟨P.lift (1, pathHomotopyLiftData J se),
    (P.projects 1 _).trans (Path.Homotopy.target J se.1)⟩
  continuous_toFun := (P.lift.continuous.comp
    (continuous_const.prodMk (pathHomotopyLiftData J).continuous)).subtype_mk _
  map_zero_left e := by
    apply Subtype.ext
    change P.lift (1, pathHomotopyLiftData J (0, e)) = _
    rw [pathHomotopyLiftData_zero]
    rfl
  map_one_left e := by
    apply Subtype.ext
    change P.lift (1, pathHomotopyLiftData J (1, e)) = _
    rw [pathHomotopyLiftData_one]
    rfl

/-- Transport along a constant base path is homotopic to the identity. -/
def fiberTransportReflHomotopy (b : B) :
    (ContinuousMap.id (Fiber p b)).Homotopy (P.fiberTransport (Path.refl b)) where
  toFun te := ⟨P.lift (te.1, pathLiftData (Path.refl b) te.2), P.projects te.1 _⟩
  continuous_toFun := (P.lift.continuous.comp (continuous_fst.prodMk
    ((pathLiftData (p := p) (Path.refl b)).continuous.comp continuous_snd))).subtype_mk _
  map_zero_left e := by
    apply Subtype.ext
    exact P.initial _
  map_one_left _ := rfl

end PathLifting

end

end Submission.Obl.hs304_relative_dress_lower_e2_rows
