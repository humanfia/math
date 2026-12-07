-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homotopy/Homeomorph.lean, DifferentialGeometry/Topology/Homotopy/BasedMap.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Homotopy.LoopTopology
import Submission.DG.Topology.Homotopy.Map

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homotopy/Homeomorph.lean ======
section




noncomputable section

open Set Function ContinuousMap
open scoped Topology

namespace DifferentialGeometry.Topology

variable {N X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]



def genLoopTargetHomeomorph (e : X ≃ₜ Y) (x : X) : GenLoop N X x ≃ₜ GenLoop N Y (e x) where
  toFun := genLoopPostcompose ⟨e, e.continuous⟩ x
  invFun p := ⟨(⟨e.symm, e.symm.continuous⟩ : C(Y, X)).comp p.val,
    fun y hy => by
      change e.symm (p y) = x
      rw [GenLoop.boundary p y hy, e.symm_apply_apply]⟩
  left_inv p := by ext t; exact e.symm_apply_apply (p t)
  right_inv p := by ext t; exact e.apply_symm_apply (p t)
  continuous_toFun := ((continuous_postcomp (⟨e, e.continuous⟩ : C(X, Y))).comp
    continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_postcomp (⟨e.symm, e.symm.continuous⟩ : C(Y, X))).comp
    continuous_subtype_val).subtype_mk _


def homotopyGroupHomeomorphMulEquiv [DecidableEq N] [Nonempty N] (e : X ≃ₜ Y) (x : X) :
    HomotopyGroup N X x ≃* HomotopyGroup N Y (e x) where
  toEquiv := Quotient.congr (genLoopTargetHomeomorph e x).toEquiv
    (fun p q => (genLoopHomeomorph_homotopic_iff (genLoopTargetHomeomorph e x) p q).symm)
  map_mul' a b := (homotopyGroupMapHom (N := N) ⟨e, e.continuous⟩ x).map_mul a b

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homotopy/Homeomorph.lean ======

-- ====== begin DifferentialGeometry/Topology/Homotopy/BasedMap.lean ======
section




noncomputable section

open Set Function ContinuousMap
open scoped Topology

namespace DifferentialGeometry.Topology

variable {N X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]



def genLoopBasedMap (f : C(X, Y)) (x : X) (y : Y) (hf : f x = y)
    (p : GenLoop N X x) : GenLoop N Y y :=
  ⟨f.comp p.val, fun t ht => (congrArg f (GenLoop.boundary p t ht)).trans hf⟩


def homotopyGroupBasedMap (f : C(X, Y)) (x : X) (y : Y) (hf : f x = y) :
    HomotopyGroup N X x → HomotopyGroup N Y y :=
  Quotient.map (genLoopBasedMap f x y hf)
    (fun _ _ h => ContinuousMap.HomotopicRel.comp_continuousMap h f)


def homotopyGroupBasedMapHom [DecidableEq N] [Nonempty N]
    (f : C(X, Y)) (x : X) (y : Y) (hf : f x = y) :
    HomotopyGroup N X x →* HomotopyGroup N Y y where
  toFun := homotopyGroupBasedMap f x y hf
  map_one' := by
    subst y
    exact (homotopyGroupMapHom f x).map_one
  map_mul' a b := by
    subst y
    exact (homotopyGroupMapHom f x).map_mul a b



def genLoopBasedHomeomorph (e : X ≃ₜ Y) (x : X) (y : Y) (he : e x = y) :
    GenLoop N X x ≃ₜ GenLoop N Y y where
  toFun := genLoopBasedMap ⟨e, e.continuous⟩ x y he
  invFun := genLoopBasedMap ⟨e.symm, e.symm.continuous⟩ y x
    ((congrArg e.symm he).symm.trans (e.symm_apply_apply x))
  left_inv p := by ext t; exact e.symm_apply_apply (p t)
  right_inv p := by ext t; exact e.apply_symm_apply (p t)
  continuous_toFun := ((continuous_postcomp (⟨e, e.continuous⟩ : C(X, Y))).comp
    continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_postcomp (⟨e.symm, e.symm.continuous⟩ : C(Y, X))).comp
    continuous_subtype_val).subtype_mk _


def homotopyGroupBasedHomeomorphMulEquiv [DecidableEq N] [Nonempty N]
    (e : X ≃ₜ Y) (x : X) (y : Y) (he : e x = y) :
    HomotopyGroup N X x ≃* HomotopyGroup N Y y where
  toEquiv := Quotient.congr (genLoopBasedHomeomorph e x y he).toEquiv
    (fun p q => (genLoopHomeomorph_homotopic_iff (genLoopBasedHomeomorph e x y he) p q).symm)
  map_mul' a b := (homotopyGroupBasedMapHom ⟨e, e.continuous⟩ x y he).map_mul a b

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homotopy/BasedMap.lean ======
