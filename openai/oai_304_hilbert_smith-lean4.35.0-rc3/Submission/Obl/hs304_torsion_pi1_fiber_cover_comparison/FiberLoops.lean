import Submission.Obl.hs304_torsion_pi1_fiber_cover_comparison.ActionEvaluation
import Submission.Obl.hs304_postnikov_mapping_fiber_homotopy.FiberConsequences
import Submission.Obl.hs304_postnikov_mapping_fiber_homotopy.HomotopyInvariance
import Mathlib.Topology.Homotopy.HSpaces
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Evaluation loops of a homotopy fiber

Concatenating a target loop with the recorded path gives a global right action
on the concrete homotopy fiber. The right-unit homotopy is continuous in all
parameters, including the varying source endpoint. When the source space is
simply connected the orbit map is onto on pi1, so all loops at the canonical
fiber point are traces of identity self-homotopies. This part does not require
torsion pi1 or any hypothesis on the target space.
-/

namespace Submission.Obl.hs304_torsion_pi1_fiber_cover_comparison

open scoped unitInterval
open Submission.Obl.hs304_postnikov_mapping_fiber_homotopy
open HomotopyFiber

universe u

noncomputable section

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Append a target loop to the recorded path of a homotopy-fiber point. -/
def fiberLoopAction (f : C(X, Y)) (y : Y) : C(Fiber f y × Path y y, Fiber f y) where
  toFun z := ⟨(z.1.val.1, ((path f y z.1).trans z.2).toContinuousMap),
    ((path f y z.1).trans z.2).source, ((path f y z.1).trans z.2).target⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · fun_prop
    · apply ContinuousMap.continuous_of_continuous_uncurry
      exact Path.trans_continuous_family (fun z : Fiber f y × Path y y => path f y z.1)
        (by
          change Continuous (fun z : (Fiber f y × Path y y) × I => z.1.1.val.2 z.2)
          fun_prop)
        (fun z : Fiber f y × Path y y => z.2) (by fun_prop)

/-- Shrinking the final constant segment is the right-unit homotopy of the action. -/
def fiberLoopActionUnit (f : C(X, Y)) (y : Y) :
    ((fiberLoopAction f y).comp
      ((ContinuousMap.id (Fiber f y)).prodMk (ContinuousMap.const _ (Path.refl y)))).Homotopy
      (ContinuousMap.id (Fiber f y)) where
  toFun z := ⟨(z.2.val.1, (Path.delayReflRight z.1 (path f y z.2)).toContinuousMap),
    (Path.delayReflRight z.1 (path f y z.2)).source,
    (Path.delayReflRight z.1 (path f y z.2)).target⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · fun_prop
    · apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun z : (I × Fiber f y) × I =>
        z.1.2.val.2 (unitInterval.qRight (z.2, z.1.1)))
      fun_prop
  map_zero_left z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact congrArg Path.toContinuousMap (Path.delayReflRight_zero (path f y z))
  map_one_left z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact congrArg Path.toContinuousMap (Path.delayReflRight_one (path f y z))

/-- The orbit map at the canonical fiber point is homotopic to loop inclusion. -/
def fiberLoopOrbitHomotopy (f : C(X, Y)) (x : X) :
    ((fiberLoopAction f (f x)).comp
      ((ContinuousMap.const _ (basepoint f x)).prodMk
        (ContinuousMap.id (Path (f x) (f x))))).Homotopy (inclusion f x) where
  toFun z := inclusion f x (Path.delayReflLeft z.1 z.2)
  continuous_toFun := (inclusion f x).continuous.comp Path.continuous_delayReflLeft
  map_zero_left z := by
    rw [Path.delayReflLeft_zero]
    rfl
  map_one_left z := by
    rw [Path.delayReflLeft_one]

/-- The inclusion of the target loop space is onto on pi1 when the source is
simply connected. -/
theorem fiber_inclusion_pi1_surjective (f : C(X, Y)) (x : X) [SimplyConnectedSpace X] :
    Function.Surjective
      (HomotopyGroup.inducedMap 1 (Path.refl (f x)) (inclusion f x)) := by
  let : Subsingleton (HomotopyGroup.Pi 1 X x) :=
    (HomotopyGroup.pi1EquivFundamentalGroup (X := X) (x := x)).injective.subsingleton
  intro b
  exact (image_inclusion_iff f x 1 b).mpr
    (@Subsingleton.elim (HomotopyGroup.Pi 1 X x) inferInstance _ _)

/-- The fundamental group of the homotopy fiber is abelian at the canonical point. -/
theorem fiber_pi1_comm (f : C(X, Y)) (x : X) [SimplyConnectedSpace X]
    (a b : HomotopyGroup.Pi 1 (Fiber f (f x)) (basepoint f x)) : a * b = b * a := by
  obtain ⟨c, rfl⟩ := fiber_inclusion_pi1_surjective f x a
  obtain ⟨d, rfl⟩ := fiber_inclusion_pi1_surjective f x b
  let inclHom := Submission.Lib.HS304HomotopyMaps.inducedMapHom 0 (Path.refl (f x)) (inclusion f x)
  change inclHom c * inclHom d = inclHom d * inclHom c
  rw [← map_mul, ← map_mul]
  congr 1
  apply (LoopAdjunction.piMulEquiv (y := f x) 0).injective
  simp only [map_mul]
  exact mul_comm _ _

/-- Torsion of the canonical fiber fundamental group implies that each of its
finitely generated subgroups is finite. -/
theorem fiber_pi1_finite_fg_subgroup (f : C(X, Y)) (x : X) [SimplyConnectedSpace X]
    (ht : ∀ a : HomotopyGroup.Pi 1 (Fiber f (f x)) (basepoint f x), IsOfFinOrder a)
    (S : Subgroup (HomotopyGroup.Pi 1 (Fiber f (f x)) (basepoint f x))) (hS : S.FG) :
    Finite S := by
  let : CommGroup (HomotopyGroup.Pi 1 (Fiber f (f x)) (basepoint f x)) :=
    { (inferInstance : Group (HomotopyGroup.Pi 1 (Fiber f (f x)) (basepoint f x))) with
      mul_comm := fiber_pi1_comm f x }
  let : Group.FG S := hS
  exact CommGroup.finite_of_fg_isMulTorsion S ((show IsMulTorsion _ from ht).subgroup S)

/-- Simple connectivity of the source makes the action orbit map onto on pi1. -/
theorem fiberLoopOrbit_pi1_surjective (f : C(X, Y)) (x : X) [SimplyConnectedSpace X] :
    Function.Surjective (HomotopyGroup.inducedMap 1 (Path.refl (f x))
      ((fiberLoopAction f (f x)).comp
        ((ContinuousMap.const _ (basepoint f x)).prodMk
          (ContinuousMap.id (Path (f x) (f x)))))) := by
  let hincl := fiber_inclusion_pi1_surjective f x
  let H := fiberLoopOrbitHomotopy f x
  let p := H.evalAt (Path.refl (f x))
  intro b
  obtain ⟨a, ha⟩ := hincl (BasepointPath.HomotopyGroup.changeBasePt 1 p b)
  refine ⟨a, (BasepointPath.HomotopyGroup.piEquiv 1 p).injective ?_⟩
  exact (BasepointPath.HomotopyGroup.transport_inducedMap_of_homotopy 1
    (Path.refl (f x)) H a).trans ha

/-- Every canonical based fiber loop is the trace of a self-homotopy of identity. -/
theorem fiber_evaluation_loops (f : C(X, Y)) (x : X) [SimplyConnectedSpace X] :
    ∀ γ : Path (basepoint f x) (basepoint f x),
      ∃ H : (ContinuousMap.id (Fiber f (f x))).Homotopy (ContinuousMap.id (Fiber f (f x))),
        (H.evalAt (basepoint f x)).Homotopic γ :=
  evaluation_loops_of_action (fiberLoopAction f (f x)) (Path.refl (f x)) (basepoint f x)
    ⟨fiberLoopActionUnit f (f x)⟩ (fiberLoopOrbit_pi1_surjective f x)

/-- At every fiber point the loop-space orbit is onto on pi1. Transport the
canonical orbit map along a path in the fiber. -/
theorem fiberLoopOrbit_pi1_surjective_at (f : C(X, Y)) (x : X)
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y] (z : Fiber f (f x)) :
    Function.Surjective (HomotopyGroup.inducedMap 1 (Path.refl (f x))
      ((fiberLoopAction f (f x)).comp
        ((ContinuousMap.const _ z).prodMk (ContinuousMap.id (Path (f x) (f x)))))) := by
  let : Subsingleton (HomotopyGroup.Pi 1 Y (f x)) :=
    (HomotopyGroup.pi1EquivFundamentalGroup (X := Y) (x := f x)).injective.subsingleton
  let : PathConnectedSpace (Fiber f (f x)) :=
    pathConnectedSpace_fiber f x (fun a => ⟨default, Subsingleton.elim _ _⟩)
  let β := PathConnectedSpace.somePath (basepoint f x) z
  let H : ((fiberLoopAction f (f x)).comp
      ((ContinuousMap.const _ (basepoint f x)).prodMk
        (ContinuousMap.id (Path (f x) (f x))))).Homotopy
      ((fiberLoopAction f (f x)).comp
        ((ContinuousMap.const _ z).prodMk (ContinuousMap.id (Path (f x) (f x))))) :=
    { toFun := fun w => fiberLoopAction f (f x) (β w.1, w.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun q => congrArg (fun v => fiberLoopAction f (f x) (v, q)) β.source
      map_one_left := fun q => congrArg (fun v => fiberLoopAction f (f x) (v, q)) β.target }
  let p := H.evalAt (Path.refl (f x))
  intro b
  obtain ⟨a, ha⟩ := fiberLoopOrbit_pi1_surjective f x
    ((BasepointPath.HomotopyGroup.piEquiv 1 p).symm b)
  refine ⟨a, ?_⟩
  exact (BasepointPath.HomotopyGroup.transport_inducedMap_of_homotopy 1
    (Path.refl (f x)) H a).symm.trans
    ((congrArg (BasepointPath.HomotopyGroup.changeBasePt 1 p) ha).trans
      ((BasepointPath.HomotopyGroup.piEquiv 1 p).apply_symm_apply b))

/-- Every based loop of the concrete fiber is an identity evaluation loop. -/
theorem fiber_evaluation_loops_at (f : C(X, Y)) (x : X)
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y] (z : Fiber f (f x)) :
    ∀ γ : Path z z,
      ∃ H : (ContinuousMap.id (Fiber f (f x))).Homotopy (ContinuousMap.id (Fiber f (f x))),
        (H.evalAt z).Homotopic γ :=
  evaluation_loops_of_action (fiberLoopAction f (f x)) (Path.refl (f x)) z
    ⟨fiberLoopActionUnit f (f x)⟩ (fiberLoopOrbit_pi1_surjective_at f x z)

end

end Submission.Obl.hs304_torsion_pi1_fiber_cover_comparison
