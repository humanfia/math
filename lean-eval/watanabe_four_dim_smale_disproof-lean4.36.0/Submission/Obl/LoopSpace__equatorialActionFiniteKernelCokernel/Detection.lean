module

public import Submission.Obl.LoopSpace__equatorialActionFiniteKernelCokernel.Projection
import Submission.Obl.LoopSpace__equatorialActionFiniteKernelCokernel.Sphere
import all Submission.Obl.LoopSpace__equatorialActionFiniteKernelCokernel.Projection
import all Submission.Obl.LoopSpace__equatorialActionFiniteKernelCokernel.Actions
import all Submission.Obl.LoopSpace__equatorialActionFiniteKernelCokernel.Triangles
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.HomologyTheory.SphereHomology1
import all LeanPool.HopfProblem.HomologyTheory.SphereHomology2
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1

/-! # Detecting the loop action in degrees two, four and six -/

namespace Submission.Obl.LoopSpace__equatorialActionFiniteKernelCokernel

open Mathoverflow1973 FirstHurewicz SingularMayerVietoris PeriodTorusHigherHomology
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped ContinuousMap

noncomputable section

public def spherePoint : SphereTwo := SphereHomology.basePoint 2

/-- The class of the sphere times the constant loop belongs to the projection
kernel. Acting on it gives the image of the sphere class under the loop family. -/
public theorem sphereCoordinate {B : Type} [TopologicalSpace B] [SimplyConnectedSpace B] {y : B}
    (τ : C(SphereTwo, Path y y)) :
    ∃ d : (inducedAdd (ContinuousMap.snd : C(SphereTwo × Path y y, Path y y)) 2).ker,
      d ≠ 0 ∧ ∃ a : H SphereTwo 2,
        inducedAdd (HSpace.hmul.comp (τ.prodMap (ContinuousMap.id _))) 2 d.val = inducedAdd τ 2 a := by
  let e := SphereHomology.unitSphereHomologyTopEquiv 1
  let a : H SphereTwo 2 := e.symm 1
  have ha : a ≠ 0 := by
    intro h
    exact one_ne_zero ((e.apply_symm_apply 1).symm.trans ((congrArg e h).trans (map_zero e)))
  let i := (ContinuousMap.id SphereTwo).prodMk (ContinuousMap.const _ (Path.refl y))
  let p : C(SphereTwo,Unit) := ContinuousMap.const _ ()
  let q : C(Unit,Path y y) := ContinuousMap.const _ (Path.refl y)
  have : Subsingleton (H Unit 2) := point_homology_subsingleton 2 (by decide)
  have hs : inducedAdd ContinuousMap.snd 2 (inducedAdd i 2 a) = 0 := by
    change singularHomologyMap ContinuousMap.snd 2 (singularHomologyMap i 2 a) = 0
    rw [comp_apply, show ContinuousMap.snd.comp i = q.comp p from rfl, ← comp_apply,
      Subsingleton.elim (singularHomologyMap p 2 a) 0, map_zero]
  refine ⟨⟨inducedAdd i 2 a, hs⟩, ?_, a, ?_⟩
  · intro h
    have hi : singularHomologyMap i 2 a = 0 := congrArg Subtype.val h
    have hf := comp_apply i ContinuousMap.fst 2 a
    rw [hi, map_zero, show ContinuousMap.fst.comp i = ContinuousMap.id _ from rfl,
      singularHomologyMap_id] at hf
    exact ha hf.symm
  · change singularHomologyMap _ 2 (singularHomologyMap i 2 a) = singularHomologyMap τ 2 a
    rw [comp_apply]
    exact LinearMap.congr_fun (homotopic_homologyMap (mul_const τ (Path.refl y)) 2) a

/-- A functional detecting the image of the sphere class gives a nonzero action
on the projection kernel in degrees four and six, by evaluating its cup powers. -/
public theorem detected_loop_action {B : Type} [TopologicalSpace B] [SimplyConnectedSpace B]
    {y : B} (τ : C(SphereTwo,Path y y)) (hne : inducedAdd τ 2 ≠ 0)
    (Z : singularComplex (Path y y) ⟶ (single _ (ComplexShape.down ℕ) 2).obj (ModuleCat.of ℤ ℤ))
    (hZ : Function.Injective (homologyMap Z 2).hom) (k : ℕ) (hk : k = 1 ∨ k = 2) :
    ∃ z : H (SphereTwo × Path y y) (2*(k+1)), inducedAdd ContinuousMap.snd _ z = 0 ∧
      inducedAdd (HSpace.hmul.comp (τ.prodMap (ContinuousMap.id _))) _ z ≠ 0 := by
  let e := singleObjXSelf (ComplexShape.down ℕ) 2 (ModuleCat.of ℤ ℤ)
  let φ : Chains (Path y y) 2 →ₗ[ℤ] ℤ := (Z.f 2 ≫ e.hom).hom
  have hφ : Closed φ := by
    intro b
    have hz := (Z.comm 3 2).symm
    rw [single_obj_d, comp_zero] at hz
    exact (congrArg e.hom.hom (congrArg (fun f ↦ f.hom b) hz)).trans (map_zero _)
  obtain ⟨a, ha⟩ : ∃ a, inducedAdd τ 2 a ≠ 0 := by
    by_contra! h
    exact hne (AddMonoidHom.ext h)
  obtain ⟨c, rfl⟩ := ModuleHomology.cycleClass_surjective (singularComplex SphereTwo) 2 a
  have he : φ (inducedChain τ 2 c.val) ≠ 0 := by
    intro hz
    let d := pushCyc τ c
    have dz : (Z.f 2).hom d.val = 0 := by
      apply e.toLinearEquiv.injective
      rw [map_zero]
      change e.hom.hom ((Z.f 2).hom (pushCyc τ c).val) = 0
      rw [push_val]
      exact hz
    have zd : ModuleHomology.mapCycles Z 2 d = 0 :=
      Subtype.ext ((ModuleHomology.mapCycles_val Z 2 d).trans dz)
    have hc : (homologyMap Z 2).hom (cls d) = 0 := by
      rw [cls, ModuleHomology.homologyMap_cycleClass, zd, map_zero]
    exact ha ((push_cls τ c).symm.trans (hZ (hc.trans (map_zero _).symm)))
  let : SimplyConnectedSpace SphereTwo := EuclideanSphere.simplyConnectedSpace 0
  let ψ := φ.comp (inducedChain τ 2)
  have hψ : Closed ψ := by
    intro b
    exact (congrArg φ (inducedChain_boundary τ 3 2 b)).trans (hφ _)
  obtain ⟨t, ht⟩ := detects_triangle spherePoint ψ hψ c.val
    (ModuleHomology.cycle_condition _ 2 c) he
  apply cup_witness τ t φ hφ _ k hk
  rw [based_val, map_sub, map_sub]
  exact sub_ne_zero.mpr ht

end
end Submission.Obl.LoopSpace__equatorialActionFiniteKernelCokernel
