import Submission.Lib.HS304Transgression.CochainComparison
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Topology.LocallyConstant.Algebra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_product_open_direct_image_cohomology

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304Transgression

noncomputable section

/-- Linear functionals on a coproduct of scalar modules are arbitrary scalar families. -/
def scalarCoproductDualEquiv (R : Type) [CommRing R] (ι : Type) :
    Module.Dual R (∐ fun _ : ι => ModuleCat.of R R : ModuleCat R) ≃ₗ[R] (ι → R) where
  toFun φ i := φ ((Sigma.ι (fun _ : ι => ModuleCat.of R R) i) 1)
  invFun c := (Sigma.desc (fun i =>
    ModuleCat.ofHom (LinearMap.toSpanSingleton R R (c i)))).hom
  left_inv φ := by
    apply ModuleCat.hom_ext_iff.mp
    apply Sigma.hom_ext
    intro i
    simp only [Sigma.ι_comp_desc]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change r • φ ((Sigma.ι (fun _ : ι => ModuleCat.of R R) i) 1) =
      φ ((Sigma.ι (fun _ : ι => ModuleCat.of R R) i) r)
    rw [← φ.map_smul]
    congr 1
    rw [← (Sigma.ι (fun _ : ι => ModuleCat.of R R) i).hom.map_smul]
    simp
  right_inv c := by
    funext i
    change (Sigma.ι (fun _ : ι => ModuleCat.of R R) i ≫
      Sigma.desc (fun i => ModuleCat.ofHom (LinearMap.toSpanSingleton R R (c i)))) 1 = c i
    simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Functions on path components are precisely locally constant functions on a
locally path-connected space. -/
def pathComponentFunctionsEquiv (R : Type) [CommRing R]
    (X : Type) [TopologicalSpace X] [LocallyPathConnectedSpace X] :
    (ZerothHomotopy X → R) ≃ₗ[R] LocallyConstant X R where
  toFun c :=
    { toFun := fun x => c (ZerothHomotopy.mk x)
      isLocallyConstant := (IsLocallyConstant.iff_exists_open _).mpr (by
        intro x
        refine ⟨pathComponent x, IsOpen.pathComponent x, mem_pathComponent_self x, ?_⟩
        intro y hy
        exact congrArg c (Quotient.sound (mem_pathComponent_iff.mp hy).symm)) }
  invFun f := ZerothHomotopy.lift f (fun x y p => by
    have h := (f.comap p.toContinuousMap).apply_eq_of_preconnectedSpace
      (0 : unitInterval) 1
    simpa using h)
  left_inv c := by
    funext z
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective z
    rfl
  right_inv f := by ext x; rfl
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl

/-- The literal singular cohomology coefficient in degree zero is the module
of locally constant functions on a locally path-connected space. -/
def singularCochainHomologyZeroIso (R : Type) [Field R]
    (X : TopCat.{0}) [LocallyPathConnectedSpace X] :
    (CupProduct.cochainComplex R (TopCat.toSSet.obj X)).homology 0 ≅
      ModuleCat.of R (LocallyConstant X R) := by
  let h := X.singularHomology₀Iso (ModuleCat.of R R)
  let e : Module.Dual R (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).homology 0) ≃ₗ[R]
      Module.Dual R (∐ fun _ : ZerothHomotopy X => ModuleCat.of R R : ModuleCat R) :=
    (ModuleCat.homLinearEquiv (R := R) (S := R)).symm.trans
      ((Linear.homCongr R h (Iso.refl (ModuleCat.of R R))).trans
        (ModuleCat.homLinearEquiv (R := R) (S := R)))
  exact CupProduct.cochainHomologyIso R (TopCat.toSSet.obj X) 0 ≪≫
    (e.trans ((scalarCoproductDualEquiv R (ZerothHomotopy X)).trans
      (pathComponentFunctionsEquiv R X))).toModuleIso

end

end Submission.Obl.hs304_product_open_direct_image_cohomology
