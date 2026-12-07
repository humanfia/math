import Submission.Obl.hs304_ball_basis_compact_cohomology.BasisShell
import Submission.Obl.hs304_ball_basis_compact_cohomology.GlobalTransport
import Submission.Obl.hs304_ball_basis_compact_cohomology.ConstantRestriction

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_ball_basis_compact_cohomology

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CoefficientSheaf
open Submission.Obl.hs304_semialgebraic_sphere_duality

noncomputable section

local instance complementDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance complementPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat ℝ) f).Additive where
  map_add := by intros; rfl

/-- Actual endpoint restriction on the ordinary constant coefficient sheaf,
followed by the specified actual derived direct image to the point. -/
def CylinderEndpointInvariant : Prop := ∀ n : ℕ,
  IsIso ((derivedPush (toPoint (TopCat.of (SphereCylinder n)))).map
    ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of (SphereCylinder n))) 0).map
      (lcPullbackMap (sphereCylinderEndpoint n))))

theorem sphereSpace_zero_isEmpty : IsEmpty (SphereSpace 0) := by
  refine ⟨fun u => ?_⟩
  have hu : (u : EuclideanSpace ℝ (Fin 0)) = 0 := Subsingleton.elim _ _
  have hh := unitSphere_norm u
  rw [hu, norm_zero] at hh
  exact zero_ne_one hh

def zeroCylinderEndpointIso :
    TopCat.of (SphereSpace 0) ≅ TopCat.of (SphereCylinder 0) := by
  letI := sphereSpace_zero_isEmpty
  exact {
    hom := sphereCylinderEndpoint 0
    inv := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩
    hom_inv_id := by ext u; rfl
    inv_hom_id := by ext z <;> exact isEmptyElim z }

theorem cylinderEndpointInvariant_zero :
    IsIso ((derivedPush (toPoint (TopCat.of (SphereCylinder 0)))).map
      ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of (SphereCylinder 0))) 0).map
        (lcPullbackMap (sphereCylinderEndpoint 0)))) := by
  haveI : IsIso (lcPullbackMap (sphereCylinderEndpoint 0)) :=
    lcPullbackMap_isIso_of_homeomorph (TopCat.homeoOfIso zeroCylinderEndpointIso)
  infer_instance

def cylinderEndSet (n : ℕ) : Set (TopCat.of (SphereCylinder n)) := {z | z.2 = 1}

theorem cylinderEndSet_isClosed (n : ℕ) : IsClosed (cylinderEndSet n) :=
  isClosed_singleton.preimage continuous_snd

def cylinderEndHomeomorph (n : ℕ) : SphereSpace n ≃ₜ cylinderEndSet n where
  toFun u := ⟨(u, 1), rfl⟩
  invFun z := z.val.1
  left_inv _ := rfl
  right_inv z := by
    apply Subtype.ext
    exact Prod.ext rfl z.property.symm
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def cylinderEndpointCoefficientIso (n : ℕ) :
    locallyConstantPushforward ℝ ℝ (sphereCylinderEndpoint n) ≅
      subsetCoefficientSheaf (cylinderEndSet n) :=
  locallyConstantPushIsoOfHomeomorph (cylinderEndHomeomorph n) (sphereCylinderEndpoint n)
    (TopCat.closedIncl (cylinderEndSet_isClosed n)) (fun _ => rfl)

theorem cylinderEndpointCoefficient_fac (n : ℕ) :
    lcPullbackMap (sphereCylinderEndpoint n) ≫ (cylinderEndpointCoefficientIso n).hom =
      ambientCoefficientRestriction (cylinderEndSet n) := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  change LocallyConstant U.unop ℝ at s
  apply LocallyConstant.ext
  intro z
  change s ⟨(z.val.val.1, 1), _⟩ = s ⟨z.val.val, _⟩
  congr 1
  apply Subtype.ext
  exact Prod.ext rfl z.val.property.symm

/-- The equivalent closed-support formulation is convenient for Mayer-Vietoris. -/
theorem cylinderEndpointInvariant_of_closedEnd
    (h : ∀ n : ℕ,
      IsIso ((derivedPush (toPoint (TopCat.of (SphereCylinder n)))).map
        ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of (SphereCylinder n))) 0).map
          (ambientCoefficientRestriction (cylinderEndSet n))))) :
    CylinderEndpointInvariant := by
  intro n
  let F := DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of (SphereCylinder n))) 0 ⋙
    derivedPush (toPoint (TopCat.of (SphereCylinder n)))
  have he : F.map (lcPullbackMap (sphereCylinderEndpoint n)) ≫
      F.map (cylinderEndpointCoefficientIso n).hom =
      F.map (ambientCoefficientRestriction (cylinderEndSet n)) := by
    rw [← Functor.map_comp, cylinderEndpointCoefficient_fac]
  haveI : IsIso (F.map (ambientCoefficientRestriction (cylinderEndSet n))) := h n
  have hcomp : IsIso (F.map (lcPullbackMap (sphereCylinderEndpoint n)) ≫
      F.map (cylinderEndpointCoefficientIso n).hom) := by
    rw [he]
    infer_instance
  exact (isIso_comp_right_iff (F.map (lcPullbackMap (sphereCylinderEndpoint n)))
    (F.map (cylinderEndpointCoefficientIso n).hom)).mp hcomp

/-- Sphere-cylinder invariance gives exactly the closed-complement
restriction isomorphisms needed by the natural compact-support diagram. -/
theorem basisComplementRestriction_isIso_of_cylinder (hcyl : CylinderEndpointInvariant)
    (n : ℕ) (U : Basis n) :
    IsIso ((derivedPush (toPoint (BallSpace n))).map
      ((DerivedCategory.Plus.singleFunctor (RealSheaf (BallSpace n)) 0).map
        (freeOpenShortComplexMap (BallSpace n) (homOfLE (basis_le_interior n U))).τ₃)) := by
  let A : Set (BallSpace n) := (U.obj : Set (BallSpace n))ᶜ
  let e : TopCat.of (SphereCylinder n) ≃ₜ A := basisShellHomeomorph n U
  let d : TopCat.of (SphereSpace n) ≃ₜ BoundarySpace n := interiorComplementHomeomorph n
  let p : TopCat.of (SphereCylinder n) ⟶ BallSpace n := closedModelMap A e
  let q : TopCat.of A ⟶ BallSpace n := TopCat.closedIncl U.obj.isOpen.isClosed_compl
  let i := sphereCylinderEndpoint n
  let j := complementBoundaryInclusion n U
  let F := DerivedCategory.Plus.singleFunctor (RealSheaf (BallSpace n)) 0 ⋙
    derivedPush (toPoint (BallSpace n))
  letI : (TopCat.Sheaf.pushforward (ModuleCat ℝ) p).PreservesHomology :=
    closedModelMap_push_exact A U.obj.isOpen.isClosed_compl e
  have hi : IsIso (F.map (lcPushRestriction i p)) :=
    (exactPushToPoint_isIso_iff p (lcPullbackMap i)).mpr (hcyl n)
  have he : ∀ z, q (e z) = p z := fun _ => rfl
  have hd : ∀ z, (j ≫ q) (d z) = (i ≫ p) z := by
    intro z
    exact congrArg Subtype.val (basisShellHomeomorph_endpoint n U z).symm
  have hh : ∀ z, e (i z) = j (d z) := basisShellHomeomorph_endpoint n U
  have hj := lcPushRestriction_isIso_of_homeomorph e d i j p q he hd hh F hi
  exact hj

/-- The complete canonical diagram follows from two explicit cohomology
inputs: one interior value and cylinder endpoint invariance. -/
def compactDiagramIsoOfCylinder (hcyl : CylinderEndpointInvariant) (n : ℕ)
    (e : compactInteriorValue n ≅ compactValue n) :
    compactDiagram n ≅ (Functor.const (Basis n)).obj (compactValue n) :=
  compactDiagramIsoOfInterior n (basisComplementRestriction_isIso_of_cylinder hcyl n) e

end
end Submission.Obl.hs304_ball_basis_compact_cohomology
