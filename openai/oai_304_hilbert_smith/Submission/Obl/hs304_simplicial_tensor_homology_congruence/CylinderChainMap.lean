import Submission.Obl.hs304_simplicial_tensor_homology_congruence.IntervalMap

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

open CategoryTheory Opposite AlgebraicTopology
open CategoryTheory.Preadditive CategoryTheory.Limits
open scoped Simplicial

namespace Submission.Obl.hs304_simplicial_tensor_homology_congruence

variable {X Y : SimplicialObject (ModuleCat.{0} ℚ)} {f g : X ⟶ Y}
variable (H : Homotopy (rationalAF.map f) (rationalAF.map g))

/-- Extend the interval formula linearly in each degree. -/
def cylinderChainComponent (n : ℕ) : (linearCylinder X) _⦋n⦌ ⟶ Y _⦋n⦌ :=
  ModuleCat.ofHom (Finsupp.lsum ℚ
    (fun α => (intervalTerm H n ((intervalEquiv n).symm α)).hom))

@[simp]
lemma cylinderChainComponent_single (n : ℕ) (j : Fin (n + 2)) (x : X _⦋n⦌) :
    cylinderChainComponent H n (Finsupp.single (SSet.stdSimplex.objMk₁ j) x) =
      intervalTerm H n j x := by
  change (Finsupp.lsum ℚ (fun α =>
      (intervalTerm H n ((intervalEquiv n).symm α)).hom))
        (Finsupp.single (intervalEquiv n j) x) = (intervalTerm H n j).hom x
  rw [Finsupp.lsum_single, (intervalEquiv n).symm_apply_apply]

lemma alternatingDifferential_apply (V : SimplicialObject (ModuleCat.{0} ℚ))
    (n : ℕ) (x : V _⦋n + 1⦌) :
    AlternatingFaceMapComplex.objD V n x =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • V.δ i x := by
  simp [AlternatingFaceMapComplex.objD]

/-- A chain homotopy gives a chain map out of the linear simplicial cylinder. -/
def cylinderChainMap : rationalAF.obj (linearCylinder X) ⟶ rationalAF.obj Y :=
  ChainComplex.ofHom (cylinderChainComponent H) (fun n => by
    simp only [rationalAF, alternatingFaceMapComplex_obj_d]
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro α x
    obtain ⟨j, rfl⟩ := SSet.stdSimplex.objMk₁_surjective α
    change AlternatingFaceMapComplex.objD Y n
        (cylinderChainComponent H (n + 1) (Finsupp.single (SSet.stdSimplex.objMk₁ j) x)) =
      cylinderChainComponent H n
        (AlternatingFaceMapComplex.objD (linearCylinder X) n
          (Finsupp.single (SSet.stdSimplex.objMk₁ j) x))
    rw [cylinderChainComponent_single]
    conv_rhs => rw [alternatingDifferential_apply]
    simp only [linearCylinder_δ_single, interval_face]
    simp only [map_sum, map_zsmul, cylinderChainComponent_single]
    have hh := ConcreteCategory.congr_hom (intervalTerm_comm H n j) x
    simpa [intervalBoundary, ModuleCat.comp_apply] using hh)

lemma intervalTerm_last (n : ℕ) :
    intervalTerm H n (Fin.last (n + 1)) = f.app _ := by
  cases n with
  | zero => exact intervalTerm_one_zero H
  | succ n => exact intervalTerm_of_two_le H (n + 1) _ (by simp)

@[simp]
lemma cylinderChainMap_endpoint_zero :
    rationalAF.map (cylinderEndpoint X 0) ≫ cylinderChainMap H = rationalAF.map f := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change cylinderChainComponent H n
    (Finsupp.single (SSet.stdSimplex.const 1 0 (op ⦋n⦌)) x) = f.app (op ⦋n⦌) x
  rw [← interval_last, cylinderChainComponent_single, intervalTerm_last]

@[simp]
lemma cylinderChainMap_endpoint_one :
    rationalAF.map (cylinderEndpoint X 1) ≫ cylinderChainMap H = rationalAF.map g := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change cylinderChainComponent H n
    (Finsupp.single (SSet.stdSimplex.const 1 1 (op ⦋n⦌)) x) = g.app (op ⦋n⦌) x
  rw [← interval_zero, cylinderChainComponent_single, intervalTerm_zero]

end Submission.Obl.hs304_simplicial_tensor_homology_congruence
