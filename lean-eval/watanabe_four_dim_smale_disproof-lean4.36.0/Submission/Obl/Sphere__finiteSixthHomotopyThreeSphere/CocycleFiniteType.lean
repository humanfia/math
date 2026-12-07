import Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.Cech
import Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.CochainDelooping

/-! # Finite generation under the delooping of simplicial cocycle groups -/

namespace Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.CocycleFiniteType

open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
open CocycleFibration
noncomputable section

abbrev R : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

def FiniteType (X : SSet.{0}) : Prop := ∀ n, Module.Finite ℤ (X.homology R n : ModuleCat ℤ)

theorem FiniteType.ofIso {X Y : SSet.{0}} (h : FiniteType X) (e : X ≅ Y) : FiniteType Y := by
  intro n
  have : Module.Finite ℤ ((SSet.homologyFunctor R n).obj X) := h n
  exact Module.Finite.equiv ((SSet.homologyFunctor R n).mapIso e).toLinearEquiv

attribute [-instance] AddCommGroup.toIntModule in
theorem finiteType_of_degreewise_finite (X : SSet.{0}) (h : ∀ n, Finite (X _⦋n⦌)) : FiniteType X := by
  intro n
  let F := fun _ : X _⦋n⦌ ↦ R
  let e := (ModuleCat.biproductIsoPi F).symm ≪≫ biproduct.isoCoproduct F
  let C := X.chainComplex R
  let S := C.sc n
  have : Module.Finite ℤ S.X₂ := Module.Finite.of_surjective e.hom.hom
    ((ModuleCat.epi_iff_surjective e.hom).mp inferInstance)
  have : Module.Finite ℤ S.g.hom.ker := Module.Finite.of_fg (IsNoetherian.noetherian _)
  let iso := S.moduleCatHomologyIso
  have : Module.Finite ℤ S.moduleCatLeftHomologyData.H :=
    inferInstanceAs (Module.Finite ℤ (S.g.hom.ker ⧸ S.moduleCatToCycles.range))
  exact Module.Finite.equiv iso.symm.toLinearEquiv

variable (A : Type) [AddCommGroup A] (k : ℕ)

private def zeroSection (X : SSet.{0}) : X ⟶ X ⊗ cochains A k where
  app _ := ↾fun x ↦ (x, 0)
  naturality _ _ _ := rfl

private def productContraction (X : SSet.{0}) :
    SSet.Homotopy (fst X (cochains A k) ≫ zeroSection A k X) (𝟙 _) where
  h := { app _ := ↾fun x ↦ (x.1.1, (cochainContraction A k).app _ (x.1.2,x.2))
         naturality d e f := by
           apply ConcreteCategory.hom_ext
           intro x
           apply Prod.ext
           · rfl
           · exact (cochainContraction A k).naturality_apply f (show (cochains A k ⊗ Δ[1]).obj d from (x.1.2,x.2)) }
  h₀ := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    apply Prod.ext
    · rfl
    · exact (congr($(cochainContraction_zero (A := A) (k := k)).app d x.2))
  h₁ := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    apply Prod.ext
    · rfl
    · exact (congr($(cochainContraction_one (A := A) (k := k)).app d x.2))
  rel := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨_,h⟩,_⟩
    exact h.elim

theorem finiteType_prod_cochains (X : SSet.{0}) (h : FiniteType X) : FiniteType (X ⊗ cochains A k) := by
  intro n
  let s := SSet.homologyMap (zeroSection A k X) R n
  have fac : SSet.homologyMap (fst X (cochains A k)) R n ≫ s = 𝟙 _ := by
    rw [← SSet.homologyMap_id, ← (productContraction A k X).congr_homologyMap]
    exact (SSet.homologyMap_comp ..).symm
  have he : Epi s := epi_of_epi_fac fac
  have := h n
  exact Module.Finite.of_surjective s.hom ((ModuleCat.epi_iff_surjective _).mp he)

abbrev projection := Functor.whiskerRight (coboundary A k) (forget Ab)

private def familyOfDifferences (m : ℕ) :
    power (target A k) (Fin m) ⊗ cochains A k ⟶ Cech.level (projection A k) (m+1) where
  app d := ↾fun z ↦
    { base := (coboundary A k).app d z.2
      lifts := Fin.cons z.2 (fun i ↦ (cocycleInclusion A k).app d (z.1 i) + z.2)
      above := Fin.forall_fin_succ.mpr ⟨rfl, fun i ↦ by
        change (coboundary A k).app d ((cocycleInclusion A k).app d (z.1 i) + z.2) = _
        rw [map_add, (coboundary_exact d _).2 ⟨z.1 i, rfl⟩, zero_add]⟩ }
  naturality d b f := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Cech.Family.ext
    · exact (coboundary A k).naturality_apply f z.2
    · intro i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => rfl

private theorem family_bijective (m : ℕ) (d : SimplexCategoryᵒᵖ) :
    Function.Bijective ((familyOfDifferences A k m).app d) := by
  constructor
  · rintro ⟨z,c⟩ ⟨w,b⟩ eq
    have h := congrArg (fun a : Cech.Family (projection A k) d (m+1) ↦ a.lifts 0) eq
    change c = b at h
    subst b
    apply Prod.ext _ (rfl : c = c)
    funext i
    apply cocycleInclusion_injective d
    apply add_right_cancel (b := c)
    exact congrArg (fun a : Cech.Family (projection A k) d (m+1) ↦ a.lifts i.succ) eq
  · intro x
    let c := x.lifts 0
    have h (i : Fin m) : ∃ z, (cocycleInclusion A k).app d z = x.lifts i.succ - c := by
      apply (coboundary_exact ..).mp
      rw [show (coboundary A k).app d (x.lifts i.succ - c) = (coboundary A k).app d (x.lifts i.succ) - (coboundary A k).app d c from map_sub ((coboundary A k).app d).hom _ _, sub_eq_zero]
      exact (x.above i.succ).trans (x.above 0).symm
    refine ⟨(fun i ↦ (h i).choose, c), ?_⟩
    apply Cech.Family.ext
    · exact x.above 0
    · intro i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact ((congrArg (· + c) (h i).choose_spec).trans (sub_add_cancel ..))

/-- Passing from normalized k-cocycles to (k+1)-cocycles preserves finite type if all
finite powers of the k-cocycle space have finite type. -/
theorem delooping (h : ∀ m, FiniteType (power (target A k) (Fin m))) :
    FiniteType (target A (k+1)) := by
  apply Cech.finite_homology (projection A k) (fun d ↦ coboundary_surjective d)
  intro m
  have : IsIso (familyOfDifferences A k m) := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun d ↦ (isIso_iff_bijective _).mpr (family_bijective A k m d)
  exact (finiteType_prod_cochains A k _ (h m)).ofIso (asIso (familyOfDifferences A k m))

end
end Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.CocycleFiniteType
