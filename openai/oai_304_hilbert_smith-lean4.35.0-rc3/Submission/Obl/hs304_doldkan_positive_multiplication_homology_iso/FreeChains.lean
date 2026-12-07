import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Data.Rat.Defs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory Limits Functor
open scoped Simplicial

namespace Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso
namespace FreeChains

/-- A coproduct of copies of `ℚ` is the free rational module on its index set. -/
def sigmaFreeIso (X : Type) :
    (sigmaConst.obj (ModuleCat.of ℚ ℚ)).obj X ≅ (ModuleCat.free ℚ).obj X :=
  (coproductIsCoproduct (fun _ : X => ModuleCat.of ℚ ℚ)).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit ℚ ℚ X)

@[reassoc (attr := simp)]
lemma ι_sigmaFreeIso_hom (X : Type) (x : X) :
    Sigma.ι (fun _ : X => ModuleCat.of ℚ ℚ) x ≫ (sigmaFreeIso X).hom =
      ModuleCat.ofHom (Finsupp.lsingle x) := by
  exact (coproductIsCoproduct (fun _ : X => ModuleCat.of ℚ ℚ)).comp_coconePointUniqueUpToIso_hom
      (ModuleCat.finsuppCoconeIsColimit ℚ ℚ X)
      (Discrete.mk x)

@[simp]
lemma sigmaFreeIso_inv_freeMk (X : Type) (x : X) :
    (sigmaFreeIso X).inv (ModuleCat.freeMk x) =
      Sigma.ι (fun _ : X => ModuleCat.of ℚ ℚ) x 1 := by
  have h := IsColimit.comp_coconePointUniqueUpToIso_inv
    (coproductIsCoproduct (fun _ : X => ModuleCat.of ℚ ℚ))
    (ModuleCat.finsuppCoconeIsColimit ℚ ℚ X) ⟨x⟩
  exact congrArg (fun f : ModuleCat.of ℚ ℚ ⟶
    (sigmaConst.obj (ModuleCat.of ℚ ℚ)).obj X => f (1 : ℚ)) h

/-- The generator identification is natural in the index set. -/
def sigmaFreeNatIso : sigmaConst.obj (ModuleCat.of ℚ ℚ) ≅ ModuleCat.free ℚ :=
  NatIso.ofComponents sigmaFreeIso (by
    intro X Y f
    apply Sigma.hom_ext
    intro x
    dsimp
    rw [Sigma.ι_comp_map'_assoc, Category.id_comp, ι_sigmaFreeIso_hom,
      ι_sigmaFreeIso_hom_assoc]
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change ModuleCat.freeMk (f x) = (ModuleCat.free ℚ).map f (ModuleCat.freeMk x)
    exact (ModuleCat.free_map_apply f x).symm)

/-- Degreewise free rational modules on a simplicial set. -/
abbrev simplicial (X : SSet.{0}) : SimplicialObject (ModuleCat.{0} ℚ) :=
  X ⋙ ModuleCat.free ℚ

abbrev simplicialFunctor : SSet.{0} ⥤ SimplicialObject (ModuleCat.{0} ℚ) :=
  (SimplicialObject.whiskering (Type 0) (ModuleCat.{0} ℚ)).obj (ModuleCat.free ℚ)

abbrev chainsFunctor : SSet.{0} ⥤ ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  simplicialFunctor ⋙ AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} ℚ)

/-- Mathlib's simplicial rational chains are the alternating-face complex of
the degreewise free rational module. -/
def chainsNatIso :
    (SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ) ≅
      chainsFunctor :=
  isoWhiskerRight
    ((SimplicialObject.whiskering (Type 0) (ModuleCat.{0} ℚ)).mapIso sigmaFreeNatIso)
    (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} ℚ))

abbrev chainsIso (X : SSet.{0}) :
    X.chainComplex (ModuleCat.of ℚ ℚ) ≅
      (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} ℚ)).obj (simplicial X) :=
  chainsNatIso.app X

/-- The comparison also identifies the two homology functors. -/
def homologyNatIso (q : ℕ) :
    SSet.homologyFunctor (ModuleCat.of ℚ ℚ) q ≅
      chainsFunctor ⋙ HomologicalComplex.homologyFunctor _ _ q :=
  isoWhiskerRight chainsNatIso (HomologicalComplex.homologyFunctor _ _ q)

/-- Homology relations calculated in the free module model hold for the literal
simplicial-set homology maps. -/
theorem sum_homologyMap_eq_zero_of_free_relation
    (X : SSet.{0}) (q : ℕ) {ι : Type*} (s : Finset ι) (c : ι → ℤ)
    (f : ι → (X ⟶ X))
    (h : (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) q).map
      ((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} ℚ)).map
        (∑ i ∈ s, c i • simplicialFunctor.map (f i))) = 0) :
    ∑ i ∈ s, c i • SSet.homologyMap (f i) (ModuleCat.of ℚ ℚ) q = 0 := by
  let e := (homologyNatIso q).hom.app X
  apply (cancel_mono e).mp
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, zero_comp]
  have hn (i : ι) : SSet.homologyMap (f i) (ModuleCat.of ℚ ℚ) q ≫ e =
      e ≫ (chainsFunctor ⋙ HomologicalComplex.homologyFunctor _ _ q).map (f i) :=
    (homologyNatIso q).hom.naturality (f i)
  simp_rw [hn, ← Preadditive.comp_zsmul, ← Preadditive.comp_sum]
  have h' : (∑ i ∈ s, c i •
      (chainsFunctor ⋙ HomologicalComplex.homologyFunctor _ _ q).map (f i)) = 0 := by
    simpa only [Functor.map_sum, Functor.map_zsmul, chainsFunctor, Functor.comp_map] using h
  rw [h', comp_zero]

end FreeChains
end Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso
