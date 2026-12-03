import Mathlib

/-!
Finite generation for constant finitely generated coefficients. A finite free
presentation of the coefficient module, and the homology long exact sequence,
suffice; no universal coefficient splitting is needed.
-/

namespace Submission.Obl.hs304_homotopy_fiber_finite_type

open CategoryTheory Limits
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

/-- An additive functor takes finite free modules to finitely generated modules
provided its value on the rank-one free module is finitely generated. -/
theorem additiveFunctor_finite_of_free {R : Type} [Ring R] [StrongRankCondition R]
    (F : ModuleCat.{0} R ⥤ ModuleCat.{0} R) [F.Additive]
    [Module.Finite R (F.obj (ModuleCat.of R R))]
    (A : ModuleCat.{0} R) [Module.Free R A] [Module.Finite R A] :
    Module.Finite R (F.obj A) := by
  let b := Module.finBasis R A
  let T := fun _ : Fin (Module.finrank R A) => ModuleCat.of R R
  let e : F.obj A ≅ ModuleCat.of R (Fin (Module.finrank R A) → F.obj (ModuleCat.of R R)) :=
    F.mapIso b.equivFun.toModuleIso ≪≫
      F.mapIso (ModuleCat.piIsoPi T).symm ≪≫
      PreservesProduct.iso F T ≪≫ ModuleCat.piIsoPi _
  exact Module.Finite.of_surjective e.inv.hom
    ((ModuleCat.epi_iff_surjective e.inv).mp inferInstance)

/-- For an exact sequence, finite generation of the outside terms implies
finite generation of the middle term; the last arrow need not be onto. -/
theorem shortComplex_middle_finite {R : Type} [Ring R] [IsNoetherianRing R]
    (S : ShortComplex (ModuleCat.{0} R)) (hS : S.Exact)
    [Module.Finite R S.X₁] [Module.Finite R S.X₃] : Module.Finite R S.X₂ := by
  refine ⟨(⊤ : Submodule R S.X₂).fg_of_fg_map_of_fg_inf_ker S.g.hom ?_ ?_⟩
  · simp only [Submodule.map_top]
    exact IsNoetherian.noetherian _
  · simp only [top_inf_eq, ← hS.moduleCat_range_eq_ker]
    exact Submodule.fg_range S.f.hom

/-- Singular chains as a functor of their coefficient module. -/
abbrev coefficientChains (X : TopCat.{0}) :
    ModuleCat.{0} ℤ ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).flip.obj X

local instance coefficientChains_additive (X : TopCat.{0}) : (coefficientChains X).Additive := by
  change (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ) ⋙
    (evaluation _ _).obj X).Additive
  infer_instance

/-- The coproduct in each singular-chain degree is an exact functor of the coefficient. -/
def coefficientCoproductIso (I : Type) :
    (sigmaConst (C := ModuleCat.{0} ℤ)).flip.obj I ≅
      Functor.const (Discrete I) ⋙ colim := by
  refine NatIso.ofComponents (fun A => Iso.refl _) ?_
  intro A A' f
  apply Sigma.hom_ext
  intro i
  dsimp [sigmaConst]
  simp only [Category.comp_id, Category.id_comp, Sigma.ι_map, Sigma.ι,
    ι_colimMap, Functor.const_map_app]
  rfl

local instance coefficientChains_eval_preservesFiniteLimits (X : TopCat.{0}) (n : ℕ) :
    PreservesFiniteLimits (coefficientChains X ⋙ HomologicalComplex.eval _ _ n) := by
  change PreservesFiniteLimits
    ((sigmaConst (C := ModuleCat.{0} ℤ)).flip.obj ((TopCat.toSSet.obj X).obj (Opposite.op ⦋n⦌)))
  exact preservesFiniteLimits_of_natIso (coefficientCoproductIso _).symm

local instance coefficientChains_eval_preservesFiniteColimits (X : TopCat.{0}) (n : ℕ) :
    PreservesFiniteColimits (coefficientChains X ⋙ HomologicalComplex.eval _ _ n) := by
  change PreservesFiniteColimits
    ((sigmaConst (C := ModuleCat.{0} ℤ)).flip.obj ((TopCat.toSSet.obj X).obj (Opposite.op ⦋n⦌)))
  exact preservesFiniteColimits_of_natIso (coefficientCoproductIso _).symm

/-- Short exact coefficient sequences give short exact singular-chain sequences. -/
theorem coefficientChains_shortExact (X : TopCat.{0})
    (S : ShortComplex (ModuleCat.{0} ℤ)) (hS : S.ShortExact) :
    (S.map (coefficientChains X)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  exact hS.map_of_exact (coefficientChains X ⋙ HomologicalComplex.eval _ _ n)

/-- Singular homology as a functor of the coefficient module. -/
abbrev coefficientHomology (X : TopCat.{0}) (n : ℕ) : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ :=
  coefficientChains X ⋙ HomologicalComplex.homologyFunctor _ _ n

local instance coefficientHomology_additive (X : TopCat.{0}) (n : ℕ) :
    (coefficientHomology X n).Additive := by infer_instance

/-- Finitely generated integral homology implies finitely generated homology
with every constant finitely generated abelian coefficient module. -/
theorem singularHomology_finite_coefficients (X : TopCat.{0})
    (hX : ∀ n : ℕ, Module.Finite ℤ
      (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ ℤ)).obj X))
    (A : ModuleCat.{0} ℤ) [Module.Finite ℤ A] (n : ℕ) :
    Module.Finite ℤ
      (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) n).obj A).obj X) := by
  have hfree (P : ModuleCat.{0} ℤ) [Module.Free ℤ P] [Module.Finite ℤ P] (k : ℕ) :
      Module.Finite ℤ ((coefficientHomology X k).obj P) := by
    have : Module.Finite ℤ ((coefficientHomology X k).obj (ModuleCat.of ℤ ℤ)) := hX k
    exact additiveFunctor_finite_of_free (coefficientHomology X k) P
  obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' ℤ A
  let S := f.shortComplexKer
  have hs : S.ShortExact := LinearMap.shortExact_shortComplexKer hf
  let T := S.map (coefficientChains X)
  have ht : T.ShortExact := coefficientChains_shortExact X S hs
  have : Module.Finite ℤ (LinearMap.ker f) := inferInstance
  have : Module.Free ℤ (LinearMap.ker f) := inferInstance
  cases n with
  | zero =>
      have : Epi (T.g.f 0) := (ht.map_of_exact (HomologicalComplex.eval _ _ 0)).epi_g
      have : Epi (HomologicalComplex.homologyMap T.g 0) :=
        HomologicalComplex.epi_homologyMap_of_epi_of_not_rel T.g 0 (by
          intro j
          simp [ComplexShape.down_Rel])
      have : Module.Finite ℤ (T.X₂.homology 0) := hfree S.X₂ 0
      exact Module.Finite.of_surjective (HomologicalComplex.homologyMap T.g 0).hom
        ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  | succ n =>
      have : Module.Finite ℤ (T.X₂.homology (n + 1)) := hfree S.X₂ (n + 1)
      have : Module.Finite ℤ (T.X₁.homology n) := hfree S.X₁ n
      exact shortComplex_middle_finite _ (ht.homology_exact₃ (n + 1) n (by simp))

end

end Submission.Obl.hs304_homotopy_fiber_finite_type
