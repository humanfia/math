import Mathlib

/-!+# Constant rational coefficients

Tensoring with an arbitrary rational vector space commutes with singular
chains and homology. Consequently rational acyclicity also gives acyclicity
with any constant rational coefficient space, without a dimension bound.
-/

namespace Submission.Obl.hs304_acyclic_base_mapping_fiber_homology

open CategoryTheory Limits MonoidalCategory AlgebraicTopology

noncomputable section

abbrev rationalHomology (B : TopCat.{0}) (V : ModuleCat.{0} ℚ) (n : ℕ) :=
  ((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj V).obj B

/-- Constant vector-space coefficients can be tensored out of homology. -/
def coefficientTensorIso (B : TopCat.{0}) (V : ModuleCat.{0} ℚ) (n : ℕ) :
    (tensorLeft V).obj (rationalHomology B (ModuleCat.of ℚ ℚ) n) ≅
      rationalHomology B V n := by
  let F := tensorLeft V
  let K := ((singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
    (ModuleCat.of ℚ ℚ)).obj B
  let e : (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K ≅
      ((singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj V).obj B :=
    (SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of ℚ ℚ)).app
      (TopCat.toSSet.obj B) ≪≫
    ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).mapIso (ρ_ V)).app
      (TopCat.toSSet.obj B)
  exact ((K.sc n).mapHomologyIso F).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso e

/-- Vanishing with scalar coefficients implies vanishing with every
constant rational vector space as coefficient module. -/
theorem acyclic_constant_coefficients (B : TopCat.{0})
    (hB : ∀ q : ℕ, Subsingleton
      (rationalHomology B (ModuleCat.of ℚ ℚ) (q + 1)))
    (V : ModuleCat.{0} ℚ) (q : ℕ) :
    Subsingleton (rationalHomology B V (q + 1)) := by
  have := hB q
  have hz : IsZero ((tensorLeft V).obj
      (rationalHomology B (ModuleCat.of ℚ ℚ) (q + 1))) :=
    (tensorLeft V).map_isZero (ModuleCat.isZero_of_subsingleton _)
  exact ModuleCat.subsingleton_of_isZero
    (hz.of_iso (coefficientTensorIso B V (q + 1)).symm)

/-- For a path connected base the zero-degree coefficient homology is
the coefficient module itself. -/
def connected_coefficient_zero_iso (B : TopCat.{0}) [PathConnectedSpace B]
    (V : ModuleCat.{0} ℚ) : rationalHomology B V 0 ≅ V :=
  asIso (B.singularHomology₀ε V)

set_option backward.isDefEq.respectTransparency false in
/-- A homotopy equivalence induces an isomorphism on rational homology,
also with arbitrary constant coefficient modules. -/
def homologyIsoOfHomotopyEquiv {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y)
    (V : ModuleCat.{0} ℚ) (n : ℕ) :
    rationalHomology (TopCat.of X) V n ≅ rationalHomology (TopCat.of Y) V n where
  hom := ((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj V).map
    (TopCat.ofHom e.toFun)
  inv := ((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj V).map
    (TopCat.ofHom e.invFun)
  hom_inv_id := by
    let P := (singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj V
    change P.map (TopCat.ofHom e.toFun) ≫ P.map (TopCat.ofHom e.invFun) = _
    rw [← P.map_comp]
    let H : TopCat.Homotopy (TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun)
        (𝟙 (TopCat.of X)) := Classical.choice e.left_inv
    exact (H.congr_homologyMap_singularChainComplexFunctor V n).trans (P.map_id _)
  inv_hom_id := by
    let P := (singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj V
    change P.map (TopCat.ofHom e.invFun) ≫ P.map (TopCat.ofHom e.toFun) = _
    rw [← P.map_comp]
    let H : TopCat.Homotopy (TopCat.ofHom e.invFun ≫ TopCat.ofHom e.toFun)
        (𝟙 (TopCat.of Y)) := Classical.choice e.right_inv
    exact (H.congr_homologyMap_singularChainComplexFunctor V n).trans (P.map_id _)

end

end Submission.Obl.hs304_acyclic_base_mapping_fiber_homology
