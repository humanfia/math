import Mathlib
import Submission.Obl.hs304_rational_homology_flat_comparison

/-!
# Rationalizing integral double complexes and singular homology

Extension of scalars `ℤ → ℚ` (`rationalize`, from the accepted o066 module) is exact
and preserves coproducts.  Hence it commutes with

* total complexes of first-quadrant double complexes (`totalRatIso`),
* homology of chain complexes (`homologyRatIso`),
* the column-first second page of a double complex (`secondPageRatIso`),
* singular homology with arbitrary integral coefficients (`singularRatIso`).
-/

namespace Submission.Obl.hs304_acyclic_base_mapping_fiber_homology

open CategoryTheory Limits AlgebraicTopology
open Submission.Obl.hs304_rational_homology_flat_comparison

noncomputable section

local instance : rationalize.IsLeftAdjoint :=
  (ModuleCat.extendRestrictScalarsAdj (Int.castRingHom ℚ)).isLeftAdjoint

local instance : PreservesFiniteLimits rationalize := by
  apply ModuleCat.preservesFiniteLimits_extendScalars_of_flat
  change (algebraMap ℤ ℚ).Flat
  rw [RingHom.flat_algebraMap_iff]
  exact IsLocalization.flat ℚ (nonZeroDivisors ℤ)

local instance : rationalize.Additive :=
  Functor.additive_of_preserves_binary_products _

local instance : PreservesColimitsOfSize.{0, 0} rationalize :=
  (ModuleCat.extendRestrictScalarsAdj (Int.castRingHom ℚ)).leftAdjoint_preservesColimits

/-- Integral first-quadrant double complexes. -/
abbrev ZBicomplex :=
  HomologicalComplex₂ (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)

/-- The column-first second page `H_p(H_q^vert(D))` of an integral double complex. -/
abbrev zSecondPage (D : ZBicomplex) (p q : ℕ) : ModuleCat.{0} ℤ :=
  (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) q).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj D).homology p

/-- The rationalization of an integral double complex. -/
abbrev ratBicomplex (D : ZBicomplex) :
    HomologicalComplex₂ (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  ((rationalize.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj D

/-! ## Total complexes -/

/-- Degreewise comparison of total complexes: extension of scalars preserves the
finite coproducts defining the total complex. -/
def totalRatXIso (D : ZBicomplex) (n : ℕ) :
    ((ratBicomplex D).total (ComplexShape.down ℕ)).X n ≅
      rationalize.obj ((D.total (ComplexShape.down ℕ)).X n) :=
  (PreservesCoproduct.iso rationalize (D.toGradedObject.mapObjFun
    (ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)) n)).symm

lemma ιTotal_totalRatXIso (D : ZBicomplex) (p q n : ℕ) (h : p + q = n) :
    (ratBicomplex D).ιTotal (ComplexShape.down ℕ) p q n h ≫ (totalRatXIso D n).hom =
      rationalize.map (D.ιTotal (ComplexShape.down ℕ) p q n h) := by
  simp only [totalRatXIso, HomologicalComplex₂.ιTotal, GradedObject.ιMapObj, Iso.symm_hom,
    PreservesCoproduct.inv_hom]
  exact ι_comp_sigmaComparison rationalize _ _

lemma ιTotalOrZero_totalRatXIso (D : ZBicomplex) (p q n : ℕ) :
    (ratBicomplex D).ιTotalOrZero (ComplexShape.down ℕ) p q n ≫ (totalRatXIso D n).hom =
      rationalize.map (D.ιTotalOrZero (ComplexShape.down ℕ) p q n) := by
  by_cases h : ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (ComplexShape.down ℕ) (p, q) = n
  · rw [HomologicalComplex₂.ιTotalOrZero_eq _ _ _ _ _ h,
      HomologicalComplex₂.ιTotalOrZero_eq _ _ _ _ _ h, ιTotal_totalRatXIso]
  · rw [HomologicalComplex₂.ιTotalOrZero_eq_zero _ _ _ _ _ h,
      HomologicalComplex₂.ιTotalOrZero_eq_zero _ _ _ _ _ h, zero_comp, Functor.map_zero]

lemma d₁_totalRatXIso (D : ZBicomplex) (p q n : ℕ) :
    (ratBicomplex D).d₁ (ComplexShape.down ℕ) p q n ≫ (totalRatXIso D n).hom =
      rationalize.map (D.d₁ (ComplexShape.down ℕ) p q n) := by
  by_cases h : (ComplexShape.down ℕ).Rel p ((ComplexShape.down ℕ).next p)
  · rw [HomologicalComplex₂.d₁_eq' _ _ h, HomologicalComplex₂.d₁_eq' _ _ h,
      Units.smul_def, Units.smul_def, Preadditive.zsmul_comp, Category.assoc,
      ιTotalOrZero_totalRatXIso, Functor.map_zsmul, Functor.map_comp]
    rfl
  · rw [HomologicalComplex₂.d₁_eq_zero _ _ _ _ _ h, HomologicalComplex₂.d₁_eq_zero _ _ _ _ _ h,
      zero_comp, Functor.map_zero]

lemma d₂_totalRatXIso (D : ZBicomplex) (p q n : ℕ) :
    (ratBicomplex D).d₂ (ComplexShape.down ℕ) p q n ≫ (totalRatXIso D n).hom =
      rationalize.map (D.d₂ (ComplexShape.down ℕ) p q n) := by
  by_cases h : (ComplexShape.down ℕ).Rel q ((ComplexShape.down ℕ).next q)
  · rw [HomologicalComplex₂.d₂_eq' _ _ _ h, HomologicalComplex₂.d₂_eq' _ _ _ h,
      Units.smul_def, Units.smul_def, Preadditive.zsmul_comp, Category.assoc,
      ιTotalOrZero_totalRatXIso, Functor.map_zsmul, Functor.map_comp]
    rfl
  · rw [HomologicalComplex₂.d₂_eq_zero _ _ _ _ _ h, HomologicalComplex₂.d₂_eq_zero _ _ _ _ _ h,
      zero_comp, Functor.map_zero]

/-- The total complex of the rationalization is the rationalization of the total complex. -/
def totalRatIso (D : ZBicomplex) :
    (ratBicomplex D).total (ComplexShape.down ℕ) ≅
      (rationalize.mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (D.total (ComplexShape.down ℕ)) :=
  HomologicalComplex.Hom.isoOfComponents (totalRatXIso D) (by
    intro n m _
    apply HomologicalComplex₂.total.hom_ext
    intro p q h
    rw [HomologicalComplex₂.total_d, Preadditive.add_comp, Preadditive.comp_add,
      HomologicalComplex₂.ι_D₁_assoc, HomologicalComplex₂.ι_D₂_assoc,
      d₁_totalRatXIso, d₂_totalRatXIso, ← Category.assoc, ιTotal_totalRatXIso,
      Functor.mapHomologicalComplex_obj_d, ← Functor.map_comp, HomologicalComplex₂.total_d,
      Preadditive.comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂, Functor.map_add])

/-! ## Homology -/

/-- Homology of chain complexes commutes with extension of scalars to `ℚ`. -/
def homologyRatIso (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ) :
    ((rationalize.mapHomologicalComplex (ComplexShape.down ℕ)).obj K).homology n ≅
      rationalize.obj (K.homology n) :=
  (K.sc n).mapHomologyIso rationalize

lemma homologyRatIso_hom_naturality {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ} (φ : K ⟶ L)
    (n : ℕ) :
    HomologicalComplex.homologyMap
        ((rationalize.mapHomologicalComplex (ComplexShape.down ℕ)).map φ) n ≫
      (homologyRatIso L n).hom =
    (homologyRatIso K n).hom ≫ rationalize.map (HomologicalComplex.homologyMap φ n) :=
  ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n).map φ)
    rationalize

/-- Total homology of the rationalization. -/
def totalHomologyRatIso (D : ZBicomplex) (n : ℕ) :
    ((ratBicomplex D).total (ComplexShape.down ℕ)).homology n ≅
      rationalize.obj ((D.total (ComplexShape.down ℕ)).homology n) :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso (totalRatIso D) ≪≫
    homologyRatIso _ n

/-- The complex of `q`-th column homologies of the rationalization is the rationalization
of the complex of `q`-th column homologies. -/
def columnHomologyRatIso (D : ZBicomplex) (q : ℕ) :
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) q).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj (ratBicomplex D) ≅
      (rationalize.mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) q).mapHomologicalComplex
          (ComplexShape.down ℕ)).obj D) :=
  HomologicalComplex.Hom.isoOfComponents (fun p => homologyRatIso (D.X p) q) (by
    intro p p' _
    exact (homologyRatIso_hom_naturality (D.d p p') q).symm)

/-- The second page of the rationalization is the rationalization of the second page. -/
def secondPageRatIso (D : ZBicomplex) (p q : ℕ) :
    (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) q).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj (ratBicomplex D)).homology p ≅
      rationalize.obj (zSecondPage D p q) :=
  (HomologicalComplex.homologyFunctor _ _ p).mapIso (columnHomologyRatIso D q) ≪≫
    homologyRatIso _ p

/-! ## Singular homology -/

/-- Rationalizing integral singular homology with coefficients `M` gives rational singular
homology with coefficients `ℚ ⊗ M`. -/
def singularRatIso (Y : TopCat.{0}) (M : ModuleCat.{0} ℤ) (n : ℕ) :
    rationalize.obj (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj M).obj Y) ≅
      ((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (rationalize.obj M)).obj Y :=
  (homologyRatIso (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj M).obj Y) n).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso
      ((SSet.chainComplexFunctorObjCompMapIso rationalize M).app (TopCat.toSSet.obj Y))

/-- Rationalized integral singular homology is rational singular homology. -/
def singularRatIsoQ (Y : TopCat.{0}) (n : ℕ) :
    rationalize.obj (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ ℤ)).obj Y) ≅
      ((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj Y :=
  singularRatIso Y _ n ≪≫ ((singularHomologyFunctor (ModuleCat.{0} ℚ) n).mapIso
    coefficientIso).app Y

/-- Rationalization of a zero module is zero. -/
lemma rationalize_isZero {M : ModuleCat.{0} ℤ} (hM : IsZero M) : IsZero (rationalize.obj M) :=
  rationalize.map_isZero hM

end

end Submission.Obl.hs304_acyclic_base_mapping_fiber_homology
