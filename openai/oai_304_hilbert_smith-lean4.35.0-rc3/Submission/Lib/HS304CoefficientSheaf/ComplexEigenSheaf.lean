import Submission.Lib.HS304CoefficientSheaf.Basic

/-!
# Complex character eigensheaves and their stalks

Complex-linear eigensheaves retain the full character eigenvalue. Their
underlying real sheaves are the coefficient summands used by the real
orientation pairing. This file concerns actual sheaves and stalk maps.
-/

namespace Submission.Lib.HS304CoefficientSheaf

open CategoryTheory TopologicalSpace Opposite

noncomputable abbrev ComplexImageSheaf {X Y : TopCat.{0}} (q : X ⟶ Y) :
    CategoryTheory.Sheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} ℂ) :=
  locallyConstantPushforward ℂ ℂ q

noncomputable def complexTranslation {X Y : TopCat.{0}} (q : X ⟶ Y)
    (h : C(X, X)) (hq : ∀ x : X, q (h x) = q x) :
    ComplexImageSheaf q ⟶ ComplexImageSheaf q :=
  locallyConstantPushforwardPrecompose ℂ ℂ q h hq

noncomputable def complexScalar {X Y : TopCat.{0}} (q : X ⟶ Y) (zeta : ℂ) :
    ComplexImageSheaf q ⟶ ComplexImageSheaf q :=
  zeta • 𝟙 (ComplexImageSheaf q)

noncomputable def complexCharacterOperator {X Y : TopCat.{0}} (q : X ⟶ Y)
    (h : C(X, X)) (hq : ∀ x : X, q (h x) = q x) (zeta : ℂ) :
    ComplexImageSheaf q ⟶ ComplexImageSheaf q :=
  complexTranslation q h hq - complexScalar q zeta

noncomputable def complexCharacterEigenSheaf {X Y : TopCat.{0}} (q : X ⟶ Y)
    (h : C(X, X)) (hq : ∀ x : X, q (h x) = q x) (zeta : ℂ) :
    CategoryTheory.Sheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} ℂ) :=
  Limits.kernel (complexCharacterOperator q h hq zeta)

noncomputable def complexSectionOperator {X Y : TopCat.{0}} (q : X ⟶ Y)
    (h : C(X, X)) (hq : ∀ x : X, q (h x) = q x) (zeta : ℂ) (U : Opens Y) :
    LocallyConstant {x : X | q x ∈ U} ℂ →ₗ[ℂ]
      LocallyConstant {x : X | q x ∈ U} ℂ :=
  ((complexCharacterOperator q h hq zeta).hom.app (op U)).hom

/-- On actual sections the complex character operator has its expected formula. -/
theorem complexSectionOperator_apply {X Y : TopCat.{0}} (q : X ⟶ Y)
    (h : C(X, X)) (hq : ∀ x : X, q (h x) = q x) (zeta : ℂ)
    (U : Opens Y) (s : LocallyConstant {x : X | q x ∈ U} ℂ)
    (x : {x : X | q x ∈ U}) :
    complexSectionOperator q h hq zeta U s x =
      s ⟨h x.1, by change q (h x.1) ∈ U; rw [hq]; exact x.2⟩ - zeta * s x := rfl

/-- The complex eigensheaf has the concrete eigenfunction kernel as sections. -/
noncomputable def complexEigenSheafSectionsIso {X Y : TopCat.{0}} (q : X ⟶ Y)
    (h : C(X, X)) (hq : ∀ x : X, q (h x) = q x) (zeta : ℂ) (U : Opens Y) :
    (coefficientSectionFunctor ℂ Y U).obj (complexCharacterEigenSheaf q h hq zeta) ≅
      ModuleCat.of ℂ (complexSectionOperator q h hq zeta U).ker :=
  sheafKernelSectionsIso (complexCharacterOperator q h hq zeta) U

/-- Scalar coefficient operators act on every stalk by the same complex
scalar; no finiteness assumption on the stalk is needed. -/
theorem complexScalar_stalk_apply {X Y : TopCat.{0}} (q : X ⟶ Y)
    (zeta : ℂ) (y : Y)
    (s : TopCat.Presheaf.stalk (C := ModuleCat.{0} ℂ) (ComplexImageSheaf q).obj y) :
    ((TopCat.Presheaf.stalkFunctor (ModuleCat ℂ) y).map
      (complexScalar q zeta).hom).hom s = zeta • s := by
  obtain ⟨U, hyU, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq (ComplexImageSheaf q).obj s
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  change (TopCat.Presheaf.germ (ComplexImageSheaf q).obj U y hyU).hom (zeta • t) =
    zeta • (TopCat.Presheaf.germ (ComplexImageSheaf q).obj U y hyU).hom t
  exact map_smul _ _ _

end Submission.Lib.HS304CoefficientSheaf
