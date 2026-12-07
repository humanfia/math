-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.SheafScalarRestriction
import Submission.Lib.HS304SheafCharacters.OrbitCharacterSheaf
import Submission.Lib.HS304SheafCharacters.ConstantSheafComparison

/-!
# Character coproducts in real module sheaves

The character summands are retained separately when the complex coefficient
plane is regarded as a real module. Restriction of coefficients preserves
both their kernel definitions and their algebraic sheaf coproduct.
-/

namespace Submission.Lib.HS304SheafCharacters

open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

section Coefficients

variable {R K : Type} [Field R] [Field K] {X : TopCat.{0}}
    (f : R →+* K) (F : TopCat.Sheaf (ModuleCat.{0} K) X) (T : F ⟶ F)

/-- The eigensheaf defined by the same operator after restriction of coefficients. -/
def restrictedEigenSheaf (a : K) : TopCat.Sheaf (ModuleCat.{0} R) X :=
  kernel ((moduleSheafRestrictScalars f X).map (T - a • 𝟙 F))

/-- Its inclusion in the restricted coefficient sheaf. -/
def restrictedEigenSheafι (a : K) :
    restrictedEigenSheaf f F T a ⟶ (moduleSheafRestrictScalars f X).obj F :=
  kernel.ι ((moduleSheafRestrictScalars f X).map (T - a • 𝟙 F))

/-- Restriction of coefficients preserves the eigenkernel, with its inclusion. -/
def restrictEigenSheafIso (a : K) :
    (moduleSheafRestrictScalars f X).obj (eigenSheaf F T a) ≅
      restrictedEigenSheaf f F T a :=
  PreservesKernel.iso (moduleSheafRestrictScalars f X) (T - a • 𝟙 F)

@[reassoc (attr := simp)]
theorem restrictEigenSheafIso_hom_ι (a : K) :
    (restrictEigenSheafIso f F T a).hom ≫ restrictedEigenSheafι f F T a =
      (moduleSheafRestrictScalars f X).map (eigenSheafι F T a) := by
  change (PreservesKernel.iso (moduleSheafRestrictScalars f X) (T - a • 𝟙 F)).hom ≫
    kernel.ι ((moduleSheafRestrictScalars f X).map (T - a • 𝟙 F)) = _
  rw [← PreservesKernel.iso_inv_ι, Iso.hom_inv_id_assoc]
  rfl

variable [DecidableEq K] [IsAlgClosed K] [CharZero K]

/-- The algebraic character coproduct remains a coproduct after forgetting
part of the coefficient structure. -/
def restrictedCharacterCoproductIso (p : ℕ) (hp : 0 < p)
    (hT : ∀ x : X, ∀ v : (sheafStalk x).obj F,
      ∃ k : ℕ, (stalkEnd F T x ^ (p ^ k)) v = v) :
    (∐ fun a : PowerRoot K p => restrictedEigenSheaf f F T a.1) ≅
      (moduleSheafRestrictScalars f X).obj F :=
  (Sigma.mapIso (fun a : PowerRoot K p => (restrictEigenSheafIso f F T a.1).symm)) ≪≫
    (PreservesCoproduct.iso (moduleSheafRestrictScalars f X)
      (fun a : PowerRoot K p => eigenSheaf F T a.1)).symm ≪≫
    (moduleSheafRestrictScalars f X).mapIso (characterCoproductIso F T p hp hT)

end Coefficients

variable {p : ℕ} [Fact p.Prime] {X : Type} [TopologicalSpace X]
  [AddAction (PadicInt p) X] [ContinuousVAdd (PadicInt p) X]

/-- The locally constant complex coefficient plane with only real scalars. -/
def complexPlaneModuleSheaf (Z : TopCat.{0}) : TopCat.Sheaf (ModuleCat.{0} ℝ) Z :=
  (moduleSheafRestrictScalars (algebraMap ℝ ℂ) Z).obj (locallyConstantModuleSheaf ℂ Z)

/-- The orbit sheaf with the complex coefficient plane regarded as real. -/
def realOrbitCoefficientSheaf :
    TopCat.Sheaf (ModuleCat.{0} ℝ) (orbitBase (p := p) (X := X)) :=
  (moduleSheafRestrictScalars (algebraMap ℝ ℂ) orbitBase).obj orbitCoefficientSheaf

/-- The real orbit sheaf is the actual direct image of the real coefficient plane. -/
def realOrbitCoefficientSheafPushforwardIso : realOrbitCoefficientSheaf (p := p) (X := X) ≅
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ)
      (TopCat.ofHom (Submission.Lib.HS304LocalInterfaces.orbitMap (PadicInt p) X))).obj
        (complexPlaneModuleSheaf (TopCat.of X)) :=
  (moduleSheafRestrictScalarsPushforwardIso (algebraMap ℝ ℂ)
    (TopCat.ofHom (Submission.Lib.HS304LocalInterfaces.orbitMap (PadicInt p) X))).app
      (locallyConstantModuleSheaf ℂ (TopCat.of X))

/-- Individual complex characters, each defining an actual real module sheaf. -/
def realOrbitEigenSheaf (a : PowerRoot ℂ p) :
    TopCat.Sheaf (ModuleCat.{0} ℝ) (orbitBase (p := p) (X := X)) :=
  restrictedEigenSheaf (algebraMap ℝ ℂ) orbitCoefficientSheaf orbitGenerator a.1

/-- The ordinary character decomposition over the real coefficient plane. -/
def realOrbitCharacterCoproductIso :
    (∐ fun a : PowerRoot ℂ p => realOrbitEigenSheaf (X := X) a) ≅
      realOrbitCoefficientSheaf :=
  restrictedCharacterCoproductIso (algebraMap ℝ ℂ) orbitCoefficientSheaf orbitGenerator p
    (Fact.out : p.Prime).pos orbitCoefficientStalk_locally_periodic

/-- The complex coefficient plane as a bundled real module. -/
def realComplexPlaneModule : ModuleCat.{0} ℝ :=
  (ModuleCat.restrictScalars (algebraMap ℝ ℂ)).obj (ModuleCat.of ℂ ℂ)

/-- Direct image of Mathlib's canonical real constant coefficient plane. -/
def canonicalRealOrbitCoefficientSheaf :
    TopCat.Sheaf (ModuleCat.{0} ℝ) (orbitBase (p := p) (X := X)) :=
  (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ)
    (TopCat.ofHom (Submission.Lib.HS304LocalInterfaces.orbitMap (PadicInt p) X))).obj
      ((constantSheaf (Opens.grothendieckTopology (TopCat.of X))
        (ModuleCat.{0} ℝ)).obj realComplexPlaneModule)

/-- The canonical and concrete real orbit coefficient sheaves agree. -/
def canonicalRealOrbitCoefficientSheafIso :
    canonicalRealOrbitCoefficientSheaf (p := p) (X := X) ≅ realOrbitCoefficientSheaf :=
  (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ)
    (TopCat.ofHom (Submission.Lib.HS304LocalInterfaces.orbitMap (PadicInt p) X))).mapIso
      (restrictedConstantSheafLocallyConstantIso ℂ (TopCat.of X) (algebraMap ℝ ℂ)) ≪≫
    realOrbitCoefficientSheafPushforwardIso.symm

/-- The character coproduct with Mathlib's canonical constant sheaf as its source model. -/
def canonicalRealOrbitCharacterCoproductIso :
    (∐ fun a : PowerRoot ℂ p => realOrbitEigenSheaf (X := X) a) ≅
      canonicalRealOrbitCoefficientSheaf :=
  realOrbitCharacterCoproductIso ≪≫ canonicalRealOrbitCoefficientSheafIso.symm

end

end Submission.Lib.HS304SheafCharacters
