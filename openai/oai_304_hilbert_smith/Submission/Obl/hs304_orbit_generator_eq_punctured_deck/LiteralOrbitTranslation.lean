-- Adapted from this LOT tree, o239 `hs304_native_orbit_generator_isometry`,
-- session x0994, commit 76d9d887 (branch x1000 at 207751e7),
-- Submission/Obl/hs304_native_orbit_generator_isometry/LiteralOrbitTranslation.lean.
-- Only the namespace was renamed into this obligation's namespace.
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.RestrictedCoefficient
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.InvariantPush
import Submission.Lib.HS304SheafCharacters.RealCharacterSheaf

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_orbit_generator_eq_punctured_deck

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Submission.Lib.HS304SheafCharacters Submission.Lib.HS304TestTopology
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

section Orbit

variable {p : ℕ} [Fact p.Prime] {X : Type} [TopologicalSpace X]
    [AddAction (PadicInt p) X] [ContinuousVAdd (PadicInt p) X]

/-- The actual upstairs translation in the orbit generator convention. -/
def orbitInverseTranslation : C(X, X) :=
  ⟨fun x => (-1 : PadicInt p) +ᵥ x, continuous_const_vadd _⟩

/-- Inverse translation is literally over the specified quotient map. -/
theorem orbitInverseTranslation_over :
    TopCat.ofHom (orbitInverseTranslation (p := p) (X := X)) ≫
      TopCat.ofHom (Submission.Lib.HS304LocalInterfaces.orbitMap (PadicInt p) X) =
        TopCat.ofHom (Submission.Lib.HS304LocalInterfaces.orbitMap (PadicInt p) X) := by
  ext x
  exact Quotient.sound ⟨(-1 : PadicInt p), rfl⟩

/-- On the concrete orbit coefficients the invariant direct-image map is
exactly inverse translation of locally constant functions. -/
theorem orbitGenerator_eq_invariantLocallyConstant :
    invariantPushEnd ℝ
        (TopCat.ofHom (Submission.Lib.HS304LocalInterfaces.orbitMap (PadicInt p) X))
        (TopCat.ofHom (orbitInverseTranslation (p := p) (X := X)))
        (orbitInverseTranslation_over (p := p) (X := X))
        ((moduleSheafRestrictScalars (algebraMap ℝ ℂ) (TopCat.of X)).map
          (locallyConstantSheafPull ℂ
            (TopCat.ofHom (orbitInverseTranslation (p := p) (X := X))))) =
      (moduleSheafRestrictScalars (algebraMap ℝ ℂ) (orbitBase (p := p) (X := X))).map
        (orbitGenerator (p := p) (X := X)) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  apply LocallyConstant.ext
  intro x
  let q := TopCat.ofHom (Submission.Lib.HS304LocalInterfaces.orbitMap (PadicInt p) X)
  let g := TopCat.ofHom (orbitInverseTranslation (p := p) (X := X))
  let b := (moduleSheafRestrictScalars (algebraMap ℝ ℂ) (TopCat.of X)).map
    (locallyConstantSheafPull ℂ g)
  exact restrictedLocallyConstant_pushforward_eqToIso_apply (algebraMap ℝ ℂ)
    (g ≫ q) q (orbitInverseTranslation_over (p := p) (X := X)) U.unop
    (((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) q).map b).hom.app U s) x

/-- The conjugated real orbit generator is the canonical coefficient-one
map of inverse translation, followed by the literal invariant-base transport. -/
theorem canonicalRealOrbitGenerator_eq_invariantPush :
    (canonicalRealOrbitCoefficientSheafIso (p := p) (X := X)).hom ≫
        (moduleSheafRestrictScalars (algebraMap ℝ ℂ) (orbitBase (p := p) (X := X))).map
          (orbitGenerator (p := p) (X := X)) ≫
        (canonicalRealOrbitCoefficientSheafIso (p := p) (X := X)).inv =
      invariantPushEnd ℝ
        (TopCat.ofHom (Submission.Lib.HS304LocalInterfaces.orbitMap (PadicInt p) X))
        (TopCat.ofHom (orbitInverseTranslation (p := p) (X := X)))
        (orbitInverseTranslation_over (p := p) (X := X))
        (constantModulePush ℝ realComplexPlaneModule
          (TopCat.ofHom (orbitInverseTranslation (p := p) (X := X)))) := by
  let q := TopCat.ofHom (Submission.Lib.HS304LocalInterfaces.orbitMap (PadicInt p) X)
  let g := TopCat.ofHom (orbitInverseTranslation (p := p) (X := X))
  let h := orbitInverseTranslation_over (p := p) (X := X)
  let Q := TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) q
  let e := restrictedConstantSheafLocallyConstantIso ℂ (TopCat.of X) (algebraMap ℝ ℂ)
  let c := canonicalRealOrbitCoefficientSheafIso (p := p) (X := X)
  let b := (moduleSheafRestrictScalars (algebraMap ℝ ℂ) (TopCat.of X)).map
    (locallyConstantSheafPull ℂ g)
  have hc : c.hom = Q.map e.hom := by
    change Q.map e.hom ≫ 𝟙 _ = Q.map e.hom
    exact Category.comp_id _
  have hn := invariantPushEnd_naturality ℝ q g h
    (constantModulePush ℝ realComplexPlaneModule g) b e.hom
    (restrictedConstantSheafLocallyConstantIso_push (algebraMap ℝ ℂ) g)
  have hb := orbitGenerator_eq_invariantLocallyConstant (p := p) (X := X)
  change invariantPushEnd ℝ q g h b = _ at hb
  rw [hb, ← hc] at hn
  apply (cancel_mono c.hom).mp
  change (c.hom ≫ _ ≫ c.inv) ≫ c.hom = _
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hn.symm

end Orbit
end
end Submission.Obl.hs304_orbit_generator_eq_punctured_deck
