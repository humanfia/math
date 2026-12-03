-- Adapted from: here:o087
-- Original proof by session x0309, commit 22c9dcd.
import Submission.Lib.HS304FiniteResolutions.Projective
import Submission.Lib.HS304SpectralFinite
import Mathlib.CategoryTheory.Abelian.LeftDerived
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.RingTheory.TensorProduct.Finite

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace Submission.Lib.HS304FiniteResolutions

open CategoryTheory

variable {R S : Type} [CommRing R] [IsNoetherianRing R]
  [CommRing S] [IsNoetherianRing S]

/-- An additive functor preserving finite modules has finite left-derived values
on finite modules over a Noetherian ring. -/
theorem leftDerived_finite_of_finite_modules (F : ModuleCat.{0} R ⥤ ModuleCat.{0} S)
    [F.Additive]
    (hF : ∀ (N : ModuleCat.{0} R), Module.Finite R N → Module.Finite S (F.obj N))
    (M : ModuleCat.{0} R) [Module.Finite R M] (n : ℕ) :
    Module.Finite S ((F.leftDerived n).obj M) := by
  let P := finiteProjectiveResolution R M
  let K := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
  have hterm : Module.Finite S (K.sc n).X₂ := by
    change Module.Finite S (K.X n)
    exact hF (P.complex.X n) (finiteProjectiveResolution_finite R M n)
  letI := hterm
  have : Module.Finite S (K.homology n) :=
    Submission.Lib.HS304SpectralFinite.short_homology_finite (K.sc n)
  exact Module.Finite.equiv (show K.homology n ≃ₗ[S] ((F.leftDerived n).obj M) from
    (P.isoLeftDerivedObj F n).toLinearEquiv.symm)

local instance extendScalarsAdditive (f : R →+* S) :
    (ModuleCat.extendScalars f).Additive :=
  (ModuleCat.extendRestrictScalarsAdj f).left_adjoint_additive

/-- Extension of scalars preserves finite generation. -/
theorem extendScalars_finite (f : R →+* S) (M : ModuleCat.{0} R)
    [Module.Finite R M] : Module.Finite S ((ModuleCat.extendScalars f).obj M) := by
  letI := f.toAlgebra
  change Module.Finite S (TensorProduct R S M)
  infer_instance

/-- Scalar extension of any projective resolution of a finite module has finite
homology in every degree over a Noetherian target ring. -/
theorem extendScalars_resolution_homology_finite (f : R →+* S)
    (M : ModuleCat.{0} R) [Module.Finite R M] (P : ProjectiveResolution M) (n : ℕ) :
    Module.Finite S ((((ModuleCat.extendScalars f).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj P.complex).homology n) := by
  have hderived : Module.Finite S (((ModuleCat.extendScalars f).leftDerived n).obj M) :=
    leftDerived_finite_of_finite_modules (ModuleCat.extendScalars f)
      (fun N hN => by
        let := hN
        exact extendScalars_finite f N) M n
  exact Module.Finite.equiv (P.isoLeftDerivedObj (ModuleCat.extendScalars f) n).toLinearEquiv

/-- A unital augmentation to the integers makes the integer module cyclic. -/
theorem restrictScalars_int_finite (f : R →+* ℤ) :
    Module.Finite R ((ModuleCat.restrictScalars f).obj (ModuleCat.of ℤ ℤ)) := by
  let g : R →ₗ[R] ((ModuleCat.restrictScalars f).obj (ModuleCat.of ℤ ℤ)) := {
    toFun := f
    map_add' := f.map_add
    map_smul' := by
      intro r a
      change f (r * a) = f r * f a
      exact f.map_mul r a
  }
  apply Module.Finite.of_surjective g
  intro z
  let z' : ℤ := z
  refine ⟨(z' : R), ?_⟩
  change f (z' : R) = z'
  exact map_intCast f z'

/-- The integral homology of an augmented projective resolution is finite after
extending scalars along an augmentation to the integers. -/
theorem augmentation_resolution_homology_finite (f : R →+* ℤ)
    (P : ProjectiveResolution ((ModuleCat.restrictScalars f).obj (ModuleCat.of ℤ ℤ)))
    (n : ℕ) :
    Module.Finite ℤ ((((ModuleCat.extendScalars f).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj P.complex).homology n) := by
  let := restrictScalars_int_finite f
  exact extendScalars_resolution_homology_finite f _ P n

end Submission.Lib.HS304FiniteResolutions
