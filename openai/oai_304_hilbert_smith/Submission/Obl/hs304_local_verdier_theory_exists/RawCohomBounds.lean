import Submission.Obl.hs304_local_verdier_theory_exists.RawFlabbyQuasiIso
import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives

/-! Bounds for raw duals of flabby models with bounded cohomology.
The terms may be unbounded in both directions.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open CompactSectionModels

noncomputable section

variable {X : TopCat.{0}} [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]

local instance rawCohomDerivedChoice : HasDerivedCategory (RealSheaf X) := derivedChoice X

local instance rawCohomFunctorAdditive :
    (rawCompactDualFunctor (K := ℝ) (X := X)).Additive := rawCompactDualFunctor_additive

/-- A lower COHOMOLOGY bound on a flabby model reverses to an upper
cohomology bound on its actual raw dual, without a lower bound on its terms. -/
theorem rawCompactDualComplex_Q_isLE_of_isGE
    (N : ℕ) (φ : X → (Fin N → ℝ)) (hφ : Continuous φ) (hinj : Function.Injective φ)
    (L : CochainComplex (RealSheaf X) ℤ) (a : ℤ) [L.IsGE a]
    (hL : ∀ n : ℤ, (L.X n).IsFlasque) :
    (DerivedCategory.Q.obj (rawCompactDualComplex L)).IsLE (-a) := by
  let C := RealSheaf X
  let T : CochainComplex.Plus C := ⟨L.truncGE a, a, inferInstance⟩
  obtain ⟨I, hI, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective T a
  let J := (InjectiveObject.ι C).mapCochainComplexPlus.obj I
  have hJinj (n : ℤ) : Injective (J.obj.X n) := by
    change Injective ((InjectiveObject.ι C).obj (I.obj.X n))
    exact (I.obj.X n).property
  have hJ (n : ℤ) : (J.obj.X n).IsFlasque :=
    Submission.Obl.hs304_compact_source_bounded.injective_moduleSheaf_isFlasque _
  have hJge : J.obj.IsStrictlyGE a := by
    dsimp [J, Functor.mapCochainComplexPlus]
    infer_instance
  letI : QuasiIso i.hom := hi
  let g : L ⟶ J.obj := L.πTruncGE a ≫ i.hom
  letI : QuasiIso g := by dsimp [g]; infer_instance
  letI := rawCompactDualComplex_map_quasiIso N φ hφ hinj g hL hJ
  let e : DerivedCategory.Q.obj (rawCompactDualComplex J.obj) ≅
      DerivedCategory.Q.obj (rawCompactDualComplex L) :=
    asIso (DerivedCategory.Q.map
      ((contravariantComplexFunctor rawCompactDualFunctor).map g.op))
  have hbound := rawCompactDualComplex_Q_isLE_of_isStrictlyGE J.obj a
  exact DerivedCategory.TStructure.t.isLE_of_iso e (-a)

/-- The actual raw dual of any flabby model with cohomology in [a,b]
has cohomology in [-(b+N+2),-a]. There is no assumption on term bounds. -/
theorem rawCompactDualComplex_Q_bounded_of_cohomBounds
    (N : ℕ) (φ : X → (Fin N → ℝ)) (hφ : Continuous φ) (hinj : Function.Injective φ)
    (L : CochainComplex (RealSheaf X) ℤ) (a b : ℤ) [L.IsGE a] [L.IsLE b]
    (hL : ∀ n : ℤ, (L.X n).IsFlasque) :
    DerivedCategory.TStructure.t.bounded (DerivedCategory.Q.obj (rawCompactDualComplex L)) :=
  ⟨⟨-(b + (N : ℤ) + 2), rawCompactDualComplex_Q_isGE_of_isLE N φ hφ hinj L hL b⟩,
    ⟨-a, rawCompactDualComplex_Q_isLE_of_isGE N φ hφ hinj L a hL⟩⟩

/-- Invariant formulation for the fully faithful flabby homotopy-model
construction: bounded cohomology survives the actual raw dual. -/
theorem rawCompactDualComplex_Q_bounded_of_bounded
    (N : ℕ) (φ : X → (Fin N → ℝ)) (hφ : Continuous φ) (hinj : Function.Injective φ)
    (L : CochainComplex (RealSheaf X) ℤ)
    (hL : ∀ n : ℤ, (L.X n).IsFlasque)
    (hbound : DerivedCategory.TStructure.t.bounded (DerivedCategory.Q.obj L)) :
    DerivedCategory.TStructure.t.bounded (DerivedCategory.Q.obj (rawCompactDualComplex L)) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hbound
  have hge : L.IsGE a := (DerivedCategory.isGE_Q_obj_iff L a).mp ha
  have hle : L.IsLE b := (DerivedCategory.isLE_Q_obj_iff L b).mp hb
  exact rawCompactDualComplex_Q_bounded_of_cohomBounds N φ hφ hinj L a b hL

end
end Submission.Obl.hs304_local_verdier_theory_exists
