-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.DerivedLocalizationCoproducts

/-!
# Uniform injective models in the bounded below derived category

A common cohomological lower bound permits choosing injective complexes
with that same bound, and consequently supplies the family's coproduct.
-/

namespace Submission.Lib.HS304SheafCharacters

noncomputable section

open CategoryTheory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] [EnoughInjectives C]
    {ι : Type}

/-- A family of injective complexes modeling derived objects with a
uniform lower bound. -/
structure UniformDerivedInjectiveModel (A : ι → DerivedCategory.Plus C) (b : ℤ) where
  complex : ι → CochainComplex.Plus (InjectiveObject C)
  bound : ∀ i, (complex i).obj.IsStrictlyGE b
  iso : ∀ i, DerivedCategory.Plus.Q.obj
    ((InjectiveObject.ι C).mapCochainComplexPlus.obj (complex i)) ≅ A i

/-- Choose injective models without weakening the common lower bound. -/
def uniformDerivedInjectiveModel (A : ι → DerivedCategory.Plus C) (b : ℤ)
    (hA : ∀ i, (A i).IsGE b) : UniformDerivedInjectiveModel A b := by
  have hex (i : ι) := by
    have : (A i).IsGE b := hA i
    exact DerivedCategory.Plus.exists_injective_nonempty_iso (A i) b
  choose L hL e using hex
  exact ⟨L, hL, fun i => (e i).some⟩

namespace UniformDerivedInjectiveModel

variable {A : ι → DerivedCategory.Plus C} {b : ℤ} (M : UniformDerivedInjectiveModel A b)

/-- The underlying family of bounded below complexes. -/
def family : ι → CochainComplex.Plus C := fun i =>
  (InjectiveObject.ι C).mapCochainComplexPlus.obj (M.complex i)

omit [EnoughInjectives C] in
/-- The underlying complexes retain the common bound. -/
theorem family_bound (i : ι) : (M.family i).obj.IsStrictlyGE b := by
  have : (M.complex i).obj.IsStrictlyGE b := M.bound i
  change CochainComplex.IsStrictlyGE
    (((InjectiveObject.ι C).mapHomologicalComplex (.up ℤ)).obj (M.complex i).obj) b
  infer_instance

omit [EnoughInjectives C] in
/-- Each term of every model is injective. -/
theorem family_injective (i : ι) (n : ℤ) : Injective ((M.family i).obj.X n) :=
  inferInstanceAs (Injective ((InjectiveObject.ι C).obj ((M.complex i).obj.X n)))

end UniformDerivedInjectiveModel

/-- Any uniformly cohomologically bounded below family has a coproduct
in the bounded below derived category. -/
theorem derivedPlus_hasCoproduct_of_uniformGE [HasCoproducts.{0} C]
    (A : ι → DerivedCategory.Plus C) (b : ℤ) (hA : ∀ i, (A i).IsGE b) :
    HasCoproduct A := by
  let M := uniformDerivedInjectiveModel A b hA
  have : HasCoproduct M.family := boundedPlus_hasCoproduct M.family b M.family_bound
  have : PreservesColimit (Discrete.functor M.family) DerivedCategory.Plus.Q :=
    derivedPlus_Q_preservesCoproduct M.family b M.family_bound
  have : HasCoproduct (fun i => DerivedCategory.Plus.Q.obj (M.family i)) :=
    hasCoproduct_of_preservesCoproduct DerivedCategory.Plus.Q M.family
  let e : Discrete.functor A ≅
      Discrete.functor (fun i => DerivedCategory.Plus.Q.obj (M.family i)) :=
    Discrete.natIso (fun i => (M.iso i.as).symm)
  exact hasColimit_of_iso e

end

end Submission.Lib.HS304SheafCharacters
