import Mathlib
import ChallengeDeps
/-!
# Discrete integral chains in the derived category of light condensed groups

Extension by zero along an embedding of complex shapes preserves short exact
sequences. Discretization and the degree change n ↦ -n preserve short exact
sequences and quasi-isomorphisms, giving natural distinguished triangles.
-/

open CategoryTheory Limits LightCondensed Pretriangulated
noncomputable section
namespace Submission.Lib.DiscreteChainTransport
local instance discrete_preservesFiniteLimits :
    PreservesFiniteLimits (discrete (ModuleCat ℤ)) := by
  change PreservesFiniteLimits
    (Functor.const LightProfiniteᵒᵖ ⋙ presheafToSheaf (coherentTopology LightProfinite) (ModuleCat ℤ))
  infer_instance
local instance discrete_preservesColimits : PreservesColimits (discrete (ModuleCat ℤ)) :=
  (discreteUnderlyingAdj _).leftAdjoint_preservesColimits
local instance discrete_additive : (discrete (ModuleCat ℤ)).Additive := by
  have : PreservesBinaryBiproducts (discrete (ModuleCat ℤ)) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  exact Functor.additive_of_preservesBinaryBiproducts _
abbrev discreteCochainFunctor : ChainComplex (ModuleCat ℤ) ℕ ⥤ CochainComplex LightCondAb ℤ :=
  (discrete (ModuleCat ℤ)).mapHomologicalComplex (.down ℕ) ⋙
    ComplexShape.embeddingDownNat.extendFunctor LightCondAb

/-- Extension by zero along an embedding of complex shapes preserves short exact sequences. -/
lemma shortExact_extend {C : Type*} [Category* C] [Abelian C]
    {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    (e : c.Embedding c') (S : ShortComplex (HomologicalComplex C c)) (hS : S.ShortExact) :
    (S.map (e.extendFunctor C)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro j'
  by_cases hj' : ∃ j, e.f j = j'
  · obtain ⟨j, hj'⟩ := hj'
    exact ShortComplex.shortExact_of_iso
      (S.mapNatIso (e.extendFunctorCompEvalIso C hj')).symm
      ((HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS j)
  · have hj' : ∀ j, e.f j ≠ j' := by simpa using hj'
    have h₁ := HomologicalComplex.isZero_extend_X S.X₁ e j' hj'
    have h₂ := HomologicalComplex.isZero_extend_X S.X₂ e j' hj'
    have h₃ := HomologicalComplex.isZero_extend_X S.X₃ e j' hj'
    let T := (S.map (e.extendFunctor C)).map (HomologicalComplex.eval C c' j')
    have : IsIso T.f := h₁.isIso h₂ _
    have : IsIso T.g := h₂.isIso h₃ _
    exact ⟨T.exact_of_isZero_X₂ h₂⟩

lemma discreteCochain_shortExact (S : ShortComplex (ChainComplex (ModuleCat ℤ) ℕ))
    (hS : S.ShortExact) : (S.map discreteCochainFunctor).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  exact shortExact_extend ComplexShape.embeddingDownNat _
    (hS.map ((discrete (ModuleCat ℤ)).mapHomologicalComplex (.down ℕ)))


/-- Discrete chains with homological degree n in cohomological degree -n, then localized. -/
abbrev discreteChainDerivedFunctor : ChainComplex (ModuleCat ℤ) ℕ ⥤ Solid.DLightCondAb :=
  discreteCochainFunctor ⋙ DerivedCategory.Q

lemma discreteCochain_map_quasiIso {K L : ChainComplex (ModuleCat ℤ) ℕ}
    (f : K ⟶ L) [QuasiIso f] : QuasiIso (discreteCochainFunctor.map f) := by
  change QuasiIso (HomologicalComplex.extendMap
    (((discrete (ModuleCat ℤ)).mapHomologicalComplex (.down ℕ)).map f)
    ComplexShape.embeddingDownNat)
  infer_instance

lemma discreteChainDerived_map_isIso {K L : ChainComplex (ModuleCat ℤ) ℕ}
    (f : K ⟶ L) [QuasiIso f] : IsIso (discreteChainDerivedFunctor.map f) := by
  have := discreteCochain_map_quasiIso f
  change IsIso (DerivedCategory.Q.map (discreteCochainFunctor.map f))
  infer_instance

/-- The derived distinguished triangle carried by a short exact sequence of integral chains. -/
def discreteChainTriangle (S : ShortComplex (ChainComplex (ModuleCat ℤ) ℕ)) (hS : S.ShortExact) :
    Triangle Solid.DLightCondAb :=
  DerivedCategory.triangleOfSES (discreteCochain_shortExact S hS)

lemma discreteChainTriangle_distinguished (S : ShortComplex (ChainComplex (ModuleCat ℤ) ℕ))
    (hS : S.ShortExact) : discreteChainTriangle S hS ∈ distTriang Solid.DLightCondAb :=
  DerivedCategory.triangleOfSES_distinguished _

/-- The connecting maps are compatible with morphisms of short exact sequences. -/
def discreteChainTriangleMap {S T : ShortComplex (ChainComplex (ModuleCat ℤ) ℕ)}
    (hS : S.ShortExact) (hT : T.ShortExact) (f : S ⟶ T) :
    discreteChainTriangle S hS ⟶ discreteChainTriangle T hT :=
  DerivedCategory.triangleOfSES.map _ _ ((Functor.mapShortComplex discreteCochainFunctor).map f)

end Submission.Lib.DiscreteChainTransport
