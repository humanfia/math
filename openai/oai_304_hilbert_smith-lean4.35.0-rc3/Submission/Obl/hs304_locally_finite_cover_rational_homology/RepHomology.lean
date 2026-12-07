import Mathlib

namespace Submission.Obl.hs304_locally_finite_cover_rational_homology

open CategoryTheory
noncomputable section
universe u v
variable {G : Type u} [Group G]

/-- Every group element acts naturally on the underlying modules of representations. -/
def forgetAction (g : G) :
    forget₂ (Rep.{v} ℚ G) (ModuleCat ℚ) ⟶ forget₂ (Rep.{v} ℚ G) (ModuleCat ℚ) where
  app V := ModuleCat.ofHom (V.ρ g)
  naturality V W f := ModuleCat.hom_ext (f.hom.isIntertwining' g).symm

/-- If the action on the underlying short complex induces identity homology maps,
the homology representation is trivial. -/
lemma homology_trivial (S : ShortComplex (Rep.{v} ℚ G))
    (h : ∀ g : G, ShortComplex.homologyMap (S.mapNatTrans (forgetAction g)) = 𝟙 _) :
    S.homology.IsTrivial := by
  constructor
  intro g
  have he := (forgetAction.{u, v} g).app_homology S
  rw [h g] at he
  have he' : ModuleCat.ofHom (S.homology.ρ g) = 𝟙 _ := by
    simpa [forgetAction] using he
  exact congrArg ModuleCat.Hom.hom he'

lemma coinvariantsMk_isIso_of_trivial (V : Rep.{v} ℚ G) [V.IsTrivial] :
    IsIso ((Rep.coinvariantsMk ℚ G).app V) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨?_, Representation.Coinvariants.mk_surjective V.ρ⟩
  let f : Representation.Coinvariants V.ρ →ₗ[ℚ] V :=
    Representation.Coinvariants.lift V.ρ LinearMap.id (fun g => by
      simpa only [LinearMap.id_comp] using Representation.isTrivial_def V.ρ g)
  intro x y hxy
  exact congrArg f hxy

/-- The canonical quotient chain map induces a homology isomorphism whenever
coinvariants are exact and the action on this homology is trivial. -/
lemma coinvariants_homology_isIso (S : ShortComplex (Rep.{v} ℚ G))
    [(Rep.coinvariantsFunctor.{v} ℚ G).PreservesHomology]
    (h : ∀ g : G, ShortComplex.homologyMap (S.mapNatTrans (forgetAction g)) = 𝟙 _) :
    IsIso (ShortComplex.homologyMap (S.mapNatTrans (Rep.coinvariantsMk ℚ G))) := by
  letI := homology_trivial S h
  haveI := coinvariantsMk_isIso_of_trivial S.homology
  rw [ShortComplex.homologyMap_mapNatTrans]
  infer_instance

end
end Submission.Obl.hs304_locally_finite_cover_rational_homology
