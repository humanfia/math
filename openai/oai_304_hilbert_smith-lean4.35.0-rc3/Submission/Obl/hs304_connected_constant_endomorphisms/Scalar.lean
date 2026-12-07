import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304SheafCharacters.ConstantSheafComparison

namespace Submission.Obl.hs304_connected_constant_endomorphisms
open CategoryTheory Opposite TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters
noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- A map from the constant real presheaf is fixed by its global value on one. -/
lemma constant_presheaf_morphism (X : TopCat.{0}) [ConnectedSpace X]
    (η : (Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of ℝ ℝ) ⟶
      locallyConstantModulePresheaf ℝ X) :
    ∃ c : ℝ, η = c • constantToLocallyConstant ℝ X := by
  have : ConnectedSpace (⊤ : Opens X) :=
    isConnected_iff_connectedSpace.mp (show IsConnected (Set.univ : Set X) from isConnected_univ)
  obtain ⟨c, hc⟩ := (show LocallyConstant (⊤ : Opens X) ℝ from
    (η.app (op ⊤)).hom (1 : ℝ)).exists_eq_const
  refine ⟨c, ?_⟩
  ext U
  apply LocallyConstant.ext
  intro x
  have hn := η.naturality_apply (homOfLE (show U.unop ≤ ⊤ from le_top)).op (1 : ℝ)
  have hv := congrArg (fun s : LocallyConstant U.unop ℝ => s x) hn
  change (show LocallyConstant U.unop ℝ from (η.app U).hom (1 : ℝ)) x =
    (show LocallyConstant (⊤ : Opens X) ℝ from (η.app (op ⊤)).hom (1 : ℝ)) ⟨x.1, trivial⟩ at hv
  rw [hc] at hv
  change (show LocallyConstant U.unop ℝ from (η.app U).hom (1 : ℝ)) x = c * 1
  simpa using hv

local instance (X : TopCat.{0}) : Linear ℝ (RealSheaf X) := realSheafLinear X

/-- Connectedness makes every endomorphism of the real constant sheaf a scalar. -/
lemma realConstant_endomorphisms (X : TopCat.{0}) [ConnectedSpace X]
    (f : realConstant X ⟶ realConstant X) :
    ∃ c : ℝ, f = c • 𝟙 (realConstant X) := by
  let e := constantSheafLocallyConstantIso ℝ X
  obtain ⟨c, hc⟩ := constant_presheaf_morphism X
    (realConstantUnit X ≫ f.hom ≫ e.hom.hom)
  refine ⟨c, ?_⟩
  apply (cancel_mono e.hom).mp
  rw [Linear.smul_comp, Category.id_comp]
  apply Sheaf.hom_ext
  apply sheafify_hom_ext (Opens.grothendieckTopology X) _ _
    (locallyConstantModuleSheaf ℝ X).property
  change realConstantUnit X ≫ f.hom ≫ e.hom.hom = realConstantUnit X ≫ (c • e.hom.hom)
  rw [Linear.comp_smul]
  have he : realConstantUnit X ≫ e.hom.hom = constantToLocallyConstant ℝ X :=
    toSheafify_sheafifyLift _ _ _
  rw [he]
  exact hc

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance (X : TopCat.{0}) : Linear ℝ (Ambient X) := ambientLinear X

/-- Full faithfulness of the single functor transports the scalar calculation. -/
lemma realConstantComplex_endomorphisms (X : TopCat.{0}) [ConnectedSpace X]
    (f : realConstantComplex X ⟶ realConstantComplex X) :
    ∃ c : ℝ, f = c • 𝟙 (realConstantComplex X) := by
  let F := DerivedCategory.singleFunctor (RealSheaf X) 0
  obtain ⟨g, hg⟩ := F.map_surjective f.hom
  obtain ⟨c, hc⟩ := realConstant_endomorphisms X g
  refine ⟨c, ?_⟩
  apply ObjectProperty.hom_ext
  change f.hom = c • 𝟙 (F.obj (realConstant X))
  rw [← hg, hc, F.map_smul, F.map_id]

end
end Submission.Obl.hs304_connected_constant_endomorphisms
