import Submission.Obl.hs304_compact_cylinder_neutral.GermLemma
import Submission.Obl.hs304_open_core_image_duality.AmbientSupport.PullbackStalks
import Submission.Lib.HS304SheafCharacters.CompactSectionExtension

/-! Compact section extension is preserved by restriction to a subspace.
The proof lifts a section near the compact image through the actual inverse-image
unit before using compact section extension on the ambient space. -/

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set
open Submission.Lib.HS304SheafCharacters GermLemma

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] {X Y : TopCat.{0}} [T2Space Y]

/-- Inverse image along an inducing map preserves extension of sections near
compact subsets. In particular, compact-extending sheaves restrict to such
sheaves on every closed fibre. -/
theorem hasCompactSectionExtension_pullback_of_isInducing
    (i : X ⟶ Y) (hi : Topology.IsInducing i)
    (F : TopCat.Sheaf (ModuleCat.{0} K) Y) (hF : HasCompactSectionExtension F) :
    HasCompactSectionExtension ((TopCat.Sheaf.pullback (ModuleCat.{0} K) i).obj F) := by
  let P := (TopCat.Sheaf.pullback (ModuleCat.{0} K) i).obj F
  let N := (TopCat.Sheaf.pushforward (ModuleCat.{0} K) i).obj P
  let η : F ⟶ N := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} K) i).unit.app F
  intro U s C hC hCU
  obtain ⟨O, hO, hOU⟩ := hi.isOpen_iff.mp U.isOpen
  let V : Opens Y := ⟨O, hO⟩
  have hVU : (Opens.map i).obj V = U := SetLike.coe_injective hOU
  let s' : N.presheaf.obj (op V) := P.presheaf.map (eqToHom hVU).op s
  have hCV : i '' C ⊆ V := by
    rintro _ ⟨c, hc, rfl⟩
    change c ∈ (Opens.map i).obj V
    rw [hVU]
    exact hCU hc
  have hbij : ∀ y ∈ i '' C, Function.Bijective ((sheafStalk (K := K) y).map η) := by
    rintro _ ⟨c, _, rfl⟩
    have h := Submission.Obl.hs304_open_core_image_duality.AmbientSupport.sheafPullback_unit_stalk_isIso_of_isInducing
      (K := K) i hi F c
    exact (ConcreteCategory.isIso_iff_bijective _).mp h
  have hCi : IsCompact (i '' C) := hC.image i.hom.continuous
  obtain ⟨W, hWV, hCW, a, ha⟩ := exists_lift_near_compact η (i '' C) hCi hbij V hCV s'
  obtain ⟨g, Z, hZW, hCZ, hg⟩ := hF W a (i '' C) hCi hCW
  let T := (Opens.map i).obj Z
  have hTU : T ≤ U := by
    rw [← hVU]
    exact leOfHom ((Opens.map i).map (homOfLE (hZW.trans hWV)))
  have hCT : C ⊆ T := fun c hc => hCZ ⟨c, hc, rfl⟩
  refine ⟨η.hom.app (op ⊤) g, T, hTU, hCT, ?_⟩
  have heq : N.presheaf.map (homOfLE (show Z ≤ ⊤ from le_top)).op
      (η.hom.app (op ⊤) g) =
      N.presheaf.map (homOfLE (hZW.trans hWV)).op s' := by
    rw [← map_res η, hg, map_res η, ha, res_trans]
  change P.presheaf.map _ (η.hom.app (op ⊤) g) =
    P.presheaf.map _ (P.presheaf.map _ s) at heq
  rw [← Functor.map_comp_apply] at heq
  exact heq

end
end Submission.Obl.hs304_compact_cylinder_neutral
