-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.CompactExtensionQuotients
import Submission.Lib.HS304CoefficientSheaf.CompactCoefficientExtension

/-!
# Proper direct image of sequences with an extending kernel

For a closed map with compact fibers, compact-neighborhood lifting gives
local lifts after direct image. The accepted coefficient-sheaf library
supplies the closed-map neighborhood lemma.
-/

namespace Submission.Lib.HS304SheafCharacters

open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] {X Y : TopCat.{0}} [T2Space X]

/-- A compact-extending kernel suffices to lift quotient sections locally
after direct image along a closed map with compact fibers. -/
theorem closed_compact_pushforward_locallySurjective
    (q : X ⟶ Y) (hq : IsClosedMap q)
    (hK : ∀ y : Y, IsCompact (q ⁻¹' {y}))
    (S : ShortComplex (TopCat.Sheaf (ModuleCat.{0} K) X)) (hS : S.ShortExact)
    (hker : HasCompactSectionExtension S.X₁) :
    TopCat.Presheaf.IsLocallySurjective
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) q).map S.g).hom := by
  apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
  intro U t y hyU
  let UX : Opens X := (Opens.map q).obj U
  have hKU : q ⁻¹' {y} ⊆ UX := by
    intro x hx
    change q x ∈ U
    rw [hx]
    exact hyU
  obtain ⟨O, hOU, hKO, s, hs⟩ :=
    sheaf_lift_near_compact_of_kernel_extension S hS hker UX t _ (hK y) hKU
  obtain ⟨V, hV, hyV, hVO⟩ :=
    Submission.Lib.HS304CoefficientSheaf.closedMap_exists_open_preimage_subset
      q.hom hq y O O.isOpen hKO
  let V' : Opens Y := ⟨V ∩ (U : Set Y), hV.inter U.isOpen⟩
  have hVU : V' ≤ U := fun z hz => hz.2
  let VX : Opens X := (Opens.map q).obj V'
  have hXO : VX ≤ O := fun x hx => hVO hx.1
  refine ⟨V', hVU, ⟨S.X₂.obj.map (homOfLE hXO).op s, ?_⟩, hyV, hyU⟩
  change S.g.hom.app (op VX) (S.X₂.obj.map (homOfLE hXO).op s) =
    S.X₃.obj.map ((Opens.map q).map (homOfLE hVU)).op t
  rw [← ConcreteCategory.comp_apply, S.g.hom.naturality, ConcreteCategory.comp_apply, hs]
  rw [← ConcreteCategory.comp_apply, ← S.X₃.obj.map_comp]
  rfl

/-- Direct image preserves short exact sequences whose kernel extends
sections near compact sets. -/
theorem closed_compact_pushforward_shortExact
    (q : X ⟶ Y) (hq : IsClosedMap q)
    (hK : ∀ y : Y, IsCompact (q ⁻¹' {y}))
    (S : ShortComplex (TopCat.Sheaf (ModuleCat.{0} K) X)) (hS : S.ShortExact)
    (hker : HasCompactSectionExtension S.X₁) :
    (S.map (TopCat.Sheaf.pushforward (ModuleCat.{0} K) q)).ShortExact := by
  let P := TopCat.Sheaf.pushforward (ModuleCat.{0} K) q
  have : P.Additive := ⟨rfl⟩
  have : Epi (P.map S.g) :=
    (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp
      (closed_compact_pushforward_locallySurjective q hq hK S hS hker)
  have hleft := (((Functor.preservesFiniteLimits_tfae P).out 2 4 rfl rfl).mpr
    (inferInstance : PreservesFiniteLimits P)) S ⟨hS.exact, hS.mono_f⟩
  exact
    { exact := hleft.1
      mono_f := hleft.2
      epi_g := by change Epi (P.map S.g); infer_instance }

end

end Submission.Lib.HS304SheafCharacters
