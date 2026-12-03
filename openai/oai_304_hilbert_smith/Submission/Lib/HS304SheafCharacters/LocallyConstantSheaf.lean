-- Adapted from: here:o004
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.Sheaves.Forget
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.LocalPredicate

/-!
# The module-valued sheaf of locally constant coefficient functions

This concrete model provides the constant coefficient sheaf used in the
ordinary character decomposition. Coefficients are algebraic; no topology
on the coefficient ring is used.
-/

namespace Submission.Lib.HS304SheafCharacters

open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

open CategoryTheory TopologicalSpace Opposite Filter Topology

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (K : Type) [Ring K] (X : TopCat.{0})

/-- Being locally constant is a local predicate, with arbitrary coefficient type. -/
def locallyConstantLocalPredicate : TopCat.LocalPredicate (fun _ : X => K) where
  pred f := IsLocallyConstant f
  res i _ hf := hf.comp_continuous (Opens.isOpenEmbedding_of_le i.le).continuous
  locality {U} f h := by
    apply (IsLocallyConstant.iff_eventually_eq f).mpr
    intro x
    obtain ⟨V, hxV, i, hi⟩ := h x
    have hloc := hi.eventually_eq ⟨x, hxV⟩
    have hmap := (Opens.isOpenEmbedding_of_le i.le).map_nhds_eq ⟨x, hxV⟩
    change map (fun y : V => (i y : U)) (𝓝 (⟨x, hxV⟩ : V)) = 𝓝 x at hmap
    rw [← hmap]
    exact hloc

/-- Locally constant coefficient functions and their restriction maps. -/
def locallyConstantModulePresheaf : TopCat.Presheaf (ModuleCat K) X where
  obj U := ModuleCat.of K (LocallyConstant U.unop K)
  map i := ModuleCat.ofHom (LocallyConstant.comapₗ K
    ⟨i.unop, (Opens.isOpenEmbedding_of_le i.unop.le).continuous⟩)
  map_id U := by ext f x; rfl
  map_comp i j := by ext f x; rfl

/-- The underlying set-valued presheaf is the subsheaf defined by local constancy. -/
def locallyConstantModulePresheafForgetIso :
    locallyConstantModulePresheaf K X ⋙ forget (ModuleCat K) ≅
      TopCat.subpresheafToTypes (locallyConstantLocalPredicate K X).toPrelocalPredicate :=
  NatIso.ofComponents (fun U =>
    { hom := ↾fun f => ⟨(show LocallyConstant U.unop K from f).toFun,
        (show LocallyConstant U.unop K from f).isLocallyConstant⟩
      inv := ↾fun f => ⟨f.1, f.2⟩
      hom_inv_id := by ext f; rfl
      inv_hom_id := by ext f; rfl })
    (by intro U V i; ext f; rfl)

/-- The locally constant coefficient presheaf satisfies the sheaf condition. -/
theorem locallyConstantModulePresheaf_isSheaf :
    (locallyConstantModulePresheaf K X).IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp
    (forget (ModuleCat K)) (locallyConstantModulePresheaf K X)).mpr
  exact TopCat.Presheaf.isSheaf_of_iso
    (locallyConstantModulePresheafForgetIso K X).symm
    (TopCat.subpresheafToTypes.isSheaf (locallyConstantLocalPredicate K X))

/-- A concrete module-valued model of the constant coefficient sheaf. -/
def locallyConstantModuleSheaf : TopCat.Sheaf (ModuleCat K) X :=
  ⟨locallyConstantModulePresheaf K X, locallyConstantModulePresheaf_isSheaf K X⟩

end

end Submission.Lib.HS304SheafCharacters
