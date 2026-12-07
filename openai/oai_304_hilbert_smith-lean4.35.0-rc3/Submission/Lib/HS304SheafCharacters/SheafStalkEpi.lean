-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.SheafCharacters
import Mathlib.Topology.Sheaves.LocallySurjective

/-!
# Detecting epimorphisms of module sheaves on stalks

The stalk functors preserve epimorphisms, and are jointly faithful on
sheaf morphisms. Thus stalkwise surjectivity is the epimorphism criterion
needed for exact direct-image arguments.
-/

namespace Submission.Lib.HS304SheafCharacters

open scoped Submission.Lib.HS304SheafCharacters

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] {X : TopCat.{0}}

/-- Equality of morphisms of module sheaves can be checked on every stalk. -/
theorem moduleSheaf_hom_ext_stalks {F G : TopCat.Sheaf (ModuleCat.{0} K) X}
    (f g : F ⟶ G) (h : ∀ x : X, (sheafStalk x).map f = (sheafStalk x).map g) : f = g := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  ext s
  apply TopCat.Presheaf.section_ext G U.unop
  intro x hx
  rw [← TopCat.Presheaf.stalkFunctor_map_germ_apply U.unop x hx f.hom s,
    ← TopCat.Presheaf.stalkFunctor_map_germ_apply U.unop x hx g.hom s]
  exact congrArg (fun k => k (F.presheaf.germ U.unop x hx s)) (h x)

/-- Stalkwise epimorphisms are epimorphisms of sheaves. -/
theorem moduleSheaf_epi_of_stalk_epi {F G : TopCat.Sheaf (ModuleCat.{0} K) X}
    (f : F ⟶ G) (h : ∀ x : X, Epi ((sheafStalk x).map f)) : Epi f where
  left_cancellation g g' hgg' := by
    apply moduleSheaf_hom_ext_stalks g g'
    intro x
    have := h x
    apply (cancel_epi ((sheafStalk x).map f)).mp
    simpa only [Functor.map_comp] using congrArg ((sheafStalk x).map) hgg'

/-- The epimorphism criterion for module sheaves. -/
theorem moduleSheaf_epi_iff_stalk_epi {F G : TopCat.Sheaf (ModuleCat.{0} K) X}
    (f : F ⟶ G) : Epi f ↔ ∀ x : X, Epi ((sheafStalk x).map f) := by
  constructor
  · intro h x
    have := h
    infer_instance
  · exact moduleSheaf_epi_of_stalk_epi f

/-- In the concrete category of modules, stalk epimorphisms are exactly surjections. -/
theorem moduleSheaf_epi_iff_surjective_stalks {F G : TopCat.Sheaf (ModuleCat.{0} K) X}
    (f : F ⟶ G) : Epi f ↔ ∀ x : X, Function.Surjective ((sheafStalk x).map f) := by
  rw [moduleSheaf_epi_iff_stalk_epi]
  apply forall_congr'
  intro x
  exact ModuleCat.epi_iff_surjective _

end Submission.Lib.HS304SheafCharacters
