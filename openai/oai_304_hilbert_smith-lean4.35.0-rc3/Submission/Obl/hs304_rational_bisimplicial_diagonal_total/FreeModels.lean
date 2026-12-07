/- Adapted from: here:o054, session x0396, commits through 1a2a9f2. -/

import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Submission.Obl.hs304_rational_bisimplicial_diagonal_total.AcyclicModels

/-! # Free modules on representing models -/

open CategoryTheory CategoryTheory.Limits Opposite

namespace Submission.Obl.hs304_rational_bisimplicial_diagonal_total.FreeModels

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (R : Type) [Ring R]

/-- Coproduct and Finsupp implementations of the free module agree. -/
noncomputable def freeIsoSigma (S : Type) :
    (ModuleCat.free R).obj S ≅ ∐ fun _ : S => ModuleCat.of R R where
  hom := ModuleCat.freeDesc (↾fun s =>
    (Sigma.ι (fun _ : S => ModuleCat.of R R) s) (1 : R))
  inv := Sigma.desc (fun s => ModuleCat.ofHom (Finsupp.lsingle s))
  hom_inv_id := by
    apply ModuleCat.free_hom_ext
    intro s
    simp only [ModuleCat.comp_apply, ModuleCat.freeDesc_apply, ModuleCat.id_apply]
    change (Sigma.ι (fun _ : S => ModuleCat.of R R) s ≫
      Sigma.desc (fun s => ModuleCat.ofHom (Finsupp.lsingle s))) 1 = _
    rw [Sigma.ι_comp_desc]
    rfl
  inv_hom_id := by
    apply Sigma.hom_ext
    intro s
    rw [Sigma.ι_comp_desc_assoc]
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change (ModuleCat.freeDesc (↾fun s =>
      (Sigma.ι (fun _ : S => ModuleCat.of R R) s) (1 : R))) (ModuleCat.freeMk s) = _
    rw [ModuleCat.freeDesc_apply, Category.comp_id]
    rfl

theorem freeIsoSigma_hom_freeMk (S : Type) (s : S) :
    (freeIsoSigma R S).hom (ModuleCat.freeMk s) =
      (Sigma.ι (fun _ : S => ModuleCat.of R R) s) 1 := by
  apply ModuleCat.freeDesc_apply

/-- The identification of the two free module constructions is natural in the
set of generators. -/
noncomputable def freeSigmaIso : ModuleCat.free R ≅ sigmaConst.obj (ModuleCat.of R R) :=
  NatIso.ofComponents (freeIsoSigma R) (by
    intro S T f
    apply ModuleCat.free_hom_ext
    intro s
    simp only [ModuleCat.comp_apply, ModuleCat.free_map_apply]
    dsimp only [freeIsoSigma]
    erw [ModuleCat.freeDesc_apply, ModuleCat.freeDesc_apply]
    change (Sigma.ι (fun _ : T => ModuleCat.of R R) (f s)) 1 =
      (Sigma.ι (fun _ : S => ModuleCat.of R R) s ≫
        Sigma.map' f (fun _ => 𝟙 (ModuleCat.of R R))) 1
    rw [Sigma.ι_comp_map', Category.id_comp])

variable {D : Type*} [Category.{0} D]

/-- The free covariant representable, expressed on a double opposite so that
it fits the presheaf convention of the acyclic-models comparison. -/
noncomputable def freeCorepresentable (M : D) : Dᵒᵖᵒᵖ ⥤ ModuleCat R :=
  (opOpEquivalence D).functor ⋙ coyoneda.obj (op M) ⋙ ModuleCat.free R

/-- Opposite morphisms identify a covariant representable with the corresponding
presheaf on the opposite category. -/
def corepresentableOppIso (M : D) :
    (opOpEquivalence D).functor ⋙ coyoneda.obj (op M) ≅ yoneda.obj (op M) :=
  NatIso.ofComponents (fun _ => Equiv.toIso Quiver.Hom.opEquiv) (by
    intro X Y f
    ext g
    rfl)

/-- Free covariant representables are free presheaves on the corresponding
opposite model. -/
noncomputable def freeCorepresentableIso (M : D) :
    freeCorepresentable R M ≅ Presheaf.freeYoneda (op M) (ModuleCat.of R R) :=
  Functor.isoWhiskerRight (corepresentableOppIso M) (ModuleCat.free R) ≪≫
    Functor.isoWhiskerLeft (yoneda.obj (op M)) (freeSigmaIso R)

variable {E : Type} [SmallCategory E]

/-- Free modules on evaluation of a set-valued functor have a single representing
model, by the covariant Yoneda lemma. -/
noncomputable def freeEvaluationBasis (e : E) :
    AcyclicModels.ModelBasis
      ((opOpEquivalence (E ⥤ Type)).functor ⋙
        (evaluation E (Type)).obj e ⋙ ModuleCat.free R) :=
  AcyclicModels.ModelBasis.single (op (coyoneda.obj (op e))) (ModuleCat.of R R)
    (Functor.isoWhiskerLeft (opOpEquivalence (E ⥤ Type)).functor
      (Functor.isoWhiskerRight (curriedCoyonedaLemma.app e).symm (ModuleCat.free R)) ≪≫
        freeCorepresentableIso R (coyoneda.obj (op e)))

end Submission.Obl.hs304_rational_bisimplicial_diagonal_total.FreeModels
