-- Adapted from: here:o004
import Submission.Lib.HS304ProperSheaves.DerivedBaseChangeTranspose
import Submission.Lib.HS304ProperSheaves.DerivedEmbeddingCounit

/-! Detecting invertibility of the canonical mate along inducing maps. -/

namespace Submission.Lib.HS304ProperSheaves

noncomputable section

open CategoryTheory CategoryTheory.Limits Topology
open Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable (R : Type) [Ring R] {X Y X' Y' : TopCat.{0}}
    [HasDerivedCategory (CoeffSheaf R X)] [HasDerivedCategory (CoeffSheaf R Y)]
    [HasDerivedCategory (CoeffSheaf R X')] [HasDerivedCategory (CoeffSheaf R Y')]
    (f : X ⟶ Y) (f' : X' ⟶ Y') (u : X' ⟶ X) (v : Y' ⟶ Y)
    (h : f' ≫ v = u ≫ f)

/-- Along inducing vertical maps, any natural comparison isomorphism
forces the specific canonical mate to be invertible. -/
theorem derivedBaseChange_app_isIso_of_natIso
    (hu : IsInducing u) (hv : IsInducing v)
    (e : derivedPushforward (R := R) f ⋙ derivedPullback (R := R) v ≅
      derivedPullback (R := R) u ⋙ derivedPushforward (R := R) f')
    (A : DerivedSheaves (R := R) X) :
    IsIso ((derivedBaseChange R f f' u v h).app A) := by
  let adj := derivedPullbackPushforwardAdjunction (R := R) u
  have : IsIso adj.counit := Embeddings.derivedInducingCounit_isIso R u hu
  have hc : IsIso ((derivedPullback (R := R) u).map (adj.unit.app A) ≫
      adj.counit.app ((derivedPullback (R := R) u).obj A)) := by
    rw [adj.left_triangle_components A]
    exact (Iso.refl ((derivedPullback (R := R) u).obj A)).isIso_hom
  have : IsIso ((derivedPullback (R := R) u).map (adj.unit.app A)) :=
    IsIso.of_isIso_comp_right _ (adj.counit.app ((derivedPullback (R := R) u).obj A))
  have ht : IsIso ((derivedPullback (R := R) u ⋙
      derivedPushforward (R := R) f').map (adj.unit.app A)) := by
    change IsIso ((derivedPushforward (R := R) f').map
      ((derivedPullback (R := R) u).map (adj.unit.app A)))
    infer_instance
  have hs := (NatIso.isIso_map_iff e (adj.unit.app A)).mpr ht
  change IsIso ((derivedPullback (R := R) v).map
    ((derivedPushforward (R := R) f).map (adj.unit.app A))) at hs
  have : IsIso (derivedPullbackPushforwardAdjunction (R := R) v).counit :=
    Embeddings.derivedInducingCounit_isIso R v hv
  rw [derivedBaseChange_app_unit_form R f f' u v h A, Functor.map_comp]
  infer_instance

/-- The resulting canonical base-change map is an isomorphism of functors. -/
theorem derivedBaseChange_isIso_of_natIso
    (hu : IsInducing u) (hv : IsInducing v)
    (e : derivedPushforward (R := R) f ⋙ derivedPullback (R := R) v ≅
      derivedPullback (R := R) u ⋙ derivedPushforward (R := R) f') :
    IsIso (derivedBaseChange R f f' u v h) := by
  have (A : DerivedSheaves (R := R) X) :=
    derivedBaseChange_app_isIso_of_natIso R f f' u v h hu hv e A
  exact NatIso.isIso_of_isIso_app _

end

end Submission.Lib.HS304ProperSheaves
