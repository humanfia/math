-- Adapted from: here:o174
-- From session x0631, 6a6818f, MiddleTransport.lean on the o174 branch.
import Submission.Lib.HS304MiddleDuality.Basic

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Lib.HS304MiddleDuality

open CategoryTheory
open Submission.Lib.HS304SheafWitt

noncomputable section

universe u₁ u₂ v₁ v₂

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasShift C ℤ]
  {D : Duality C} {H G : C ⥤ ModuleCat.{0} ℝ} {P : ObjectProperty C}

namespace MiddleDualityData

variable (M : MiddleDualityData D H P)

/-- Change only the realization of the same cohomological functor by a
natural isomorphism, preserving the actual evaluation compatibility. -/
def transportFunctor (e : G ≅ H) : MiddleDualityData D G P where
  finite A hA := by
    let := M.finite A hA
    exact Module.Finite.of_injective (e.app A).hom.hom (e.app A).toLinearEquiv.injective
  dual_stable := M.dual_stable
  compare A hA := (e.app (D.obj A)).toLinearEquiv.trans
    ((M.compare A hA).trans (e.app A).toLinearEquiv.dualMap)
  natural A B hA hB f w x := by
    have hn := congrArg (fun k => k w) (e.hom.naturality (D.map f))
    have hm := congrArg (fun k => k x) (e.hom.naturality f)
    simp only [ModuleCat.comp_apply] at hn hm
    change M.compare A hA ((e.hom.app (D.obj A)) ((G.map (D.map f)) w))
      ((e.hom.app A) x) =
      M.compare B hB ((e.hom.app (D.obj B)) w) ((e.hom.app B) ((G.map f) x))
    rw [hn, hm, M.natural A B hA hB f]
  coherent A hA x w := by
    have hn := congrArg (fun k => k x) (e.hom.naturality (D.eta A).hom)
    simp only [ModuleCat.comp_apply] at hn
    change M.compare (D.obj A) (M.dual_stable A hA)
        ((e.hom.app (D.obj (D.obj A))) ((G.map (D.eta A).hom) x))
        ((e.hom.app (D.obj A)) w) =
      M.compare A hA ((e.hom.app (D.obj A)) w) ((e.hom.app A) x)
    rw [hn, M.coherent A hA]

variable {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasShift B ℤ]
  {E : Duality B} {K : B ⥤ ModuleCat.{0} ℝ} {Q : ObjectProperty B}

/-- Pull compatible middle duality back through an actual duality functor.
This is the passage from local restrictions back to the original sphere
objects. -/
def pullback (N : MiddleDualityData E K Q) (F : DualityFunctor D E)
    (hQ : ∀ (A B : B), (A ≅ B) → Q B → Q A) :
    MiddleDualityData D (F.functor ⋙ K) (fun A => Q (F.functor.obj A)) where
  finite A hA := N.finite (F.functor.obj A) hA
  dual_stable A hA := hQ _ _ (F.compare A) (N.dual_stable _ hA)
  compare A hA := (K.mapIso (F.compare A)).toLinearEquiv.trans
    (N.compare (F.functor.obj A) hA)
  natural A B hA hB f w x := by
    have hn := congrArg (fun k => (K.map k) w) (F.naturality f)
    simp only [K.map_comp, ModuleCat.comp_apply] at hn
    change N.compare (F.functor.obj A) hA
        ((K.map (F.compare A).hom) ((K.map (F.functor.map (D.map f))) w)) x =
      N.compare (F.functor.obj B) hB ((K.map (F.compare B).hom) w)
        ((K.map (F.functor.map f)) x)
    rw [hn, N.natural (F.functor.obj A) (F.functor.obj B) hA hB (F.functor.map f)]
  coherent A hA x w := by
    have hn := congrArg (fun k => (K.map k) x) (F.coherent A)
    simp only [K.map_comp, ModuleCat.comp_apply] at hn
    change N.compare (F.functor.obj (D.obj A))
        (hQ _ _ (F.compare A) (N.dual_stable _ hA))
        ((K.map (F.compare (D.obj A)).hom) ((K.map (F.functor.map (D.eta A).hom)) x)) w =
      N.compare (F.functor.obj A) hA ((K.map (F.compare A).hom) w) x
    rw [hn, N.natural (F.functor.obj (D.obj A)) (E.obj (F.functor.obj A))
      (hQ _ _ (F.compare A) (N.dual_stable _ hA)) (N.dual_stable _ hA) (F.compare A).hom,
      N.coherent (F.functor.obj A) hA]

end MiddleDualityData

end

end Submission.Lib.HS304MiddleDuality
