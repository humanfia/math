/- Adapted from: here:o054, session x0396, commits through 1a2a9f2. -/

import Mathlib.Algebra.Homology.Functor

/-! # Chain complexes in functor categories -/

open CategoryTheory CategoryTheory.Limits

namespace Submission.Obl.hs304_rational_bisimplicial_diagonal_total.ChainFunctor

variable {T A I : Type*} [Category* T] [Category* A] [HasZeroMorphisms A]
  {c : ComplexShape I}

/-- Turn a functor to chain complexes into a chain complex of functors. -/
def ofFunctor (F : T ⥤ HomologicalComplex A c) : HomologicalComplex (T ⥤ A) c where
  X i := F ⋙ HomologicalComplex.eval A c i
  d i j := { app t := (F.obj t).d i j
             naturality _ _ f := (F.map f).comm i j }
  shape i j h := by
    ext t
    exact (F.obj t).shape i j h
  d_comp_d' i j k _ _ := by
    ext t
    exact (F.obj t).d_comp_d i j k

/-- Turn a natural chain comparison into a map of complexes of functors. -/
def ofNatTrans {F G : T ⥤ HomologicalComplex A c} (f : F ⟶ G) :
    ofFunctor F ⟶ ofFunctor G where
  f i := { app t := (f.app t).f i
           naturality _ _ g := HomologicalComplex.congr_hom (f.naturality g) i }
  comm' i j _ := by
    ext t
    exact (f.app t).comm i j

/-- Evaluating the resulting complex recovers the original chain functor. -/
def asFunctorIso (F : T ⥤ HomologicalComplex A c) : (ofFunctor F).asFunctor ≅ F :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Y f
    ext i
    change (F.map f).f i ≫ 𝟙 _ = 𝟙 _ ≫ (F.map f).f i
    simp only [Category.comp_id, Category.id_comp])

end Submission.Obl.hs304_rational_bisimplicial_diagonal_total.ChainFunctor
