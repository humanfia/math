import Mathlib
import Submission.Lib.SimplicialConnectedCover

/-! The last-vertex map to Kan's Ex functor and its action on pointed classes. -/

open CategoryTheory Opposite SSet
open scoped Simplicial

namespace Submission.Lib.PointedEx

open Submission.Lib.SimplicialConnectedCover (pointedClasses)

universe u

noncomputable section

private def greatestVertex (d : SimplexCategory) :
    PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin (d.len + 1))) →o
      ULift.{u} (Fin (d.len + 1)) where
  toFun s := s.finset.max' s.nonempty
  monotone' s t h := Finset.le_max' t.finset _ (h (Finset.max'_mem s.finset _))

/-- On the subdivision of a standard simplex, a face goes to its greatest vertex. -/
def lastVertex : SimplexCategory.sd.{u} ⟶ stdSimplex.{u} where
  app d := nerveMap (greatestVertex d).monotone.functor ≫ (stdSimplex.isoNerve d.len).inv
  naturality d e f := by
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    intro s
    apply SSet.stdSimplex.ext
    intro i
    let g : ULift.{u} (Fin (d.len + 1)) →o ULift.{u} (Fin (e.len + 1)) :=
      (SimplexCategory.toPartOrd.{u}.map f).hom
    let c : PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin (d.len + 1))) := s.obj i
    change (greatestVertex e (c.map g)).down = (g (greatestVertex d c)).down
    apply congrArg ULift.down
    classical
    apply le_antisymm
    · apply Finset.max'_le _ (c.map g).nonempty _
      intro y hy
      obtain ⟨x, hx, rfl⟩ := (PartialOrder.NonemptyFiniteChains.mem_map_iff ..).mp hy
      exact g.monotone (Finset.le_max' c.finset _ hx)
    · exact Finset.le_max' _ _ ((PartialOrder.NonemptyFiniteChains.mem_map_iff ..).mpr
        ⟨_, Finset.max'_mem c.finset c.nonempty, rfl⟩)

/-- Precomposition with the last-vertex map, on each simplex of a simplicial set. -/
def toEx : 𝟭 SSet.{u} ⟶ SSet.ex where
  app X :=
    { app d := ↾fun s ↦ ULift.up (lastVertex.app d.unop ≫ yonedaEquiv.symm s)
      naturality d e f := by
        apply ConcreteCategory.hom_ext
        intro s
        apply ULift.ext
        change lastVertex.app _ ≫ yonedaEquiv.symm (X.map f s) =
          SimplexCategory.sd.map f.unop ≫ lastVertex.app _ ≫ yonedaEquiv.symm s
        rw [lastVertex.naturality_assoc f.unop, SSet.yonedaEquiv_symm_naturality_left f.unop s]
        rfl }
  naturality X Y f := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro s
    apply ULift.ext
    change lastVertex.app _ ≫ yonedaEquiv.symm (f.app _ s) = (_ ≫ _) ≫ f
    rw [← yonedaEquiv_symm_comp, Category.assoc]

/-- The finite iterates of Ex. -/
def stage (r : ℕ) : SSet.{u} ⥤ SSet.{u} :=
  match r with
  | 0 => 𝟭 _
  | r + 1 => stage r ⋙ SSet.ex

/-- Apply the last-vertex inclusion at each successive stage. -/
def toStage (r : ℕ) : 𝟭 SSet.{u} ⟶ stage r :=
  match r with
  | 0 => 𝟙 _
  | r + 1 => toStage r ≫ Functor.whiskerLeft (stage r) toEx

variable {X Y : SSet.{u}}

/-- Postcomposition on pointed relative homotopy classes. -/
def mapClasses (f : X ⟶ Y) (v : X _⦋0⦌) (n : ℕ) :
    pointedClasses v n → pointedClasses (f.app _ v) n :=
  fun a ↦ a.postcomp (RelativeMorphism.ofSimplex₀ f v _ rfl) (by simp)

/-- The image of a vertex after a finite number of last-vertex inclusions. -/
abbrev stageVertex (r : ℕ) (v : X _⦋0⦌) := ((toStage r).app X).app _ v

/-- The image of a pointed class at a finite Ex stage. -/
abbrev toStageClasses (r : ℕ) (v : X _⦋0⦌) (n : ℕ) :
    pointedClasses v n → pointedClasses (stageVertex r v) n :=
  mapClasses ((toStage r).app X) v n

/-- The map at a finite stage, using naturality to identify the target vertex. -/
def mapStageClasses (r : ℕ) (f : X ⟶ Y) (v : X _⦋0⦌) (n : ℕ) :
    pointedClasses (stageVertex r v) n → pointedClasses (stageVertex r (f.app _ v)) n :=
  fun a ↦ a.postcomp (RelativeMorphism.ofSimplex₀ ((stage r).map f) _ _
    (congr($((toStage r).naturality f).app (op ⦋0⦌) v)).symm) (by simp)

end

end Submission.Lib.PointedEx
