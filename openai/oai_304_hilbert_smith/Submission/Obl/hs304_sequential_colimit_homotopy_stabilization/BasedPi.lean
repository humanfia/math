-- Developed on o086 by x0308; offered to o115 from commit 6411ba8.
import Submission.Lib.HS304HomotopyMaps

/-!
# Induced maps with specified basepoints

Thin adapters for lean-pool's pointed induced maps. These keep the target
basepoint fixed when a colimit cocone commutes by an equality.
-/

open CategoryTheory
open scoped Topology Topology.Homotopy
universe u
namespace Submission.Obl.hs304_sequential_colimit_homotopy_stabilization

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def basedMap (f : C(X, Y)) (x : X) (y : Y) (h : f x = y) :
    PointedTopCat.of x ⟶ PointedTopCat.of y :=
  Under.homMk (TopCat.ofHom f) (by ext t; exact h)

def basedPiMap (m : ℕ) (f : C(X, Y)) (x : X) (y : Y) (h : f x = y) :
    HomotopyGroup.Pi m X x → HomotopyGroup.Pi m Y y :=
  HomotopyGroup.inducedMap' m (basedMap f x y h)

lemma basedPiMap_rfl (m : ℕ) (f : C(X, Y)) (x : X) :
    basedPiMap m f x (f x) rfl = HomotopyGroup.inducedMap m x f := rfl

lemma basedPiMap_congr (m : ℕ) {f g : C(X, Y)} (hfg : f = g)
    (x : X) (y : Y) (hf : f x = y) (hg : g x = y) :
    basedPiMap m f x y hf = basedPiMap m g x y hg := by
  cases hfg
  rfl

lemma basedPiMap_comp (m : ℕ) (f : C(X, Y)) (g : C(Y, Z)) (x : X) (y : Y) (z : Z)
    (hf : f x = y) (hg : g y = z) (hgf : (g.comp f) x = z) :
    basedPiMap m (g.comp f) x z hgf =
      (basedPiMap m g y z hg) ∘ (basedPiMap m f x y hf) := by
  funext a
  refine Quotient.inductionOn a (fun p => ?_)
  rfl

lemma basedPiMap_bijective (m : ℕ) (f : C(X, Y)) (x : X) (y : Y) (h : f x = y)
    (hf : Function.Bijective (HomotopyGroup.inducedMap m x f)) :
    Function.Bijective (basedPiMap m f x y h) := by
  subst y
  exact hf

lemma basedPiMap_map_one (q : ℕ) (f : C(X, Y)) (x : X) (y : Y) (h : f x = y) :
    basedPiMap (q + 1) f x y h 1 = 1 := by
  change HomotopyGroup.inducedMap' (q + 1) (basedMap f x y h) default = default
  exact HomotopyGroup.inducedMap'_default _ _

end Submission.Obl.hs304_sequential_colimit_homotopy_stabilization
