-- From this LOT tree, o064/x0166 at 150d5db, PairRetraction.lean.
import Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.OrbitExcision

/-! Positive-degree relative homology of a deformation retract of pairs. -/

noncomputable section
namespace Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.OrbitExcision

open Set CellHomology MorseFiltration
open Submission.Lib.ModTwoSingularChains Submission.Lib.ModTwoRectangleHomology.BoxShell
open Submission.Lib.ModTwoRectangleHomology.ReducedChains
attribute [local instance] chainGroup chainModule

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem retraction (p : C(X,Y)) (i : C(Y,X)) {U A : Set X} {V B : Set Y}
    (hp : MapsTo p U V) (hp' : MapsTo p A B) (hi : MapsTo i V U) (hi' : MapsTo i B A)
    (hid : p.comp i = .id Y) (H : (ContinuousMap.id X).Homotopy (i.comp p))
    (hU : ∀ t x, x ∈ U → H (t,x) ∈ U) (hA : ∀ t x, x ∈ A → H (t,x) ∈ A) (k : ℕ) :
    Same U A V B (k+1) := by
  let H' := ((ContinuousMap.Homotopy.refl (.id Y)).cast rfl hid.symm)
  have preserves (S : Set Y) (t : unitInterval) (x : Y) (hx : x ∈ S) : H' (t,x) ∈ S := hx
  exact ⟨⟨Submission.Lib.IsolatedRampIndex.Prism.exact_of_retraction i p hi hi' hp hp' H' (preserves _) (preserves _) k,
      Submission.Lib.IsolatedRampIndex.Prism.exact_of_retraction p i hp hp' hi hi' H hU hA k⟩,
    ⟨rank_retract i p hi hi' hp hp' H' (preserves _) (preserves _),
      rank_retract p i hp hp' hi hi' H hU hA⟩⟩

end Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.OrbitExcision
