import Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.ClassValues
import Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.CocycleFibration
import Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.CoverHurewicz

/-! # The homotopy class fibration of a singular connected cover -/

open CategoryTheory Opposite SSet HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen
open Submission.Lib.SimplicialConnectedCover

namespace Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere

noncomputable section

variable {X : Type} [TopologicalSpace X] (x : X) (n : ℕ)

private abbrev K := connectedCover (vertex x) (n+1)

private theorem lower_constant (s : singularCover x (n+1) _⦋n+1⦌) :
    s.val = base x (n+1) :=
  congrArg Subtype.val (cover_simplex_eq _ _ le_rfl s)

/-- On the cover with constant (n+1)-skeleton, the cubical classes of its
(n+2)-simplices form a normalized cocycle. -/
def coverCocycle : CocycleFibration.Cocycle (singularCover x (n+1))
    (Additive (HomotopyGroup.Pi (n+2) X x)) (n+2) where
  value := simplexValue x (K x n) n (lower_constant x n)
  closed := simplexValue_closed x (K x n) n (lower_constant x n)
  degenerate {d} s θ hθ := by
    obtain ⟨i,f,rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective θ hθ
    apply simplexValue_zero
    change sing.map (f.op ≫ (SimplexCategory.σ i).op) s.val = _
    rw [Functor.map_comp_apply, s.property (n+1) le_rfl f.op]
    exact map_atVertex (vertex x) _

theorem coverCocycle_onto : Function.Surjective (coverCocycle x n).value := by
  apply simplexValue_surjective
  intro p
  exact (SSet.yonedaEquiv (liftPointed (vertex x) (n+1) (Nat.lt_succ_self _) p).map).property

/-- The classifying map from the singular cover to the simplicial cocycle group
is a Kan fibration. -/
theorem coverCocycle_fibration : Fibration (coverCocycle x n).classify := by
  let : KanComplex (sing (X := X)) := singular_kanComplex _
  let : KanComplex (singularCover x (n+1)) := cover_kanComplex _ _
  exact (coverCocycle x n).fibration (fun _ h ↦ cover_subsingleton _ _ (Nat.le_of_lt_succ h))
    (coverCocycle_onto x n)

end

end Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere
