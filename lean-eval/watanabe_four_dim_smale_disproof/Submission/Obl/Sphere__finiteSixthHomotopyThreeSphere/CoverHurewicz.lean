import Submission.Lib.SimplicialConnectedCover
import Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.SubcomplexHurewicz

namespace Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere

open CategoryTheory Opposite SSet
open scoped Simplicial
open Submission.Lib.SimplicialConnectedCover

variable {X : Type} [TopologicalSpace X] (x : X)

/-- The singular subcomplex consisting of simplices constant on the k-skeleton. -/
noncomputable abbrev singularCover (k : ℕ) := (connectedCover (vertex x) k).toSSet

/-- Every cubical homotopy class of dimension n+2 is detected by homology of
the singular subcomplex with constant (n+1)-skeleton. -/
theorem coverHomology_surjects_pi (n : ℕ) :
    ∃ f : ((singularCover x (n+1)).homology (ModuleCat.of ℤ ℤ) (n+2) : ModuleCat ℤ) →ₗ[ℤ]
      Additive (HomotopyGroup.Pi (n+2) X x), Function.Surjective f := by
  apply subcomplexHomology_surjects_pi x (connectedCover (vertex x) (n+1)) n
  · intro s
    exact congrArg Subtype.val (cover_simplex_eq _ _ le_rfl s)
  · intro p
    let l := liftPointed (vertex x) (n+1) (Nat.lt_succ_self _) p
    exact (SSet.yonedaEquiv l.map).property

/-- A direct homological finiteness criterion for cubical homotopy. -/
theorem finite_pi_of_finite_cover_homology (n : ℕ)
    [Finite ((singularCover x (n+1)).homology (ModuleCat.of ℤ ℤ) (n+2) : ModuleCat ℤ)] :
    Finite (HomotopyGroup.Pi (n+2) X x) := by
  obtain ⟨f,hf⟩ := coverHomology_surjects_pi x n
  exact Finite.of_surjective f hf

end Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere
