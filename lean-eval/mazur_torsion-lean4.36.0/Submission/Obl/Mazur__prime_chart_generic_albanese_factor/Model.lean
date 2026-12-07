import Submission.Obl.Mazur__prime_chart_generic_albanese_factor.Comparison
import Submission.Lib.GroupHomExtension.Descent
namespace Submission.Obl.Mazur__prime_chart_generic_albanese_factor
open AlgebraicGeometry CategoryTheory MonObj
open Lib.PointedAlbanese
universe u
/-- Equality with the identity section can be checked on a schematically dense
quasi-compact base change. -/
theorem pointed_of_base_change {S T : Scheme.{u}} (k : T ⟶ S)
    [IsSchemeTheoreticallyDominant k] [QuasiCompact k]
    {C : Over S} (s : Over.mk (𝟙 S) ⟶ C) (P : AbelianScheme S) (b : C ⟶ P.group.X)
    (h : (Functor.LaxMonoidal.ε (Over.pullback k) ≫ (Over.pullback k).map s) ≫
      (Over.pullback k).map b = η[((Over.pullback k).mapGrp.obj P.group).X]) :
    s ≫ b = η[P.group.X] := by
  let F := Over.pullback k
  have := P.proper
  have : Flat (Over.mk (𝟙 S)).hom := inferInstanceAs (Flat (𝟙 S))
  apply Lib.GroupHomExtension.base_change_hom_injective k
  apply (cancel_epi (Functor.LaxMonoidal.ε F)).mp
  change Functor.LaxMonoidal.ε F ≫ F.map (s ≫ b) = Functor.LaxMonoidal.ε F ≫ F.map η[P.group.X]
  rw [Functor.map_comp, ← Category.assoc]
  exact h
end Submission.Obl.Mazur__prime_chart_generic_albanese_factor
