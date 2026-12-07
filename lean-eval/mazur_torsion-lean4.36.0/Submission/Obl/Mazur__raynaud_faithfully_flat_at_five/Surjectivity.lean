import Submission.Lib.GroupHomExtension.Descent
namespace Submission.Obl.Mazur__raynaud_faithfully_flat_at_five
open AlgebraicGeometry CategoryTheory Limits
universe u
/-- A finite morphism into a flat family is surjective if its restriction to a
quasi-compact, schematically dense base change is dominant. -/
theorem surjective_of_generic_dominant {S T : Scheme.{u}} (i : T ⟶ S)
    [QuasiCompact i] [IsSchemeTheoreticallyDominant i] {X Y : Over S}
    (f : X ⟶ Y) [IsFinite X.hom] [IsSeparated Y.hom] [Flat Y.hom]
    [IsDominant ((Over.pullback i).map f).left] : Surjective f.left := by
  have : IsFinite (f.left ≫ Y.hom) := f.w ▸ ‹IsFinite X.hom›
  have := IsFinite.of_comp f.left Y.hom
  have : IsDominant (pullback.fst X.hom i ≫ f.left) := by
    rw [← (Lib.GroupHomExtension.base_change_square i f).w]
    infer_instance
  have := IsDominant.of_comp (pullback.fst X.hom i) f.left
  infer_instance
end Submission.Obl.Mazur__raynaud_faithfully_flat_at_five
