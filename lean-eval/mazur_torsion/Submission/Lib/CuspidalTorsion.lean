import Submission.Lib.GeometricDivisors
import Submission.Lib.PrimeChartCusps
import Submission.Lib.PrimeChartGenericFiber
namespace Submission.Lib.CuspidalTorsion
open AlgebraicGeometry CategoryTheory MonObj
open GeometricDivisors ModularCuspChart PointedAlbanese PrimeChartGenericFiber
universe u
variable {K : Type u} [Field K]
/-- A rational point viewed over the algebraic closure. -/
noncomputable def geometric {X : Over (Spec (.of K))}
    (x : Over.mk (𝟙 (Spec (.of K))) ⟶ X) : Points X :=
  Over.homMk (geometricPoint K ≫ x.left) (by simp)
/-- The degree-zero divisor [x] − [y] on the geometric fiber. -/
noncomputable def difference {X : Over (Spec (.of K))}
    (x y : Over.mk (𝟙 (Spec (.of K))) ⟶ X) : DivisorZero X := by
  classical
  refine ⟨Finsupp.single (geometric x) 1 - Finsupp.single (geometric y) 1, ?_⟩
  change (Finsupp.liftAddHom fun _ : Points X ↦ AddMonoidHom.id ℤ) _ = 0
  rw [map_sub]
  simp
/-- The images of the width-one and width-p cusps, in that order. -/
noncomputable def cuspDifference (p : ℕ) [NeZero p] {C : Over (Spec (.of ℚ))}
    (i : (Over.pullback genericInclusion).obj (chart p) ⟶ C) : DivisorZero C :=
  difference (pullSection genericInclusion (infinity p) ≫ i)
    (pullSection genericInclusion (PrimeChartCusps.zeroCusp p) ≫ i)
/-- The group of rational points contains an element of exact order n. -/
def HasPointOfOrder (A : AbelianScheme (Spec (.of K))) (n : ℕ) : Prop :=
  ∃ P : Over.mk (𝟙 (Spec (.of K))) ⟶ A.group.X, orderOf P = n
/-- A nonzero abelian variety that is simple over its field of definition. -/
def IsSimple (A : AbelianScheme (Spec (.of K))) : Prop :=
  (𝟙 A.group.X : A.group.X ⟶ A.group.X) ≠ 1 ∧
    ∀ (D : AbelianScheme (Spec (.of K))) (h : D.group ⟶ A.group),
      h.hom.hom ≠ 1 → Surjective h.hom.hom.left
end Submission.Lib.CuspidalTorsion
