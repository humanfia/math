import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
import Submission.Lib.PointedAlbanese
namespace Submission.Lib.AbelianSchemeTorsion
open AlgebraicGeometry CategoryTheory Limits MonObj PointedAlbanese
universe u
variable {S : Scheme.{u}}
/-- Multiplication by `n` is the zero homomorphism on this group scheme. -/
def KilledBy (n : ℕ) (G : Grp (Over S)) : Prop :=
  (𝟙 G.X : G.X ⟶ G.X) ^ n = 1
/-- The kernel of multiplication by `n` on an abelian scheme. -/
noncomputable def subgroup (n : ℕ) (A : AbelianScheme S) : Grp (Over S) :=
  letI := A.commutative
  equalizer ((𝟙 A.group : A.group ⟶ A.group) ^ n) 1
/-- Restriction of a homomorphism of abelian schemes to their `n`-torsion. -/
noncomputable def map (n : ℕ) {J A : AbelianScheme S} (f : J.group.X ⟶ A.group.X)
    (hf : IsMonHom f) : subgroup n J ⟶ subgroup n A := by
  letI := J.commutative
  letI := A.commutative
  let φ : J.group ⟶ A.group := Grp.homMk f
  let i := equalizer.ι ((𝟙 J.group : J.group ⟶ J.group) ^ n) 1
  have hi : i ^ n = 1 := by
    simpa only [comp_pow, Category.comp_id, comp_one] using equalizer.condition
      ((𝟙 J.group : J.group ⟶ J.group) ^ n) 1
  unfold subgroup
  refine equalizer.lift (i ≫ φ) ?_
  simp only [comp_pow, Category.comp_id, comp_one]
  rw [← pow_comp i n φ, hi, one_comp]
end Submission.Lib.AbelianSchemeTorsion
