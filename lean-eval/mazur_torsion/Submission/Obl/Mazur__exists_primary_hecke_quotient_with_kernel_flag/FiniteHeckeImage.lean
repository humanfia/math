import Submission.Lib.AbelianImageQuotient.HeckeAction
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.PrimaryTorsion
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
open CategoryTheory AlgebraicGeometry MonObj
open Submission.Lib.PointedAlbanese Submission.Lib.PrimeEisensteinQuotient
open Submission.Lib.GeometricDivisors Submission.Lib.EtaleGroupPower
/-- Torsion killed by the specified integer, as an additive subgroup. -/
abbrev boundedTorsion (n : ℕ) (A : Type*) [AddCommGroup A] : AddSubgroup A :=
  (nsmulAddMonoidHom (α := A) n).ker
/-- A fixed nonzero integer kills only finitely many geometric points
of an abelian variety over the rationals. -/
theorem finite_boundedTorsion (A : AbelianScheme baseQ) {n : ℕ} (hn : n ≠ 0) :
    Finite (boundedTorsion n (geometricGroup A)) := by
  have := A.smooth
  have := A.proper
  let := A.commutative
  let m := (𝟙 A.group.X : A.group.X ⟶ A.group.X) ^ n
  have : Etale m.left := etale_power_of_invertible _ n (Nat.cast_ne_zero.mpr hn)
  have : LocallyQuasiFinite m.left := by
    constructor
    intro U hU V hV e
    let := (m.left.appLE U V e).hom.toAlgebra
    have : Algebra.Etale Γ(A.group.X.left, U) Γ(A.group.X.left, V) := m.left.etale_appLE hU hV e
    exact inferInstanceAs (Algebra.QuasiFinite Γ(A.group.X.left, U) Γ(A.group.X.left, V))
  have : IsProper (m.left ≫ A.group.X.hom) := m.w.symm ▸ A.proper
  have := IsProper.of_comp m.left A.group.X.hom
  have := finite_fieldPoint_fiber m (geometricPoint ℚ) (1 : Points A.group.X)
  let j (v : boundedTorsion n (geometricGroup A)) :
      {x : Points A.group.X // x ≫ m = 1} :=
    let x : Points A.group.X := v.val
    ⟨x, by rw [show m = (𝟙 A.group.X : A.group.X ⟶ A.group.X) ^ n from rfl, comp_pow, Category.comp_id]
           exact v.property⟩
  apply Finite.of_injective j
  intro x y e
  apply Subtype.ext
  exact congrArg (fun w : {x : Points A.group.X // x ≫ m = 1} ↦ w.val) e
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
