import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.RealizedAction
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.UnitPower
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.EtaleSectionIndex
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.TorusComponent
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.PrimaryLattice
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
open AlgebraicGeometry CategoryTheory MonObj MonoidalCategory IsLocalRing
open Submission.Lib.PointedAlbanese Submission.Lib.PrimeEisensteinQuotient Submission.Lib.PrimaryHeckeDescent
open Submission.Lib.GeometricDivisors Kummer
open scoped CategoryTheory.Obj Submission.Lib.PrimaryHeckeDescent
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] AbelianScheme.commutative Submission.Lib.SplitToricReduction.Model.commutative Submission.Lib.SplitToricReduction.Model.qc Submission.Lib.SplitToricReduction.Model.smooth
variable {p ℓ : ℕ} {M : Model p} (D : FieldFactor M)
/-- The rational endomorphism with the prescribed action on geometric points. -/
def rationalEnd (t : M.T) := (D.endomorphism t).choose
private theorem act (t : M.T) (x : geometricGroup D.A) : onPoints (rationalEnd D t) x = D.action t x :=
  DFunLike.congr_fun (D.endomorphism t).choose_spec.symm x
theorem rationalEnd_eq (t : M.T) (f : D.A.group ⟶ D.A.group) (h : D.action t = onPoints f) : rationalEnd D t = f :=
  Grp.hom_ext _ _ (RealizedAction.hom_ext fun x ↦ (act D t x).trans (DFunLike.congr_fun h x))
theorem rationalEnd_zero (t : M.T) (ht : D.character t = 0) : (rationalEnd D t).hom.hom = 1 :=
  RealizedAction.zero_of D.action (rationalEnd D) (fun u ↦ (D.endomorphism u).choose_spec) t ((D.exact_kernel t).mpr ht)
private theorem is_power_of_action {f g : D.A.group ⟶ D.A.group} {n : ℕ}
    (eq : (onPoints g).comp (onPoints f) = (n : AddMonoid.End (geometricGroup D.A))) :
    (f ≫ g).hom.hom = (𝟙 D.A.group.X : D.A.group.X ⟶ _)^n := by
  apply RealizedAction.hom_ext
  intro x
  rw [comp_pow,Category.comp_id]
  change x ≫ f.hom.hom ≫ g.hom.hom = x^n
  rw [← Category.assoc]
  exact DFunLike.congr_fun eq (Additive.ofMul x)
/-- The primary isogeny has a two-sided rational return with composites a power of ℓ. -/
theorem primary_power_return (P : PrimaryIsogeny D ℓ) :
    ∃ n : ℕ, ∃ u : D.A.group ⟶ D.A.group,
      (u ≫ P.h).hom.hom = (𝟙 D.A.group.X : _ ⟶ _)^(ℓ^n) ∧
      (P.h ≫ u).hom.hom = (𝟙 D.A.group.X : _ ⟶ _)^(ℓ^n) := by
  obtain ⟨n,u,h₁,h₂⟩ := primary_return D P D.action (fun t ht ↦ (D.exact_kernel t).mpr ht)
  rw [P.realizes,(D.endomorphism u).choose_spec] at h₁ h₂
  exact ⟨n,rationalEnd D u,is_power_of_action D h₁,is_power_of_action D h₂⟩
variable {R F : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [Field F] [CharZero F] [Algebra R F]
  [IsFractionRing R F] (N : MarkedModel R F D.A)
  {L : Type} [AddCommGroup L]
abbrev specialGroup := (Over.pullback (toResidue R)).mapGrp.obj N.group
variable (T : TorusComponent (specialGroup D N) L)
local instance {S U : Scheme} (i : U ⟶ S) (G : Grp (Over S)) [IsCommMonObj G.X] :
    IsCommMonObj ((Over.pullback i).mapGrp.obj G).toMon.X :=
  Functor.isCommMonObj_obj (F := Over.pullback i) (M := G.X)
variable [Module.Free ℤ L] [Module.Finite ℤ L]
variable [hp : Fact p.Prime] [hℓ : Fact ℓ.Prime] (P : PrimaryIsogeny D ℓ)
  [IsAlgClosed (ResidueField R)] [CharP (ResidueField R) p]
variable [IsAdicComplete (maximalIdeal R) R]
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
