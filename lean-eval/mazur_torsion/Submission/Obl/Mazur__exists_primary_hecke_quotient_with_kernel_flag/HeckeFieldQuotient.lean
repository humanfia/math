import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.HeckeFieldSupport
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.EisensteinAction
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.HeckeFieldQuotient
open AlgebraicGeometry CategoryTheory MonObj
open Submission.Lib.PointedAlbanese Submission.Lib.PrimeEisensteinQuotient
open Submission.Lib.GeometricDivisors Submission.Lib.GeometricDivisorDescent
open Submission.Lib.CuspidalTorsion
open HeckeProjection HeckeFieldSupport EisensteinFibers EisensteinAction
noncomputable section
attribute [local instance] FieldSupport.field FieldSupport.algebra FieldSupport.finite
variable {p : ℕ} {M : Model p} {B : AbelianScheme baseQ}
/-- A connected Hecke-stable quotient carrying the given field character and projection. -/
structure Realization (H : FieldSupport M B) where
  Q : AbelianScheme baseQ
  q : M.J.group ⟶ Q.group
  quotient : IsIdealQuotient M (RingHom.ker H.character) Q q
  toTarget : Q.group ⟶ B.group
  comp_target : q ≫ toTarget = H.projection
theorem exists_realization (H : FieldSupport M B) : Nonempty (Realization H) := by
  obtain ⟨Q,q,hq⟩ := exists_ideal_quotient M (RingHom.ker H.character)
  obtain ⟨v,hv,-⟩ := hq.2.2 B H.projection (fun t ht ↦ (H.kernel t).mp ht)
  exact ⟨⟨Q,q,hq,v,hv⟩⟩
variable {H : FieldSupport M B} (D : Realization H)
theorem surjective_target (hs : IsSimple B) : Surjective D.toTarget.hom.hom.left := by
  apply hs.2 D.Q D.toTarget
  intro he
  apply H.nonzero
  rw [← D.comp_target]
  change D.q.hom.hom ≫ D.toTarget.hom.hom = 1
  rw [he, comp_one]
theorem connected : GeometricallyConnected D.q.hom.hom.left :=
  geometricallyConnected_ideal M D.quotient
abbrev scalar (t : M.T) := IdealAction.descendedHom M D.quotient t
abbrev action := IdealAction.action M D.quotient
theorem scalar_spec (t : M.T) (x : geometricGroup M.J) :
    action D t (onPoints D.q x) = onPoints D.q (M.action t x) :=
  IdealAction.descendedHom_spec M D.quotient t x
/-- The ideal of the field character is the exact kernel on the geometric quotient. -/
theorem action_eq_zero_iff (t : M.T) : action D t = 0 ↔ H.character t = 0 := by
  have := D.quotient.1
  constructor
  · intro hz
    apply (H.kernel t).mpr
    intro x
    rw [← D.comp_target]
    change (_ ≫ D.q.hom.hom ≫ D.toTarget.hom.hom) = 1
    rw [← Category.assoc]
    change onPoints D.toTarget (onPoints D.q (M.action t x)) = 0
    rw [← scalar_spec, hz]
    exact (onPoints D.toTarget).map_zero
  · intro ht
    ext x
    obtain ⟨z,rfl⟩ := onPoints_surjective D.q x
    exact (scalar_spec D t z).trans (D.quotient.2.1 ht z)
/-- A multiplicative identity in the number field is an identity of actual
endomorphisms, including the relevant positive-integer multiplications. -/
theorem scalar_comp_of_mul_eq_nat (s t : M.T) (n : ℕ)
    (h : H.character (s*t) = (n : H.F)) :
    (scalar D s).hom.hom ≫ (scalar D t).hom.hom = (𝟙 D.Q.group.X : D.Q.group.X ⟶ D.Q.group.X)^n := by
  have hz : action D (t*s - (n : M.T)) = 0 :=
    (action_eq_zero_iff D _).mpr (by rw [map_sub, _root_.mul_comm t s, h, map_natCast, sub_self])
  rw [map_sub, sub_eq_zero, map_mul, map_natCast] at hz
  have := D.Q.smooth
  have := D.Q.proper
  have := Submission.Lib.AbelianRigidity.geometricallyIntegral_abelianScheme D.Q
  apply hom_ext_on_points
  intro x
  rw [← Category.assoc, comp_pow, Category.comp_id]
  exact congrArg (fun m : AddMonoid.End (geometricGroup D.Q) ↦ m (show geometricGroup D.Q from x)) hz
private theorem finite_power (Q : AbelianScheme baseQ) (n : ℕ) (hn : n ≠ 0) :
    IsFinite ((𝟙 Q.group.X : Q.group.X ⟶ Q.group.X)^n).left := by
  have := Q.smooth
  have := Q.proper
  let := Q.commutative
  let f := (𝟙 Q.group.X : Q.group.X ⟶ Q.group.X)^n
  have : Etale f.left := Submission.Lib.EtaleGroupPower.etale_power_of_invertible Q.group.X n (Nat.cast_ne_zero.mpr hn)
  have : LocallyQuasiFinite f.left := by
    constructor
    intro U hU V hV e
    let := (f.left.appLE U V e).hom.toAlgebra
    have : Algebra.Etale Γ(Q.group.X.left,U) Γ(Q.group.X.left,V) := f.left.etale_appLE hU hV e
    exact inferInstanceAs (Algebra.QuasiFinite Γ(Q.group.X.left,U) Γ(Q.group.X.left,V))
  have : IsProper (f.left ≫ Q.group.X.hom) := f.w.symm ▸ Q.proper
  have := IsProper.of_comp f.left Q.group.X.hom
  exact IsFinite.of_isProper_of_locallyQuasiFinite f.left
/-- Every nonzero integral scalar on the realized field factor is an isogeny. -/
theorem scalar_isogeny (t : M.T) (ht : H.character t ≠ 0) :
    IsFinite (scalar D t).hom.hom.left ∧ Surjective (scalar D t).hom.hom.left := by
  obtain ⟨u,n,hn,hu⟩ := H.lift_multiple (H.character t)⁻¹
  have he : H.character (t*u) = n := by
    rw [map_mul, ← hu, ← _root_.mul_assoc, mul_inv_cancel₀ ht, _root_.one_mul]
  have hf := scalar_comp_of_mul_eq_nat D t u n he
  have hg := scalar_comp_of_mul_eq_nat D u t n (by rwa [_root_.mul_comm])
  have := D.Q.proper
  let := D.Q.commutative
  have := Submission.Lib.AbelianRigidity.geometricallyIntegral_abelianScheme D.Q
  have := GeometricallyIntegral.isIntegral_of_subsingleton D.Q.group.X.hom
  let a := (scalar D t).hom.hom
  let b := (scalar D u).hom.hom
  have : IsSeparated (b.left ≫ D.Q.group.X.hom) := b.w.symm ▸ inferInstanceAs (IsSeparated D.Q.group.X.hom)
  have := IsSeparated.of_comp b.left D.Q.group.X.hom
  have : IsFinite (a.left ≫ b.left) := by
    change IsFinite (a ≫ b).left
    rw [show a ≫ b = _ from hf]
    exact finite_power D.Q n hn.ne'
  have : Surjective (b.left ≫ a.left) := by
    change Surjective (b ≫ a).left
    rw [show b ≫ a = _ from hg]
    exact Submission.Lib.GroupSchemePower.surjective_power_of_irreducible D.Q.group.X n (Nat.cast_ne_zero.mpr hn.ne')
  exact ⟨IsFinite.of_comp a.left b.left, Surjective.of_comp b.left a.left⟩
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.HeckeFieldQuotient
