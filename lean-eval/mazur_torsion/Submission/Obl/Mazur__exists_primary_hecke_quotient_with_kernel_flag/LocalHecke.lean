import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticFrobenius
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.SpecialFiberEquation
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ReductionAtPlace
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.LocalHecke
open CategoryTheory AlgebraicGeometry Limits MonObj NumberField IsDedekindDomain IsLocalRing
open Submission.Lib.PointedAlbanese
open PointTransport ArithmeticFrobenius SpecialFiberEquation
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {E : Type} [Field E] [NumberField E] (Q : HeightOneSpectrum (𝓞 E))
variable (R : Type) [CommRing R] [IsLocalization.AtPrime R (Q.asIdeal.under ℤ)]
local instance : Fact (r Q).Prime := ⟨Nat.absNorm_under_prime Q.asIdeal⟩
attribute [local instance] residueAlgebra
abbrev place := sp (baseMap Q R)
abbrev gen := sp (algebraMap (O Q) E)
abbrev placeGen := gen Q ≫ place Q R
variable (J : AbelianScheme (Spec (.of R))) (T : J.group ⟶ J.group)
    {g : Gal(E/ℚ)} (hg : IsArithFrobAt ℤ g Q.asIdeal)
private theorem integral_fixed : sp (ArithmeticFrobenius.lift Q hg) ≫ place Q R = place Q R := by
  rw [sp_comp]
  exact congrArg sp (comp_eq Q _ _)
def integralFrob := pre J.group.X (sp (ArithmeticFrobenius.lift Q hg)) (integral_fixed Q R hg)
private theorem generic_fixed (g : Gal(E/ℚ)) : sp g.toRingHom ≫ placeGen Q R = placeGen Q R := by
  change sp _ ≫ sp _ ≫ sp _ = sp _ ≫ sp _
  simp only [sp_comp]
  exact congrArg sp (comp_eq Q _ _)
def genericFrob (g : Gal(E/ℚ)) := pre J.group.X (sp g.toRingHom) (generic_fixed Q R g)
abbrev restrict := pre J.group.X (gen Q) (c := place Q R) rfl
theorem restrict_frob (s : Over.mk (place Q R) ⟶ J.group.X) :
    restrict Q R J (integralFrob Q R J hg s) = genericFrob Q R J g (restrict Q R J s) := by
  apply Over.OverMorphism.ext
  change sp _ ≫ sp _ ≫ s.left = sp _ ≫ sp _ ≫ s.left
  rw [← Category.assoc, ← Category.assoc, sp_comp, sp_comp, lift_generic Q hg]
theorem integral_equation {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hgood : r Q ∉ insert ℓ (discr E).natAbs.primeFactors)
    (red : R →+* ZMod (r Q)) (h : Equation (sp red) J T)
    (s : Over.mk (place Q R) ⟶ J.group.X) (hs : s^ℓ = 1) :
    let F := integralFrob Q R J hg
    F (F s) * s^(r Q) = F s ≫ T.hom.hom := by
  let := J.commutative
  let v := place Q R
  let d := sp (residue (O Q))
  let a := sp (algebraMap (ZMod (r Q)) (k Q))
  have w : a ≫ sp red = d ≫ v := by
    rw [sp_comp,sp_comp]
    exact congrArg sp (comp_eq Q _ _)
  let f := sp (ArithmeticFrobenius.lift Q hg)
  have fd : d ≫ f = (SchemeFrobenius.map (Over.mk a)).left ≫ d := by
    rw [SchemeFrobenius.spec_left,sp_comp]
    exact congrArg sp (lift_residue Q hg) |>.trans (sp_comp ..).symm
  let F := integralFrob Q R J hg
  have he := specialize_equation T v d a w f (integral_fixed Q R hg) fd h s
  have hr := (Nat.coprime_primes hℓ (Nat.absNorm_under_prime Q.asIdeal)).mpr
    (fun eq ↦ hgood (Finset.mem_insert.mpr (Or.inl eq.symm)))
  apply ReductionAtPlace.integral_injective
    (LocalUniformizer.maximal_eq E Q (fun h ↦ hgood (Finset.mem_insert_of_mem h))) hr v J.group.X
  · change (F (F s) * s^r Q)^ℓ = 1
    rw [mul_pow, ← map_pow, ← map_pow, hs, map_one, map_one, pow_right_comm, hs, one_pow, _root_.one_mul]
  · change (IsMonHom.monoidHom T.hom.hom _ (F s))^ℓ = 1
    rw [← map_pow, ← map_pow, hs, map_one, map_one]
  · have eqn := congrArg (fun z ↦ z.left ≫ pullback.fst J.group.X.hom (sp red)) he
    exact (specialize_fst v d a w (F (F s) * s^r Q)).symm.trans
      (eqn.trans (specialize_fst v d a w (F s ≫ T.hom.hom)))
include hg in
/-- The lift of an arithmetic Frobenius satisfies the quadratic relation
on every point of exponent ℓ over the fraction field. -/
theorem generic_equation {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hgood : r Q ∉ insert ℓ (discr E).natAbs.primeFactors)
    (red : R →+* ZMod (r Q)) (h : Equation (sp red) J T)
    (x : Over.mk (placeGen Q R) ⟶ J.group.X) (hx : x^ℓ = 1) :
    let F := genericFrob Q R J g
    F (F x) * x^(r Q) = F x ≫ T.hom.hom := by
  let := J.proper
  let lift := ReductionAtPlace.lift (O Q) E (place Q R) J.group.X
  let s := lift x
  have hs : s^ℓ = 1 := by rw [show s^ℓ = lift (x^ℓ) from (map_pow lift x ℓ).symm, hx, map_one]
  have eqn := integral_equation Q R J T hg hℓ hgood red h s hs
  have he := congrArg (restrict Q R J) eqn
  have e : restrict Q R J s = x := lift.symm_apply_apply x
  have post (a : Over.mk (place Q R) ⟶ J.group.X) :
      restrict Q R J (a ≫ T.hom.hom) = restrict Q R J a ≫ T.hom.hom := Over.OverMorphism.ext (Category.assoc ..).symm
  simpa only [map_mul, map_pow, post, restrict_frob, e] using he
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.LocalHecke
