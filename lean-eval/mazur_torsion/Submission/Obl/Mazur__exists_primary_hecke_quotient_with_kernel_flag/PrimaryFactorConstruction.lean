import Submission.Lib.PrimaryHeckeDescent
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.GoodResidualField
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.EisensteinIndex
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.RationalChartCurve
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ChartQuotient
import Submission.Lib.ScalarPointDescent
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.PrimaryFactorConstruction
open CategoryTheory AlgebraicGeometry MonObj
open Submission.Lib.PointedAlbanese Submission.Lib.PrimeEisensteinQuotient
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartGenericFiber
open Submission.Lib.CuspidalTorsion Submission.Lib.PrimaryHeckeDescent
open HeckeFieldSupport HeckeFieldQuotient GoodResidualField
noncomputable section
attribute [local instance] FieldSupport.field FieldSupport.algebra FieldSupport.finite
variable {p : ℕ} {M : Model p} {B : AbelianScheme baseQ} {H : FieldSupport M B}
/-- The geometric realization in the shared primary descent interface. -/
def fieldFactor (D : Realization H) : FieldFactor M where
  A := D.Q
  q := D.q
  onto := D.quotient.1
  connected := connected D
  F := H.F
  numberField := by
    have : CharZero H.F := charZero_of_injective_algebraMap (algebraMap ℚ H.F).injective
    refine { to_charZero := this, to_finiteDimensional := ?_ }
    convert H.finite using 1
    exact Subsingleton.elim _ _
  character := H.character
  lift_multiple := H.lift_multiple
  action := action D
  compatible := scalar_spec D
  exact_kernel := action_eq_zero_iff D
  endomorphism t := ⟨scalar D t,rfl⟩
/-- The primary generator from a number-field subring gives an actual
isogeny, with every good-prime congruence in one and the same residual prime. -/
theorem exists_primary (D : Realization H) {ℓ : ℕ} (hℓ : ℓ.Prime) (hs : IsSimple B)
    (ht : HasPointOfOrder B ℓ) (S : Set ℕ)
    (good : ∀ r ∈ S, ∃ g : GoodResidualField.Galois, ∀ x : geometricGroup M.J, ℓ • x = 0 →
      galoisOnPoints M.J g (galoisOnPoints M.J g x) + r • x = M.action (M.op r) (galoisOnPoints M.J g x)) :
    ∃ a : PrimaryIsogeny (fieldFactor D) ℓ, Nontrivial (onPoints a.h).ker ∧
       ∀ r ∈ S, (fieldFactor D).character.rangeRestrict (M.op r) - (1+r : ℕ) ∈ a.prime := by
  obtain ⟨m,hm,hfinite,hl,⟨x,hx,hxm⟩,hS⟩ := exists_residual_eigenpoint D hℓ hs ht S good
  have : NumberField H.F := (fieldFactor D).numberField
  obtain ⟨a,ha,ham,-,hdiv,hpow⟩ := Submission.Lib.ScalarPointDescent.PrimaryOrder.exists_primary_scalar H.character.range m hℓ.ne_zero hl
  obtain ⟨t,rfl⟩ := H.character.rangeRestrict_surjective a
  have hn : H.character t ≠ 0 := fun e ↦ ha (Subtype.ext e)
  obtain ⟨hf,hsur⟩ := scalar_isogeny D t hn
  let z : PrimaryIsogeny (fieldFactor D) ℓ :=
    { t := t, h := scalar D t, realizes := rfl, finite := hf, onto := hsur, prime := m,
      maximal := hm, residue := hfinite, over_prime := hl, nonzero := hn, in_prime := ham,
      divides_power := hdiv, contains_power := hpow }
  have hxker : x ∈ (onPoints z.h).ker := by
    have he := hxm _ ham
    rw [orderAction_spec] at he
    exact he
  exact ⟨z,⟨⟨x,hxker⟩,0,fun e ↦ hx (congrArg Subtype.val e)⟩,hS⟩
/-- All prime-to-characteristic quadratic trace relations on the source
are compatible with a single primary scalar on a field quotient. The
construction itself needs no input about which primes satisfy the relation. -/
theorem exists_primary_in_model (N : Model p) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (f : chartQ p ⟶ B.group.X)
    (hf : (Over.pullback genericInclusion).map (infinity p) ≫ f = 1)
    (hn : f ≠ 1) (hs : IsSimple B) (ht : HasPointOfOrder B ℓ) :
    ∃ (D : FieldFactor N) (a : PrimaryIsogeny D ℓ) (v : D.A.group ⟶ B.group),
      Surjective v.hom.hom.left ∧ Nontrivial (onPoints a.h).ker ∧
      ∀ (r : ℕ) (σ : Submission.Lib.PrimaryHeckeDescent.Galois),
        (∀ x : geometricGroup N.J, ℓ • x = 0 →
          galois N.J σ (galois N.J σ x) + r • x = N.action (N.op r) (galois N.J σ x)) →
        D.character.rangeRestrict (N.op r) - (1+r : ℕ) ∈ a.prime := by
  have := EisensteinIndex.finite_rational_rank N
  obtain ⟨h,he,-⟩ := simple_quotient_of_chart (infinityQ p) N.abel N.universal f
    (pointed_pullSection genericInclusion (infinity p) f hf) hn hs
  have hne : h.hom.hom ≠ 1 := fun c ↦ hn (he.symm.trans (c ▸ comp_one N.abel))
  obtain ⟨H'⟩ := exists_fieldSupport N h hne
  obtain ⟨D⟩ := exists_realization H'
  let S := {r : ℕ | ∃ σ : GoodResidualField.Galois, ∀ x : geometricGroup N.J, ℓ • x = 0 →
    galoisOnPoints N.J σ (galoisOnPoints N.J σ x) + r • x = N.action (N.op r) (galoisOnPoints N.J σ x)}
  obtain ⟨a,hak,hS⟩ := exists_primary D hℓ hs ht S (fun _ hr ↦ hr)
  exact ⟨fieldFactor D,a,D.toTarget,surjective_target D hs,hak,fun r σ hσ ↦ hS r ⟨σ,hσ⟩⟩
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.PrimaryFactorConstruction
