import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.LocalHecke
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.DivisionPoints
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.DivisionFieldFlag
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.GoodHeckeModel
open CategoryTheory AlgebraicGeometry Limits MonObj NumberField IsDedekindDomain
open Submission.Lib.GeometricDivisors Submission.Lib.PointedAlbanese
open Submission.Lib.PrimeEisensteinQuotient Submission.Lib.PrimaryHeckeDescent
open PointTransport DivisionPoints DivisionFieldRelations
open scoped CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} (M : Model p)
/-- A good integral model marked by its identification with the rational Jacobian.
Its integral operator reduces to the Frobenius correspondence. -/
structure Reduction (r : ℕ) [Fact r.Prime] where
  R : Type
  [ring : CommRing R]
  [localization : IsLocalization.AtPrime R (Ideal.span {(r : ℤ)})]
  inc : R →+* ℚ
  red : R →+* ZMod r
  J : AbelianScheme (Spec (.of R))
  e : (baseChange (sp inc) J).group ≅ M.J.group
  T : J.group ⟶ J.group
  realizes : M.action (M.op r) = onPoints
    (e.inv ≫ (Over.pullback (sp inc)).mapGrp.map T ≫ e.hom)
  equation : SpecialFiberEquation.Equation (sp red) J T
attribute [local instance] Reduction.ring Reduction.localization
variable {M} {E : Type} [Field E] [NumberField E] (Q : HeightOneSpectrum (𝓞 E))
local instance prime : Fact (ArithmeticFrobenius.r Q).Prime := ⟨Nat.absNorm_under_prime Q.asIdeal⟩
variable (D : Reduction M (ArithmeticFrobenius.r Q))
local instance placeLocalization : IsLocalization.AtPrime D.R (Q.asIdeal.under ℤ) :=
  by
    let I : Ideal ℤ := Ideal.span {(ArithmeticFrobenius.r Q : ℤ)}
    have e : I = Q.asIdeal.under ℤ := Int.ideal_span_absNorm_eq_self _
    have : I.primeCompl = (Q.asIdeal.under ℤ).primeCompl := by
      ext a
      simp only [Ideal.mem_primeCompl_iff, e]
    change IsLocalization (Q.asIdeal.under ℤ).primeCompl D.R
    rw [← this]
    exact D.localization
private theorem tower : sp (algebraMap ℚ E) ≫ sp D.inc = LocalHecke.placeGen Q D.R := by
  change sp _ ≫ sp _ = sp _ ≫ sp _
  rw [sp_comp,sp_comp]
  exact congrArg sp (ArithmeticFrobenius.comp_eq Q _ _)
/-- Evaluate an E-point on the integral model via its given generic marking. -/
def view : (domain E ⟶ M.J.group.X) →* (Over.mk (LocalHecke.placeGen Q D.R) ⟶ D.J.group.X) :=
  (projectedGroup _ _ _ (tower Q D) D.J.group.X).toMonoidHom.comp
    (IsMonHom.monoidHom D.e.inv.hom.hom _)
theorem view_injective : Function.Injective (view Q D) := by
  apply (projectedGroup _ _ _ (tower Q D) D.J.group.X).injective.comp
  let e := (Grp.forget _).mapIso D.e
  exact fun x y h ↦ (cancel_mono e.inv).mp h
theorem view_conjugate (g : Gal(E/ℚ)) (y : domain E ⟶ M.J.group.X) :
    view Q D (conjugate M.J g y) = LocalHecke.genericFrob Q D.R D.J g (view Q D y) := by
  apply Over.OverMorphism.ext
  change ((sp g.toRingHom ≫ y.left) ≫ D.e.inv.hom.hom.left) ≫ _ =
    sp g.toRingHom ≫ (y.left ≫ D.e.inv.hom.hom.left) ≫ _
  simp only [Category.assoc]
def hecke {r : ℕ} [Fact r.Prime] (D : Reduction M r) : M.J.group ⟶ M.J.group :=
  D.e.inv ≫ (Over.pullback (sp D.inc)).mapGrp.map D.T ≫ D.e.hom
theorem view_hecke (y : domain E ⟶ M.J.group.X) :
    view Q D (y ≫ (hecke D).hom.hom) = view Q D y ≫ D.T.hom.hom := by
  have he : (hecke D).hom.hom ≫ D.e.inv.hom.hom =
      D.e.inv.hom.hom ≫ (Over.pullback (sp D.inc)).map D.T.hom.hom := by
    exact congrArg (fun t ↦ (Grp.forget _).map t)
      (show hecke D ≫ D.e.inv = D.e.inv ≫ (Over.pullback (sp D.inc)).mapGrp.map D.T from
        by simp [hecke])
  apply Over.OverMorphism.ext
  change ((y.left ≫ (hecke D).hom.hom.left) ≫ D.e.inv.hom.hom.left) ≫ _ =
    ((y.left ≫ D.e.inv.hom.hom.left) ≫ _) ≫ _
  have h := congrArg Over.Hom.left he
  change (hecke D).hom.hom.left ≫ _ = _ ≫ ((Over.pullback (sp D.inc)).map D.T.hom.hom).left at h
  have ht : ((Over.pullback (sp D.inc)).map D.T.hom.hom).left ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ D.T.hom.hom.left := pullback.lift_fst ..
  simp only [Category.assoc]
  rw [← Category.assoc (hecke D).hom.hom.left, h, Category.assoc, ht]
variable {ℓ : ℕ}
theorem field_equation (hℓ : ℓ.Prime)
    (hgood : ArithmeticFrobenius.r Q ∉ insert ℓ (discr E).natAbs.primeFactors)
    {g : Gal(E/ℚ)} (hg : IsArithFrobAt ℤ g Q.asIdeal)
    (y : domain E ⟶ M.J.group.X) (hy : y^ℓ = 1) :
    let F := conjugate M.J g
    F (F y) * y^(ArithmeticFrobenius.r Q) = F y ≫ (hecke D).hom.hom := by
  apply view_injective Q D
  dsimp only
  rw [map_mul, map_pow, view_hecke, view_conjugate, view_conjugate]
  exact LocalHecke.generic_equation Q D.R D.J D.T hg hℓ hgood D.red D.equation (view Q D y)
    (by rw [← map_pow,hy,map_one])
local instance (E : DivisionField) : NumberField E where
  to_charZero := inferInstance
  to_finiteDimensional := FiniteGaloisIntermediateField.finiteDimensional E
theorem geometric_equation (s : Split M.J ℓ) (hℓ : ℓ.Prime)
    (P : HeightOneSpectrum (𝓞 s.E)) (D : Reduction M (ArithmeticFrobenius.r P))
    (hgood : ArithmeticFrobenius.r P ∉ insert ℓ (discr s.E).natAbs.primeFactors)
    (σ : Galois) (hg : IsArithFrobAt ℤ (AlgEquiv.restrictNormalHom s.E σ) P.asIdeal)
    (x : geometricGroup M.J) (hx : ℓ • x = 0) :
    galois M.J σ (galois M.J σ x) + ArithmeticFrobenius.r P • x =
      M.action (M.op (ArithmeticFrobenius.r P)) (galois M.J σ x) := by
  obtain ⟨y,hy⟩ := s.rational x hx
  let F := conjugate M.J (AlgEquiv.restrictNormalHom s.E σ)
  let E := toGeom M.J s.E
  have hyord : y^ℓ = 1 := (toGeom_injective M.J s.E) (by rw [map_pow,hy,map_one]; exact hx)
  have compat (z : domain s.E ⟶ M.J.group.X) :
      E (F z) = (galois M.J σ (Additive.ofMul (E z))).toMul := toGeom_conjugate M.J s.E σ z
  have post : E (F y ≫ (hecke D).hom.hom) = E (F y) ≫ (hecke D).hom.hom :=
    Over.OverMorphism.ext (Category.assoc ..).symm
  have eqn := congrArg E (field_equation P D hℓ hgood hg y hyord)
  change E (F (F y) * y^_) = E (F y ≫ (hecke D).hom.hom) at eqn
  rw [map_mul,map_pow,post,compat,compat,hy] at eqn
  rw [D.realizes]
  exact eqn
/-- One finite set of exceptional primes for models with the marked correspondence. -/
def CofiniteReduction (M : Model p) : Prop :=
  ∃ bad : Finset ℕ, ∀ (r : ℕ) (hr : r.Prime), r ∉ bad →
    Nonempty (@Reduction p M r ⟨hr⟩)
theorem data_of_models (hM : CofiniteReduction M) (hℓ : ℓ.Prime) :
    Nonempty (Data M ℓ) := by
  classical
  obtain ⟨s⟩ := exists_split M.J hℓ
  obtain ⟨bad,hm⟩ := hM
  refine ⟨{ E := s.E, z := s.z, primitive := s.primitive, split := s.fixed,
            bad := bad ∪ insert ℓ (discr s.E).natAbs.primeFactors, frobenius := ?_ }⟩
  intro P r hb
  obtain ⟨D⟩ := hm r (Nat.absNorm_under_prime P.asIdeal) (fun h ↦ hb (Finset.mem_union_left _ h))
  exact geometric_equation s hℓ P D (fun h ↦ hb (Finset.mem_union_right _ h))
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.GoodHeckeModel
