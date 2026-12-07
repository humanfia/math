import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Finiteness.Descent
import Submission.Obl.Mazur__abelian_hom_connected_finite_factor.FiniteAlgebra
namespace Submission.Obl.Mazur__pointed_curve_smooth_abel_sum
open scoped TensorProduct
/-- Frobenius on a finite type algebra over a perfect field is finite. -/
theorem finite_iterateFrobenius (k R : Type*) [Field k] [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] (p n : ℕ) [ExpChar k p] [ExpChar R p] [PerfectRing k p] :
    (iterateFrobenius R p n).Finite := by
  apply RingHom.finite_iff_isIntegral_and_finiteType.mpr
  constructor
  · intro x
    let f := iterateFrobenius R p n
    let := f.toAlgebra
    exact (isIntegral_algebraMap (x := x)).of_pow (expChar_pow_pos R p n)
  · apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap k R)
    rw [← RingHom.iterateFrobenius_comm]
    exact (RingHom.finiteType_algebraMap.mpr inferInstance).comp
      (RingHom.FiniteType.of_surjective _ (bijective_iterateFrobenius k p n).surjective)
/-- An injective map into a finite algebra over a Noetherian ring detects finiteness. -/
private theorem finite_of_injective_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [IsNoetherianRing R] (f : R →+* S) (g : S →+* T) (hg : Function.Injective g)
    (h : (g.comp f).Finite) : f.Finite := by
  algebraize [f, g, g.comp f]
  exact Module.Finite.of_injective (IsScalarTower.toAlgHom R S T).toLinearMap hg
/-- For a normal Noetherian domain with finite Frobenius, the integral closure
in every finite extension of its fraction field is finite. -/
theorem finite_integralClosure_of_finite_frobenius
    (R F L : Type*) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R]
    [Field F] [Field L] [Algebra R F] [IsFractionRing R F] [Algebra F L] [Algebra R L]
    [IsScalarTower R F L] [FiniteDimensional F L] (p : ℕ) [ExpChar R p]
    (h : ∀ n, (iterateFrobenius R p n).Finite) : Module.Finite R (integralClosure R L) := by
  let D := separableClosure F L
  have : ExpChar F p := expChar_of_injective_ringHom (IsFractionRing.injective R F) p
  have : ExpChar D p := expChar_of_injective_ringHom (algebraMap F D).injective p
  have : IsScalarTower R D L := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R F D, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  let n := IsPurelyInseparable.exponent D L
  let φ := IsPurelyInseparable.iterateFrobenius D L p (le_refl n)
  have hφ (x : L) : algebraMap D L (φ x) = x ^ p ^ n :=
    IsPurelyInseparable.algebraMap_iterateFrobenius D p (le_refl n) x
  let ψ : integralClosure R L →+* integralClosure R D :=
    ((φ.comp (integralClosure R L).val.toRingHom).codRestrict _ fun x => by
      apply IsIntegral.tower_bot (algebraMap D L).injective
      change IsIntegral R (algebraMap D L (φ x.val))
      rw [hφ]
      exact x.property.pow _)
  have hψ : Function.Injective ψ := fun x y e => Subtype.ext (φ.injective (congrArg Subtype.val e))
  have hc : ψ.comp (algebraMap R (integralClosure R L)) =
      (algebraMap R (integralClosure R D)).comp (iterateFrobenius R p n) := by
    ext1 r
    apply Subtype.ext
    apply (algebraMap D L).injective
    change algebraMap D L (φ (algebraMap R L r)) =
      algebraMap D L (algebraMap R D (r ^ p ^ n))
    rw [hφ, ← IsScalarTower.algebraMap_apply, map_pow]
  have := IsIntegralClosure.isNoetherian R F D (integralClosure R D)
  apply RingHom.finite_algebraMap.mp
  apply finite_of_injective_comp _ ψ hψ
  rw [hc]
  exact (RingHom.finite_algebraMap.mpr (inferInstance : Module.Finite R (integralClosure R D))).comp
    (h n)
/-- Specializing a domain at a closed point of the generic fiber embeds its
integral part in the integral closure in a finite extension. -/
private theorem finite_closure_in_finiteType_algebra (P B : Type*) [CommRing P] [IsDomain P]
    [IsIntegrallyClosed P] [IsNoetherianRing P] [CommRing B] [IsDomain B] [Algebra P B]
    [Algebra.FiniteType P B] (hinj : Function.Injective (algebraMap P B))
    (p : ℕ) [ExpChar P p] (hF : ∀ n, (iterateFrobenius P p n).Finite) :
    Module.Finite P (integralClosure P B) := by
  let F := FractionRing P
  let T := F ⊗[P] B
  have : Nontrivial T := (Algebra.TensorProduct.includeLeft_injective
    (S := F) hinj).nontrivial
  obtain ⟨m, hm⟩ := Ideal.exists_maximal T
  let L := T ⧸ m
  let : Field L := Ideal.Quotient.field m
  have : Module.Finite F L := finite_of_finite_type_of_isJacobsonRing F L
  have := finite_integralClosure_of_finite_frobenius P F L p hF
  let g : B →ₐ[P] L := (Ideal.Quotient.mkₐ P m).comp Algebra.TensorProduct.includeRight
  have hi : Function.Injective (algebraMap P L) := by
    rw [IsScalarTower.algebraMap_eq P F L]
    exact (algebraMap F L).injective.comp (IsFractionRing.injective P F)
  let ψ := g.mapIntegralClosure
  let := ψ.toRingHom.toAlgebra
  have : IsScalarTower P (integralClosure P B) (integralClosure P L) :=
    IsScalarTower.of_algebraMap_eq' ψ.comp_algebraMap.symm
  have hi' : Function.Injective (algebraMap P (integralClosure P L)) :=
    fun _ _ h => hi (congrArg Subtype.val h)
  exact Module.Finite.of_injective ψ.toLinearMap <| Algebra.IsAlgebraic.injective_tower_top (integralClosure P B) hi'
/-- Over a perfect field the relative integral closure of an affine variety
in a dominant affine variety of finite type is module finite. -/
theorem finite_integralClosure_of_perfect (k R B : Type*) [Field k] [PerfectField k]
    [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    [CommRing B] [IsDomain B] [Algebra R B] [Algebra.FiniteType R B]
    (hinj : Function.Injective (algebraMap R B)) : Module.Finite R (integralClosure R B) := by
  have : Nontrivial R := (algebraMap R B).domain_nontrivial
  obtain ⟨d, φ, hφ, hfin⟩ := exists_finite_inj_algHom_of_fg k R
  let P := MvPolynomial (Fin d) k
  let := φ.toRingHom.toAlgebra
  let := ((algebraMap R B).comp φ.toRingHom).toAlgebra
  have : IsScalarTower P R B := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Finite P R := hfin
  have : Algebra.FiniteType P B := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  obtain ⟨p, hp⟩ := ExpChar.exists k
  have : ExpChar P p := expChar_of_injective_ringHom (MvPolynomial.C_injective (Fin d) k) p
  have h := finite_closure_in_finiteType_algebra P B (hinj.comp hφ) p
    (fun n => finite_iterateFrobenius k P p n)
  rw [Submission.Obl.Mazur__abelian_hom_connected_finite_factor.integralClosure_eq_restrictScalars P R B] at h
  have : Module.Finite P (integralClosure R B) := h
  exact Module.Finite.of_restrictScalars_finite P R _
/-- For a geometrically integral affine source, finiteness of the relative
integral closure descends from a perfect extension of the ground field. -/
theorem finite_integralClosure_of_geometric_domain (k L R B : Type*) [Field k] [Field L]
    [Algebra k L] [PerfectField L] [CommRing R] [CommRing B] [Algebra k R] [Algebra R B]
    [Algebra k B] [IsScalarTower k R B] [Algebra.FiniteType k R]
    [Algebra.FiniteType R B] [IsDomain (L ⊗[k] B)] (hinj : Function.Injective (algebraMap R B)) :
    Module.Finite R (integralClosure R B) := by
  let T := R ⊗[k] L
  let : Algebra L T := Algebra.TensorProduct.rightAlgebra
  have : Algebra.FiniteType L T :=
    Algebra.FiniteType.equiv inferInstance (Algebra.TensorProduct.commRight k L R)
  let S := T ⊗[R] B
  let e := ((Algebra.TensorProduct.comm R T B).toRingEquiv.trans
    (Algebra.TensorProduct.cancelBaseChange k R R B L).toRingEquiv).trans
    (Algebra.TensorProduct.comm k B L).toRingEquiv
  have : IsDomain S := e.injective.isDomain _
  have := finite_integralClosure_of_perfect L T S (Algebra.TensorProduct.includeLeft_injective (S := T) hinj)
  have := Algebra.FiniteType.isNoetherianRing L T
  have : Module.Finite T (T ⊗[R] integralClosure R B) :=
    Module.Finite.of_injective (TensorProduct.toIntegralClosure R T B).toLinearMap
      TensorProduct.toIntegralClosure_injective_of_flat
  exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat T
end Submission.Obl.Mazur__pointed_curve_smooth_abel_sum
