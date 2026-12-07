import Mathlib
import Submission.Obl.Mazur__abelian_hom_connected_finite_factor.FiniteAlgebra
namespace Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.FiniteNormalization
open Submission.Obl.Mazur__abelian_hom_connected_finite_factor
open IsLocalRing
set_option backward.isDefEq.respectTransparency false
universe u
noncomputable section
section Localization
variable {A B A' B' : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [CommRing A'] [CommRing B'] [Algebra A A'] [Algebra B B']
    [Algebra A B'] [Algebra A' B'] [IsScalarTower A B B'] [IsScalarTower A A' B']
private def mapClosure : integralClosure A B →ₐ[A] integralClosure A' B' where
  toFun x := ⟨algebraMap B B' x, (x.property.map (IsScalarTower.toAlgHom A B B')).tower_top⟩
  map_one' := Subtype.ext (map_one _)
  map_zero' := Subtype.ext (map_zero _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  commutes' a := Subtype.ext (IsScalarTower.algebraMap_apply A B B' a).symm
private theorem closureLocalization (r : A) [IsLocalization.Away r A']
    [IsLocalization.Away (algebraMap A B r) B'] :
    letI := (mapClosure (A := A) (B := B) (A' := A') (B' := B')).toRingHom.toAlgebra
    IsLocalization.Away (algebraMap A (integralClosure A B) r) (integralClosure A' B') := by
  let f := mapClosure (A := A) (B := B) (A' := A') (B' := B')
  let := f.toRingHom.toAlgebra
  have : IsScalarTower (integralClosure A B) (integralClosure A' B') B' :=
    ⟨fun x y z ↦ by
      change (algebraMap B B' x.val * y.val) * z = x.val • (y.val * z)
      rw [Algebra.smul_def, mul_assoc]⟩
  have : IsScalarTower A (integralClosure A B) (integralClosure A' B') :=
    IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  exact IsLocalization.Away.integralClosure r
private theorem finite_localized_closure (r : A) [IsLocalization.Away r A']
    [IsLocalization.Away (algebraMap A B r) B'] [Module.Finite A (integralClosure A B)] :
    Module.Finite A' (integralClosure A' B') := by
  let f := mapClosure (A := A) (B := B) (A' := A') (B' := B')
  let := f.toRingHom.toAlgebra
  have : IsScalarTower A (integralClosure A B) (integralClosure A' B') :=
    IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  have := closureLocalization (B := B) (A' := A') (B' := B') r
  exact Module.Finite.of_isLocalization A (integralClosure A B) (.powers r)
private theorem finite_awayMap_closure (r : A) [IsLocalization.Away r A']
    [IsLocalization.Away (algebraMap A B r) B'] [Module.Finite A' (integralClosure A' B')] :
    (Localization.awayMap (algebraMap A (integralClosure A B)) r).Finite := by
  let f := mapClosure (A := A) (B := B) (A' := A') (B' := B')
  let := f.toRingHom.toAlgebra
  let e := IsLocalization.algEquiv (.powers r) (Localization.Away r) A'
  have := closureLocalization (B := B) (A' := A') (B' := B') r
  let d := IsLocalization.algEquiv (.powers (algebraMap A (integralClosure A B) r))
    (integralClosure A' B') (Localization.Away (algebraMap A (integralClosure A B) r))
  let h := d.toRingHom.comp ((algebraMap A' (integralClosure A' B')).comp e.toRingHom)
  have he : h = Localization.awayMap (algebraMap A (integralClosure A B)) r := by
    apply IsLocalization.ringHom_ext (.powers r)
    ext a
    change d (algebraMap A' _ (e (algebraMap A _ a))) = _
    rw [e.commutes]
    rw [← IsScalarTower.algebraMap_apply A A' (integralClosure A' B'), ← f.commutes]
    rw [show f (algebraMap A (integralClosure A B) a) =
      algebraMap (integralClosure A B) (integralClosure A' B') _ from rfl, d.commutes]
    simp [Localization.awayMap, IsLocalization.Away.map]
  rw [← he]
  exact (RingHom.Finite.of_surjective _ d.surjective).comp
    (RingHom.finite_algebraMap.mpr inferInstance |>.comp (RingHom.Finite.of_surjective _ e.surjective))
end Localization
private theorem scalarTower_away (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (r : R) :
    let := (Localization.awayMap (algebraMap R S) r).toAlgebra
    IsScalarTower R (Localization.Away r) (Localization.Away (algebraMap R S r)) := by
  let := (Localization.awayMap (algebraMap R S) r).toAlgebra
  apply IsScalarTower.of_algebraMap_eq
  intro x
  change algebraMap S (Localization.Away (algebraMap R S r)) (algebraMap R S x) =
    Localization.awayMap (algebraMap R S) r (algebraMap R _ x)
  simp [Localization.awayMap, IsLocalization.Away.map]
private theorem finite_closure_tower (P T B : Type u) [CommRing P] [CommRing T] [CommRing B]
    [Algebra P T] [Algebra T B] [Algebra P B] [IsScalarTower P T B]
    [Algebra.IsIntegral P T] (h : Module.Finite P (integralClosure P B)) :
    Module.Finite T (integralClosure T B) := by
  rw [integralClosure_eq_restrictScalars P T B] at h
  have : Module.Finite P (integralClosure T B) := h
  exact Module.Finite.of_restrictScalars_finite P T _
private theorem finite_of_local_chart (T A B : Type u) [CommRing T] [CommRing A] [CommRing B]
    [Algebra T A] [Algebra A B] [Algebra T B] [IsScalarTower T A B]
    [Module.Finite T (integralClosure T B)] (r : T)
    (hb : Function.Bijective (Localization.awayMap (algebraMap T A) r)) :
    (Localization.awayMap (algebraMap A (integralClosure A B)) (algebraMap T A r)).Finite := by
  let a := algebraMap T A r
  let A' := Localization.Away a
  let B' := Localization.Away (algebraMap A B a)
  let : Algebra A' B' := (Localization.awayMap (algebraMap A B) a).toAlgebra
  have : IsScalarTower A A' B' := scalarTower_away A B a
  let e : Localization.Away r ≃ₐ[T] A' := AlgEquiv.ofBijective
    (Localization.awayMapₐ (Algebra.ofId T A) r) hb
  have : IsLocalization.Away r A' := IsLocalization.isLocalization_of_algEquiv _ e
  have : IsScalarTower T B B' := inferInstance
  have : IsScalarTower T A' B' := IsScalarTower.of_algebraMap_eq fun x ↦ by
    change algebraMap B B' (algebraMap T B x) = algebraMap A' B' (algebraMap A A' (algebraMap T A x))
    rw [IsScalarTower.algebraMap_apply T A B, ← IsScalarTower.algebraMap_apply A B B',
      ← IsScalarTower.algebraMap_apply A A' B']
  have : IsLocalization.Away (algebraMap T B r) B' := by
    rw [IsScalarTower.algebraMap_apply T A B]; infer_instance
  have : Module.Finite A' (integralClosure A' B') :=
    finite_localized_closure (B := B) r
  exact finite_awayMap_closure (A' := A') (B' := B') a
section Charts
variable {R A : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
    [CommRing A] [IsDomain A] [Algebra R A] [Algebra.FiniteType R A]
omit [CharZero R] in
/-- Lifting a Noether normalization of the closed fiber gives an injective
polynomial chart which is quasi-finite at every prime on that fiber. -/
private theorem closed_chart {π : R} (hπ : Irreducible π)
    (hRA : Function.Injective (algebraMap R A)) (p : Ideal A) [p.IsPrime]
    (hπp : algebraMap R A π ∈ p) :
    ∃ (n : ℕ) (f : MvPolynomial (Fin n) R →ₐ[R] A), Function.Injective f ∧
      letI := f.toRingHom.toAlgebra
      Algebra.WeaklyQuasiFiniteAt (MvPolynomial (Fin n) R) p := by
  let J := (maximalIdeal R).map (algebraMap R A)
  have hJ : J = Ideal.span {algebraMap R A π} := by
    simp [J, hπ.maximalIdeal_eq, Ideal.map_span]
  have hJp : J ≤ p := by rwa [hJ, Ideal.span_singleton_le_iff_mem]
  have : Nontrivial (A ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top ‹p.IsPrime›.ne_top hJp)
  let k := ResidueField R
  let : Algebra k (A ⧸ J) := Ideal.Quotient.algebraQuotientOfLEComap (p := maximalIdeal R) (P := J)
    (Ideal.le_comap_map : maximalIdeal R ≤ J.comap (algebraMap R A))
  have : IsScalarTower R k (A ⧸ J) := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.FiniteType R (A ⧸ J) := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have := Algebra.FiniteType.of_restrictScalars_finiteType R k (A ⧸ J)
  obtain ⟨n, g, hg, hgfin⟩ := exists_finite_inj_algHom_of_fg k (A ⧸ J)
  choose v hv using fun i : Fin n ↦ Ideal.Quotient.mk_surjective (g (MvPolynomial.X i))
  let P := MvPolynomial (Fin n) R
  let f : P →ₐ[R] A := MvPolynomial.aeval v
  let φ : P →+* MvPolynomial (Fin n) k := MvPolynomial.map (residue R)
  have square : (Ideal.Quotient.mk J).comp f.toRingHom = g.toRingHom.comp φ := by
    apply MvPolynomial.ringHom_ext'
    · ext x
      change Ideal.Quotient.mk J (f (MvPolynomial.C x)) = g (φ (MvPolynomial.C x))
      rw [show f (MvPolynomial.C x) = algebraMap R A x from f.commutes _,
        show φ (MvPolynomial.C x) = MvPolynomial.C (residue R x) from MvPolynomial.map_C ..]
      exact (g.commutes (residue R x)).symm
    · intro i
      change (Ideal.Quotient.mk J) (f (.X i)) = g (φ (.X i))
      rw [show f (.X i) = v i from MvPolynomial.aeval_X v i,
        show φ (.X i) = .X i from MvPolynomial.map_X ..]
      exact hv i
  have hzero {a : P} (ha : f a = 0) : MvPolynomial.C π ∣ a := by
    apply (MvPolynomial.C_dvd_iff_map_hom_eq_zero (residue R) π (fun r ↦ by
      rw [residue_eq_zero_iff, hπ.maximalIdeal_eq, Ideal.mem_span_singleton]) a).mpr
    apply hg
    rw [map_zero]
    exact (DFunLike.congr_fun square a).symm.trans (by simp [ha])
  have hfinj : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    by_contra hne
    have hC := (MvPolynomial.prime_C_iff (Fin n)).mpr hπ.prime
    obtain ⟨b, hab, hnd⟩ := (hC.finiteMultiplicity_iff_ne_zero.mpr hne).exists_eq_pow_mul_and_not_dvd
    apply hnd (hzero ?_)
    rw [hab, map_mul, map_pow, mul_eq_zero] at ha
    exact ha.resolve_left (pow_ne_zero _ (by rw [show f (MvPolynomial.C π) = _ from f.commutes π]; exact (map_ne_zero_iff _ hRA).mpr hπ.ne_zero))
  refine ⟨n, f, hfinj, ?_⟩
  let := f.toRingHom.toAlgebra
  have hfin : ((Ideal.Quotient.mk J).comp (algebraMap P A)).Finite := by
    rw [show algebraMap P A = f.toRingHom from rfl, square]
    exact RingHom.Finite.comp (g := g.toRingHom) (f := φ) hgfin (RingHom.Finite.of_surjective φ (MvPolynomial.map_surjective _ (residue_surjective (R := R))))
  let I := (p.under P).map (algebraMap P A)
  have hJI : J ≤ I := by
    rw [hJ, Ideal.span_singleton_le_iff_mem]
    rw [← f.commutes π]
    exact Ideal.mem_map_of_mem (algebraMap P A) (I := p.under P) (x := MvPolynomial.C π)
      (by change f (MvPolynomial.C π) ∈ p; rwa [show f (MvPolynomial.C π) = _ from f.commutes π])
  have hfin' : ((Ideal.Quotient.mk I).comp (algebraMap P A)).Finite := by
    exact (RingHom.Finite.of_surjective _ (Ideal.Quotient.factor_surjective hJI)).comp hfin
  have : Module.Finite P (A ⧸ I) := RingHom.finite_algebraMap.mp hfin'
  infer_instance
variable {B : Type u} [CommRing B] [IsDomain B] [Algebra A B] [Algebra.FiniteType A B]
open scoped nonZeroDivisors
omit [IsDomain A] in
private theorem finite_on_generic (hRA : Function.Injective (algebraMap R A))
    (hAB : Function.Injective (algebraMap A B)) {π : R} (hπ : Irreducible π) :
    (Localization.awayMap (algebraMap A (integralClosure A B)) (algebraMap R A π)).Finite := by
  let K := Localization.Away π
  have : IsFractionRing R K := by
    apply IsLocalization.of_le_of_exists_dvd (.powers π) _
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hπ.ne_zero))
    intro t ht
    obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible
      (mem_nonZeroDivisors_iff_ne_zero.mp ht) hπ
    exact ⟨_, ⟨n, rfl⟩, hn.dvd⟩
  let : Field K := IsFractionRing.toField R
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective R K)
  let a := algebraMap R A π
  let A' := Localization.Away a
  let B' := Localization.Away (algebraMap A B a)
  let : Algebra K A' := (Localization.awayMap (algebraMap R A) π).toAlgebra
  let : Algebra A' B' := (Localization.awayMap (algebraMap A B) a).toAlgebra
  have : IsScalarTower R K A' := scalarTower_away R A π
  have : IsScalarTower A A' B' := scalarTower_away A B a
  have : IsDomain B' := IsLocalization.Away.isDomain B' ((map_ne_zero_iff _ hAB).mpr
    ((map_ne_zero_iff _ hRA).mpr hπ.ne_zero))
  have : Algebra.FiniteType R A' := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have : Algebra.FiniteType A B' := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  have := Algebra.FiniteType.of_restrictScalars_finiteType R K A'
  have := Algebra.FiniteType.of_restrictScalars_finiteType A A' B'
  have := finite_integralClosure_of_finiteType_field K A' B'
  exact finite_awayMap_closure (A' := A') (B' := B') a
private theorem finite_near_closed (hRA : Function.Injective (algebraMap R A))
    (hAB : Function.Injective (algebraMap A B)) {π : R} (hπ : Irreducible π)
    (p : Ideal A) [p.IsPrime] (hp : algebraMap R A π ∈ p) :
    ∃ r ∉ p, (Localization.awayMap (algebraMap A (integralClosure A B)) r).Finite := by
  obtain ⟨n, f, hf, hq⟩ := closed_chart hπ hRA p hp
  let P := MvPolynomial (Fin n) R
  let : Algebra P A := f.toRingHom.toAlgebra
  let : Algebra P B := ((algebraMap A B).comp f.toRingHom).toAlgebra
  have : IsScalarTower R P A := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  have : IsScalarTower P A B := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.WeaklyQuasiFiniteAt P p := hq
  have := Algebra.FiniteType.of_restrictScalars_finiteType R P A
  have : Algebra.FiniteType P B := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have hfin := finite_integralClosure_over_normal P B (hAB.comp hf)
  obtain ⟨T, hT, r, hr, hb⟩ := Algebra.QuasiFiniteAt.exists_fg_and_exists_notMem_and_awayMap_bijective
    (R := P) p
  have : Module.Finite P T := Module.Finite.of_fg hT
  let : Algebra T B := T.toAlgebra
  have : IsScalarTower P T B := T.isScalarTower_mid
  have hTfin := finite_closure_tower P T B hfin
  exact ⟨r, hr, finite_of_local_chart T A B r hb⟩
/-- Integral elements form a finite module in a tower of finite type domains
over a DVR of fraction characteristic zero. -/
theorem finite_integralClosure_of_injective (hRA : Function.Injective (algebraMap R A))
    (hAB : Function.Injective (algebraMap A B)) : Module.Finite A (integralClosure A B) := by
  let f := algebraMap A (integralClosure A B)
  let U := {r : A | (Localization.awayMap f r).Finite}
  apply RingHom.finite_algebraMap.mp (RingHom.finite_ofLocalizationSpan f U ?_ fun r ↦ r.property)
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  by_contra h
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ h
  have hsub := Ideal.span_le.mp hle
  have hπp := hsub (a := algebraMap R A π) (finite_on_generic hRA hAB hπ)
  obtain ⟨r, hr, hf⟩ := finite_near_closed hRA hAB hπ p hπp
  exact hr (hsub hf)
end Charts
/-- Finiteness of the relative integral closure also allows a non-dominant
map of affine schemes. Its image algebra embeds in the source domain. -/
theorem finite_integralClosure (R A B : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CharZero R] [CommRing A] [CommRing B] [IsDomain B]
    [Algebra R A] [Algebra A B] [Algebra.FiniteType R A] [Algebra.FiniteType A B]
    (hinj : Function.Injective ((algebraMap A B).comp (algebraMap R A))) :
    Module.Finite A (integralClosure A B) := by
  let I := RingHom.ker (algebraMap A B)
  let T := A ⧸ I
  let i := RingHom.kerLift (algebraMap A B)
  let : Algebra T B := i.toAlgebra
  have : IsScalarTower A T B := IsScalarTower.of_algebraMap_eq' rfl
  have : IsDomain T := Function.Injective.isDomain i (RingHom.kerLift_injective _)
  have : Algebra.FiniteType R T := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have := Algebra.FiniteType.of_restrictScalars_finiteType A T B
  have hRT : Function.Injective (algebraMap R T) :=
    Function.Injective.of_comp (f := i) hinj
  have := finite_integralClosure_of_injective hRT (RingHom.kerLift_injective (algebraMap A B))
  rw [integralClosure_eq_restrictScalars A T B]
  exact Module.Finite.trans (R := A) T (integralClosure T B)
end
end Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.FiniteNormalization
