import Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.NormalizationBounds
/-! Adapted from o035/x0177, commit da70c85, DvrNormalization.lean.
discrete valuation ring of characteristic zero. -/
namespace Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
open Algebra MvPolynomial IsLocalRing
private theorem finiteAway_of_injective {A M L N : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] (r : A) [CommRing L] [Algebra A L] [IsLocalization.Away r L]
    [AddCommGroup N] [Module A N] [Module L N] [IsScalarTower A L N] [IsNoetherian L N]
    (j : M →ₗ[A] N) (hj : Function.Injective j) : FiniteAway M r := by
  classical
  obtain ⟨t, ht, hs⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := L) (Set.range j)).mp
    (IsNoetherian.noetherian _)
  let s := j ⁻¹' (t : Set N)
  have hi : j '' s = t := Set.image_preimage_eq_of_subset ht
  refine ⟨Submodule.span A s, Submodule.fg_span (t.finite_toSet.preimage hj.injOn), fun x ↦ ?_⟩
  have hx : j x ∈ Submodule.span L (t : Set N) :=
    hs ▸ Submodule.subset_span (Set.mem_range_self x)
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := multiple_mem_span_of_mem_localization_span
    (Submonoid.powers r) L (t : Set N) (j x) hx
  change r ^ n • j x ∈ _ at hn
  rw [← hi, ← Submodule.map_span, ← j.map_smul] at hn
  obtain ⟨y, hy, he⟩ := hn
  exact ⟨n, hj he ▸ hy⟩
universe u
variable {R A B : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
  [CommRing A] [IsDomain A] [Algebra R A] [Algebra.FiniteType R A]
  [CommRing B] [IsDomain B] [Algebra A B] [Algebra.FiniteType A B]
omit [IsDomain A] in
open scoped nonZeroDivisors in
private theorem finiteAway_uniformizer {π : R} (hπ : Irreducible π)
    (hRA : Function.Injective (algebraMap R A)) (hAB : Function.Injective (algebraMap A B)) :
    FiniteAway (integralClosure A B) (algebraMap R A π) := by
  let r := algebraMap R A π
  let A' := Localization.Away r
  let B' := Localization.Away (algebraMap A B r)
  let K := FractionRing R
  have hr : r ≠ 0 := (map_ne_zero_iff _ hRA).mpr hπ.ne_zero
  have hr' : algebraMap A B r ≠ 0 := (map_ne_zero_iff _ hAB).mpr hr
  have : IsDomain B' := IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers (algebraMap A B r)) B' (by
    rw [Submonoid.powers_le]; exact mem_nonZeroDivisors_of_ne_zero hr')
  let : Algebra A' B' := (Localization.awayMap (algebraMap A B) r).toAlgebra
  have : IsScalarTower A A' B' := .of_algebraMap_eq' (by
    ext; simp [RingHom.algebraMap_toAlgebra, Localization.awayMap, IsLocalization.Away.map]
    apply IsScalarTower.algebraMap_apply)
  let φ : K →+* A' := IsLocalization.lift (M := R⁰) (g := algebraMap R A') fun s ↦ by
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (mem_nonZeroDivisors_iff_ne_zero.mp s.property) hπ
    rw [hu, map_mul, map_pow]
    exact (u.isUnit.map _).mul ((IsLocalization.Away.algebraMap_isUnit r).pow n)
  let : Algebra K A' := φ.toAlgebra
  have : IsScalarTower R K A' := .of_algebraMap_eq' (by
    ext; simp [RingHom.algebraMap_toAlgebra, φ])
  have : FiniteType R A' := .trans (S := A) inferInstance inferInstance
  have : FiniteType K A' := .of_restrictScalars_finiteType R _ _
  have : FiniteType A B' := .trans (S := B) inferInstance inferInstance
  have : FiniteType A' B' := .of_restrictScalars_finiteType A _ _
  have := Mazur__abelian_hom_connected_finite_factor.finite_integralClosure_of_finiteType_field K A' B'
  have := FiniteType.isNoetherianRing K A'
  let f := IsScalarTower.toAlgHom A B B'
  let j : integralClosure A B →ₗ[A] integralClosure A' B' := {
    toFun x := ⟨f x, (x.property.map f).tower_top⟩
    map_add' := fun _ _ ↦ Subtype.ext (map_add ..)
    map_smul' := fun _ _ ↦ Subtype.ext (map_smul f ..) }
  have hi : Function.Injective (algebraMap B B') := IsLocalization.injective _
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hr'))
  exact finiteAway_of_injective (L := A') r j (fun _ _ e ↦ Subtype.ext (hi (congrArg Subtype.val e)))
section SpecialFiber
set_option backward.isDefEq.respectTransparency false
/-- If a polynomial projection is injective modulo the uniformizer and the
target is torsion-free, repeated division by the uniformizer kills its kernel. -/
private theorem injective_lift_of_residue
    {R A : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing A] [IsDomain A] [Algebra R A]
    {n : ℕ} {π : R} (hπ : Irreducible π) (hreg : algebraMap R A π ≠ 0)
    (f : MvPolynomial (Fin n) R →ₐ[R] A)
    (h : ∀ x, f x = 0 → MvPolynomial.map (residue R) x = 0) :
    Function.Injective f := by
  let t : MvPolynomial (Fin n) R := C π
  let I := Ideal.span {t}
  have ht : ¬ IsUnit t := by
    intro ht
    exact hπ.not_isUnit (by simpa [t] using ht.map (constantCoeff (σ := Fin n)))
  have hdiv (x) (hx : f x = 0) : t ∣ x := by
    apply (C_dvd_iff_map_hom_eq_zero (residue R) π _ x).mpr (h x hx)
    intro r
    rw [← RingHom.mem_ker, ker_residue, (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ,
      Ideal.mem_span_singleton]
  have hft : f t ≠ 0 := by simpa [t] using hreg
  have hall (m : ℕ) (x) (hx : f x = 0) : x ∈ I ^ m := by
    induction m generalizing x with
    | zero => simp
    | succ m ih =>
      obtain ⟨y, rfl⟩ := hdiv x hx
      rw [map_mul] at hx
      exact (pow_succ' I m) ▸ Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton t))
        (ih y ((mul_eq_zero.mp hx).resolve_left hft))
  intro a b hab
  apply sub_eq_zero.mp
  have : a - b ∈ ⨅ m : ℕ, I ^ m := Ideal.mem_iInf.mpr fun m => hall m _ (by simp [hab])
  rwa [I.iInf_pow_eq_bot_of_isDomain (Ideal.span_singleton_ne_top ht), Ideal.mem_bot] at this
/-- Lift Noether normalization of the closed fiber and apply Zariski's
main theorem at a prime containing the uniformizer. -/
private theorem finite_closure_near_closed_fiber
    (R A B : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
    [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra R A] [Algebra A B] [Algebra.FiniteType R A] [Algebra.FiniteType A B]
    (hi : Function.Injective (algebraMap A B)) (π : R) (hπ : Irreducible π)
    (hreg : algebraMap R A π ≠ 0) (q : Ideal A) [q.IsPrime] (hq : algebraMap R A π ∈ q) :
    ∃ r ∉ q, FiniteAway (integralClosure A B) r := by
  let I := (maximalIdeal R).map (algebraMap R A)
  have hI : I = Ideal.span {algebraMap R A π} := by
    simp [I, (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ, Ideal.map_span]
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (Ideal.IsPrime.ne_top inferInstance : q ≠ ⊤) (hI ▸ q.span_singleton_le_iff_mem.mpr hq))
  let k := ResidueField R
  let : Algebra k (A ⧸ I) := Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  have : IsScalarTower R k (A ⧸ I) := .of_algebraMap_eq' rfl
  have : Algebra.FiniteType k (A ⧸ I) := Algebra.FiniteType.of_restrictScalars_finiteType R k _
  obtain ⟨n, g, hg, hgfin⟩ := exists_finite_inj_algHom_of_fg k (A ⧸ I)
  choose y hy using fun i => Ideal.Quotient.mk_surjective (g (X i))
  let P := MvPolynomial (Fin n) R
  let f : P →ₐ[R] A := aeval y
  let red : P →+* MvPolynomial (Fin n) k := MvPolynomial.map (residue R)
  have hc : (Ideal.Quotient.mk I).comp f.toRingHom = g.toRingHom.comp red := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change (Ideal.Quotient.mk I) (f (C a)) = g (red (C a))
      rw [show f (C a) = _ from f.commutes a]
      rw [show red (C a) = C (residue R a) from MvPolynomial.map_C _ _,
        show g (C (residue R a)) = _ from g.commutes _]
      rfl
    · intro i
      change (Ideal.Quotient.mk I) (f (X i)) = g (red (X i))
      rw [show f (X i) = y i from MvPolynomial.aeval_X y i]
      rw [show red (X i) = X i from MvPolynomial.map_X _ i]
      exact hy i
  have hf : Function.Injective f := by
    apply injective_lift_of_residue hπ hreg f
    intro x hx
    apply hg
    change (g.toRingHom.comp red) x = g 0
    rw [← hc]
    change (Ideal.Quotient.mk I) (f x) = g 0
    rw [hx, map_zero, map_zero]
  let := f.toRingHom.toAlgebra
  let := ((algebraMap A B).comp f.toRingHom).toAlgebra
  have : IsScalarTower P A B := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R P A := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  have : Algebra.FiniteType P A := Algebra.FiniteType.of_restrictScalars_finiteType R P A
  have hred : red.Finite := RingHom.Finite.of_surjective _ (MvPolynomial.map_surjective _
    (Ideal.Quotient.mk_surjective (I := maximalIdeal R)))
  have hfin : (algebraMap P (A ⧸ I)).Finite := by
    change ((Ideal.Quotient.mk I).comp f.toRingHom).Finite
    rw [hc]
    exact RingHom.Finite.comp (g := g.toRingHom) (f := red) hgfin hred
  let J := (q.under P).map (algebraMap P A)
  have hIJ : I ≤ J := by
    rw [hI, J.span_singleton_le_iff_mem]
    have hx : C π ∈ q.under P := by
      change f (C π) ∈ q
      rwa [show f (C π) = _ from f.commutes π]
    have hm : f (C π) ∈ J := Ideal.mem_map_of_mem _ hx
    rwa [show f (C π) = _ from f.commutes π] at hm
  have : Module.Finite P (A ⧸ J) := RingHom.finite_algebraMap.mp
    ((RingHom.Finite.of_surjective _ (Ideal.Quotient.factor_surjective hIJ)).comp hfin)
  have : Algebra.WeaklyQuasiFiniteAt P q := by
    unfold Algebra.WeaklyQuasiFiniteAt
    infer_instance
  have := Algebra.QuasiFiniteAt.of_weaklyQuasiFiniteAt (R := P) q
  exact finiteAway_of_quasiFiniteAt (P := P) (B := B) (hi.comp hf) q
end SpecialFiber
/-- Relative integral closure is finite for a tower of horizontal
finite-type domains over a DVR of characteristic zero. -/
theorem finite_integralClosure_of_finiteType_dvr_domain
    (hRA : Function.Injective (algebraMap R A)) (hAB : Function.Injective (algebraMap A B)) :
    Module.Finite A (integralClosure A B) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  apply finite_of_finiteAway
  intro q hq
  by_cases hm : algebraMap R A π ∈ q
  · exact finite_closure_near_closed_fiber R A B hAB π hπ
      ((map_ne_zero_iff _ hRA).mpr hπ.ne_zero) q hm
  · exact ⟨algebraMap R A π, hm, finiteAway_uniformizer hπ hRA hAB⟩
/-- A horizontal integral finite-type algebra has finite relative normalization
also over a base algebra with a kernel. -/
theorem finite_integralClosure_of_finiteType_dvr
    (R A B : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
    [CommRing A] [CommRing B] [IsDomain B] [Algebra R A] [Algebra A B]
    [Algebra.FiniteType R A] [Algebra.FiniteType A B]
    (hinj : Function.Injective ((algebraMap A B).comp (algebraMap R A))) :
    Module.Finite A (integralClosure A B) := by
  let D := A ⧸ RingHom.ker (algebraMap A B)
  let i := RingHom.kerLift (algebraMap A B)
  let := i.toAlgebra
  have hi : Function.Injective (algebraMap D B) := RingHom.kerLift_injective _
  have : IsDomain D := hi.isDomain
  have : IsScalarTower A D B := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.FiniteType D B := Algebra.FiniteType.of_restrictScalars_finiteType A D B
  have hinj' : Function.Injective (algebraMap R D) := by
    intro x y he
    exact hinj (congrArg (algebraMap D B) he)
  have := finite_integralClosure_of_finiteType_dvr_domain hinj' hi
  rw [Mazur__abelian_hom_connected_finite_factor.integralClosure_eq_restrictScalars A D B]
  exact Module.Finite.trans (R := A) D (integralClosure D B)
end Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
