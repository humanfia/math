import Mathlib
namespace Submission.Obl.Mazur__prime_level_chart_compactification
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct Polynomial
noncomputable section
/-- In a reduced Noetherian local ring with principal maximal ideal, a nonzero
element is a power of the generator times a unit. This prevents zero divisors. -/
theorem domain_of_reduced_of_principal_maximal (A : Type*) [CommRing A] [IsLocalRing A]
    [IsReduced A] [IsNoetherianRing A] (hp : (maximalIdeal A).IsPrincipal) : IsDomain A := by
  classical
  obtain ⟨t, ht : maximalIdeal A = Ideal.span {t}⟩ := hp
  by_cases ht0 : t = 0
  · have h : IsField A := isField_iff_maximalIdeal_eq.mpr (by simp [ht, ht0])
    let := h.toField
    infer_instance
  have factor (a : A) (ha : a ≠ 0) : ∃ (n : ℕ) (u : Aˣ), a = t^n * u := by
    have hsep := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal A) (maximalIdeal.isMaximal A).ne_top
    have H : ∃ n : ℕ, a ∉ maximalIdeal A ^ n := by
      by_contra! hall
      exact ha (show a ∈ (⊥ : Ideal A) by rw [← hsep]; exact Ideal.mem_iInf.mpr hall)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find H ≠ 0 from fun h =>
      (Nat.find_spec H) (by rw [h]; simp))
    have hmem : a ∈ maximalIdeal A ^ n := not_not.mp (Nat.find_min H (by omega))
    have hnot : a ∉ maximalIdeal A ^ (n+1) := by simpa only [hn] using Nat.find_spec H
    rw [ht, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem hnot
    obtain ⟨u, rfl⟩ := hmem
    have hu : IsUnit u := by
      by_contra h
      have hmu : u ∈ maximalIdeal A := h
      rw [ht, Ideal.mem_span_singleton] at hmu
      obtain ⟨v, rfl⟩ := hmu
      exact hnot ⟨v, by rw [pow_succ, mul_assoc]⟩
    exact ⟨n, hu.unit, by simp⟩
  refine @NoZeroDivisors.to_isDomain A _ _ ?_
  constructor
  intro x y h
  by_contra! hne
  obtain ⟨n, u, rfl⟩ := factor x hne.1
  obtain ⟨m, v, rfl⟩ := factor y hne.2
  have hpow : t^(n+m) * ((u*v : Aˣ) : A) = 0 := by
    simpa [pow_add, mul_mul_mul_comm, mul_comm, mul_assoc, mul_left_comm] using h
  exact ht0 (IsNilpotent.eq_zero ⟨_, (u*v).isUnit.mul_left_eq_zero.mp hpow⟩)
/-- An étale algebra over a domain is reduced, by passage to the fraction field. -/
theorem reduced_of_etale_domain (R A : Type*) [CommRing R] [IsDomain R]
    [CommRing A] [Algebra R A] [Algebra.Etale R A] : _root_.IsReduced A := by
  let F := FractionRing R
  have := Algebra.FormallyUnramified.isReduced_of_field F (F ⊗[R] A)
  apply isReduced_of_injective (Algebra.TensorProduct.includeRight : A →ₐ[R] F ⊗[R] A)
  exact Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective R F)
/-- An étale algebra over a polynomial line has local domains. -/
theorem domain_atPrime_of_standardSmoothCurve (K A : Type*) [Field K] [CommRing A]
    [Algebra K A] [Algebra.IsStandardSmoothOfRelativeDimension 1 K A]
    (q : Ideal A) [q.IsPrime] : IsDomain (Localization.AtPrime q) := by
  let R := MvPolynomial (Fin 1) K
  let e := MvPolynomial.uniqueAlgEquiv K (Fin 1)
  have : IsPrincipalIdealRing R := IsPrincipalIdealRing.of_surjective e.symm e.symm.surjective
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial 1 K A
  let := g.toRingHom.toAlgebra
  have : Algebra.Etale R A := hg
  have := reduced_of_etale_domain R A
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
  let p := q.under R
  let := Localization.AtPrime.algebraOfLiesOver p q
  have : Algebra.IsUnramifiedAt R q := Algebra.FormallyUnramified.comp R A _
  apply domain_of_reduced_of_principal_maximal
  rw [← Algebra.IsUnramifiedAt.map_eq R p q]
  infer_instance
theorem domain_stalk_of_smooth_curve {K : Type*} [Field K] {C : Scheme}
    (f : C ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 f] (x : C) :
    IsDomain (C.presheaf.stalk x) := by
  obtain ⟨U, _, V, hV, hx, e, hs⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (f := f) (n := 1) x
  have ht : U = ⊤ := top_unique fun y _ => Subsingleton.elim (f x) y ▸ e hx
  subst U
  let := (isField_of_isIntegral_of_subsingleton (Spec (.of K))).toField
  let := (f.appLE ⊤ V e).hom.toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 Γ(Spec (.of K), ⊤) Γ(C, V) := hs
  let := TopCat.Presheaf.algebra_section_stalk C.presheaf (⟨x, hx⟩ : V)
  let q := (hV.primeIdealOf ⟨x, hx⟩).asIdeal
  have := hV.isLocalization_stalk ⟨x, hx⟩
  have := domain_atPrime_of_standardSmoothCurve Γ(Spec (.of K), ⊤) Γ(C, V) q
  let j := IsLocalization.algEquiv q.primeCompl (C.presheaf.stalk x) (Localization.AtPrime q)
  exact Function.Injective.isDomain j.toRingHom j.injective
/-- A point with a domain as stalk lies on only one irreducible component:
the closure of its generalizations is irreducible and contains each such component. -/
theorem component_eq_closure_generalizations {X : Scheme} {x : X}
    [IsDomain (X.presheaf.stalk x)] {Z : Set X} (hZ : Z ∈ irreducibleComponents X) (hx : x ∈ Z) :
    Z = closure (Set.range (X.fromSpecStalk x)) := by
  apply hZ.eq_of_subset
  · have hi := (IrreducibleSpace.isIrreducible_univ _).image (X.fromSpecStalk x)
      (X.fromSpecStalk x).continuous.continuousOn
    simpa using hi.closure
  · let g := hZ.1.genericPoint
    have hg : g ∈ Set.range (X.fromSpecStalk x) := by
      rw [X.range_fromSpecStalk]
      exact (hZ.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hZ)).specializes hx
    rw [← hZ.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents _ hZ)]
    exact closure_mono (Set.singleton_subset_iff.mpr hg)
/-- Finitely many components and local domains make the components clopen.
On a connected scheme there is just one. -/
theorem integral_of_connected_of_domain_stalks (C : Scheme) [ConnectedSpace C]
    (hc : (irreducibleComponents C).Finite) [∀ x : C, IsDomain (C.presheaf.stalk x)] :
    AlgebraicGeometry.IsIntegral C := by
  classical
  have : IsReduced C := isReduced_of_isReduced_stalk C
  refine @isIntegral_of_irreducibleSpace_of_isReduced C _ ?_
  rw [irreducibleSpace_def]
  let Z := irreducibleComponent (Classical.arbitrary C)
  have hz : Z ∈ irreducibleComponents C := irreducibleComponent_mem_irreducibleComponents _
  have hcompl : Zᶜ = ⋃₀ (irreducibleComponents C \ {Z}) := by
    ext x
    constructor
    · intro hx
      refine ⟨irreducibleComponent x, ⟨irreducibleComponent_mem_irreducibleComponents x, ?_⟩,
        mem_irreducibleComponent⟩
      rintro (heq : irreducibleComponent x = Z)
      exact hx (heq ▸ mem_irreducibleComponent)
    · rintro ⟨W, ⟨hw, hne⟩, hxW⟩ hxZ
      exact hne ((component_eq_closure_generalizations hw hxW).trans
        (component_eq_closure_generalizations hz hxZ).symm)
  have hcl : IsClopen Z := ⟨isClosed_of_mem_irreducibleComponents _ hz,
    isClosed_compl_iff.mp (hcompl ▸ hc.sdiff.isClosed_sUnion
      fun W hW => isClosed_of_mem_irreducibleComponents _ hW.1)⟩
  change IsIrreducible (Set.univ : Set C)
  exact (hcl.eq_univ hz.1.nonempty) ▸ hz.1
/-- A connected quasi-compact smooth curve over a field is integral. -/
theorem integral_of_connected_smooth_curve {K : Type*} [Field K] {C : Scheme}
    (f : C ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 f] [QuasiCompact f] [ConnectedSpace C] :
    AlgebraicGeometry.IsIntegral C := by
  have := SmoothOfRelativeDimension.smooth 1 f
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace C := (quasiCompact_iff_compactSpace f).mp inferInstance
  have : IsNoetherian C := {}
  have (x : C) := domain_stalk_of_smooth_curve f x
  exact integral_of_connected_of_domain_stalks C TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
end
end Submission.Obl.Mazur__prime_level_chart_compactification
