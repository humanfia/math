import Submission.CharacterProjector

open scoped DirectSum

namespace Submission.Helpers

section RangeTransport

variable {K G U U' : Type} [Field K] [Group G]
variable [AddCommGroup U] [Module K U] [AddCommGroup U'] [Module K U']

/-- An equivalence carrying one endomorphism to another identifies their ranges. -/
noncomputable def rangeLinearEquivOfEquiv
    (p : Module.End K U) (q : Module.End K U') (e : U ≃ₗ[K] U')
    (he : ∀ x, e (p x) = q (e x)) :
    LinearMap.range p ≃ₗ[K] LinearMap.range q := by
  let f : LinearMap.range p →ₗ[K] LinearMap.range q :=
    { toFun := fun x =>
        ⟨e x.1, by
          rcases x.2 with ⟨u, hu⟩
          exact ⟨e u, by rw [← he, hu]⟩⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp }
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply e.injective
    exact congrArg Subtype.val hxy
  · intro y
    rcases y.2 with ⟨u, hu⟩
    let x : LinearMap.range p :=
      ⟨e.symm y.1, by
        refine ⟨e.symm u, ?_⟩
        apply e.injective
        rw [he, e.apply_symm_apply, hu, e.apply_symm_apply]⟩
    refine ⟨x, ?_⟩
    apply Subtype.ext
    exact e.apply_symm_apply y.1

/-- Equivariant transport of commuting ranges along a representation equivalence. -/
noncomputable def rangeRepresentationEquivOfEquiv
    (tau : Representation K G U) (tau' : Representation K G U')
    (p : Module.End K U) (q : Module.End K U')
    (hp : ∀ g, (tau g).comp p = p.comp (tau g))
    (hq : ∀ g, (tau' g).comp q = q.comp (tau' g))
    (e : tau.Equiv tau') (he : ∀ x, e (p x) = q (e x)) :
    (rangeRepresentation tau p hp).Equiv (rangeRepresentation tau' q hq) := by
  apply Representation.Equiv.mk
    (rangeLinearEquivOfEquiv p q e.toLinearEquiv he)
  intro g
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) x.1

end RangeTransport

section ComplexCharacterRange

variable {G V U U' : Type} [Group G] [Fintype G]
variable [AddCommGroup V] [Module ℂ V]
variable [AddCommGroup U] [Module ℂ U]
variable [AddCommGroup U'] [Module ℂ U']

/-- The complex character operator is natural under an equivalence of representations. -/
theorem complexCharacterOperator_equiv_apply (rho : Representation ℂ G V)
    (tau : Representation ℂ G U) (tau' : Representation ℂ G U')
    (e : tau.Equiv tau') (x : U) :
    e (complexCharacterOperator rho tau x) =
      complexCharacterOperator rho tau' (e x) := by
  simp only [complexCharacterOperator, classFunctionOperator,
    LinearMap.coe_sum, Fintype.sum_apply, LinearMap.smul_apply]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [map_smul]
  congr 1
  exact LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) x

/-- On a product representation the character operator acts componentwise. -/
theorem complexCharacterOperator_prod_apply (rho : Representation ℂ G V)
    (tau : Representation ℂ G U) (tau' : Representation ℂ G U') (x : U × U') :
    complexCharacterOperator rho (tau.prod tau') x =
      (complexCharacterOperator rho tau x.1,
        complexCharacterOperator rho tau' x.2) := by
  ext <;> simp [complexCharacterOperator, classFunctionOperator,
    Prod.fst_sum, Prod.snd_sum]

variable (rho : Representation ℂ G V) (tau' : Representation ℂ G U')

/-- Projection to the first factor from the range of the character operator on
`rho.prod tau'`. -/
noncomputable def complexCharacterOperatorRangeToFirst :
    LinearMap.range (complexCharacterOperator rho (rho.prod tau')) →ₗ[ℂ] V :=
  (LinearMap.fst ℂ V U').comp
    (LinearMap.range (complexCharacterOperator rho (rho.prod tau'))).subtype

theorem complexCharacterOperatorRangeToFirst_bijective
    [FiniteDimensional ℂ V] [Representation.IsIrreducible rho]
    (hzero : complexCharacterOperator rho tau' = 0) :
    Function.Bijective (complexCharacterOperatorRangeToFirst rho tau') := by
  have hbij : Function.Bijective (complexCharacterOperator rho rho) :=
    complexCharacterOperator_bijective_of_equiv rho rho
      ⟨Representation.Equiv.refl rho⟩
  constructor
  · intro x y hxy
    have second_eq_zero :
        ∀ z : LinearMap.range (complexCharacterOperator rho (rho.prod tau')),
          z.1.2 = 0 := by
      intro z
      rcases z.2 with ⟨w, hw⟩
      rw [← hw, complexCharacterOperator_prod_apply, hzero]
      rfl
    apply Subtype.ext
    apply Prod.ext
    · exact hxy
    · rw [second_eq_zero x, second_eq_zero y]
  · intro v
    rcases hbij.2 v with ⟨u, hu⟩
    let z : LinearMap.range (complexCharacterOperator rho (rho.prod tau')) :=
      ⟨(v, 0), ⟨(u, 0), by
        rw [complexCharacterOperator_prod_apply, hu, hzero]
        rfl⟩⟩
    exact ⟨z, rfl⟩

/-- If the complementary summand has no `rho`-isotypic part, the range of the
character operator on `rho.prod tau'` is equivariantly one copy of `rho`. -/
noncomputable def complexCharacterOperatorRangeEquiv
    [FiniteDimensional ℂ V] [Representation.IsIrreducible rho]
    (hzero : complexCharacterOperator rho tau' = 0) :
    (rangeRepresentation (rho.prod tau')
      (complexCharacterOperator rho (rho.prod tau'))
      (complexCharacterOperator_commutes rho (rho.prod tau'))).Equiv rho := by
  apply Representation.Equiv.mk
    (LinearEquiv.ofBijective (complexCharacterOperatorRangeToFirst rho tau')
      (complexCharacterOperatorRangeToFirst_bijective rho tau' hzero))
  intro g
  apply LinearMap.ext
  intro x
  rfl

end ComplexCharacterRange

section DirectSumCharacterRange

variable {G V T ι : Type} [Group G] [Fintype G]
variable [AddCommGroup V] [Module ℂ V]
variable [AddCommGroup T] [Module ℂ T]
variable {U : ι → Type}
variable [(i : ι) → AddCommGroup (U i)] [(i : ι) → Module ℂ (U i)]

/-- The character operator on a direct sum is evaluated componentwise. -/
theorem complexCharacterOperator_directSum_apply
    (rho : Representation ℂ G V) (tau : (i : ι) → Representation ℂ G (U i))
    (x : ⨁ i, U i) (i : ι) :
    (complexCharacterOperator rho (Representation.directSum tau) x) i =
      complexCharacterOperator rho (tau i) (x i) := by
  simp only [complexCharacterOperator, classFunctionOperator,
    LinearMap.coe_sum, Fintype.sum_apply, LinearMap.smul_apply]
  rw [DirectSum.sum_apply]
  apply Finset.sum_congr rfl
  intro g _
  rw [DirectSum.smul_apply]
  change rho.character g⁻¹ • (DirectSum.lmap (fun i => tau i g) x) i = _
  rw [DirectSum.lmap_apply]

/-- A direct sum of irreducibles not equivalent to `rho` has zero
`rho`-character operator. -/
theorem complexCharacterOperator_directSum_eq_zero
    [FiniteDimensional ℂ V]
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho]
    (tau : (i : ι) → Representation ℂ G (U i))
    [(i : ι) → FiniteDimensional ℂ (U i)]
    [(i : ι) → Representation.IsIrreducible (tau i)]
    (hne : ∀ i, ¬ Nonempty ((tau i).Equiv rho)) :
    complexCharacterOperator rho (Representation.directSum tau) = 0 := by
  apply LinearMap.ext
  intro x
  apply DirectSum.ext
  intro i
  rw [complexCharacterOperator_directSum_apply]
  rw [complexCharacterOperator_eq_zero_of_not_equiv rho (tau i) (hne i)]
  rfl

/-- Vanishing of the character operator transfers from a direct-sum
decomposition to any equivalent representation. -/
theorem complexCharacterOperator_eq_zero_of_equiv_directSum
    [FiniteDimensional ℂ V]
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho]
    (tau : (i : ι) → Representation ℂ G (U i))
    [(i : ι) → FiniteDimensional ℂ (U i)]
    [(i : ι) → Representation.IsIrreducible (tau i)]
    (target : Representation ℂ G T)
    (e : (Representation.directSum tau).Equiv target)
    (hne : ∀ i, ¬ Nonempty ((tau i).Equiv rho)) :
    complexCharacterOperator rho target = 0 := by
  apply LinearMap.ext
  intro x
  have h := complexCharacterOperator_equiv_apply rho
    (Representation.directSum tau) target e (e.symm x)
  rw [complexCharacterOperator_directSum_eq_zero rho tau hne] at h
  simpa using h.symm

end DirectSumCharacterRange

section MultiplicityOneDescent

variable {G V W U : Type} [Group G] [Fintype G]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable [AddCommGroup W]
  [Module (CyclotomicField (Monoid.exponent G) ℚ) W]
variable [AddCommGroup U] [Module ℂ U]

/-- An irreducible representation descends once it occurs with multiplicity one
inside a descended representation and the complementary summand has zero
`rho`-character operator. -/
theorem irreducible_descends_of_equiv_prod
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho]
    (sigma : Representation (CyclotomicField (Monoid.exponent G) ℚ) G W)
    (tau' : Representation ℂ G U)
    (e :
      letI : Algebra (CyclotomicField (Monoid.exponent G) ℚ) ℂ :=
        (cyclotomicEmbedding G).toAlgebra
      (baseChangeRepresentation
        (K := CyclotomicField (Monoid.exponent G) ℚ) (L := ℂ) sigma).Equiv
          (rho.prod tau'))
    (hzero : complexCharacterOperator rho tau' = 0) :
    Descends (cyclotomicEmbedding G) rho := by
  let fieldMap := cyclotomicEmbedding G
  letI : Algebra (CyclotomicField (Monoid.exponent G) ℚ) ℂ := fieldMap.toAlgebra
  let p := cyclotomicCharacterOperator rho sigma
  let hp := cyclotomicCharacterOperator_commutes rho sigma
  let pL := p.baseChange ℂ
  let tau := baseChangeRepresentation
    (K := CyclotomicField (Monoid.exponent G) ℚ) (L := ℂ) sigma
  let q := complexCharacterOperator rho (rho.prod tau')
  let hq := complexCharacterOperator_commutes rho (rho.prod tau')
  have hpL : ∀ g, (tau g).comp pL = pL.comp (tau g) := by
    intro g
    simpa only [tau, pL, baseChangeRepresentation_apply,
      LinearMap.baseChange_comp] using
      congrArg (fun f : Module.End (CyclotomicField (Monoid.exponent G) ℚ) W =>
        f.baseChange ℂ) (hp g)
  have hbase : pL = complexCharacterOperator rho tau := by
    exact cyclotomicCharacterOperator_baseChange rho sigma
  have heop : ∀ x, e (pL x) = q (e x) := by
    intro x
    rw [hbase]
    exact complexCharacterOperator_equiv_apply rho tau (rho.prod tau') e x
  let erange :
      (baseChangeRangeRepresentation (L := ℂ) sigma p hp).Equiv
        (rangeRepresentation (rho.prod tau') q hq) := by
    apply Representation.Equiv.mk
      (rangeLinearEquivOfEquiv pL q e.toLinearEquiv heop)
    intro g
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) x.1
  let etarget :
      (rangeRepresentation (rho.prod tau') q hq).Equiv rho :=
    complexCharacterOperatorRangeEquiv rho tau' hzero
  let etotal := erange.trans etarget
  apply Descends.of_equiv fieldMap
    (baseChangeRangeRepresentation (L := ℂ) sigma p hp) rho
    etotal.toLinearEquiv
  · intro g x
    exact LinearMap.congr_fun (etotal.toIntertwiningMap.isIntertwining' g) x
  · exact baseChangeRangeRepresentation_descends fieldMap sigma p hp

/-- Direct-sum form of `irreducible_descends_of_equiv_prod`, suited to a
Maschke decomposition of the complementary representation. -/
theorem irreducible_descends_of_equiv_prod_directSum
    {ι : Type} {U' : ι → Type}
    [(i : ι) → AddCommGroup (U' i)] [(i : ι) → Module ℂ (U' i)]
    [(i : ι) → FiniteDimensional ℂ (U' i)]
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho]
    (sigma : Representation (CyclotomicField (Monoid.exponent G) ℚ) G W)
    (tau : (i : ι) → Representation ℂ G (U' i))
    [(i : ι) → Representation.IsIrreducible (tau i)]
    (e :
      letI : Algebra (CyclotomicField (Monoid.exponent G) ℚ) ℂ :=
        (cyclotomicEmbedding G).toAlgebra
      (baseChangeRepresentation
        (K := CyclotomicField (Monoid.exponent G) ℚ) (L := ℂ) sigma).Equiv
          (rho.prod (Representation.directSum tau)))
    (hne : ∀ i, ¬ Nonempty ((tau i).Equiv rho)) :
    Descends (cyclotomicEmbedding G) rho :=
  irreducible_descends_of_equiv_prod rho sigma (Representation.directSum tau) e
    (complexCharacterOperator_directSum_eq_zero rho tau hne)

/-- Version allowing the complementary representation to be supplied together
with a Maschke direct-sum equivalence. -/
theorem irreducible_descends_of_equiv_prod_semisimpleComplement
    {T ι : Type} {U' : ι → Type}
    [AddCommGroup T] [Module ℂ T]
    [(i : ι) → AddCommGroup (U' i)] [(i : ι) → Module ℂ (U' i)]
    [(i : ι) → FiniteDimensional ℂ (U' i)]
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho]
    (sigma : Representation (CyclotomicField (Monoid.exponent G) ℚ) G W)
    (target : Representation ℂ G T)
    (tau : (i : ι) → Representation ℂ G (U' i))
    [(i : ι) → Representation.IsIrreducible (tau i)]
    (targetEquiv : (Representation.directSum tau).Equiv target)
    (e :
      letI : Algebra (CyclotomicField (Monoid.exponent G) ℚ) ℂ :=
        (cyclotomicEmbedding G).toAlgebra
      (baseChangeRepresentation
        (K := CyclotomicField (Monoid.exponent G) ℚ) (L := ℂ) sigma).Equiv
          (rho.prod target))
    (hne : ∀ i, ¬ Nonempty ((tau i).Equiv rho)) :
    Descends (cyclotomicEmbedding G) rho :=
  irreducible_descends_of_equiv_prod rho sigma target e
    (complexCharacterOperator_eq_zero_of_equiv_directSum
      rho tau target targetEquiv hne)

end MultiplicityOneDescent

end Submission.Helpers
