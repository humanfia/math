import Submission.ProjectorDescent

namespace Submission.Helpers

section FieldValueLift

variable {K L : Type} [Field K] [Field L]

/-- The unique preimage of a value known to lie in the range of a field embedding. -/
noncomputable def fieldValueLift (fieldMap : K →+* L) (x : L)
    (hx : x ∈ fieldMap.fieldRange) : K :=
  fieldMap.rangeRestrictFieldEquiv.symm ⟨x, hx⟩

@[simp]
theorem map_fieldValueLift (fieldMap : K →+* L) (x : L)
    (hx : x ∈ fieldMap.fieldRange) :
    fieldMap (fieldValueLift fieldMap x hx) = x :=
  RingHom.rangeRestrictFieldEquiv_apply_symm_apply fieldMap ⟨x, hx⟩

end FieldValueLift

section CentralOperator

variable {K G W : Type} [Field K] [Group G] [Fintype G]
variable [AddCommGroup W] [Module K W]

/-- The group-algebra operator obtained by weighting the action with a class function. -/
noncomputable def classFunctionOperator (sigma : Representation K G W) (a : G → K) :
    Module.End K W :=
  ∑ g : G, a g • sigma g

/-- A character-weighted group-algebra operator commutes with the group action. -/
theorem classFunctionOperator_commutes (sigma : Representation K G W) (a : G → K)
    (ha : ∀ h g, a (h * g * h⁻¹) = a g) (h : G) :
    (sigma h).comp (classFunctionOperator sigma a) =
      (classFunctionOperator sigma a).comp (sigma h) := by
  apply LinearMap.ext
  intro x
  simpa [classFunctionOperator, ← Module.End.mul_apply, ← map_mul, ha] using
    Fintype.sum_bijective (fun g : G ↦ h * g * h⁻¹)
      (MulAut.conj h).bijective
      (fun g ↦ a g • sigma (h * g) x)
      (fun g ↦ a g • sigma (g * h) x) (by
        intro g
        rw [ha]
        congr 2
        group)

end CentralOperator

section CyclotomicCharacterOperator

variable {G V W : Type} [Group G] [Fintype G]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- A character value, lifted to the exponent cyclotomic field through the fixed embedding. -/
noncomputable def cyclotomicCharacterLift (rho : Representation ℂ G V) (g : G) :
    CyclotomicField (Monoid.exponent G) ℚ :=
  fieldValueLift (cyclotomicEmbedding G) (rho.character g)
    (character_mem_fieldRange_cyclotomic G V rho g)

@[simp]
theorem map_cyclotomicCharacterLift (rho : Representation ℂ G V) (g : G) :
    cyclotomicEmbedding G (cyclotomicCharacterLift rho g) = rho.character g :=
  map_fieldValueLift _ _ _

theorem cyclotomicCharacterLift_conj (rho : Representation ℂ G V) (h g : G) :
    cyclotomicCharacterLift rho (h * g * h⁻¹) = cyclotomicCharacterLift rho g := by
  apply (cyclotomicEmbedding G).injective
  simp

variable [AddCommGroup W] [Module (CyclotomicField (Monoid.exponent G) ℚ) W]

/-- The cyclotomic-field operator whose coefficients are the inverse character values of `rho`. -/
noncomputable def cyclotomicCharacterOperator (rho : Representation ℂ G V)
    (sigma : Representation (CyclotomicField (Monoid.exponent G) ℚ) G W) :
    Module.End (CyclotomicField (Monoid.exponent G) ℚ) W :=
  classFunctionOperator sigma fun g ↦ cyclotomicCharacterLift rho g⁻¹

/-- The corresponding character-weighted operator over the complex numbers. -/
noncomputable def complexCharacterOperator (rho : Representation ℂ G V)
    {U : Type} [AddCommGroup U] [Module ℂ U] (tau : Representation ℂ G U) :
    Module.End ℂ U :=
  classFunctionOperator tau fun g ↦ rho.character g⁻¹

omit [FiniteDimensional ℂ V] in
theorem complexCharacterOperator_commutes (rho : Representation ℂ G V)
    {U : Type} [AddCommGroup U] [Module ℂ U] (tau : Representation ℂ G U) (h : G) :
    (tau h).comp (complexCharacterOperator rho tau) =
      (complexCharacterOperator rho tau).comp (tau h) := by
  apply classFunctionOperator_commutes
  intro k g
  convert rho.char_conj g⁻¹ k using 1
  · group

omit [FiniteDimensional ℂ V] in
theorem trace_complexCharacterOperator (rho : Representation ℂ G V)
    {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (tau : Representation ℂ G U) :
    LinearMap.trace ℂ U (complexCharacterOperator rho tau) =
      ∑ g : G, rho.character g⁻¹ * tau.character g := by
  simp [complexCharacterOperator, classFunctionOperator, Representation.character]

omit [FiniteDimensional ℂ V] in
/-- The complex character operator, packaged as an equivariant endomorphism. -/
noncomputable def complexCharacterIntertwiningMap (rho : Representation ℂ G V)
    {U : Type} [AddCommGroup U] [Module ℂ U] (tau : Representation ℂ G U) :
    tau.IntertwiningMap tau :=
  ⟨complexCharacterOperator rho tau,
    fun g ↦ (complexCharacterOperator_commutes rho tau g).symm⟩

omit [FiniteDimensional ℂ V] in
theorem sum_inverse_character_mul_character (rho : Representation ℂ G V)
    {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (tau : Representation ℂ G U) :
    (∑ g : G, rho.character g⁻¹ * tau.character g) =
      ∑ g : G, rho.character g * tau.character g⁻¹ := by
  simpa using Fintype.sum_bijective (fun g : G ↦ g⁻¹) (Equiv.inv G).bijective
    (fun g ↦ rho.character g⁻¹ * tau.character g)
    (fun g ↦ rho.character g * tau.character g⁻¹) (by simp)

omit [FiniteDimensional ℂ V] in
theorem exists_complexCharacterOperator_eq_smul_id (rho : Representation ℂ G V)
    {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (tau : Representation ℂ G U) [Representation.IsIrreducible tau] :
    ∃ c : ℂ, complexCharacterOperator rho tau = c • LinearMap.id := by
  let f := complexCharacterIntertwiningMap rho tau
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := tau)).2 f
  refine ⟨c, ?_⟩
  have hc' := congrArg Representation.IntertwiningMap.toLinearMap hc
  change c • LinearMap.id = complexCharacterOperator rho tau at hc'
  exact hc'.symm

theorem trace_complexCharacterOperator_eq_zero_of_not_equiv
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho]
    {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (tau : Representation ℂ G U) [Representation.IsIrreducible tau]
    (hiso : ¬ Nonempty (tau.Equiv rho)) :
    LinearMap.trace ℂ U (complexCharacterOperator rho tau) = 0 := by
  letI : NeZero (Nat.card G : ℂ) := by
    rw [← @Fintype.card_eq_nat_card G inferInstance]
    exact NeZero.charZero
  have := invertibleOfNonzero (NeZero.ne (Nat.card G : ℂ))
  have hortho := Representation.char_orthonormal rho tau
  rw [if_neg hiso] at hortho
  have hsum : (∑ g : G, rho.character g * tau.character g⁻¹) = 0 :=
    (mul_eq_zero.mp hortho).resolve_left (inv_ne_zero (NeZero.ne _))
  rw [trace_complexCharacterOperator, sum_inverse_character_mul_character, hsum]

theorem trace_complexCharacterOperator_ne_zero_of_equiv
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho]
    {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (tau : Representation ℂ G U) [Representation.IsIrreducible tau]
    (hiso : Nonempty (tau.Equiv rho)) :
    LinearMap.trace ℂ U (complexCharacterOperator rho tau) ≠ 0 := by
  letI : NeZero (Nat.card G : ℂ) := by
    rw [← @Fintype.card_eq_nat_card G inferInstance]
    exact NeZero.charZero
  have := invertibleOfNonzero (NeZero.ne (Nat.card G : ℂ))
  have hortho := Representation.char_orthonormal rho tau
  rw [if_pos hiso] at hortho
  intro htrace
  have hsum : (∑ g : G, rho.character g * tau.character g⁻¹) = 0 := by
    rw [← sum_inverse_character_mul_character rho tau,
      ← trace_complexCharacterOperator rho tau, htrace]
  rw [hsum, mul_zero] at hortho
  exact zero_ne_one hortho

theorem complexCharacterOperator_eq_zero_of_not_equiv
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho]
    {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (tau : Representation ℂ G U) [Representation.IsIrreducible tau]
    (hiso : ¬ Nonempty (tau.Equiv rho)) :
    complexCharacterOperator rho tau = 0 := by
  obtain ⟨c, hc⟩ := exists_complexCharacterOperator_eq_smul_id rho tau
  letI : Nontrivial U := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) tau.asModule
  have hfinrank : (Module.finrank ℂ U : ℂ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℂ U).ne'
  have htrace := trace_complexCharacterOperator_eq_zero_of_not_equiv rho tau hiso
  rw [hc] at htrace
  simp only [map_smul, LinearMap.trace_id, smul_eq_mul] at htrace
  have hc0 : c = 0 := (mul_eq_zero.mp htrace).resolve_right hfinrank
  simp [hc, hc0]

theorem complexCharacterOperator_bijective_of_equiv
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho]
    {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (tau : Representation ℂ G U) [Representation.IsIrreducible tau]
    (hiso : Nonempty (tau.Equiv rho)) :
    Function.Bijective (complexCharacterOperator rho tau) := by
  let f := complexCharacterIntertwiningMap rho tau
  rcases Representation.IsIrreducible.bijective_or_eq_zero f with hf | hf
  · exact hf
  · exfalso
    apply trace_complexCharacterOperator_ne_zero_of_equiv rho tau hiso
    have hf' := congrArg Representation.IntertwiningMap.toLinearMap hf
    change complexCharacterOperator rho tau = 0 at hf'
    rw [hf']
    simp

theorem cyclotomicCharacterOperator_commutes (rho : Representation ℂ G V)
    (sigma : Representation (CyclotomicField (Monoid.exponent G) ℚ) G W) (h : G) :
    (sigma h).comp (cyclotomicCharacterOperator rho sigma) =
      (cyclotomicCharacterOperator rho sigma).comp (sigma h) := by
  apply classFunctionOperator_commutes
  intro k g
  simp only [mul_inv_rev, inv_inv]
  convert cyclotomicCharacterLift_conj rho k g⁻¹ using 1
  · group

/-- Extending the cyclotomic character operator to `ℂ` gives the complex character
operator. -/
theorem cyclotomicCharacterOperator_baseChange (rho : Representation ℂ G V)
    (sigma : Representation (CyclotomicField (Monoid.exponent G) ℚ) G W) :
    letI : Algebra (CyclotomicField (Monoid.exponent G) ℚ) ℂ :=
      (cyclotomicEmbedding G).toAlgebra
    (cyclotomicCharacterOperator rho sigma).baseChange ℂ =
      complexCharacterOperator rho
        (baseChangeRepresentation
          (K := CyclotomicField (Monoid.exponent G) ℚ) (L := ℂ) sigma) := by
  letI : Algebra (CyclotomicField (Monoid.exponent G) ℚ) ℂ :=
    (cyclotomicEmbedding G).toAlgebra
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c w =>
      simp [cyclotomicCharacterOperator, complexCharacterOperator,
        classFunctionOperator]
      rw [TensorProduct.tmul_sum]
      apply Finset.sum_congr rfl
      intro g _
      rw [TensorProduct.tmul_smul]
      change
        (cyclotomicEmbedding G (cyclotomicCharacterLift rho g⁻¹) * c) ⊗ₜ _ =
          (rho.character g⁻¹ * c) ⊗ₜ _
      rw [map_cyclotomicCharacterLift]
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy

end CyclotomicCharacterOperator

end Submission.Helpers
