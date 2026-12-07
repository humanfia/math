import Submission.CharacterInjective
import Mathlib.RingTheory.PrincipalIdealDomain

namespace Submission.Helpers

noncomputable section

section FrobeniusReciprocity

variable {K H G A V : Type}
variable [Field K] [Group H] [Group G]
variable [AddCommGroup A] [Module K A]
variable [AddCommGroup V] [Module K V]

/-- The common weight space on which a subgroup acts through a fixed
one-dimensional character. -/
def characterWeightSpace
    (chi : H →* K) (rho : Representation K H V) : Submodule K V where
  carrier := {v | ∀ h, rho h v = chi h • v}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy h
    rw [map_add, hx h, hy h, smul_add]
  smul_mem' := by
    intro c x hx h
    rw [map_smul, hx h, smul_comm]

/-- Evaluation at `1` identifies an intertwiner out of a scalar
representation with the corresponding weight vector. -/
noncomputable def scalarIntertwiningEquivWeightSpace
    (chi : H →* K) (rho : Representation K H V) :
    (scalarRepresentation chi).IntertwiningMap rho ≃ₗ[K]
      characterWeightSpace chi rho where
  toFun f :=
    ⟨f 1, fun h => by
      have hf :=
        Representation.IntertwiningMap.isIntertwining
          (scalarRepresentation chi) rho f h 1
      calc
        rho h (f 1) = f ((scalarRepresentation chi) h 1) := hf.symm
        _ = f (chi h) := by simp [scalarRepresentation_apply]
        _ = chi h • f 1 := by
          simpa using f.toLinearMap.map_smul (chi h) (1 : K)⟩
  map_add' f g := by
    apply Subtype.ext
    simp
  map_smul' c f := by
    apply Subtype.ext
    simp
  invFun v :=
    { toLinearMap :=
        { toFun := fun c => c • v.1
          map_add' := fun c d => add_smul c d v.1
          map_smul' := fun c d => by
            simp only [RingHom.id_apply]
            exact mul_smul c d v.1 }
      isIntertwining' := by
        intro h
        apply LinearMap.ext
        intro c
        change (chi h * c) • v.1 = rho h (c • v.1)
        rw [map_smul, v.2 h, smul_smul, mul_comm] }
  left_inv f := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro c
    change c • f 1 = f c
    rw [← map_smul]
    simp
  right_inv v := by
    apply Subtype.ext
    simp

/-- Frobenius reciprocity in the raw `Representation.IntertwiningMap` API. -/
noncomputable def indResIntertwiningEquiv
    (inclusion : H →* G)
    (eta : Representation K H A) (rho : Representation K G V) :
    (Representation.ind inclusion eta).IntertwiningMap rho ≃ₗ[K]
      eta.IntertwiningMap (rho.comp inclusion) :=
  (Rep.homLinearEquiv
      (Rep.ind inclusion (Rep.of eta)) (Rep.of rho)).symm
    |>.trans (Rep.indResHomEquiv inclusion (Rep.of eta) (Rep.of rho))
    |>.trans (Rep.homLinearEquiv
      (Rep.of eta) (Rep.res inclusion (Rep.of rho)))

/-- Induction and restriction give equal multiplicities. -/
theorem finrank_ind_intertwining_eq_finrank_res
    (inclusion : H →* G)
    (eta : Representation K H A) (rho : Representation K G V) :
    Module.finrank K
        ((Representation.ind inclusion eta).IntertwiningMap rho) =
      Module.finrank K (eta.IntertwiningMap (rho.comp inclusion)) :=
  (indResIntertwiningEquiv inclusion eta rho).finrank_eq

/-- The multiplicity of an induced subgroup character is the dimension of
its weight space in the restricted representation. -/
theorem finrank_ind_scalar_intertwining_eq_finrank_weightSpace
    (inclusion : H →* G) (chi : H →* K)
    (rho : Representation K G V) :
    Module.finrank K
        ((Representation.ind inclusion
          (scalarRepresentation chi)).IntertwiningMap rho) =
      Module.finrank K
        (characterWeightSpace chi (rho.comp inclusion)) := by
  rw [finrank_ind_intertwining_eq_finrank_res]
  exact (scalarIntertwiningEquivWeightSpace
    chi (rho.comp inclusion)).finrank_eq

end FrobeniusReciprocity

section FiniteCharacterRelation

variable {K G V : Type}
variable [Field K] [CharZero K]
variable [Group G] [Fintype G]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- A finite signed character relation is enough to descend an irreducible
representation, provided every representation on the two auxiliary sides
already descends.  This is the exact interface supplied by integral Brauer
induction after its positive and negative terms are separated. -/
theorem Descends.of_fin_directSum_character_relation
    {m n : ℕ}
    {U : Fin m → Type} {T : Fin n → Type}
    [(i : Fin m) → AddCommGroup (U i)]
    [(i : Fin m) → Module ℂ (U i)]
    [(i : Fin m) → FiniteDimensional ℂ (U i)]
    [(i : Fin n) → AddCommGroup (T i)]
    [(i : Fin n) → Module ℂ (T i)]
    [(i : Fin n) → FiniteDimensional ℂ (T i)]
    (fieldMap : K →+* ℂ)
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho]
    (negative : (i : Fin m) → Representation ℂ G (U i))
    (positive : (i : Fin n) → Representation ℂ G (T i))
    (hchar :
      (rho.prod (Representation.directSum negative)).character =
        (Representation.directSum positive).character)
    (hnegative : ∀ i, Descends fieldMap (negative i))
    (hpositive : ∀ i, Descends fieldMap (positive i)) :
    Descends fieldMap rho := by
  apply Descends.of_character_stable fieldMap rho
    (Representation.directSum negative)
    (Representation.directSum positive) hchar
  · exact Descends.directSum fieldMap negative hnegative
  · exact Descends.directSum fieldMap positive hpositive

end FiniteCharacterRelation

section MonomialAtoms

variable {G V : Type}
variable [Group G] [Fintype G]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- One of the monomial representations occurring in Brauer induction:
a subgroup, together with a one-dimensional complex character of it. -/
structure BrauerAtom (G : Type) [Group G] where
  subgroup : Subgroup G
  character : subgroup →* ℂ

namespace BrauerAtom

noncomputable instance : Fintype (BrauerAtom G) := by
  classical
  letI : Fintype (Subgroup G) := Fintype.ofFinite _
  letI (H : Subgroup G) : Fintype (H →* ℂˣ) := Fintype.ofFinite _
  letI (H : Subgroup G) : Fintype (H →* ℂ) :=
    Fintype.ofEquiv (H →* ℂˣ)
      (MonoidHom.toHomUnitsMulEquiv (G := H) (M := ℂ)).symm
  let encode : BrauerAtom G → (H : Subgroup G) × (H →* ℂ) :=
    fun a => ⟨a.subgroup, a.character⟩
  exact Fintype.ofInjective encode fun a b h => by
    cases a
    cases b
    simpa [encode] using h

variable (a : BrauerAtom G)

/-- The carrier of the representation induced by a Brauer atom. -/
abbrev Carrier : Type :=
  Representation.IndV a.subgroup.subtype
    (scalarRepresentation a.character)

/-- The monomial representation induced by a Brauer atom. -/
noncomputable def representation : Representation ℂ G a.Carrier :=
  Representation.ind a.subgroup.subtype
    (scalarRepresentation a.character)

instance : FiniteDimensional ℂ a.Carrier := by
  dsimp only [Carrier, Representation.IndV]
  infer_instance

/-- Every Brauer atom is defined over the exponent cyclotomic field of the
ambient group. -/
theorem descends :
    Descends (cyclotomicEmbedding G) a.representation := by
  exact oneDimensional_ind_descends_cyclotomic
    G a.subgroup a.subgroup.subtype Subtype.val_injective ℂ
    (scalarRepresentation a.character) (LinearEquiv.refl ℂ ℂ)

omit [Fintype G] [FiniteDimensional ℂ V] in
theorem multiplicity_eq_weightSpace (rho : Representation ℂ G V) :
    Module.finrank ℂ (a.representation.IntertwiningMap rho) =
      Module.finrank ℂ
        (characterWeightSpace a.character
          (rho.comp a.subgroup.subtype)) :=
  finrank_ind_scalar_intertwining_eq_finrank_weightSpace
    a.subgroup.subtype a.character rho

end BrauerAtom

/-- The multiplicity with which an irreducible representation occurs in a
monomial Brauer atom. -/
noncomputable def brauerMultiplicity
    (rho : Representation ℂ G V) (a : BrauerAtom G) : ℕ :=
  Module.finrank ℂ (a.representation.IntertwiningMap rho)

/-- The common divisor of all monomial multiplicities.  Brauer induction says
that this number is one for an irreducible complex representation. -/
noncomputable def brauerMultiplicityGCD
    (rho : Representation ℂ G V) : ℕ :=
  Finset.univ.gcd (brauerMultiplicity rho)

omit [FiniteDimensional ℂ V] in
/-- If the Brauer multiplicities have gcd one, then one is an integral
linear combination of them. -/
theorem exists_brauerMultiplicity_int_combination
    (rho : Representation ℂ G V)
    (h : brauerMultiplicityGCD rho = 1) :
    ∃ c : BrauerAtom G → ℤ,
      ∑ a, (brauerMultiplicity rho a : ℤ) * c a = 1 := by
  classical
  have hcast :
      ∀ s : Finset (BrauerAtom G),
        ((s.gcd (brauerMultiplicity rho) : ℕ) : ℤ) =
          s.gcd (fun a => (brauerMultiplicity rho a : ℤ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.gcd_insert, Finset.gcd_insert, ← ih,
          ← Int.coe_gcd, Int.gcd_natCast_natCast]
        rfl
  obtain ⟨c, hc⟩ :=
    Finset.gcd_eq_sum_mul (R := ℤ) Finset.univ
      (fun a => (brauerMultiplicity rho a : ℤ))
  refine ⟨c, ?_⟩
  calc
    ∑ a, (brauerMultiplicity rho a : ℤ) * c a =
        Finset.univ.gcd
          (fun a => (brauerMultiplicity rho a : ℤ)) := by
            simpa using hc.symm
    _ = (brauerMultiplicityGCD rho : ℤ) := (hcast Finset.univ).symm
    _ = 1 := by rw [h]; rfl

/-- A finite signed Brauer relation made from concrete induced
one-dimensional subgroup characters descends its irreducible term. -/
theorem Descends.of_brauer_atom_character_relation
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho]
    {m n : ℕ}
    (negative : Fin m → BrauerAtom G)
    (positive : Fin n → BrauerAtom G)
    (hchar :
      (rho.prod
          (Representation.directSum fun i => (negative i).representation)).character =
        (Representation.directSum fun i => (positive i).representation).character) :
    Descends (cyclotomicEmbedding G) rho := by
  exact Descends.of_fin_directSum_character_relation
    (cyclotomicEmbedding G) rho
    (fun i => (negative i).representation)
    (fun i => (positive i).representation)
    hchar
    (fun i => (negative i).descends)
    (fun i => (positive i).descends)

end MonomialAtoms

end

end Submission.Helpers
