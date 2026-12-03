import Submission.Lib.HS304Characters.Eigenspaces

/-!
Adapted from: here:o028

# Cyclic partitions of the character set

An injective cyclic character acts freely by multiplication on the full
character group. Choosing representatives of its cosets gives a partition
cyclically permuted by that character, as required in §6.4 of the paper.
-/

namespace Submission.Lib.HS304Characters

/-- Coset representatives provide a coordinate in a subgroup that is
equivariant for multiplication by that subgroup. -/
theorem exists_subgroup_coordinate {G : Type*} [CommGroup G] (H : Subgroup G) :
    ∃ c : G → H, ∀ (a : H) (g : G), c ((a : G) * g) = a * c g := by
  classical
  let c : G → H := fun g =>
    ⟨(Quotient.out (QuotientGroup.mk g : G ⧸ H))⁻¹ * g,
      QuotientGroup.eq.mp (Quotient.out_eq' (QuotientGroup.mk g : G ⧸ H))⟩
  refine ⟨c, fun a g => ?_⟩
  have hq : (QuotientGroup.mk ((a : G) * g) : G ⧸ H) = QuotientGroup.mk g := by
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr a.property, one_mul]
  apply Subtype.ext
  change (Quotient.out (QuotientGroup.mk ((a : G) * g) : G ⧸ H))⁻¹ *
    ((a : G) * g) = (a : G) * ((Quotient.out (QuotientGroup.mk g : G ⧸ H))⁻¹ * g)
  rw [hq]
  ac_rfl

/-- Any subgroup embedded in an abelian group has an equivariant coordinate
on that group, without a claim that the coordinate is a homomorphism. -/
theorem exists_mul_equivariant_coordinate {A G : Type*} [Group A] [CommGroup G]
    (χ : A →* G) (hχ : Function.Injective χ) :
    ∃ c : G → A, ∀ (a : A) (g : G), c (χ a * g) = a * c g := by
  obtain ⟨c, hc⟩ := exists_subgroup_coordinate χ.range
  let e : A ≃* χ.range := MonoidHom.ofInjective hχ
  refine ⟨fun g => e.symm (c g), fun a g => ?_⟩
  change e.symm (c ((e a : G) * g)) = a * e.symm (c g)
  rw [hc, map_mul, e.symm_apply_apply]

/-- The additive indexing convention for an equivariant character coordinate. -/
theorem exists_character_coordinate {A G : Type*} [AddCommGroup A] [CommGroup G]
    (χ : AddChar A G) (hχ : Function.Injective χ) :
    ∃ c : G → A, ∀ (a : A) (g : G), c (χ a * g) = a + c g := by
  obtain ⟨c, hc⟩ := exists_mul_equivariant_coordinate χ.toMonoidHom
    (fun _ _ h => congrArg Multiplicative.ofAdd (hχ h))
  refine ⟨fun g => (c g).toAdd, fun a g => ?_⟩
  exact congrArg Multiplicative.toAdd (hc (Multiplicative.ofAdd a) g)

/-- The fibers of a character coordinate form a disjoint partition permuted
by multiplication by the character. -/
theorem exists_character_partition {A G : Type*} [AddCommGroup A] [CommGroup G]
    (χ : AddChar A G) (hχ : Function.Injective χ) :
    ∃ D : A → Set G,
      (∀ g : G, ∃! i : A, g ∈ D i) ∧
      ∀ a i : A, (fun g => χ a * g) '' D i = D (a + i) := by
  classical
  obtain ⟨c, hc⟩ := exists_character_coordinate χ hχ
  refine ⟨fun i => {g | c g = i}, ?_, ?_⟩
  · exact fun g => ⟨c g, rfl, fun i hi => hi.symm⟩
  · intro a i
    ext g
    constructor
    · rintro ⟨x, hx, rfl⟩
      change c (χ a * x) = a + i
      rw [hc, hx]
    · intro hg
      obtain ⟨x, rfl⟩ := (Equiv.mulLeft (χ a)).surjective g
      refine ⟨x, ?_, rfl⟩
      change c x = i
      change c (χ a * x) = a + i at hg
      rw [hc] at hg
      exact add_left_cancel hg

/-- Finite cyclic roots, as an additive character into the entire p-primary
character group. -/
noncomputable def finiteRootCharacter {p : ℕ} [Fact p.Prime] (k : ℕ) :
    AddChar (ZMod (p ^ k)) (PrimaryCircle p) where
  toFun := finiteRoot k
  map_zero_eq_one' := by apply Subtype.ext; exact AddChar.map_zero_eq_one _
  map_add_eq_mul' a b := by apply Subtype.ext; exact AddChar.map_add_eq_mul _ a b

/-- The finite cyclic root character embeds its indexing group. -/
theorem finiteRootCharacter_injective {p : ℕ} [Fact p.Prime] (k : ℕ) :
    Function.Injective (finiteRootCharacter (p := p) k) := by
  intro i j hij
  exact ZMod.injective_toCircle (congrArg Subtype.val hij)

/-- The character set has a `p^k`-part partition with the required cyclic
translation law. No choice here depends on a sphere test. -/
theorem exists_padic_character_partition {p : ℕ} [Fact p.Prime] (k : ℕ) :
    ∃ D : ZMod (p ^ k) → Set (PrimaryCircle p),
      (∀ zeta : PrimaryCircle p, ∃! i : ZMod (p ^ k), zeta ∈ D i) ∧
      ∀ a i : ZMod (p ^ k),
        (fun zeta => finiteRootCharacter k a * zeta) '' D i = D (a + i) :=
  exists_character_partition (finiteRootCharacter k) (finiteRootCharacter_injective k)

end Submission.Lib.HS304Characters
