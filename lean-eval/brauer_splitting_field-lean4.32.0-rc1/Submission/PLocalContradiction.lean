import Submission.PLocalProjection
import Submission.BrauerPrimeReduction

namespace Submission.Helpers

open scoped TensorProduct

noncomputable section

/-- Iterated forward difference, with the sign convention corresponding to
`a j - a (j + 1)`. -/
def integerForwardDifference (a : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, j => a j
  | n + 1, j =>
      integerForwardDifference a n j -
        integerForwardDifference a n (j + 1)

theorem dvd_integerForwardDifference_of_pos
    {d : ℤ} {a : ℕ → ℤ}
    (h : ∀ j, 0 < j → d ∣ a j)
    (n j : ℕ) (hj : 0 < j) :
    d ∣ integerForwardDifference a n j := by
  induction n generalizing j with
  | zero =>
      exact h j hj
  | succ n ih =>
      rw [integerForwardDifference]
      exact (ih j hj).sub (ih (j + 1) (by omega))

theorem dvd_integerForwardDifference_sub_zero
    {d : ℤ} {a : ℕ → ℤ}
    (h : ∀ j, 0 < j → d ∣ a j)
    (n : ℕ) :
    d ∣ integerForwardDifference a n 0 - a 0 := by
  induction n with
  | zero =>
      simp [integerForwardDifference]
  | succ n ih =>
      rw [integerForwardDifference]
      have hpositive :
          d ∣ integerForwardDifference a n 1 :=
        dvd_integerForwardDifference_of_pos h n 1 (by omega)
      simpa only [sub_eq_add_neg, add_assoc, add_left_comm,
        add_comm] using ih.sub hpositive

section PLocalDefect

variable {p : ℕ} [Fact p.Prime]
variable {G : Type} [Group G] [Fintype G]

/-- The fixed-point count of the lifted p-local permutation set. -/
noncomputable abbrev pLocalFixedPointCard (g : G) : ℕ :=
  Nat.card
    (Function.fixedPoints
      (g • · : PLocalPermutationPoint p G →
        PLocalPermutationPoint p G))

/-- The modular p-local relation says that `p` divides the integral defect
`1 - |X^g|`. -/
theorem prime_dvd_pLocal_fixedPoint_defect (g : G) :
    (p : ℤ) ∣ 1 - (pLocalFixedPointCard (p := p) g : ℤ) :=
  (pLocalPermutation_fixedPointCard_modEq_one
    (p := p) (G := G) g).dvd

/-- An integral quotient of the p-local fixed-point defect by `p`. -/
noncomputable def pLocalDefectQuotient (g : G) : ℤ :=
  Classical.choose
    (prime_dvd_pLocal_fixedPoint_defect (p := p) g)

theorem prime_mul_pLocalDefectQuotient (g : G) :
    (p : ℤ) * pLocalDefectQuotient (p := p) g =
      1 - (pLocalFixedPointCard (p := p) g : ℤ) :=
  (Classical.choose_spec
    (prime_dvd_pLocal_fixedPoint_defect (p := p) g)).symm

theorem pLocalDefectQuotient_eq_of_fixedPointCard_eq
    {g h : G}
    (hcard :
      pLocalFixedPointCard (p := p) g =
        pLocalFixedPointCard (p := p) h) :
    pLocalDefectQuotient (p := p) g =
      pLocalDefectQuotient (p := p) h := by
  apply mul_left_cancel₀
    (show (p : ℤ) ≠ 0 by
      exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [prime_mul_pLocalDefectQuotient,
    prime_mul_pLocalDefectQuotient, hcard]

theorem pLocalDefectQuotient_eq_of_zpowers_eq
    {g h : G} (hpow : Subgroup.zpowers g = Subgroup.zpowers h) :
    pLocalDefectQuotient (p := p) g =
      pLocalDefectQuotient (p := p) h :=
  pLocalDefectQuotient_eq_of_fixedPointCard_eq
    (pLocalPermutation_fixedPointCard_eq_of_zpowers_eq
      (p := p) (G := G) hpow)

theorem pLocalDefectQuotient_conjugate (x g : G) :
    pLocalDefectQuotient (p := p) (x * g * x⁻¹) =
      pLocalDefectQuotient (p := p) g :=
  pLocalDefectQuotient_eq_of_fixedPointCard_eq
    (pLocalPermutation_fixedPointCard_conjugate
      (p := p) (G := G) x g)

/-- The integral defect quotient, raised to a fixed exponent and regarded as
a function on cyclic subgroups. -/
noncomputable def pLocalCyclicDefectPower
    (n : ℕ) (C : CyclicSubgroup G) : ℤ :=
  pLocalDefectQuotient (p := p)
      (cyclicSubgroupGenerator C) ^ n

theorem pLocalCyclicDefectPower_element
    (n : ℕ) (g : G) :
    pLocalCyclicDefectPower (p := p) n
        (cyclicSubgroupOfElement g) =
      pLocalDefectQuotient (p := p) g ^ n := by
  apply congrArg (· ^ n)
  apply pLocalDefectQuotient_eq_of_zpowers_eq
  exact zpowers_cyclicSubgroupGenerator
    (cyclicSubgroupOfElement g)

theorem pLocalCyclicDefectPower_conjugate
    (n : ℕ) (x g : G) :
    pLocalCyclicDefectPower (p := p) n
        (cyclicSubgroupOfElement (x * g * x⁻¹)) =
      pLocalCyclicDefectPower (p := p) n
        (cyclicSubgroupOfElement g) := by
  rw [pLocalCyclicDefectPower_element,
    pLocalCyclicDefectPower_element,
    pLocalDefectQuotient_conjugate]

theorem pLocal_fixedPoint_defect_pow
    (n : ℕ) (g : G) :
    (1 - (pLocalFixedPointCard (p := p) g : ℤ)) ^ n =
      (p : ℤ) ^ n *
        pLocalCyclicDefectPower (p := p) n
          (cyclicSubgroupOfElement g) := by
  rw [← prime_mul_pLocalDefectQuotient, mul_pow,
    pLocalCyclicDefectPower_element]

end PLocalDefect

section PermutationCharacterSum

variable {G X V : Type} [Group G] [Fintype G]
variable [MulAction G X] [Fintype X]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The character inner-product formula with the denominator cleared for a
tensor product with a finite permutation representation. -/
theorem card_mul_permutationTensorMultiplicity
    (rho : Representation ℂ G V) :
    (Nat.card G : ℂ) *
        (Module.finrank ℂ
          ((rho.tprod
            (Representation.ofMulAction ℂ G X)).IntertwiningMap rho) :
          ℂ) =
      ∑ g : G,
        rho.character g * rho.character g⁻¹ *
          (Nat.card
            (Function.fixedPoints
              (g⁻¹ • · : X → X)) : ℂ) := by
  classical
  letI : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let tau :=
    rho.tprod (Representation.ofMulAction ℂ G X)
  have htau :=
    Representation.card_inv_mul_sum_char_mul_char_eq_finrank
      tau rho
  calc
    (Nat.card G : ℂ) *
          (Module.finrank ℂ (tau.IntertwiningMap rho) : ℂ) =
        (Nat.card G : ℂ) *
          ((Nat.card G : ℂ)⁻¹ *
            ∑ g : G,
              rho.character g * tau.character g⁻¹) := by
      rw [htau]
    _ = ∑ g : G,
          rho.character g * tau.character g⁻¹ := by
      rw [← mul_assoc,
        mul_inv_cancel₀
          (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
        one_mul]
    _ = ∑ g : G,
          rho.character g * rho.character g⁻¹ *
            (Nat.card
              (Function.fixedPoints
                (g⁻¹ • · : X → X)) : ℂ) := by
      apply Finset.sum_congr rfl
      intro g _hg
      dsimp [tau]
      rw [congrFun
        (Representation.char_tensor rho
          (Representation.ofMulAction ℂ G X)) g⁻¹]
      simp only [Pi.mul_apply]
      rw [character_ofMulAction_eq_fixedPoints_ncard,
        ← Nat.card_coe_set_eq]
      ring

end PermutationCharacterSum

section PLocalTensorMultiplicities

variable {p : ℕ} [Fact p.Prime]
variable {G V : Type} [Group G] [Fintype G]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Multiplicity of `rho` in its tensor product with the `k`-fold power of
the lifted p-local permutation set. -/
noncomputable def pLocalTensorMultiplicity
    (rho : Representation ℂ G V) (k : ℕ) : ℕ :=
  Module.finrank ℂ
    ((rho.tprod
      (Representation.ofMulAction ℂ G
        (PLocalPermutationPower p G k))).IntertwiningMap rho)

/-- The denominator-cleared character formula for the p-local tensor
multiplicities. -/
theorem card_mul_pLocalTensorMultiplicity
    (rho : Representation ℂ G V) (k : ℕ) :
    (Nat.card G : ℂ) *
        (pLocalTensorMultiplicity (p := p) rho k : ℂ) =
      ∑ g : G,
        rho.character g * rho.character g⁻¹ *
          (pLocalFixedPointCard (p := p) g⁻¹ : ℂ) ^ k := by
  unfold pLocalTensorMultiplicity
  rw [card_mul_permutationTensorMultiplicity]
  apply Finset.sum_congr rfl
  intro g _hg
  rw [pLocalPermutationPower_fixedPointCard]
  push_cast
  rfl

/-- The zeroth p-local tensor multiplicity is the Schur endomorphism
multiplicity of `rho`, hence is one for irreducible `rho`. -/
theorem pLocalTensorMultiplicity_zero
    (rho : Representation ℂ G V)
    [Representation.IsIrreducible rho] :
    pLocalTensorMultiplicity (p := p) rho 0 = 1 := by
  let tau :=
    rho.tprod
      (Representation.ofMulAction ℂ G
        (PLocalPermutationPower p G 0))
  have hchar : tau.character = rho.character := by
    funext g
    dsimp [tau]
    rw [congrFun
      (Representation.char_tensor rho
        (Representation.ofMulAction ℂ G
          (PLocalPermutationPower p G 0))) g]
    simp only [Pi.mul_apply]
    rw [character_ofMulAction_eq_fixedPoints_ncard,
      ← Nat.card_coe_set_eq,
      pLocalPermutationPower_fixedPointCard]
    simp
  calc
    pLocalTensorMultiplicity (p := p) rho 0 =
        Module.finrank ℂ (tau.IntertwiningMap rho) :=
      rfl
    _ = Module.finrank ℂ (rho.IntertwiningMap tau) :=
      finrank_intertwiningMap_comm tau rho
    _ = 1 *
        Module.finrank ℂ (rho.IntertwiningMap rho) :=
      finrank_intertwiningMap_of_target_character_nsmul
        rho tau rho 1 (by simpa using hchar)
    _ = 1 := by
      rw [Representation.IsIrreducible.finrank_intertwiningMap_self]

/-- Every positive p-local tensor multiplicity is divisible by `p²` under
the global Brauer-multiplicity divisibility hypothesis. -/
theorem prime_sq_dvd_pLocalTensorMultiplicity
    (rho : Representation ℂ G V)
    (hglobal : ∀ a : BrauerAtom G,
      p ∣ brauerMultiplicity rho a)
    {k : ℕ} (hk : 0 < k) :
    p ^ 2 ∣ pLocalTensorMultiplicity (p := p) rho k := by
  unfold pLocalTensorMultiplicity
  apply prime_sq_dvd_permutation_projection_multiplicity
    rho hglobal
  intro x
  exact
    pLocalPermutationPower_stabilizer_hereditary
      (p := p) (G := G) hk x

/-- Iterating the difference operator corresponds, in the character sum,
to multiplication by successive copies of the p-local fixed-point
defect. -/
theorem card_mul_pLocalForwardDifference
    (rho : Representation ℂ G V) (n j : ℕ) :
    (Nat.card G : ℂ) *
        (integerForwardDifference
          (fun k =>
            (pLocalTensorMultiplicity (p := p) rho k : ℤ))
          n j : ℂ) =
      ∑ g : G,
        rho.character g * rho.character g⁻¹ *
          (pLocalFixedPointCard (p := p) g⁻¹ : ℂ) ^ j *
          (1 - (pLocalFixedPointCard (p := p) g⁻¹ : ℂ)) ^ n := by
  induction n generalizing j with
  | zero =>
      simpa only [integerForwardDifference, Int.cast_natCast,
        pow_zero, mul_one] using
          card_mul_pLocalTensorMultiplicity
            (p := p) rho j
  | succ n ih =>
      rw [integerForwardDifference, Int.cast_sub, mul_sub,
        ih j, ih (j + 1), ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro g _hg
      rw [pow_succ, pow_succ]
      ring

/-- Consequently the full forward difference is congruent to one modulo
`p²` for irreducible `rho`. -/
theorem prime_sq_dvd_pLocalForwardDifference_sub_one
    (rho : Representation ℂ G V)
    [Representation.IsIrreducible rho]
    (hglobal : ∀ a : BrauerAtom G,
      p ∣ brauerMultiplicity rho a)
    (n : ℕ) :
    (p : ℤ) ^ 2 ∣
      integerForwardDifference
          (fun k =>
            (pLocalTensorMultiplicity (p := p) rho k : ℤ))
          n 0 -
        1 := by
  let a : ℕ → ℤ := fun k =>
    (pLocalTensorMultiplicity (p := p) rho k : ℤ)
  have hpositive :
      ∀ j, 0 < j → (p : ℤ) ^ 2 ∣ a j := by
    intro j hj
    dsimp [a]
    exact_mod_cast
      prime_sq_dvd_pLocalTensorMultiplicity
        (p := p) rho hglobal hj
  have hdiff :=
    dvd_integerForwardDifference_sub_zero
      hpositive n
  simpa only [a, pLocalTensorMultiplicity_zero,
    Nat.cast_one] using hdiff

end PLocalTensorMultiplicities

section ArtinWeightedCharacterSum

variable {G V : Type} [Group G] [Fintype G]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Multiplicity obtained by tensoring with the transitive permutation
representation attached to a cyclic subgroup. -/
noncomputable def cyclicCosetTensorMultiplicity
    (rho : Representation ℂ G V) (C : CyclicSubgroup G) : ℕ :=
  Module.finrank ℂ
    ((rho.tprod (cosetRepresentation ℂ C.1)).IntertwiningMap rho)

/-- The denominator-cleared character formula for a cyclic coset
permutation representation. -/
theorem card_mul_cyclicCosetTensorMultiplicity
    (rho : Representation ℂ G V) (C : CyclicSubgroup G) :
    (Nat.card G : ℂ) *
        (cyclicCosetTensorMultiplicity rho C : ℂ) =
      ∑ g : G,
        rho.character g * rho.character g⁻¹ *
          (cosetMark C.1 g⁻¹ : ℂ) := by
  unfold cyclicCosetTensorMultiplicity cosetRepresentation
  rw [card_mul_permutationTensorMultiplicity]
  apply Finset.sum_congr rfl
  intro g _hg
  rw [cosetMark, ← Nat.card_coe_set_eq]

/-- Pairing Artin's integral mark identity with the character of `rho`
cancels the group-order denominator and produces an integral sum of
cyclic-coset tensor multiplicities. -/
theorem weighted_artin_character_sum
    (rho : Representation ℂ G V)
    (q c : CyclicSubgroup G → ℤ)
    (hartin : ∀ g : G,
      ∑ C : CyclicSubgroup G,
          c C * (cosetMark C.1 g : ℤ) =
        (Nat.card G : ℤ) * q (cyclicSubgroupOfElement g)) :
    ∑ g : G,
        rho.character g * rho.character g⁻¹ *
          (q (cyclicSubgroupOfElement g⁻¹) : ℂ) =
      ∑ C : CyclicSubgroup G,
        (c C : ℂ) *
          (cyclicCosetTensorMultiplicity rho C : ℂ) := by
  classical
  apply mul_left_cancel₀
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne' :
      (Nat.card G : ℂ) ≠ 0)
  calc
    (Nat.card G : ℂ) *
          ∑ g : G,
            rho.character g * rho.character g⁻¹ *
              (q (cyclicSubgroupOfElement g⁻¹) : ℂ) =
        ∑ g : G,
          rho.character g * rho.character g⁻¹ *
            ((Nat.card G : ℂ) *
              (q (cyclicSubgroupOfElement g⁻¹) : ℂ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _hg
      ring
    _ = ∑ g : G,
          rho.character g * rho.character g⁻¹ *
            (∑ C : CyclicSubgroup G,
              (c C : ℂ) * (cosetMark C.1 g⁻¹ : ℂ)) := by
      apply Finset.sum_congr rfl
      intro g _hg
      have hcast :
          ∑ C : CyclicSubgroup G,
              (c C : ℂ) * (cosetMark C.1 g⁻¹ : ℂ) =
            (Nat.card G : ℂ) *
              (q (cyclicSubgroupOfElement g⁻¹) : ℂ) := by
        exact_mod_cast hartin g⁻¹
      rw [hcast]
    _ = ∑ g : G, ∑ C : CyclicSubgroup G,
          rho.character g * rho.character g⁻¹ *
            ((c C : ℂ) * (cosetMark C.1 g⁻¹ : ℂ)) := by
      apply Finset.sum_congr rfl
      intro g _hg
      rw [Finset.mul_sum]
    _ = ∑ C : CyclicSubgroup G, ∑ g : G,
          rho.character g * rho.character g⁻¹ *
            ((c C : ℂ) * (cosetMark C.1 g⁻¹ : ℂ)) :=
      Finset.sum_comm
    _ = ∑ C : CyclicSubgroup G,
          (c C : ℂ) *
            ∑ g : G,
              rho.character g * rho.character g⁻¹ *
                (cosetMark C.1 g⁻¹ : ℂ) := by
      apply Finset.sum_congr rfl
      intro C _hC
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _hg
      ring
    _ = ∑ C : CyclicSubgroup G,
          (c C : ℂ) *
            ((Nat.card G : ℂ) *
              (cyclicCosetTensorMultiplicity rho C : ℂ)) := by
      apply Finset.sum_congr rfl
      intro C _hC
      rw [card_mul_cyclicCosetTensorMultiplicity]
    _ = (Nat.card G : ℂ) *
        ∑ C : CyclicSubgroup G,
          (c C : ℂ) *
            (cyclicCosetTensorMultiplicity rho C : ℂ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro C _hC
      ring

end ArtinWeightedCharacterSum

section ArtinDifferenceIdentity

variable {p : ℕ} [Fact p.Prime]
variable {G V : Type} [Group G] [Fintype G]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Artin's mark identity turns the full p-local forward difference into
an integer divisible by the chosen power of `p`, after clearing the single
group-order denominator. -/
theorem exists_pLocalForwardDifference_artin_identity
    (rho : Representation ℂ G V) (n : ℕ) :
    ∃ c : CyclicSubgroup G → ℤ,
      (Nat.card G : ℤ) *
          integerForwardDifference
            (fun k =>
              (pLocalTensorMultiplicity (p := p) rho k : ℤ))
            n 0 =
        (p : ℤ) ^ n *
          ∑ C : CyclicSubgroup G,
            c C *
              (cyclicCosetTensorMultiplicity rho C : ℤ) := by
  obtain ⟨c, hc⟩ :=
    exists_artin_mark_coefficients
      (pLocalCyclicDefectPower (p := p) n)
      (pLocalCyclicDefectPower_conjugate
        (p := p) (G := G) n)
  refine ⟨c, ?_⟩
  have hdefect (g : G) :
      (1 - (pLocalFixedPointCard (p := p) g : ℂ)) ^ n =
        (p : ℂ) ^ n *
          (pLocalCyclicDefectPower (p := p) n
            (cyclicSubgroupOfElement g) : ℂ) := by
    exact_mod_cast
      pLocal_fixedPoint_defect_pow
        (p := p) (G := G) n g
  have hweighted :=
    weighted_artin_character_sum
      rho (pLocalCyclicDefectPower (p := p) n) c hc
  have hcomplex :
      (Nat.card G : ℂ) *
          (integerForwardDifference
            (fun k =>
              (pLocalTensorMultiplicity (p := p) rho k : ℤ))
            n 0 : ℂ) =
        (p : ℂ) ^ n *
          ∑ C : CyclicSubgroup G,
            (c C : ℂ) *
              (cyclicCosetTensorMultiplicity rho C : ℂ) := by
    calc
      (Nat.card G : ℂ) *
            (integerForwardDifference
              (fun k =>
                (pLocalTensorMultiplicity (p := p) rho k : ℤ))
              n 0 : ℂ) =
          ∑ g : G,
            rho.character g * rho.character g⁻¹ *
              (1 -
                (pLocalFixedPointCard (p := p) g⁻¹ : ℂ)) ^ n := by
        simpa only [pow_zero, mul_one] using
          card_mul_pLocalForwardDifference
            (p := p) rho n 0
      _ = ∑ g : G,
            rho.character g * rho.character g⁻¹ *
              ((p : ℂ) ^ n *
                (pLocalCyclicDefectPower (p := p) n
                  (cyclicSubgroupOfElement g⁻¹) : ℂ)) := by
        apply Finset.sum_congr rfl
        intro g _hg
        rw [hdefect]
      _ = (p : ℂ) ^ n *
          ∑ g : G,
            rho.character g * rho.character g⁻¹ *
              (pLocalCyclicDefectPower (p := p) n
                (cyclicSubgroupOfElement g⁻¹) : ℂ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro g _hg
        ring
      _ = (p : ℂ) ^ n *
          ∑ C : CyclicSubgroup G,
            (c C : ℂ) *
              (cyclicCosetTensorMultiplicity rho C : ℂ) := by
        rw [hweighted]
  exact_mod_cast hcomplex

end ArtinDifferenceIdentity

section PrimewiseContradiction

variable {p : ℕ} [Fact p.Prime]
variable {G V : Type} [Group G] [Fintype G]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- A prime cannot divide every monomial multiplicity of an irreducible
complex representation. -/
theorem not_forall_prime_dvd_brauerMultiplicity
    (rho : Representation ℂ G V)
    [Representation.IsIrreducible rho] :
    ¬∀ a : BrauerAtom G,
      p ∣ brauerMultiplicity rho a := by
  intro hglobal
  let D : ℤ :=
    integerForwardDifference
      (fun k =>
        (pLocalTensorMultiplicity (p := p) rho k : ℤ))
      (Nat.card G) 0
  have hmod :
      (p : ℤ) ^ 2 ∣ D - 1 := by
    dsimp [D]
    exact
      prime_sq_dvd_pLocalForwardDifference_sub_one
        (p := p) rho hglobal (Nat.card G)
  have hpD : ¬(p : ℤ) ∣ D := by
    intro hD
    obtain ⟨u, hu⟩ := hD
    obtain ⟨v, hv⟩ := hmod
    have hpOne : (p : ℤ) ∣ 1 := by
      refine ⟨u - (p : ℤ) * v, ?_⟩
      calc
        (1 : ℤ) = D - (D - 1) := by ring
        _ = (p : ℤ) * u - (p : ℤ) ^ 2 * v := by
          rw [hv, hu]
        _ = (p : ℤ) * (u - (p : ℤ) * v) := by
          ring
    exact
      (Fact.out : p.Prime).not_dvd_one
        ((Int.natCast_dvd_natCast).mp hpOne)
  obtain ⟨c, hArtin⟩ :=
    exists_pLocalForwardDifference_artin_identity
      (p := p) rho (Nat.card G)
  have hpowInt :
      (p : ℤ) ^ Nat.card G ∣
        (Nat.card G : ℤ) * D := by
    refine ⟨∑ C : CyclicSubgroup G,
      c C * (cyclicCosetTensorMultiplicity rho C : ℤ), ?_⟩
    simpa only [D] using hArtin
  have hpowInt' :
      ((p ^ Nat.card G : ℕ) : ℤ) ∣
        (Nat.card G : ℤ) * D := by
    simpa only [Nat.cast_pow] using hpowInt
  have hpowNat :
      p ^ Nat.card G ∣ Nat.card G * D.natAbs := by
    have habs := (Int.natCast_dvd).mp hpowInt'
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using habs
  have hpDabs : ¬p ∣ D.natAbs := by
    intro h
    exact hpD ((Int.natCast_dvd).mpr h)
  have hcoprime :
      (p ^ Nat.card G).Coprime D.natAbs :=
    ((Fact.out : p.Prime).coprime_pow_of_not_dvd hpDabs).symm
  have hpowCard :
      p ^ Nat.card G ∣ Nat.card G :=
    hcoprime.dvd_of_dvd_mul_right hpowNat
  have hle :
      p ^ Nat.card G ≤ Nat.card G :=
    Nat.le_of_dvd Nat.card_pos hpowCard
  exact
    (Nat.not_lt_of_ge hle)
      (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)

/-- Equivalently, every prime misses at least one monomial
multiplicity. -/
theorem exists_brauerAtom_prime_not_dvd
    (rho : Representation ℂ G V)
    [Representation.IsIrreducible rho] :
    ∃ a : BrauerAtom G,
      ¬p ∣ brauerMultiplicity rho a := by
  classical
  simpa only [not_forall] using
    not_forall_prime_dvd_brauerMultiplicity
      (p := p) rho

end PrimewiseContradiction

section BrauerMultiplicityGCD

variable {G V : Type} [Group G] [Fintype G]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The p-local contradiction supplies the primewise witness required by
the finite gcd reduction. -/
theorem hasPrimewiseBrauerWitness_of_irreducible
    (rho : Representation ℂ G V)
    [Representation.IsIrreducible rho] :
    HasPrimewiseBrauerWitness rho := by
  intro p hp _hpgcd
  letI : Fact p.Prime := ⟨hp⟩
  exact exists_brauerAtom_prime_not_dvd
    (p := p) rho

/-- Brauer's gcd-one multiplicity theorem for irreducible complex
representations of finite groups. -/
theorem brauerMultiplicityGCD_eq_one
    (rho : Representation ℂ G V)
    [Representation.IsIrreducible rho] :
    brauerMultiplicityGCD rho = 1 :=
  brauerMultiplicityGCD_eq_one_of_primewise rho
    (hasPrimewiseBrauerWitness_of_irreducible rho)

/-- Every irreducible complex representation descends to the cyclotomic
field generated by the exponent roots of unity. -/
theorem irreducible_descends_to_cyclotomic
    (rho : Representation ℂ G V)
    [Representation.IsIrreducible rho] :
    Descends (cyclotomicEmbedding G) rho :=
  irreducible_descends_of_brauerMultiplicityGCD_eq_one
    rho (brauerMultiplicityGCD_eq_one rho)

end BrauerMultiplicityGCD

end

end Submission.Helpers
