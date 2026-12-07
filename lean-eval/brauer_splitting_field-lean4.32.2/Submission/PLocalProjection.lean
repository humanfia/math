import Submission.PLocalGCD

namespace Submission.Helpers

open scoped MonoidAlgebra TensorProduct

noncomputable section

section CharacterSumMultiplicity

variable {G V U : Type} [Group G] [Fintype G]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]

/-- Intertwining multiplicity is additive when the source character is a
finite sum of characters. -/
theorem finrank_intertwiningMap_eq_sum_of_source_characters
    {ι : Type} [Fintype ι]
    {W : ι → Type}
    [(i : ι) → AddCommGroup (W i)]
    [(i : ι) → Module ℂ (W i)]
    [(i : ι) → FiniteDimensional ℂ (W i)]
    (tau : Representation ℂ G U)
    (rho : Representation ℂ G V)
    (sigma : (i : ι) → Representation ℂ G (W i))
    (hchar : tau.character =
      ∑ i : ι, (sigma i).character) :
    Module.finrank ℂ (tau.IntertwiningMap rho) =
      ∑ i : ι,
        Module.finrank ℂ ((sigma i).IntertwiningMap rho) := by
  classical
  letI : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have htau :=
    Representation.card_inv_mul_sum_char_mul_char_eq_finrank
      tau rho
  have hsigma (i : ι) :=
    Representation.card_inv_mul_sum_char_mul_char_eq_finrank
      (sigma i) rho
  have hcast :
      (Module.finrank ℂ (tau.IntertwiningMap rho) : ℂ) =
        ∑ i : ι,
          (Module.finrank ℂ
            ((sigma i).IntertwiningMap rho) : ℂ) := by
    calc
      (Module.finrank ℂ (tau.IntertwiningMap rho) : ℂ) =
          (Nat.card G : ℂ)⁻¹ *
            ∑ g : G,
              rho.character g * tau.character g⁻¹ :=
        htau.symm
      _ = (Nat.card G : ℂ)⁻¹ *
            ∑ g : G,
              rho.character g *
                ∑ i : ι, (sigma i).character g⁻¹ := by
        rw [hchar]
        simp only [Finset.sum_apply]
      _ = ∑ g : G, ∑ i : ι,
            (Nat.card G : ℂ)⁻¹ *
              (rho.character g *
                (sigma i).character g⁻¹) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro g _hg
        rw [Finset.mul_sum]
        rw [Finset.mul_sum]
      _ = ∑ i : ι, ∑ g : G,
            (Nat.card G : ℂ)⁻¹ *
              (rho.character g *
                (sigma i).character g⁻¹) :=
        Finset.sum_comm
      _ = ∑ i : ι,
            ((Nat.card G : ℂ)⁻¹ *
              ∑ g : G,
                rho.character g *
                  (sigma i).character g⁻¹) := by
        apply Finset.sum_congr rfl
        intro i _hi
        rw [Finset.mul_sum]
      _ = ∑ i : ι,
            (Module.finrank ℂ
              ((sigma i).IntertwiningMap rho) : ℂ) := by
        apply Finset.sum_congr rfl
        intro i _hi
        rw [hsigma i]
  exact_mod_cast hcast

end CharacterSumMultiplicity

section OrbitProjectionFormula

variable {G X V : Type} [Group G] [Fintype G]
variable [MulAction G X] [Fintype X]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

noncomputable local instance :
    Fintype (MulAction.orbitRel.Quotient G X) :=
  Fintype.ofFinite _

/-- Tensoring by the permutation representation of a finite `G`-set has
multiplicity equal to the sum of restriction endomorphism dimensions over
its orbits. -/
theorem permutation_projection_multiplicity
    (rho : Representation ℂ G V) :
    Module.finrank ℂ
        ((rho.tprod
          (Representation.ofMulAction ℂ G X)).IntertwiningMap rho) =
      ∑ ω : MulAction.orbitRel.Quotient G X,
        Module.finrank ℂ
          (Representation.IntertwiningMap
            (rho.comp
              (MulAction.stabilizer G ω.out).subtype :
                Representation ℂ
                  (MulAction.stabilizer G ω.out) V)
            (rho.comp
              (MulAction.stabilizer G ω.out).subtype :
                Representation ℂ
                  (MulAction.stabilizer G ω.out) V)) := by
  classical
  let tau :=
    rho.tprod (Representation.ofMulAction ℂ G X)
  let sigma :
      (ω : MulAction.orbitRel.Quotient G X) →
        Representation ℂ G
          (V ⊗[ℂ]
            ℂ[RightCoset
              (MulAction.stabilizer G ω.out)]) :=
    fun ω =>
      rho.tprod
        (cosetRepresentation ℂ
          (MulAction.stabilizer G ω.out))
  have hchar :
      tau.character =
        ∑ ω : MulAction.orbitRel.Quotient G X,
          (sigma ω).character := by
    funext g
    simp only [Finset.sum_apply]
    calc
      tau.character g =
          rho.character g *
            (Nat.card
              (Function.fixedPoints
                (g • · : X → X)) : ℂ) := by
        rw [congrFun
          (Representation.char_tensor rho
            (Representation.ofMulAction ℂ G X)) g]
        simp only [Pi.mul_apply]
        rw [character_ofMulAction_eq_fixedPoints_ncard]
        rw [← Nat.card_coe_set_eq]
      _ = rho.character g *
            (∑ ω : MulAction.orbitRel.Quotient G X,
              cosetMark
                (MulAction.stabilizer G ω.out) g : ℕ) := by
        rw [fixedPointCard_eq_sum_orbit_cosetMark]
      _ = ∑ ω : MulAction.orbitRel.Quotient G X,
            rho.character g *
              (cosetMark
                (MulAction.stabilizer G ω.out) g : ℂ) := by
        push_cast
        rw [Finset.mul_sum]
      _ = ∑ ω : MulAction.orbitRel.Quotient G X,
            (sigma ω).character g := by
        apply Finset.sum_congr rfl
        intro ω _hω
        exact
          (tprod_cosetRepresentation_character
            rho (MulAction.stabilizer G ω.out) g).symm
  rw [finrank_intertwiningMap_eq_sum_of_source_characters
    tau rho sigma hchar]
  apply Finset.sum_congr rfl
  intro ω _hω
  let H := MulAction.stabilizer G ω.out
  calc
    Module.finrank ℂ ((sigma ω).IntertwiningMap rho) =
        Module.finrank ℂ
          ((Representation.ind H.subtype
            (rho.comp H.subtype)).IntertwiningMap rho) :=
      (intertwiningMapSourceEquiv rho
        (tensorCosetEquivIndRestriction rho H)).finrank_eq
    _ = Module.finrank ℂ
          (Representation.IntertwiningMap
            (rho.comp H.subtype : Representation ℂ H V)
            (rho.comp H.subtype : Representation ℂ H V)) :=
      finrank_ind_intertwining_eq_finrank_res
        H.subtype (rho.comp H.subtype) rho

/-- If all point stabilizers have hereditary cyclic-normal steps, the
permutation-tensor multiplicity has a `p²` factor under the global Brauer
divisibility hypothesis. -/
theorem prime_sq_dvd_permutation_projection_multiplicity
    {p : ℕ}
    (rho : Representation ℂ G V)
    (hglobal : ∀ a : BrauerAtom G,
      p ∣ brauerMultiplicity rho a)
    (hstabilizer : ∀ x : X,
      HasHereditaryCyclicNormalQuotientSteps
        (MulAction.stabilizer G x)) :
    p ^ 2 ∣
      Module.finrank ℂ
        ((rho.tprod
          (Representation.ofMulAction ℂ G X)).IntertwiningMap rho) := by
  classical
  rw [permutation_projection_multiplicity rho]
  apply Finset.dvd_sum
  intro ω _hω
  letI : Fintype (MulAction.stabilizer G ω.out) :=
    Fintype.ofFinite _
  exact
    prime_sq_dvd_restriction_end
      rho hglobal
        (MulAction.stabilizer G ω.out).subtype
        (MulAction.stabilizer G ω.out).subtype_injective
        (hstabilizer ω.out)

end OrbitProjectionFormula

end

end Submission.Helpers
