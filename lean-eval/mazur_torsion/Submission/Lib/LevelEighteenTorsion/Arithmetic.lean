import Submission.Lib.LevelEighteenQuotient
namespace Submission.Lib.LevelEighteenTorsion
open Polynomial Submission.Lib.LevelEighteenQuotient
open scoped NumberField
noncomputable section
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
/-- The cubic field has a place above 17 of residue degree one, and the
two-division polynomial of the elliptic quotient has no root modulo 17. -/
theorem no_two_root (x : CubicField) : 4*x^3+(3*x-2)^2 ≠ 0 := by
  let f : ℤ[X] := X^3-3*X+1
  have hd : f.derivative.aeval (7 : ℤ_[17]) = 144 := by norm_num [f, derivative_sub, derivative_mul, map_ofNat]
  have hv : f.aeval (7 : ℤ_[17]) = 323 := by norm_num [f, map_ofNat]
  have hl : ‖f.aeval (7 : ℤ_[17])‖ < ‖f.derivative.aeval (7 : ℤ_[17])‖^2 := by
    rw [hd, hv, show ‖(144 : ℤ_[17])‖=1 from (PadicInt.norm_natCast_eq_one_iff (n := 144)).2 (by decide), one_pow]
    exact (PadicInt.norm_natCast_lt_one_iff (n := 323)).2 (by decide)
  obtain ⟨z,hz,-⟩ := hensels_lemma hl
  have hz' : z^3-3*z+1=0 := by simpa [f,map_ofNat] using hz
  let i : CubicField →+* ℚ_[17] := AdjoinRoot.lift (algebraMap ℚ _) (z : ℚ_[17]) (by
    simp only [cubic,eval₂_add,eval₂_sub,eval₂_mul,eval₂_X,eval₂_pow,eval₂_ofNat,eval₂_one]
    simpa only [map_add,map_sub,map_pow,map_mul,map_ofNat,map_one,map_zero,PadicInt.algebraMap_apply] using congrArg (algebraMap ℤ_[17] ℚ_[17]) hz')
  intro h
  let t := 4*i x
  have ht : t^3+9*t^2-48*t+64=0 := by
    have e := congrArg i h
    simp only [map_add,map_mul,map_sub,map_pow,map_ofNat,map_zero] at e
    dsimp [t]
    linear_combination 16*e
  have hi : IsIntegral ℤ_[17] t :=
    ⟨X^3+9*X^2-48*X+64, by monicity!, by simpa [map_ofNat] using ht⟩
  obtain ⟨u,hu⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have he : u^3+9*u^2-48*u+64=0 := by
    apply IsFractionRing.injective ℤ_[17] ℚ_[17]
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero,hu]
    exact ht
  exact (by decide : ∀ a : ZMod 17, a^3+9*a^2-48*a+64≠0) _
    (by simpa only [map_add,map_sub,map_mul,map_ofNat,map_pow,map_zero] using congrArg PadicInt.toZMod he)
local instance : NumberField CubicField := NumberField.mk
private abbrev R := 𝓞 CubicField
private def twoIdeal : Ideal R := Ideal.span {(2 : R)}
private theorem two_card : Nat.card (R ⧸ twoIdeal) = 8 := by
  have hd : Module.finrank ℚ CubicField = 3 := by
    rw [(AdjoinRoot.powerBasis cubic_irreducible.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
    dsimp [cubic]; compute_degree!
  rw [← Ideal.absNorm_eq_natCard, twoIdeal, show (2 : R) = ((2 : ℕ) : R) by rfl,
    Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, hd]
  decide
private def f₂ : (ZMod 2)[X] := X^3-3*X+1
private theorem f₂_irred : Irreducible f₂ := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [show f₂.natDegree=3 by dsimp [f₂]; compute_degree!]
    decide
  · intro x
    simpa [f₂,Polynomial.IsRoot] using (by decide : ∀ x : ZMod 2, x^3-3*x+1 ≠ 0) x
private theorem two_prime : twoIdeal.IsPrime := by
  let Q := R ⧸ twoIdeal
  have hcard : Nat.card Q = 8 := two_card
  let : Finite Q := Nat.finite_of_card_ne_zero (by omega)
  let : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let q := Ideal.Quotient.mk twoIdeal
  have htwo : (2 : Q)=0 := by
    change (2 : R ⧸ twoIdeal) = 0
    rw [← map_ofNat q 2, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  let : CharP Q 2 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 2)).2 htwo
  let z : R := ⟨AdjoinRoot.root cubic, (show IsIntegral ℤ (AdjoinRoot.root cubic) from
    ⟨X^3-3*X+1, by monicity!, by simpa [map_ofNat] using root_relation⟩)⟩
  have hz : z^3-3*z+1=0 := Subtype.ext (by exact root_relation)
  let : Fact (Irreducible f₂) := ⟨f₂_irred⟩
  let i : AdjoinRoot f₂ →+* Q := AdjoinRoot.lift (ZMod.castHom (dvd_refl 2) Q) (q z) (by
    simpa [f₂,map_ofNat] using congrArg q hz)
  let : Module.Finite (ZMod 2) (AdjoinRoot f₂) := (show f₂.Monic by dsimp [f₂]; monicity!).finite_adjoinRoot
  have hf : Nat.card (AdjoinRoot f₂)=8 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), (AdjoinRoot.powerBasis f₂_irred.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim, show f₂.natDegree=3 by dsimp [f₂]; compute_degree!]
    simp
  have hi := i.injective.bijective_of_nat_card_le (by rw [hf,hcard])
  apply Ideal.IsMaximal.isPrime
  apply Ideal.Quotient.maximal_of_isField
  exact ⟨⟨0,1,zero_ne_one⟩,mul_comm,by
    intro a ha
    obtain ⟨b,rfl⟩ := hi.surjective a
    have hb : b≠0 := fun e => ha (by simp [e])
    exact ⟨i b⁻¹, by rw [← map_mul, mul_inv_cancel₀ hb, map_one]⟩⟩
private def twoPlace : IsDedekindDomain.HeightOneSpectrum R :=
  ⟨twoIdeal,two_prime,Ideal.span_singleton_eq_bot.not.mpr (by norm_num)⟩
/-- The place above two is unramified and inert in the real cubic field. -/
def twoVal : Valuation CubicField (WithZero (Multiplicative ℤ)) := twoPlace.valuation CubicField
theorem twoVal_two : twoVal 2 = WithZero.exp (-1 : ℤ) := by
  rw [twoVal, ← map_ofNat (algebraMap R CubicField) 2, twoPlace.valuation_of_algebraMap]
  exact twoPlace.intValuation_singleton (by norm_num) rfl
abbrev Residue := IsLocalRing.ResidueField twoVal.valuationSubring
private def redIntegers : R →+* Residue :=
  (IsLocalRing.residue _).comp ((algebraMap R CubicField).codRestrict twoVal.valuationSubring
    (twoPlace.valuation_le_one (K := CubicField)))
private theorem red_surjective : Function.Surjective redIntegers := by
  intro z
  obtain ⟨u,rfl⟩ := IsLocalRing.residue_surjective z
  obtain ⟨a,ha⟩ := twoPlace.exists_valuation_sub_lt_of_integer u.property 1
  refine ⟨a, ?_⟩
  apply Ideal.Quotient.eq.mpr
  exact (twoVal.mem_maximalIdeal_iff CubicField).2 ha
private def redQuot : R ⧸ twoIdeal →+* Residue :=
  Ideal.Quotient.lift _ redIntegers (fun a ha => by
    apply (IsLocalRing.residue_eq_zero_iff _).2
    apply (twoVal.mem_maximalIdeal_iff CubicField).2
    exact (twoPlace.valuation_lt_one_iff_mem (K := CubicField) a).2 ha)
private theorem redQuot_surjective : Function.Surjective redQuot := by
  intro z
  obtain ⟨a,ha⟩ := red_surjective z
  exact ⟨Ideal.Quotient.mk _ a,ha⟩
theorem residue_finite : Finite Residue := by
  have := Nat.finite_of_card_ne_zero (by rw [two_card]; decide : Nat.card (R ⧸ twoIdeal) ≠ 0)
  exact Finite.of_surjective _ redQuot_surjective
theorem residue_card_le : Nat.card Residue ≤ 8 := by
  have := Nat.finite_of_card_ne_zero (by rw [two_card]; decide : Nat.card (R ⧸ twoIdeal) ≠ 0)
  rw [← two_card]
  exact Nat.card_le_card_of_surjective _ redQuot_surjective
end
end Submission.Lib.LevelEighteenTorsion
