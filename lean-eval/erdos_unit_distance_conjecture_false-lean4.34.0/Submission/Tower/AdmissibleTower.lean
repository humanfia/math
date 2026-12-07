/-
The cyclotomic-quadratic packaging in this file is adapted from
`logical-intelligence/erdos-unit-distance`, commit
`b6493074dd103ca32ea4f5e9b0bc9cb3a0379f2e` (Apache-2.0),
`Internal/Section3.lean`.  The final interface is stated directly for the
checked `Submission.TowerInterface`, avoiding the source project's
conditional class-field-tower structures.
-/

import Submission.Tower.KilledSplitting
import Submission.Tower.UnramifiedDiscriminant
import Submission.RootDiscriminant
import Submission.TowerInterface
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

namespace Submission.Tower

open NumberField
open Submission.IdealClass

/-- Adjoining a primitive fourth root of unity to a totally real number field
packages that field and any fixed collection of completely split primes as an
`AdmissibleDatum`. -/
theorem exists_admissibleDatum_adjoin_i
    (L : Type) [Field L] [NumberField L] [NumberField.IsTotallyReal L]
    (t : ℕ) (ht : 0 < t) (q : Fin t → ℕ)
    (hqPrime : ∀ b, (q b).Prime)
    (hqInj : Function.Injective q)
    (hqMod4 : ∀ b, q b % 4 = 1)
    (hqSplits : ∀ b,
      (∀ 𝔭 ∈ (Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 L),
          𝔭.ramificationIdx ℤ = 1 ∧ 𝔭.inertiaDeg ℤ = 1) ∧
        ((Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 L)).ncard =
          Module.finrank ℚ L) :
    ∃ A : AdmissibleDatum,
      Nonempty (A.L ≃ₐ[ℚ] L) ∧
        ∃ htEq : A.t = t,
          ∀ b : Fin t, A.q (Fin.cast htEq.symm b) = q b := by
  classical
  let K := CyclotomicField 4 L
  letI : IsCyclotomicExtension ({4} : Set ℕ) L K := by
    dsimp [K]
    exact
      CyclotomicField.instIsCyclotomicExtensionSingletonNatSetOfCharZero
        (n := 4) (K := L)
  obtain ⟨iK, hiKprim⟩ :=
    IsCyclotomicExtension.exists_isPrimitiveRoot L K
      (by simp : 4 ∈ ({4} : Set ℕ)) (by decide : (4 : ℕ) ≠ 0)
  have hiKsq : iK * iK = (-1 : K) := by
    have hsqPrim : IsPrimitiveRoot (iK ^ 2) 2 :=
      hiKprim.pow_of_dvd (by decide : (2 : ℕ) ≠ 0)
        (by decide : 2 ∣ 4)
    simpa [pow_two] using
      (IsPrimitiveRoot.eq_neg_one_of_two_right hsqPrim)
  haveI : Algebra.IsIntegral L K := Algebra.IsIntegral.of_finite L K
  have hiKint : IsIntegral L iK := Algebra.IsIntegral.isIntegral iK
  have hiKnotRange : iK ∉ (algebraMap L K).range := by
    rintro ⟨a, ha⟩
    have ha2 : a * a = (-1 : L) := by
      apply (algebraMap L K).injective
      simpa [ha, hiKsq]
    obtain ⟨φ⟩ := (inferInstance : Nonempty (L →+* ℂ))
    have hφ : NumberField.ComplexEmbedding.IsReal φ :=
      NumberField.IsTotallyReal.complexEmbedding_isReal φ
    let ψ : L →+* ℝ := hφ.embedding
    have hψ : ψ a * ψ a = -1 := by
      simpa using congrArg ψ ha2
    nlinarith [mul_self_nonneg (ψ a)]
  have hdegGe : 2 ≤ (minpoly L iK).natDegree :=
    (minpoly.two_le_natDegree_iff hiKint).2 hiKnotRange
  have hroot :
      Polynomial.aeval iK (Polynomial.X ^ 2 + 1 : Polynomial L) = 0 := by
    simp [Polynomial.aeval_def, hiKsq, pow_two]
  have hdiv :
      minpoly L iK ∣ (Polynomial.X ^ 2 + 1 : Polynomial L) :=
    minpoly.dvd L iK hroot
  have hdegPoly :
      (Polynomial.X ^ 2 + (1 : Polynomial L)).natDegree = 2 := by
    simpa using
      (Polynomial.natDegree_X_pow_add_C
        (R := L) (n := 2) (r := (1 : L)))
  have hdegLe : (minpoly L iK).natDegree ≤ 2 := by
    have h := Polynomial.natDegree_le_of_dvd hdiv
      (Polynomial.X_pow_add_C_ne_zero
        (R := L) (n := 2) (by decide : 0 < (2 : ℕ)) (1 : L))
    simpa [hdegPoly] using h
  have hdeg : (minpoly L iK).natDegree = 2 := by omega
  have hgen : IntermediateField.adjoin L ({iK} : Set K) = ⊤ := by
    simpa using
      (IsCyclotomicExtension.adjoin_primitive_root_eq_top
        (A := L) (B := K) (n := 4) hiKprim)
  have hfinrank : Module.finrank L K = 2 := by
    rw [← hdeg]
    exact (
      (Field.primitive_element_iff_minpoly_natDegree_eq
        (F := L) (E := K) iK).1 hgen).symm
  haveI : Module.Free L K := inferInstance
  haveI : Algebra.IsQuadraticExtension L K :=
    { finrank_eq_two' := hfinrank }
  let A : AdmissibleDatum :=
    { L := L
      K := K
      i_K := iK
      i_K_sq := hiKsq
      t := t
      t_pos := ht
      q := q
      q_prime := hqPrime
      q_inj := hqInj
      q_mod4 := hqMod4
      q_splits_in_L := hqSplits }
  refine ⟨A, ⟨1⟩, rfl, ?_⟩
  intro b
  rfl

/-- The denominator in an admissible datum depends only on the transported
finite family of rational split primes. -/
theorem admissibleDatum_denom_eq_of_prime_family
    (A : AdmissibleDatum) (t : ℕ) (q : Fin t → ℕ)
    (htEq : A.t = t)
    (hqEq : ∀ b : Fin t, A.q (Fin.cast htEq.symm b) = q b) :
    A.denom = (∏ b, q b) ^ 2 := by
  cases htEq
  unfold AdmissibleDatum.denom AdmissibleDatum.Q
  congr 1
  apply Finset.prod_congr rfl
  intro b _
  exact hqEq b

/-- Root discriminant is invariant under an equivalence of number fields. -/
theorem rootDiscr_eq_of_algEquiv
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    (e : K ≃ₐ[ℚ] L) :
    NumberField.rootDiscr K = NumberField.rootDiscr L := by
  rw [NumberField.rootDiscr_def, NumberField.rootDiscr_def,
    NumberField.discr_eq_discr_of_algEquiv K e,
    e.toLinearEquiv.finrank_eq]

/-- An infinite unramified pro-`3` quotient with finitely many killed split
primes supplies the exact admissible family required by the checked
unit-distance construction. -/
theorem erdos_unit_distance_of_infinite_unramified_quotient
    (F : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F]
    (t : ℕ) (ht : 0 < t) (q : Fin t → ℕ)
    (hqPrime : ∀ b, (q b).Prime)
    (hqInj : Function.Injective q)
    (hqMod4 : ∀ b, q b % 4 = 1)
    (hqSplitsF : ∀ b,
      (∀ 𝔭 ∈ (Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 F),
          𝔭.ramificationIdx ℤ = 1 ∧ 𝔭.inertiaDeg ℤ = 1) ∧
        ((Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 F)).ncard =
          Module.finrank ℚ F)
    (Q : ProPQuotient 3 (MaxUnramifiedProPGaloisGroup F 3))
    (hQInfinite : Infinite Q.Q)
    (hKilled : ∀ b (𝔭 : Ideal (𝓞 F))
        (hp : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥),
      𝔭 ∈ (Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 F) →
      Q.map (splittingDetectorAt F 3 𝔭 hp hne) = 1)
    (hgamma : 0 < (t : ℝ) * Real.log 2 -
      Real.log ((max 2 (2 * NumberField.rootDiscr F)) ^ (8 : ℝ))) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, ∃ (n : ℕ)
        (P : Finset (EuclideanSpace ℝ (Fin 2))),
        N ≤ n ∧ P.card = n ∧
          (n : ℝ) ^ (1 + δ) ≤
            (LeanEval.Combinatorics.unitDist P : ℝ) := by
  classical
  letI : Infinite Q.Q := hQInfinite
  let T : ProPTowerFromQuotient F 3 Q :=
    Classical.choice (infiniteQuotient_gives_tower F 3 Q hQInfinite)
  let D : ℕ := (∏ b, q b) ^ 2
  have hD : 0 < D := by
    dsimp [D]
    exact pow_pos (Finset.prod_pos fun b _ ↦ (hqPrime b).pos) 2
  let gamma : ℝ := (t : ℝ) * Real.log 2 -
    Real.log ((max 2 (2 * NumberField.rootDiscr F)) ^ (8 : ℝ))
  have hgamma' : 0 < gamma := by simpa [gamma] using hgamma
  have htendHalfNat :
      Filter.Tendsto
        (fun m : ℕ ↦ Real.exp ((gamma / 2) * (m : ℝ)))
        Filter.atTop Filter.atTop := by
    apply Real.tendsto_exp_atTop.comp
    exact Filter.Tendsto.const_mul_atTop (by positivity)
      tendsto_natCast_atTop_atTop
  have htendQuarterNat :
      Filter.Tendsto
        (fun m : ℕ ↦ Real.exp ((gamma / 4) * (m : ℝ)))
        Filter.atTop Filter.atTop := by
    apply Real.tendsto_exp_atTop.comp
    exact Filter.Tendsto.const_mul_atTop (by positivity)
      tendsto_natCast_atTop_atTop
  have htendHalf :
      Filter.Tendsto
        (fun j ↦ Real.exp
          ((gamma / 2) * (Module.finrank ℚ (T.L j) : ℝ)))
        Filter.atTop Filter.atTop :=
    htendHalfNat.comp T.degree_tendsto
  have htendQuarter :
      Filter.Tendsto
        (fun j ↦ Real.exp
          ((gamma / 4) * (Module.finrank ℚ (T.L j) : ℝ)))
        Filter.atTop Filter.atTop :=
    htendQuarterNat.comp T.degree_tendsto
  apply Submission.TowerInterface.erdos_unit_distance_of_admissible_real_rootDiscr_data
    t D hD (NumberField.rootDiscr F) hgamma
  intro N
  obtain ⟨j, hjN, hjTwo⟩ :=
    ((htendHalf.eventually_ge_atTop (N : ℝ)).and
      (htendQuarter.eventually_ge_atTop 2)).exists
  have hsplitLayer : ∀ b,
      (∀ 𝔓 ∈ (Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver
          (𝓞 (T.L j)),
          𝔓.ramificationIdx ℤ = 1 ∧ 𝔓.inertiaDeg ℤ = 1) ∧
        ((Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver
          (𝓞 (T.L j))).ncard = Module.finrank ℚ (T.L j) := by
    intro b
    exact killedSplitting_in_tower F 3 Q T (q b) (hqPrime b)
      (hqSplitsF b) (hKilled b) j
  letI : NumberField.IsTotallyReal (T.L j) :=
    (T.unramified j).isTotallyReal
  obtain ⟨A, he, htEq, hqEq⟩ :=
    exists_admissibleDatum_adjoin_i (T.L j) t ht q
      hqPrime hqInj hqMod4 hsplitLayer
  let e : A.L ≃ₐ[ℚ] T.L j := Classical.choice he
  have hfEq : A.f = Module.finrank ℚ (T.L j) := by
    simpa [AdmissibleDatum.f] using e.toLinearEquiv.finrank_eq
  let d : ℕ := A.f - 1
  have hfd : A.f = d + 1 := by
    dsimp [d]
    have := A.f_pos
    omega
  have hdegEq :
      (Module.finrank ℚ (T.L j) : ℝ) = ((d + 1 : ℕ) : ℝ) := by
    exact_mod_cast hfEq.symm.trans hfd
  refine ⟨d, A, htEq,
    admissibleDatum_denom_eq_of_prime_family A t q htEq hqEq,
    hfd, ?_, ?_, ?_⟩
  · simpa [gamma, hdegEq, div_eq_mul_inv, mul_assoc, mul_left_comm,
      mul_comm] using hjN
  · simpa [gamma, hdegEq, div_eq_mul_inv, mul_assoc, mul_left_comm,
      mul_comm] using hjTwo
  · calc
      NumberField.rootDiscr A.L = NumberField.rootDiscr (T.L j) :=
        rootDiscr_eq_of_algEquiv e
      _ = NumberField.rootDiscr F := (T.unramified j).rootDiscr_eq
      _ ≤ NumberField.rootDiscr F := le_rfl

end Submission.Tower
