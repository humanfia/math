import Submission.SmallFiveCross
import Submission.SmallFiveOnePairComplete

namespace Submission.SmallFiveNormalize

open NumberField
open scoped ZMod

set_option maxHeartbeats 800000

private lemma zmod_five_two_ne_zero : (2 : ZMod 5) ≠ 0 := by decide

private lemma zmod_five_three_mul_two : (3 : ZMod 5) * 2 = 1 := by decide

/-- Applying the squarefree phase automorphism which doubles the phase
indices produces a fresh integral residue decomposition.  Its coefficients,
up to the irrelevant common additive constant, are the old coefficients
reindexed by multiplication by three (the inverse of two modulo five). -/
lemma exists_double_dilated_decomposition
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 5)]
    [IsCyclotomicExtension {5 * m} ℚ K]
    (hpm : Nat.Coprime 5 m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range 5,
        IsCyclotomicExtension.zeta (5 * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart 5 r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (5 * m) ℚ K ^ 5) = β)
    (hβ_int : IsIntegral ℤ β) :
    ∃ (T : K ≃ₐ[ℚ] K) (f' : Polynomial ℤ),
      (∀ x : K, x ∈ Cassels.lowerCyclotomicField (K := K) 5 m →
        T x = x) ∧
      (∀ r : ZMod 5,
        T (Cassels.squarefreeWeight (K := K) 5 m r) =
          Cassels.squarefreeWeight (K := K) 5 m (2 * r)) ∧
      (∑ r ∈ Finset.range 5,
          IsCyclotomicExtension.zeta (5 * m) ℚ K ^ r *
            (CyclotomicRepresentation.residuePart 5 r f').eval₂
              (algebraMap ℤ K)
              (IsCyclotomicExtension.zeta (5 * m) ℚ K ^ 5) = T β) ∧
      ∀ r s : ZMod 5,
        Cassels.squarefreeCoeff (K := K) 5 m f' r =
            Cassels.squarefreeCoeff (K := K) 5 m f' s ↔
          Cassels.squarefreeCoeff (K := K) 5 m f (3 * r) =
            Cassels.squarefreeCoeff (K := K) 5 m f (3 * s) := by
  classical
  let coeff : ZMod 5 → K :=
    Cassels.squarefreeCoeff (K := K) 5 m f
  let weight : ZMod 5 → K :=
    Cassels.squarefreeWeight (K := K) 5 m
  obtain ⟨T, hTfix, hTweight⟩ :=
    SquarefreeLinear.exists_fixing_aut_weight_dilate
      (K := K) 5 m hpm 2 zmod_five_two_ne_zero
  have hTβ_int : IsIntegral ℤ (T β) := by
    exact hβ_int.map T.toAlgHom
  obtain ⟨f', -, hf'⟩ :=
    CyclotomicRepresentation.exists_int_polynomial_residue_decomposition
      (5 * m) hTβ_int
  have hβ' :
      ∑ r ∈ Finset.range 5,
          IsCyclotomicExtension.zeta (5 * m) ℚ K ^ r *
            (CyclotomicRepresentation.residuePart 5 r f').eval₂
              (algebraMap ℤ K)
              (IsCyclotomicExtension.zeta (5 * m) ℚ K ^ 5) = T β :=
    hf' 5 (by norm_num)
  let coeff' : ZMod 5 → K :=
    Cassels.squarefreeCoeff (K := K) 5 m f'
  have hweighted :
      ∑ r : ZMod 5, weight r * coeff r = β := by
    calc
      ∑ r : ZMod 5, weight r * coeff r =
          ∑ r : ZMod 5,
            IsCyclotomicExtension.zeta (5 * m) ℚ K ^ r.val *
              Cassels.residueBlock 5 m f r := by
                apply Finset.sum_congr rfl
                intro r _
                exact Cassels.squarefreeWeight_mul_coeff 5 m f r
      _ = ∑ r ∈ Finset.range 5,
          IsCyclotomicExtension.zeta (5 * m) ℚ K ^ r *
            (CyclotomicRepresentation.residuePart 5 r f).eval₂
              (algebraMap ℤ K)
              (IsCyclotomicExtension.zeta (5 * m) ℚ K ^ 5) := by
                rw [Cassels.sum_range_eq_sum_zmod]
                rfl
      _ = β := hβ
  have hweighted' :
      ∑ r : ZMod 5, weight r * coeff' r = T β := by
    calc
      ∑ r : ZMod 5, weight r * coeff' r =
          ∑ r : ZMod 5,
            IsCyclotomicExtension.zeta (5 * m) ℚ K ^ r.val *
              Cassels.residueBlock 5 m f' r := by
                apply Finset.sum_congr rfl
                intro r _
                exact Cassels.squarefreeWeight_mul_coeff 5 m f' r
      _ = ∑ r ∈ Finset.range 5,
          IsCyclotomicExtension.zeta (5 * m) ℚ K ^ r *
            (CyclotomicRepresentation.residuePart 5 r f').eval₂
              (algebraMap ℤ K)
              (IsCyclotomicExtension.zeta (5 * m) ℚ K ^ 5) := by
                rw [Cassels.sum_range_eq_sum_zmod]
                rfl
      _ = T β := hβ'
  have hTweighted :
      T β = ∑ r : ZMod 5, weight (2 * r) * coeff r := by
    calc
      T β = T (∑ r : ZMod 5, weight r * coeff r) := by rw [hweighted]
      _ = ∑ r : ZMod 5, weight (2 * r) * coeff r := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro r _
        dsimp only [weight, coeff]
        rw [map_mul, hTweight,
          hTfix _ (Cassels.squarefreeCoeff_mem_lower
            (K := K) 5 m hpm f r)]
  have hthree_two (r : ZMod 5) : 3 * (2 * r) = r := by
    calc
      3 * (2 * r) = ((3 : ZMod 5) * 2) * r := by rw [mul_assoc]
      _ = r := by rw [zmod_five_three_mul_two, one_mul]
  let u : (ZMod 5)ˣ := Units.mk0 2 zmod_five_two_ne_zero
  have hu (r : ZMod 5) : (Units.mulLeft u) r = 2 * r := by
    rfl
  have hreindex :
      ∑ r : ZMod 5, weight (2 * r) * coeff (3 * (2 * r)) =
        ∑ r : ZMod 5, weight r * coeff (3 * r) := by
    simpa only [hu] using
      (Equiv.sum_comp (Units.mulLeft u)
        (fun r : ZMod 5 => weight r * coeff (3 * r)))
  have htarget :
      ∑ r : ZMod 5, weight r * (coeff' r - coeff (3 * r)) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hweighted']
    have hold :
        ∑ r : ZMod 5, weight r * coeff (3 * r) = T β := by
      rw [← hreindex]
      simp_rw [hthree_two]
      exact hTweighted.symm
    rw [hold, sub_self]
  have hconstant :
      ∀ r s : ZMod 5,
        coeff' r - coeff (3 * r) = coeff' s - coeff (3 * s) := by
    apply SquarefreeLinear.coefficients_constant_of_weighted_sum_eq_zero
      5 m hpm (fun r => coeff' r - coeff (3 * r))
    · intro r
      exact sub_mem
        (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f' r)
        (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f (3 * r))
    · exact htarget
  refine ⟨T, f', hTfix, hTweight, hβ', ?_⟩
  intro r s
  have hc := hconstant r s
  constructor <;> intro h
  · change coeff' r = coeff' s at h
    rw [h] at hc
    exact sub_right_inj.mp hc
  · change coeff (3 * r) = coeff (3 * s) at h
    rw [h] at hc
    exact sub_left_inj.mp hc

end Submission.SmallFiveNormalize
