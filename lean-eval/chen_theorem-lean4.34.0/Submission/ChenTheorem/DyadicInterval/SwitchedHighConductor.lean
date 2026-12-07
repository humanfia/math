import Submission.ChenTheorem.DyadicInterval.SwitchedConductorReduction
import Submission.ChenTheorem.Lemma9.BombieriVinogradov.DyadicTypeII

set_option autoImplicit false

open Filter Real Finset
open scoped Classical

namespace Chen.DyadicInterval

open Chen.BombieriVinogradov

/-!
# High-conductor estimate for the switched sequence

The pair product is unique on its asymmetric prime ranges, so its grouped
coefficient has square norm at most one.  Together with the indicator norm
of the last-prime coefficient, this gives the two coefficient estimates
needed by the generic sharp bilinear large sieve.
-/

theorem restrictedPairCoefficient_sq_sum_le
    (x k M N : ℕ) :
    (∑ u ∈ Ioc M (M + N),
        ‖unorderedRestrictedPairCoefficient x k u‖ ^ 2) ≤ (N : ℝ) := by
  calc
    (∑ u ∈ Ioc M (M + N),
        ‖unorderedRestrictedPairCoefficient x k u‖ ^ 2) ≤
        ∑ _u ∈ Ioc M (M + N), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro u hu
      rw [norm_unorderedRestrictedPairCoefficient]
      split_ifs
      · exact_mod_cast pow_le_one₀ (Nat.zero_le _)
          (unorderedPairMultiplicity_le_one x u)
      · norm_num
    _ = (N : ℝ) := by simp

theorem restrictedLastCoefficient_sq_sum_le
    (x k M N : ℕ) :
    (∑ n ∈ Ioc M (M + N),
        ‖unorderedRestrictedLastCoefficient x k n‖ ^ 2) ≤ (N : ℝ) := by
  calc
    (∑ n ∈ Ioc M (M + N),
        ‖unorderedRestrictedLastCoefficient x k n‖ ^ 2) ≤
        ∑ _n ∈ Ioc M (M + N), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      rw [norm_unorderedRestrictedLastCoefficient]
      split_ifs <;> norm_num
    _ = (N : ℝ) := by simp

theorem restrictedSpectralMajorant_le
    {C : ℝ} (hC : 0 ≤ C) (x k D Q M K : ℕ)
    (hD : 1 ≤ D) (hM : 1 ≤ M) (hK : 1 ≤ K) :
    sharpBilinearSpectralMajorant C D Q M M K K
        (unorderedRestrictedPairCoefficient x k)
        (unorderedRestrictedLastCoefficient x k) ≤
      C ^ 2 *
        (((Q : ℝ) + (M : ℝ) / (D : ℝ)) / (M : ℝ)) *
        (((Q : ℝ) + (K : ℝ) / (D : ℝ)) / (K : ℝ)) := by
  have hpair := restrictedPairCoefficient_sq_sum_le x k M M
  have hlast := restrictedLastCoefficient_sq_sum_le x k K K
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  unfold sharpBilinearSpectralMajorant
  calc
    (C * ((Q : ℝ) + (M : ℝ) / (D : ℝ)) *
          ((∑ m ∈ Ioc M (M + M),
              ‖unorderedRestrictedPairCoefficient x k m‖ ^ 2) /
            (M : ℝ) ^ 2)) *
        (C * ((Q : ℝ) + (K : ℝ) / (D : ℝ)) *
          ((∑ n ∈ Ioc K (K + K),
              ‖unorderedRestrictedLastCoefficient x k n‖ ^ 2) /
            (K : ℝ) ^ 2)) ≤
      (C * ((Q : ℝ) + (M : ℝ) / (D : ℝ)) *
          ((M : ℝ) / (M : ℝ) ^ 2)) *
        (C * ((Q : ℝ) + (K : ℝ) / (D : ℝ)) *
          ((K : ℝ) / (K : ℝ) ^ 2)) := by
      gcongr
    _ = C ^ 2 *
        (((Q : ℝ) + (M : ℝ) / (D : ℝ)) / (M : ℝ)) *
        (((Q : ℝ) + (K : ℝ) / (D : ℝ)) / (K : ℝ)) := by
      field_simp [hMpos.ne', hKpos.ne']

/-- One dyadic rectangle restricted to the shifted product interval. -/
noncomputable def unorderedRestrictedIntervalRectangle {h : ℕ}
    (x k M K : ℕ) (ψ : DirichletCharacter ℂ h) : ℂ :=
  sharpBilinearRectangle x M M K K
      (unorderedRestrictedPairCoefficient x k)
      (unorderedRestrictedLastCoefficient x k) ψ -
    sharpBilinearRectangle (lowerTripleEndpoint x - 1) M M K K
      (unorderedRestrictedPairCoefficient x k)
      (unorderedRestrictedLastCoefficient x k) ψ

theorem unorderedRestrictedIntervalRectangle_eq_sum {h : ℕ}
    (x k M K : ℕ) (ψ : DirichletCharacter ℂ h) (hx : 2 ≤ x) :
    unorderedRestrictedIntervalRectangle x k M K ψ =
      ∑ u ∈ Ioc M (M + M),
        ∑ n ∈ Ioc K (K + K),
          if u * n ∈ tripleSupport x then
            unorderedRestrictedPairCoefficient x k u *
              unorderedRestrictedLastCoefficient x k n * ψ (u * n)
          else 0 := by
  unfold unorderedRestrictedIntervalRectangle sharpBilinearRectangle
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro u hu
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  unfold tripleSupport
  have hcutoff : lowerTripleEndpoint x - 1 ≤ x := by
    unfold lowerTripleEndpoint lowerEndpoint
    omega
  have hlowerPos : 0 < lowerTripleEndpoint x := by
    unfold lowerTripleEndpoint lowerEndpoint
    omega
  by_cases hupper : u * n ≤ x
  · rw [ite_eq_left hupper]
    by_cases hlower : lowerTripleEndpoint x ≤ u * n
    · have hnotBelow : ¬u * n ≤ lowerTripleEndpoint x - 1 := by omega
      simp [Finset.mem_Icc, hupper, hlower, hnotBelow]
    · have hbelow : u * n ≤ lowerTripleEndpoint x - 1 := by omega
      simp [Finset.mem_Icc, hupper, hlower, hbelow]
  · have hnotBelow : ¬u * n ≤ lowerTripleEndpoint x - 1 := by omega
    simp [Finset.mem_Icc, hupper, hnotBelow]

/-- The high-conductor character mean for one interval rectangle, before
inserting its elementary coefficient norms. -/
theorem unorderedRestrictedIntervalRectangle_mean_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x k D Q M K : ℕ),
        2 ≤ x → 1 ≤ D → D ≤ Q → 1 ≤ M → 1 ≤ K →
          (∑ i ∈ characterIndicesIoc D Q,
              primitiveDyadicWeight i *
                ‖unorderedRestrictedIntervalRectangle
                  x k M K i.2‖) ≤
            (1 / (2 * Real.pi)) *
              (Real.sqrt
                  (sharpBilinearSpectralMajorant C D Q M M K K
                    (unorderedRestrictedPairCoefficient x k)
                    (unorderedRestrictedLastCoefficient x k)) +
                Real.sqrt
                  (sharpBilinearSpectralMajorant C D Q M M K K
                    (unorderedRestrictedPairCoefficient x k)
                    (unorderedRestrictedLastCoefficient x k))) *
              (20 * (x : ℝ) * Real.log (2 * (x : ℝ))) := by
  rcases sharpBilinearRectangleMean_at_nat_le with ⟨C, hC, hmean⟩
  refine ⟨C, hC, ?_⟩
  intro x k D Q M K hx hD hDQ hM hK
  let a := unorderedRestrictedPairCoefficient x k
  let b := unorderedRestrictedLastCoefficient x k
  have htop := hmean x D Q M M K K a b hx hD hDQ hM hK
  have hlower := hmean (lowerTripleEndpoint x - 1) D Q M M K K a b
    (by unfold lowerTripleEndpoint lowerEndpoint; omega)
    hD hDQ hM hK
  calc
    (∑ i ∈ characterIndicesIoc D Q,
        primitiveDyadicWeight i *
          ‖unorderedRestrictedIntervalRectangle x k M K i.2‖) ≤
        ∑ i ∈ characterIndicesIoc D Q,
          primitiveDyadicWeight i *
            (‖sharpBilinearRectangle x M M K K a b i.2‖ +
              ‖sharpBilinearRectangle (lowerTripleEndpoint x - 1)
                M M K K a b i.2‖) := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left
      · exact norm_sub_le _ _
      · exact primitiveDyadicWeight_nonneg i
    _ =
        (∑ i ∈ characterIndicesIoc D Q,
          primitiveDyadicWeight i *
            ‖sharpBilinearRectangle x M M K K a b i.2‖) +
        ∑ i ∈ characterIndicesIoc D Q,
          primitiveDyadicWeight i *
            ‖sharpBilinearRectangle (lowerTripleEndpoint x - 1)
              M M K K a b i.2‖ := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib]
    _ ≤
        (1 / (2 * Real.pi)) *
            Real.sqrt (sharpBilinearSpectralMajorant C D Q M M K K a b) *
              (20 * (x : ℝ) * Real.log (2 * (x : ℝ))) +
          (1 / (2 * Real.pi)) *
            Real.sqrt (sharpBilinearSpectralMajorant C D Q M M K K a b) *
              (20 * ((lowerTripleEndpoint x - 1 : ℕ) : ℝ) *
                Real.log (2 * ((lowerTripleEndpoint x - 1 : ℕ) : ℝ))) :=
      add_le_add htop hlower
    _ ≤ (1 / (2 * Real.pi)) *
        (Real.sqrt (sharpBilinearSpectralMajorant C D Q M M K K a b) +
          Real.sqrt (sharpBilinearSpectralMajorant C D Q M M K K a b)) *
          (20 * (x : ℝ) * Real.log (2 * (x : ℝ))) := by
      have hendpoint : lowerTripleEndpoint x - 1 ≤ x := by
        unfold lowerTripleEndpoint lowerEndpoint
        omega
      have hlog :
          Real.log (2 * ((lowerTripleEndpoint x - 1 : ℕ) : ℝ)) ≤
            Real.log (2 * (x : ℝ)) := by
        apply Real.log_le_log
        · have hpos : 0 < lowerTripleEndpoint x - 1 := by
            unfold lowerTripleEndpoint lowerEndpoint
            omega
          exact_mod_cast Nat.mul_pos (by norm_num : 0 < 2) hpos
        · exact_mod_cast Nat.mul_le_mul_left 2 hendpoint
      have hscale :
          20 * ((lowerTripleEndpoint x - 1 : ℕ) : ℝ) *
              Real.log (2 * ((lowerTripleEndpoint x - 1 : ℕ) : ℝ)) ≤
            20 * (x : ℝ) * Real.log (2 * (x : ℝ)) := by
        have hlogNonneg :
            0 ≤ Real.log (2 * ((lowerTripleEndpoint x - 1 : ℕ) : ℝ)) :=
          Real.log_nonneg (by
            have hpos : 1 ≤ lowerTripleEndpoint x - 1 := by
              unfold lowerTripleEndpoint lowerEndpoint
              omega
            exact_mod_cast (show 1 ≤ 2 * (lowerTripleEndpoint x - 1) by
              omega))
        gcongr
      have hfac : 0 ≤ (1 / (2 * Real.pi)) *
          Real.sqrt (sharpBilinearSpectralMajorant C D Q M M K K a b) := by
        positivity
      calc
        _ ≤ (1 / (2 * Real.pi)) *
              Real.sqrt (sharpBilinearSpectralMajorant C D Q M M K K a b) *
                (20 * (x : ℝ) * Real.log (2 * (x : ℝ))) +
            (1 / (2 * Real.pi)) *
              Real.sqrt (sharpBilinearSpectralMajorant C D Q M M K K a b) *
                (20 * (x : ℝ) * Real.log (2 * (x : ℝ))) := by
          gcongr
        _ = _ := by ring

theorem unorderedRestrictedIntervalRectangle_mean_explicit :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x k D Q M K : ℕ),
        2 ≤ x → 1 ≤ D → D ≤ Q → 1 ≤ M → 1 ≤ K →
          (∑ i ∈ characterIndicesIoc D Q,
              primitiveDyadicWeight i *
                ‖unorderedRestrictedIntervalRectangle x k M K i.2‖) ≤
            (20 * C / Real.pi) * (x : ℝ) *
              Real.log (2 * (x : ℝ)) *
              Real.sqrt
                (((Q : ℝ) + (M : ℝ) / (D : ℝ)) / (M : ℝ) *
                  (((Q : ℝ) + (K : ℝ) / (D : ℝ)) / (K : ℝ))) := by
  rcases unorderedRestrictedIntervalRectangle_mean_le with
    ⟨C, hC, hmean⟩
  refine ⟨C, hC, ?_⟩
  intro x k D Q M K hx hD hDQ hM hK
  have hraw := hmean x k D Q M K hx hD hDQ hM hK
  let R : ℝ :=
    (((Q : ℝ) + (M : ℝ) / (D : ℝ)) / (M : ℝ)) *
      (((Q : ℝ) + (K : ℝ) / (D : ℝ)) / (K : ℝ))
  have hR : 0 ≤ R := by
    dsimp only [R]
    positivity
  have hmajorant := restrictedSpectralMajorant_le hC.le x k D Q M K
    hD hM hK
  have hmajorantR :
      sharpBilinearSpectralMajorant C D Q M M K K
          (unorderedRestrictedPairCoefficient x k)
          (unorderedRestrictedLastCoefficient x k) ≤
        C ^ 2 * R := by
    simpa only [R, mul_assoc] using hmajorant
  have hsqrt :
      Real.sqrt
          (sharpBilinearSpectralMajorant C D Q M M K K
            (unorderedRestrictedPairCoefficient x k)
            (unorderedRestrictedLastCoefficient x k)) ≤
        C * Real.sqrt R := by
    calc
      Real.sqrt
          (sharpBilinearSpectralMajorant C D Q M M K K
            (unorderedRestrictedPairCoefficient x k)
            (unorderedRestrictedLastCoefficient x k)) ≤
          Real.sqrt (C ^ 2 * R) := Real.sqrt_le_sqrt hmajorantR
      _ = Real.sqrt (C ^ 2) * Real.sqrt R := Real.sqrt_mul (sq_nonneg C) R
      _ = C * Real.sqrt R := by rw [Real.sqrt_sq_eq_abs, abs_of_pos hC]
  apply hraw.trans
  have hxreal : (1 : ℝ) ≤ 2 * (x : ℝ) := by
    exact_mod_cast (show 1 ≤ 2 * x by omega)
  have hlog : 0 ≤ Real.log (2 * (x : ℝ)) := Real.log_nonneg hxreal
  have hscale : 0 ≤ 20 * (x : ℝ) * Real.log (2 * (x : ℝ)) := by
    positivity
  calc
    (1 / (2 * Real.pi)) *
        (Real.sqrt
            (sharpBilinearSpectralMajorant C D Q M M K K
              (unorderedRestrictedPairCoefficient x k)
              (unorderedRestrictedLastCoefficient x k)) +
          Real.sqrt
            (sharpBilinearSpectralMajorant C D Q M M K K
              (unorderedRestrictedPairCoefficient x k)
              (unorderedRestrictedLastCoefficient x k))) *
        (20 * (x : ℝ) * Real.log (2 * (x : ℝ))) ≤
      (1 / (2 * Real.pi)) * (C * Real.sqrt R + C * Real.sqrt R) *
        (20 * (x : ℝ) * Real.log (2 * (x : ℝ))) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add hsqrt hsqrt) (by positivity)) hscale
    _ = (20 * C / Real.pi) * (x : ℝ) *
        Real.log (2 * (x : ℝ)) * Real.sqrt R := by ring

end Chen.DyadicInterval
