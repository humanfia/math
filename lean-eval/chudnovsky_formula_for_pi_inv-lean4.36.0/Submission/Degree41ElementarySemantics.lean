import Submission.Degree41NewtonConvolution
import Submission.Degree41Finite.ElementaryZeroAggregate

set_option warningAsError false

noncomputable section

open scoped BigOperators

namespace Degree41TaylorKernel

theorem cast_alternatingSign_succ (h : Nat) :
    (Degree41Finite.alternatingSign (h + 1) : ℂ) = (-1 : ℂ) ^ h := by
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one h with heven | hodd
  · have hsucc : (h + 1) % 2 = 1 := by omega
    simp [Degree41Finite.alternatingSign, heven, hsucc]
  · have hsucc : (h + 1) % 2 = 0 := by omega
    simp [Degree41Finite.alternatingSign, hodd, hsucc]

theorem analytic_newton_coeff (k n : Nat) :
    (k : ℂ) * (analyticElementary k).coeff n =
      ∑ h ∈ Finset.range k,
        (-1 : ℂ) ^ h *
          (analyticElementary (k - (h + 1)) *
            analyticPowerSum (h + 1)).coeff n := by
  have h := congrArg (fun p : Polynomial ℂ ↦ p.coeff n)
    (analytic_newton_range k)
  rw [Polynomial.finsetSum_coeff] at h
  have hnat : (k : Polynomial ℂ) = Polynomial.C (k : ℂ) :=
    (Polynomial.C_eq_natCast k).symm
  have hneg : (-1 : Polynomial ℂ) = Polynomial.C (-1 : ℂ) := by
    simp
  have hterm (b : Nat) (p : Polynomial ℂ) :
      (((-1 : Polynomial ℂ) ^ b) * p).coeff n =
        (-1 : ℂ) ^ b * p.coeff n := by
    rw [hneg, ← Polynomial.C_pow, Polynomial.coeff_C_mul]
  rw [hnat, Polynomial.coeff_C_mul] at h
  simp_rw [mul_assoc, hterm] at h
  exact h

theorem cast_newtonRhs (k n : Nat) :
    (Degree41Finite.newtonRhs k n : ℂ) =
      ∑ h ∈ Finset.range k,
        (Degree41Finite.alternatingSign (h + 1) : ℂ) *
          (Degree41Finite.filteredConvolutionCoefficient
            (Degree41Finite.elementaryAt (k - (h + 1))) (h + 1) n : ℂ) := by
  rw [Degree41Finite.newtonRhs, foldl_range_add]
  simp only [zero_add]
  push_cast
  apply Finset.sum_congr rfl
  intro h _hh
  ring

theorem elementaryCoefficient_semantics (k n : Nat)
    (hk41 : k ≤ 41) (hn : n < Degree41Finite.cutoff) :
    (Degree41Finite.coeff (Degree41Finite.elementaryAt k) n : ℂ) =
      (analyticElementary k).coeff n := by
  induction k using Nat.strong_induction_on generalizing n with
  | ind k ih =>
      by_cases hkzero : k = 0
      · subst k
        let ni : Fin Degree41Finite.cutoff := ⟨n, hn⟩
        have hzero := Degree41Finite.elementaryAt_zero_coeff ni
        change Degree41Finite.coeff (Degree41Finite.elementaryAt 0) n =
          (if n = 0 then 1 else 0) at hzero
        rw [hzero, analyticElementary_zero]
        by_cases hnzero : n = 0 <;> simp [hnzero, Polynomial.coeff_one]
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hkzero
        let ni : Fin Degree41Finite.cutoff := ⟨n, hn⟩
        have hfinite := Degree41Finite.newton_recurrence k hkpos hk41 ni
        change (k : Int) *
            Degree41Finite.coeff (Degree41Finite.elementaryAt k) n =
          Degree41Finite.newtonRhs k n at hfinite
        have hfiniteC :
            (k : ℂ) *
                (Degree41Finite.coeff (Degree41Finite.elementaryAt k) n : ℂ) =
              (Degree41Finite.newtonRhs k n : ℂ) := by
          exact_mod_cast hfinite
        have hrhs : (Degree41Finite.newtonRhs k n : ℂ) =
            ∑ h ∈ Finset.range k,
              (-1 : ℂ) ^ h *
                (analyticElementary (k - (h + 1)) *
                  analyticPowerSum (h + 1)).coeff n := by
          rw [cast_newtonRhs]
          apply Finset.sum_congr rfl
          intro h hh
          have hh' : h < k := Finset.mem_range.mp hh
          have hi0 : 0 < h + 1 := by omega
          have hi41 : h + 1 ≤ 41 := by omega
          have hkprev : k - (h + 1) < k := by omega
          have hconv := truncPolynomial_mul_analyticPowerSum_coeff
            (Degree41Finite.elementaryAt (k - (h + 1))) (h + 1) n
            hi0 hi41 hn
          have hproduct :
              (truncPolynomial
                    (Degree41Finite.elementaryAt (k - (h + 1))) *
                  analyticPowerSum (h + 1)).coeff n =
                (analyticElementary (k - (h + 1)) *
                  analyticPowerSum (h + 1)).coeff n := by
            rw [mul_comm (truncPolynomial _) (analyticPowerSum _),
              mul_comm (analyticElementary _) (analyticPowerSum _)]
            apply coeff_mul_congr_right_below
            intro m hm
            rw [truncPolynomial_coeff _ m (lt_of_le_of_lt hm hn)]
            exact ih (k - (h + 1)) hkprev m (by omega)
              (lt_of_le_of_lt hm hn)
          rw [cast_alternatingSign_succ h, ← hconv, hproduct]
        have hanalytic := analytic_newton_coeff k n
        have hmul :
            (k : ℂ) *
                (Degree41Finite.coeff (Degree41Finite.elementaryAt k) n : ℂ) =
              (k : ℂ) * (analyticElementary k).coeff n :=
          hfiniteC.trans (hrhs.trans hanalytic.symm)
        have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hkpos)
        exact mul_left_cancel₀ hkC hmul

end Degree41TaylorKernel
