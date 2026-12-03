/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/HomogeneousCompletion.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.HomogeneousApproximation

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Lib.BR3Homogenization.FiniteObservations
open Submission.Lib.BR3Homogenization.ProfileSelection
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Classical

/-- Limits of a countable family approximating the same observations
are Cauchy whenever the approximation costs vanish. -/
theorem cauchy_profile_of_common_approximations {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
    (p f : ∀ n, Ω n → ℝ) (g : ℕ → ∀ n, Ω n → ℝ)
    (hp : ∀ n ω, 0 ≤ p n ω) (d error : ℕ → ℝ)
    (herror : Tendsto error atTop (𝓝 0))
    (hmean : ∀ k, Tendsto (fun n => ∑ ω, p n ω * g k n ω) atTop (𝓝 (d k)))
    (happrox : ∀ k, ∀ᶠ n in atTop, (∑ ω, p n ω * |f n ω - g k n ω|) ≤ error k) :
    CauchySeq d := by
  have hbound (k j : ℕ) : |d k - d j| ≤ error k + error j := by
    apply le_of_tendsto_of_tendsto ((hmean k).sub (hmean j)).abs tendsto_const_nhds
    filter_upwards [happrox k, happrox j] with n hkn hjn
    calc
      _ = |∑ ω, p n ω * (g k n ω - g j n ω)| := by
        congr 1
        simp only [mul_sub, sum_sub_distrib]
      _ ≤ ∑ ω, p n ω * |g k n ω - g j n ω| := by
        simpa only [abs_mul, abs_of_nonneg (hp n _)] using
          abs_sum_le_sum_abs (fun ω => p n ω * (g k n ω - g j n ω)) univ
      _ ≤ ∑ ω, p n ω * (|f n ω - g k n ω| + |f n ω - g j n ω|) := by
        apply sum_le_sum
        intro ω _
        apply mul_le_mul_of_nonneg_left _ (hp n ω)
        simpa only [abs_sub_comm (g k n ω) (f n ω)] using
          abs_sub_le (g k n ω) (f n ω) (g j n ω)
      _ = (∑ ω, p n ω * |f n ω - g k n ω|) +
          (∑ ω, p n ω * |f n ω - g j n ω|) := by simp only [mul_add, sum_add_distrib]
      _ ≤ _ := add_le_add hkn hjn
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (herror.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity)))
  refine ⟨N, fun i hi j hj => ?_⟩
  rw [Real.dist_eq]
  exact (hbound i j).trans_lt (by linarith only [hN i hi, hN j hj])

/-- Dense homogeneous recovery data construct their real-depth limit.
The limiting exponent is fixed by the countable original exponents;
passing to a further law sequence is unnecessary. -/
theorem exists_homogeneous_of_recovery_approximations
    {Ω Parent Child : ℕ → Type*} {Parent' Child' : ℕ → ℕ → Type*}
    [∀ n, Fintype (Ω n)] [∀ n, Fintype (Parent n)] [∀ n, Fintype (Child n)]
    [∀ k n, Fintype (Parent' k n)] [∀ k n, Fintype (Child' k n)]
    (e : ℕ → ℝ) (p : ∀ n, Ω n → ℝ)
    (X : ∀ n, Ω n → Parent n) (Y : ∀ n, Ω n → Child n)
    (X' : ∀ k n, Ω n → Parent' k n) (Y' : ∀ k n, Ω n → Child' k n)
    (hp : ∀ n ω, 0 ≤ p n ω) (hp1 : ∀ n, ∑ ω, p n ω = 1)
    (he : ∀ n, 0 < e n) (he1 : ∀ n, e n < 1)
    (d error : ℕ → ℝ) (herror : Tendsto error atTop (𝓝 0))
    (H : ∀ k, Homogeneous e p (X' k) (Y' k) (d k))
    (hrec : ∀ k, ∀ᶠ n in atTop,
      (Obs.condEnt (p n) (fun ω => (X n ω, Y n ω)) (fun ω => (X' k n ω, Y' k n ω)) +
        Obs.condEnt (p n) (fun ω => (X' k n ω, Y' k n ω)) (fun ω => (X n ω, Y n ω)) +
        (Obs.condEnt (p n) (X n) (X' k n) + Obs.condEnt (p n) (X' k n) (X n))) /
          Real.log (1 / e n) ≤ error k) :
    ∃ a : ℝ, Tendsto d atTop (𝓝 a) ∧ Homogeneous e p X Y a := by
  have hmean (k : ℕ) : Tendsto
      (fun n => ∑ ω, p n ω * surprise (e n) (p n) (X' k n) (Y' k n) ω) atTop (𝓝 (d k)) := by
    simpa only [entropy_eq_expectation] using (H k).1
  have happ (k : ℕ) : ∀ᶠ n in atTop,
      (∑ ω, p n ω * |surprise (e n) (p n) (X n) (Y n) ω -
        surprise (e n) (p n) (X' k n) (Y' k n) ω|) ≤ error k := by
    filter_upwards [hrec k] with n hn
    exact (normalized_surprise_mean_difference_le (p n) (hp n) (X n) (Y n) (X' k n) (Y' k n)
      (Real.log_pos ((one_lt_div (he n)).mpr (he1 n)))).trans hn
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete
    (cauchy_profile_of_common_approximations p
      (fun n => surprise (e n) (p n) (X n) (Y n))
      (fun k n => surprise (e n) (p n) (X' k n) (Y' k n)) hp d error herror hmean happ)
  exact ⟨a, ha, homogeneous_of_recovery_approximations e p X Y X' Y' hp hp1 he he1 d error ha herror H hrec⟩

end Submission.Obl.br3_selected_profile_affine_block_laws
