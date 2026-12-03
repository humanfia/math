/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/HomogeneousApproximation.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.SurpriseComparison
import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteL1Convergence
import Submission.Lib.BR3Homogenization.ProfileSelection

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Lib.BR3Homogenization.FiniteObservations
open Submission.Lib.BR3Homogenization.ProfileSelection
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Classical

/-- Both parts of homogeneity are equivalent to mean absolute convergence
of the actual sampled conditional surprises. No child-alphabet bound is
needed for this equivalence. -/
theorem homogeneous_iff_l1 {Ω Parent Child : ℕ → Type*}
    [∀ n, Fintype (Ω n)] [∀ n, Fintype (Parent n)] [∀ n, Fintype (Child n)]
    (e : ℕ → ℝ) (p : ∀ n, Ω n → ℝ)
    (X : ∀ n, Ω n → Parent n) (Y : ∀ n, Ω n → Child n)
    (hp : ∀ n ω, 0 ≤ p n ω) (hp1 : ∀ n, ∑ ω, p n ω = 1)
    (he : ∀ n, 0 < e n) (he1 : ∀ n, e n < 1) (d : ℝ) :
    Homogeneous e p X Y d ↔
      Tendsto (fun n => ∑ ω, p n ω * |surprise (e n) (p n) (X n) (Y n) ω - d|)
        atTop (𝓝 0) := by
  constructor
  · intro H
    have hm := H.1
    simp only [entropy_eq_expectation] at hm
    exact finite_l1_of_nonneg_mean_and_probability p
      (fun n => surprise (e n) (p n) (X n) (Y n)) hp hp1
      (fun n ω => surprise_nonneg (hp n) (he n) (he1 n) (X n) (Y n) ω) hm H.2
  · intro H
    obtain ⟨hm, hprob⟩ := finite_mean_and_probability_of_l1 p
      (fun n => surprise (e n) (p n) (X n) (Y n)) hp hp1 H
    exact ⟨by simpa only [entropy_eq_expectation] using hm, hprob⟩

/-- A double approximation needs no diagonal change of the laws: first
fix an approximation, pass to the original precision limit, then improve
the approximation. -/
theorem finite_l1_of_approximations {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
    (p f : ∀ n, Ω n → ℝ) (g : ℕ → ∀ n, Ω n → ℝ)
    (hp : ∀ n ω, 0 ≤ p n ω) (hp1 : ∀ n, ∑ ω, p n ω = 1)
    (d error : ℕ → ℝ) {a : ℝ}
    (hd : Tendsto d atTop (𝓝 a)) (herror : Tendsto error atTop (𝓝 0))
    (hg : ∀ k, Tendsto (fun n => ∑ ω, p n ω * |g k n ω - d k|) atTop (𝓝 0))
    (happrox : ∀ k, ∀ᶠ n in atTop, (∑ ω, p n ω * |f n ω - g k n ω|) ≤ error k) :
    Tendsto (fun n => ∑ ω, p n ω * |f n ω - a|) atTop (𝓝 0) := by
  have hnonneg (n : ℕ) : 0 ≤ ∑ ω, p n ω * |f n ω - a| :=
    sum_nonneg fun ω _ => mul_nonneg (hp n ω) (abs_nonneg _)
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun n => hb.trans_le (hnonneg n)
  · intro b hb
    have hevent := herror.eventually (gt_mem_nhds (show 0 < b / 4 by positivity))
    have hdist : ∀ᶠ k in atTop, |d k - a| < b / 4 := by
      simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hd) (b / 4) (by positivity)
    obtain ⟨k, hkerr, hkdist⟩ := (hevent.and hdist).exists
    filter_upwards [happrox k, (hg k).eventually (gt_mem_nhds (show 0 < b / 4 by positivity))]
      with n hn hgsmall
    have htri : (∑ ω, p n ω * |f n ω - a|) ≤
        (∑ ω, p n ω * |f n ω - g k n ω|) +
        (∑ ω, p n ω * |g k n ω - d k|) + |d k - a| := by
      have hpoint (ω : Ω n) : |f n ω - a| ≤
          |f n ω - g k n ω| + |g k n ω - d k| + |d k - a| := by
        calc
          _ = |(f n ω - g k n ω) + (g k n ω - d k) + (d k - a)| := by congr 1; ring
          _ ≤ |(f n ω - g k n ω) + (g k n ω - d k)| + |d k - a| := abs_add_le _ _
          _ ≤ _ := add_le_add (abs_add_le (f n ω - g k n ω) (g k n ω - d k)) le_rfl
      have hh := sum_le_sum (s := univ) (fun ω _ => mul_le_mul_of_nonneg_left (hpoint ω) (hp n ω))
      simpa only [mul_add, sum_add_distrib, ← sum_mul, hp1 n, one_mul] using hh
    linarith only [htri, hn, hgsmall, hkerr, hkdist, hb]

/-- Two-way recovery of both the joint child and its parent extends a
countable homogeneous family to a fixed real-depth observation. The law
sequence remains exactly the one in the hypotheses. -/
theorem homogeneous_of_recovery_approximations
    {Ω Parent Child : ℕ → Type*} {Parent' Child' : ℕ → ℕ → Type*}
    [∀ n, Fintype (Ω n)] [∀ n, Fintype (Parent n)] [∀ n, Fintype (Child n)]
    [∀ k n, Fintype (Parent' k n)] [∀ k n, Fintype (Child' k n)]
    (e : ℕ → ℝ) (p : ∀ n, Ω n → ℝ)
    (X : ∀ n, Ω n → Parent n) (Y : ∀ n, Ω n → Child n)
    (X' : ∀ k n, Ω n → Parent' k n) (Y' : ∀ k n, Ω n → Child' k n)
    (hp : ∀ n ω, 0 ≤ p n ω) (hp1 : ∀ n, ∑ ω, p n ω = 1)
    (he : ∀ n, 0 < e n) (he1 : ∀ n, e n < 1)
    (d error : ℕ → ℝ) {a : ℝ}
    (hd : Tendsto d atTop (𝓝 a)) (herror : Tendsto error atTop (𝓝 0))
    (H : ∀ k, Homogeneous e p (X' k) (Y' k) (d k))
    (hrec : ∀ k, ∀ᶠ n in atTop,
      (Obs.condEnt (p n) (fun ω => (X n ω, Y n ω)) (fun ω => (X' k n ω, Y' k n ω)) +
        Obs.condEnt (p n) (fun ω => (X' k n ω, Y' k n ω)) (fun ω => (X n ω, Y n ω)) +
        (Obs.condEnt (p n) (X n) (X' k n) + Obs.condEnt (p n) (X' k n) (X n))) /
          Real.log (1 / e n) ≤ error k) :
    Homogeneous e p X Y a := by
  apply (homogeneous_iff_l1 e p X Y hp hp1 he he1 a).mpr
  apply finite_l1_of_approximations p
    (fun n => surprise (e n) (p n) (X n) (Y n))
    (fun k n => surprise (e n) (p n) (X' k n) (Y' k n)) hp hp1 d error hd herror
  · intro k
    exact (homogeneous_iff_l1 e p (X' k) (Y' k) hp hp1 he he1 (d k)).mp (H k)
  · intro k
    filter_upwards [hrec k] with n hn
    exact (normalized_surprise_mean_difference_le (p n) (hp n) (X n) (Y n) (X' k n) (Y' k n)
      (Real.log_pos ((one_lt_div (he n)).mpr (he1 n)))).trans hn

end Submission.Obl.br3_selected_profile_affine_block_laws
