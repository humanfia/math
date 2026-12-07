import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.EnergyLength

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
open Set MeasureTheory Filter
open scoped Topology

/-- The elementary energy estimate on each member of a chart chain. -/
theorem interval_energy_ge_twice_length_sub_duration {v : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hv : IntervalIntegrable v volume a b)
    (hv2 : IntervalIntegrable (fun s => v s ^ 2) volume a b) :
    2 * (∫ s in a..b, v s) - (b - a) ≤ ∫ s in a..b, v s ^ 2 := by
  have hlin : IntervalIntegrable (fun s => 2 * v s - 1) volume a b :=
    (hv.const_mul 2).sub intervalIntegrable_const
  have hi := intervalIntegral.integral_mono_on hab hlin hv2
    (fun s _ => by nlinarith [sq_nonneg (v s - 1)])
  simpa only [intervalIntegral.integral_sub (hv.const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    smul_eq_mul, mul_one] using hi

/-- A lower bound on total length implies the same lower bound on the total
energy, without requiring the velocities of adjacent pieces to match. -/
theorem sum_energy_ge_of_sum_length_ge {N : ℕ} {t : ℕ → ℝ} {v : ℕ → ℝ → ℝ}
    (hmono : ∀ i < N, t i ≤ t (i + 1))
    (hv : ∀ i < N, IntervalIntegrable (v i) volume (t i) (t (i + 1)))
    (hv2 : ∀ i < N, IntervalIntegrable (fun s => v i s ^ 2) volume (t i) (t (i + 1)))
    (hlen : t N - t 0 ≤ ∑ i ∈ Finset.range N, ∫ s in t i..t (i + 1), v i s) :
    t N - t 0 ≤ ∑ i ∈ Finset.range N, ∫ s in t i..t (i + 1), v i s ^ 2 := by
  have hsum := Finset.sum_le_sum (s := Finset.range N) (fun i hi =>
    interval_energy_ge_twice_length_sub_duration (hmono i (Finset.mem_range.mp hi))
      (hv i (Finset.mem_range.mp hi)) (hv2 i (Finset.mem_range.mp hi)))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_range_sub] at hsum
  linarith

/-- The total energy of piecewise competitors has a local minimum whenever their
total length is at least that of the central unit-speed curve. -/
theorem piecewise_energy_local_min {N : ℕ} {t : ℕ → ℝ}
    {v : ℕ → ℝ → ℝ → ℝ} {E : ℝ → ℝ}
    (hmono : ∀ i < N, t i ≤ t (i + 1)) (hE0 : E 0 = t N - t 0)
    (hvar : ∀ᶠ u in 𝓝 (0 : ℝ),
      (∀ i < N, IntervalIntegrable (v i u) volume (t i) (t (i + 1))) ∧
      (∀ i < N, IntervalIntegrable (fun s => v i u s ^ 2) volume (t i) (t (i + 1))) ∧
      t N - t 0 ≤ ∑ i ∈ Finset.range N, ∫ s in t i..t (i + 1), v i u s ∧
      E u = ∑ i ∈ Finset.range N, ∫ s in t i..t (i + 1), v i u s ^ 2) :
    IsLocalMin E 0 := by
  filter_upwards [hvar] with u hu
  rw [hE0, hu.2.2.2]
  exact sum_energy_ge_of_sum_length_ge hmono hu.1 hu.2.1 hu.2.2.1

/-- Matched endpoint terms telescope across a chain, including chains with only
one piece. -/
theorem sum_linked_boundary_differences {N : ℕ} (hN : 0 < N) (left right : ℕ → ℝ)
    (hmatch : ∀ i, i + 1 < N → right i = left (i + 1)) :
    ∑ i ∈ Finset.range N, (right i - left i) = right (N - 1) - left 0 := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      simp
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      rw [Finset.sum_range_succ, ih hnpos (fun i hi => hmatch i (by omega))]
      have he := hmatch (n - 1) (by omega)
      have hnsub : n - 1 + 1 = n := by omega
      rw [hnsub] at he
      simp only [Nat.add_sub_cancel]
      linarith

/-- Differentiate the total energy twice using the piecewise first and second
variation formulas. -/
theorem hasDerivAt_deriv_finsetSum {ι : Type*} {s : Finset ι}
    {E E' : ι → ℝ → ℝ} {E'' : ι → ℝ} {a : ℝ}
    (hfirst : ∀ᶠ u in 𝓝 a, ∀ i ∈ s, HasDerivAt (E i) (E' i u) u)
    (hsecond : ∀ i ∈ s, HasDerivAt (E' i) (E'' i) a) :
    HasDerivAt (deriv (fun u => ∑ i ∈ s, E i u)) (∑ i ∈ s, E'' i) a := by
  apply (HasDerivAt.fun_sum hsecond).congr_of_eventuallyEq
  filter_upwards [hfirst] with u hu
  exact (HasDerivAt.fun_sum hu).deriv

/-- Nonnegativity of the total index form from the piecewise second variation
and cancellation of internal endpoint terms. -/
theorem sum_index_nonneg_of_local_min {N : ℕ} (hN : 0 < N)
    {E : ℝ → ℝ} {J left right : ℕ → ℝ}
    (hmin : IsLocalMin E 0) (hc : ContinuousAt E 0)
    (hleft : left 0 = 0) (hright : right (N - 1) = 0)
    (hmatch : ∀ i, i + 1 < N → right i = left (i + 1))
    (hsecond : deriv (deriv E) 0 =
      ∑ i ∈ Finset.range N, (2 * J i + 2 * (right i - left i))) :
    0 ≤ ∑ i ∈ Finset.range N, J i := by
  have h := second_deriv_nonneg_at_local_min hmin hc
  rw [hsecond, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_linked_boundary_differences hN left right hmatch, hleft, hright] at h
  linarith

/-- Sum the comparison of each local index with the same scalar model index. -/
theorem integral_nonneg_of_piecewise_index {N : ℕ} {t : ℕ → ℝ}
    {Q : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hmono : ∀ i < N, t i ≤ t (i + 1))
    (hQ : ∀ i < N, IntervalIntegrable (Q i) volume (t i) (t (i + 1)))
    (hf : ∀ i < N, IntervalIntegrable f volume (t i) (t (i + 1)))
    (hle : ∀ i < N, ∀ s ∈ Icc (t i) (t (i + 1)), Q i s ≤ f s)
    (hindex : 0 ≤ ∑ i ∈ Finset.range N, ∫ s in t i..t (i + 1), Q i s) :
    0 ≤ ∫ s in t 0..t N, f s := by
  have hsum := Finset.sum_le_sum (s := Finset.range N) (fun i hi =>
    intervalIntegral.integral_mono_on (hmono i (Finset.mem_range.mp hi))
      (hQ i (Finset.mem_range.mp hi)) (hf i (Finset.mem_range.mp hi))
      (hle i (Finset.mem_range.mp hi)))
  rw [intervalIntegral.sum_integral_adjacent_intervals hf] at hsum
  exact hindex.trans hsum

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
