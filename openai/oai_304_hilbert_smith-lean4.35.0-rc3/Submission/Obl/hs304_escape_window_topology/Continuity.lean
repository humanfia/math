import Submission.Obl.hs304_escape_window_topology.Gauge

namespace Submission.Obl.hs304_escape_window_topology

open Filter Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Every finite power window is an identity neighbourhood. -/
lemma power_window_mem_nhds (K : Set G) (hK : K ∈ nhds (1 : G)) (n : ℕ) :
    {x : G | ∀ i : ℕ, i ≤ n → x ^ i ∈ K} ∈ nhds (1 : G) := by
  induction n with
  | zero =>
    have h1 : (1 : G) ∈ K := mem_of_mem_nhds hK
    simp [h1]
  | succ n hn =>
    have hp : {x : G | x ^ (n + 1) ∈ K} ∈ nhds (1 : G) :=
      ((continuous_pow (n + 1)).tendsto' 1 1 (one_pow _)).eventually hK
    filter_upwards [hn, hp] with x hx hp
    intro i hi
    by_cases he : i = n + 1
    · simpa [he] using hp
    · exact hx i (by omega)

/-- The reciprocal gauge tends to zero at the identity. -/
lemma gauge_tendsto (K : Set G) (hK : K ∈ nhds (1 : G)) :
    Tendsto (gauge K) (nhds (1 : G)) (nhds (0 : ℝ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  filter_upwards [power_window_mem_nhds K hK n] with x hx
  have hq := (gauge_window K (mem_of_mem_nhds hK) x n).mp hx
  have hbound : gauge K x ≤ 1 / ((n : ℝ) + 1) :=
    (le_div_iff₀ (Nat.cast_add_one_pos n)).mpr (by simpa [mul_comm] using hq)
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (gauge_nonneg K x)] using
    lt_of_le_of_lt hbound hn

end Submission.Obl.hs304_escape_window_topology
