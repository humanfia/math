import Submission.Obl.Root.Cuts
import Submission.Obl.Root.Smoothing
import Submission.Obl.Root.Comparison

set_option autoImplicit false

namespace Submission.Obl.Root

open Finset Matrix MetricMarkovCotype

lemma cubic_bit {I : Type*} [DecidableEq I] (B : Finset I) (i : I) :
    cubic (bit B i) = bit B i := by
  rcases bit_binary B i with h|h <;> simp [h, cubic_zero, cubic_one]

lemma cotype_constant : (12*Real.sqrt 21)^2 = (3024 : ℝ) := by
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)]
  norm_num

/-- Assembly of Sections 2--5 of the supplied paper. -/
lemma l1_cotype_nonempty {n : ℕ} (t : ℕ) (ht : 1 ≤ t)
    (π : Fin (n+1) → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (hA : A ∈ rowStochastic ℝ (Fin (n+1)))
    (hstat : ∀ j, ∑ i, π i*A i j = π j) (x : Fin (n+1) → L1) :
    ∃ y : Fin (n+1) → L1, CotypeInequality (12*Real.sqrt 21) t π A x y := by
  classical
  let w := cutWeight x
  let z : Fin (n+1) → Finset (Fin (n+1)) → ℝ := fun i B => bit B i
  let h := harmonic A t z
  let y : Fin (n+1) → L1 := fun i => reconstruct x (fun B => cubic (h i B))
  have hw : ∀ B, 0 ≤ w B := fun B => norm_nonneg _
  have hz : ∀ i B, z i B = 0 ∨ z i B = 1 := fun i B => bit_binary B i
  have hstop : ∀ i, dist (x i) (y i) ≤ wnorm w (fun B => cubic (z i B)-cubic (h i B)) := by
    intro i
    have hh := reconstruct_contraction x (fun B => bit B i) (fun B => cubic (h i B))
    rw [reconstruct_bits] at hh
    simpa only [w, z, y, wnorm, Pi.sub_apply, cubic_bit] using hh
  have hmove : ∀ i j, dist (y i) (y j) ≤
      wnorm w (fun B => cubic (h j B)-cubic (h i B)) := by
    intro i j
    rw [dist_comm]
    exact reconstruct_contraction x (fun B => cubic (h j B)) (fun B => cubic (h i B))
  have hpot : ∀ k i, potential w (z k) (z i) = dist (x k) (x i)^2 := by
    intro k i
    change (quadratic (cutWeight x) (fun B => bit B i-bit B k))^2 = dist (x k) (x i)^2
    rw [cut_quadratic_distance, dist_comm]
  have hsm := smoothing_energy hA t π hπ hstat hw z hz
  simp_rw [hpot] at hsm
  have hcomp := geometric_endpoint_comparison hπ hA hstat x t ht
  refine ⟨y, ?_⟩
  unfold CotypeInequality
  calc
    _ ≤ (∑ i, π i*wnorm w (fun B => cubic (z i B)-cubic (h i B))^2)+
        (t : ℝ)*(∑ i, ∑ j, π i*A i j*wnorm w
          (fun B => cubic (h j B)-cubic (h i B))^2) := by
      apply add_le_add
      · apply sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (hstop i) 2) (hπ i)
      · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg t)
        apply sum_le_sum
        intro i _
        apply sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (hmove i j) 2)
          (mul_nonneg (hπ i) (nonneg_of_mem_rowStochastic hA))
    _ ≤ 108*endpointCost π (geom A t) x := hsm
    _ ≤ 108*(28*endpointCost π (cesaroAverage A t) x) :=
      mul_le_mul_of_nonneg_left hcomp (by norm_num)
    _ = _ := by rw [cotype_constant]; unfold endpointCost; ring

end Submission.Obl.Root
