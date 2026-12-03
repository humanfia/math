import Submission.Obl.br3_finite_synthesis_moment_of_positive_transport.CellCount

namespace Submission.Obl.br3_finite_synthesis_moment_of_positive_transport

open Finset

/-- Within one tangent bin, a normal strip is a velocity cell. The accepted
phase-space packing estimate then bounds its actual transported candidates. -/
theorem tangent_bin_count_le {ι κ : Type*} [Fintype κ]
    (S : Finset ι) (V X : ι → Plane) (col : ι → κ)
    {s W T d : ℝ} (hs : 0 < s) (hW : 0 ≤ W) (hT : 1 ≤ T) (hd : |d| ≤ 1)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → col i = col j →
      s ≤ ‖V i - V j‖ ∨ s ≤ ‖X i - X j‖)
    (U : Plane →ₗᵢ[ℝ] Plane) (v x : Plane)
    (hNormal : ∀ i ∈ S, |(U (V i - v)) 1| ≤ W * s)
    (hX : ∀ i ∈ S, ‖X i + d • V i - x‖ ≤ T * s)
    (k : ℤ) (hbin : ∀ i ∈ S, ⌊(U (V i - v)) 0 / s⌋ = k) :
    (S.card : ℝ) ≤
      (Fintype.card κ * (8 * (1 + 2 * W) + 2) ^ 2 *
        (10 + 8 * (1 + 2 * W)) ^ 2) * T ^ 2 := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨j, hj⟩ := hS
    apply transported_candidate_count_le S V X col hs (by linarith) hT hd hsep (V j) x ?_ hX
    intro i hi
    have hTang : |(U (V i - v)) 0 - (U (V j - v)) 0| ≤ s := by
      have h := Int.abs_sub_lt_one_of_floor_eq_floor ((hbin i hi).trans (hbin j hj).symm)
      rw [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs] at h
      exact h.le
    have hNorm : |(U (V i - v)) 1 - (U (V j - v)) 1| ≤ 2 * W * s := by
      exact (abs_sub _ _).trans (by linarith [hNormal i hi, hNormal j hj])
    have hsplit : U (V i - V j) = U (V i - v) - U (V j - v) := by
      rw [← map_sub]
      congr 1
      abel
    have h0 : |(U (V i - V j)) 0| ≤ s := by simpa only [hsplit, PiLp.sub_apply] using hTang
    have h1 : |(U (V i - V j)) 1| ≤ 2 * W * s := by simpa only [hsplit, PiLp.sub_apply] using hNorm
    have hsq : ‖U (V i - V j)‖ ^ 2 =
        ((U (V i - V j)) 0) ^ 2 + ((U (V i - V j)) 1) ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hsum : ‖U (V i - V j)‖ ≤
        |(U (V i - V j)) 0| + |(U (V i - V j)) 1| := by
      nlinarith [sq_abs ((U (V i - V j)) 0), sq_abs ((U (V i - V j)) 1),
        abs_nonneg ((U (V i - V j)) 0), abs_nonneg ((U (V i - V j)) 1),
        mul_nonneg (abs_nonneg ((U (V i - V j)) 0)) (abs_nonneg ((U (V i - V j)) 1)),
        norm_nonneg (U (V i - V j))]
    rw [U.norm_map] at hsum
    linarith
  · rw [not_nonempty_iff_eq_empty.mp hS, card_empty, Nat.cast_zero]
    positivity

/-- The transported candidate population grows at most linearly in the
tangent radius, with a uniform quadratic cost for the transport radius. -/
theorem tangent_ball_count_le {ι κ : Type*} [Fintype κ]
    (S : Finset ι) (V X : ι → Plane) (col : ι → κ)
    {s W T d r : ℝ} (hs : 0 < s) (hW : 0 ≤ W) (hT : 1 ≤ T) (hd : |d| ≤ 1) (hr : 1 ≤ r)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → col i = col j →
      s ≤ ‖V i - V j‖ ∨ s ≤ ‖X i - X j‖)
    (U : Plane →ₗᵢ[ℝ] Plane) (v x : Plane) (t : ℝ)
    (hNormal : ∀ i ∈ S, |(U (V i - v)) 1| ≤ W * s)
    (hX : ∀ i ∈ S, ‖X i + d • V i - x‖ ≤ T * s)
    (hTang : ∀ i ∈ S, |(U (V i - v)) 0 - t| ≤ r * s) :
    (S.card : ℝ) ≤
      (4 * (Fintype.card κ * (8 * (1 + 2 * W) + 2) ^ 2 *
        (10 + 8 * (1 + 2 * W)) ^ 2)) * T ^ 2 * r := by
  classical
  let bin (i : ι) : ℤ := ⌊(U (V i - v)) 0 / s⌋
  let menu : Finset ℤ := Icc ⌈t / s - r - 1⌉ ⌊t / s + r⌋
  let D : ℝ := Fintype.card κ * (8 * (1 + 2 * W) + 2) ^ 2 * (10 + 8 * (1 + 2 * W)) ^ 2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hmaps (i : ι) (hi : i ∈ S) : bin i ∈ menu := by
    have h := abs_le.mp (hTang i hi)
    have hl : t / s - r ≤ (U (V i - v)) 0 / s := by
      calc
        t / s - r = (t - r * s) / s := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hs.le
    have hu : (U (V i - v)) 0 / s ≤ t / s + r := by
      calc
        _ ≤ (t + r * s) / s := div_le_div_of_nonneg_right (by linarith) hs.le
        _ = t / s + r := by field_simp
    apply mem_Icc.mpr
    constructor
    · apply Int.ceil_le.mpr
      dsimp [bin]
      linarith [Int.lt_floor_add_one ((U (V i - v)) 0 / s)]
    · apply Int.le_floor.mpr
      dsimp [bin]
      linarith [Int.floor_le ((U (V i - v)) 0 / s)]
  have hmenu : (menu.card : ℝ) ≤ 4 * r := by
    have h := br3_restricted_root_packet_bounds.card_int_interval_le
      (a := t / s - r - 1) (b := t / s + r) (by linarith)
    dsimp [menu]
    linarith
  have hbin (k : ℤ) : ((S.filter (fun i => bin i = k)).card : ℝ) ≤ D * T ^ 2 := by
    apply tangent_bin_count_le (S.filter (fun i => bin i = k)) V X col hs hW hT hd
      (fun i hi j hj hij hc => hsep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hij hc)
      U v x (fun i hi => hNormal i (mem_filter.mp hi).1)
      (fun i hi => hX i (mem_filter.mp hi).1) k
    intro i hi
    exact (mem_filter.mp hi).2
  calc
    _ = ∑ i ∈ S, (1 : ℝ) := by simp
    _ = ∑ k ∈ menu, ∑ i ∈ S.filter (fun i => bin i = k), (1 : ℝ) :=
      (sum_fiberwise_of_maps_to hmaps (fun _ => (1 : ℝ))).symm
    _ ≤ ∑ _k ∈ menu, D * T ^ 2 := by
      apply sum_le_sum
      intro k _
      simpa only [sum_const, nsmul_eq_mul, mul_one] using hbin k
    _ = (menu.card : ℝ) * (D * T ^ 2) := by simp
    _ ≤ (4 * r) * (D * T ^ 2) := mul_le_mul_of_nonneg_right hmenu (by positivity)
    _ = _ := by dsimp [D]; ring

end Submission.Obl.br3_finite_synthesis_moment_of_positive_transport
