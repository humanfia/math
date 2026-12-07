import Mathlib

namespace Submission.Obl.Weinstein__boundedCurvatureGaussianCount.GaussianTrace

open Set

noncomputable section

private def shellWeight (n : ℕ) := ((n:ℝ)+1)^3*Real.exp (-(n:ℝ))

private theorem shellWeight_nonneg (n : ℕ) : 0 ≤ shellWeight n := by dsimp [shellWeight]; positivity

private theorem summable_shellWeight : Summable shellWeight := by
  have h : Summable (fun n : ℕ => (n:ℝ)^3*Real.exp (-(n:ℝ))) := by
    simpa using Real.summable_pow_mul_exp_neg_nat_mul 3 (r := 1) zero_lt_one
  apply (((summable_nat_add_iff 1).mpr h).mul_left (Real.exp 1)).congr
  intro n
  rw [mul_left_comm,← Real.exp_add]
  simp [shellWeight]

def constant := ∑' n, shellWeight n

theorem constant_nonneg : 0 ≤ constant := tsum_nonneg shellWeight_nonneg

private theorem count_scale {r W k : ℝ} (hr : 0 ≤ r) (hk : 1 ≤ k) :
    (r+(k*W)^2)*Real.sqrt (r+(k*W)^2) ≤ (r+W^2)*Real.sqrt (r+W^2)*k^3 := by
  have hk₀ := zero_le_one.trans hk
  have hR : 0 ≤ r+W^2 := by positivity
  have hle : r+(k*W)^2 ≤ (r+W^2)*k^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ hk (n := 2)) hr]
  calc
    _ ≤ ((r+W^2)*k^2)*Real.sqrt ((r+W^2)*k^2) :=
      mul_le_mul hle (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by rw [Real.sqrt_mul hR,Real.sqrt_sq hk₀]; ring

/-- A three-dimensional uniform counting estimate gives a Gaussian trace estimate
at every spectral width, including the sum over modes outside the low band. -/
theorem gaussian_of_count {ι : Type*} (e : ι → ℝ) {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hcount : ∀ Λ ≥ (0:ℝ), ∃ s : Finset ι, (∀ i, i ∈ s ↔ |e i| ≤ Λ) ∧
      (s.card:ℝ) ≤ C*(r+Λ^2)*Real.sqrt (r+Λ^2)) {W : ℝ} (hW : 0 < W) :
    Summable (fun i => Real.exp (-((e i / W)^2))) ∧
      (∑' i, Real.exp (-((e i / W)^2))) ≤ constant*C*(r+W^2)*Real.sqrt (r+W^2) := by
  classical
  let d (i : ι) := |e i|/W
  let bin (i : ι) := ⌊d i⌋₊
  let A := C*(r+W^2)*Real.sqrt (r+W^2)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hd (i) : 0 ≤ d i := div_nonneg (abs_nonneg _) hW.le
  have hpos (i : ι) : 0 ≤ Real.exp (-((e i/W)^2)) := Real.exp_nonneg _
  have hsum (s : Finset ι) : (∑ i ∈ s, Real.exp (-((e i/W)^2))) ≤ constant*C*(r+W^2)*Real.sqrt (r+W^2) := by
    let K := s.image bin
    have hpart (n : ℕ) : (∑ i ∈ s with bin i = n, Real.exp (-((e i/W)^2))) ≤ A*shellWeight n := by
      let F := s.filter (fun i => bin i = n)
      let k := (n:ℝ)+1
      have hk : 1 ≤ k := by dsimp only [k]; linarith only [Nat.cast_nonneg (α := ℝ) n]
      obtain ⟨T,hT,hcnt⟩ := hcount (k*W) (mul_nonneg (zero_le_one.trans hk) hW.le)
      have hsub : F ⊆ T := by
        intro i hi
        have hb := (Finset.mem_filter.mp hi).2
        have hlt := Nat.lt_floor_add_one (d i)
        change d i < ↑(bin i)+1 at hlt
        rw [hb] at hlt
        exact (hT i).mpr ((div_lt_iff₀ hW).mp hlt).le
      have hcard : (F.card:ℝ) ≤ A*k^3 := by
        have h := mul_le_mul_of_nonneg_left (count_scale (W := W) hr hk) hC
        calc
          _ ≤ (T.card:ℝ) := by exact_mod_cast Finset.card_le_card hsub
          _ ≤ _ := hcnt
          _ ≤ _ := by dsimp only [A]; linarith only [h]
      have hexp (i) (hi : i ∈ F) : Real.exp (-((e i/W)^2)) ≤ Real.exp (-(n:ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hb := (Finset.mem_filter.mp hi).2
        have hn : (n:ℝ) ≤ d i := by simpa only [← hb] using Nat.floor_le (hd i)
        have hsq : (n:ℝ)^2 ≤ (e i/W)^2 := by
          simpa only [d,div_pow,sq_abs] using (sq_le_sq₀ (Nat.cast_nonneg n) (hd i)).mpr hn
        have hn₂ : (n:ℝ) ≤ (n:ℝ)^2 := by
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · norm_num
          · have hl : (1:ℝ) ≤ n := by exact_mod_cast hn
            nlinarith only [mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hl)]
        linarith only [hsq,hn₂]
      calc
        _ ≤ ∑ _i ∈ F, Real.exp (-(n:ℝ)) := Finset.sum_le_sum hexp
        _ = (F.card:ℝ)*Real.exp (-(n:ℝ)) := by simp
        _ ≤ (A*k^3)*Real.exp (-(n:ℝ)) := mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)
        _ = _ := by dsimp only [k,shellWeight]; ring
    rw [← Finset.sum_fiberwise_of_maps_to (t := K) (fun i hi => Finset.mem_image_of_mem bin hi)]
    calc
      _ ≤ ∑ n ∈ K, A*shellWeight n := Finset.sum_le_sum (fun n _ => hpart n)
      _ = A*(∑ n ∈ K, shellWeight n) := (Finset.mul_sum ..).symm
      _ ≤ A*constant := mul_le_mul_of_nonneg_left (summable_shellWeight.sum_le_tsum K (fun n _ => shellWeight_nonneg n)) hA
      _ = _ := by dsimp only [A]; ring
  exact ⟨summable_of_sum_le hpos hsum,Real.tsum_le_of_sum_le hpos hsum⟩

end
end Submission.Obl.Weinstein__boundedCurvatureGaussianCount.GaussianTrace
