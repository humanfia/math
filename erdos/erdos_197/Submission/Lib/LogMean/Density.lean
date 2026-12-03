-- Adapted from: here:root
import Mathlib

/-!
A positive solution of the transfer equation for the logarithmic density on a real interval.
The difference between consecutive dyadic Riemann sums splits into reciprocal gaps. Each gap
has a positive decreasing sum over the remaining integers, and the difference of two such
sums gives the contribution of a finite shell. Alternating-series bounds give the strict
positivity needed for the logarithmic weight.
-/

open Set Filter Finset MeasureTheory

namespace Submission.Lib.LogMean

noncomputable section

private def transfer (f : ℝ → ℝ) (t : ℝ) := (f (t/2) + f ((t+1)/2))/2

/-- The successive transfers of `1/(A+t)` on the unit interval. -/
private def mesh (A : ℝ) (n : ℕ) (t : ℝ) :=
  ∑ j ∈ range (2^n), ((2:ℝ)^n * A + j + t)⁻¹

private theorem sum_pairs (f : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ range (k*2), f i = ∑ j ∈ range k, (f (2*j) + f (2*j+1)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, sum_range_succ, sum_range_succ, sum_range_succ, ih]; ring_nf

private theorem mesh_transfer (A : ℝ) (n : ℕ) (t : ℝ) :
    mesh A (n+1) t = transfer (mesh A n) t := by
  simp only [mesh, transfer, pow_succ, sum_pairs, ← sum_add_distrib, sum_div]
  apply sum_congr rfl
  intro i _
  push_cast
  rw [show 2^n*2*A+2*i+t = 2*(2^n*A+i+t/2) by ring,
      show 2^n*2*A+(2*i+1)+t = 2*(2^n*A+i+(t+1)/2) by ring]
  simp only [mul_inv_rev]
  ring

private def gap (x a b : ℝ) := (2*x+a)⁻¹ - (2*x+b)⁻¹

private theorem gap_nonneg {x a b : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ gap x a b := sub_nonneg.mpr (inv_anti₀ (by linarith) (by linarith))

private theorem gap_antitone {x y a b : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (ha : 0 ≤ a) (hab : a ≤ b) : gap y a b ≤ gap x a b := by
  have heq (z : ℝ) (hz : 0 < z) : gap z a b = (b-a)/((2*z+a)*(2*z+b)) := by
    unfold gap
    field_simp [show 2*z+a ≠ 0 by linarith, show 2*z+b ≠ 0 by linarith]
    ring
  rw [heq x hx, heq y (hx.trans_le hxy)]
  exact div_le_div_of_nonneg_left (by linarith) (mul_pos (by linarith) (by linarith))
    (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))

private def tailGap (x a b : ℝ) := ∑' j : ℕ, gap (x+j) a b

private theorem sum_gap_le {x a b : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ a+2) (N : ℕ) :
    ∑ j ∈ range N, gap (x+j) a b ≤ (2*x+a)⁻¹ := by
  let E (j : ℕ) := (2*(x+j)+a)⁻¹
  calc
    _ ≤ ∑ j ∈ range N, (E j - E (j+1)) := by
      apply sum_le_sum
      intro j _
      apply sub_le_sub_left
      apply inv_anti₀
      · linarith [Nat.cast_nonneg (α := ℝ) j]
      · push_cast; linarith
    _ = E 0 - E N := sum_range_sub' E N
    _ ≤ _ := by dsimp [E]; simp only [Nat.cast_zero, add_zero]; linarith [show 0 ≤ (2*(x+N)+a)⁻¹ by positivity]

private theorem summable_gap {x a b : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ a+2) :
    Summable (fun j : ℕ => gap (x+j) a b) :=
  summable_of_sum_range_le (fun j => gap_nonneg (by positivity) ha hab) (sum_gap_le hx ha hab hb)

private theorem tailGap_nonneg {x a b : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ tailGap x a b := tsum_nonneg (fun j => gap_nonneg (by positivity) ha hab)

private theorem tailGap_antitone {x y a b : ℝ} (hx : 0 < x) (hxy : x ≤ y) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ a+2) : tailGap y a b ≤ tailGap x a b := by
  apply Summable.tsum_le_tsum _ (summable_gap (hx.trans_le hxy) ha hab hb) (summable_gap hx ha hab hb)
  intro j
  exact gap_antitone (by positivity) (by linarith) ha hab

private theorem tailGap_add {x a b c : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ a+2) : tailGap x a b + tailGap x b c = tailGap x a c := by
  rw [tailGap, tailGap, ← Summable.tsum_add (summable_gap hx ha hab (by linarith))
    (summable_gap hx (ha.trans hab) hbc (by linarith))]
  unfold tailGap
  congr 1
  ext j
  unfold gap
  ring

private theorem sum_gap_eq {x a b : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ a+2)
    (N : ℕ) : ∑ j ∈ range N, gap (x+j) a b = tailGap x a b - tailGap (x+N) a b := by
  have h := (summable_gap hx ha hab hb).sum_add_tsum_nat_add N
  rw [eq_sub_iff_add_eq]
  simpa [tailGap, add_assoc, add_comm, add_left_comm, Nat.cast_add] using h

private def deltaMesh (A : ℝ) (n : ℕ) (t : ℝ) := mesh A (n+1) t - mesh A n t

private theorem deltaMesh_eq (A : ℝ) (n : ℕ) (t : ℝ) : deltaMesh A n t =
    ∑ j ∈ range (2^n), (gap ((2:ℝ)^n*A+j) t (2*t) - gap ((2:ℝ)^n*A+j) (2*t) (t+1)) := by
  simp only [deltaMesh, mesh, pow_succ, sum_pairs, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  push_cast
  simp only [gap, show 2*(2^n*A+j)+2*t = 2*(2^n*A+j+t) by ring, mul_inv_rev]
  rw [show 2^n*2*A+2*j+t = 2*(2^n*A+j)+t by ring,
      show 2^n*2*A+(2*j+1)+t = 2*(2^n*A+j)+(t+1) by ring]
  ring

private def gapDif (A a b : ℝ) (n : ℕ) :=
  tailGap ((2:ℝ)^n*A) a b - tailGap ((2:ℝ)^n*(A+1)) a b

private theorem deltaMesh_eq_tail {A t : ℝ} (hA : 0 < A) (ht : t ∈ Icc (0:ℝ) 1) (n : ℕ) :
    deltaMesh A n t = gapDif A t (2*t) n - gapDif A (2*t) (t+1) n := by
  obtain ⟨ht0, ht1⟩ := ht
  rw [deltaMesh_eq, sum_sub_distrib, sum_gap_eq (by positivity) ht0 (by linarith) (by linarith),
      sum_gap_eq (by positivity) (by linarith) (by linarith) (by linarith)]
  simp only [gapDif, Nat.cast_pow, Nat.cast_ofNat, mul_add, mul_one]

private theorem alternating_bounds {f : ℕ → ℝ} (hf : Antitone f) (hnn : ∀ i, 0 ≤ f i) (N : ℕ) :
    (∑ i ∈ range N, (-1:ℝ)^i * f i) ∈ Icc 0 (f 0) := by
  induction N generalizing f with
  | zero => simpa only [range_zero, sum_empty, Set.mem_Icc, le_refl, true_and] using hnn 0
  | succ N ih =>
    have hs := ih (f := fun i => f (i+1)) (fun _ _ h => hf (by omega)) (fun _ => hnn _)
    rw [sum_range_succ']
    simp only [pow_succ, mul_neg_one, neg_mul, sum_neg_distrib, pow_zero, one_mul]
    exact ⟨by linarith [hs.2, hf (Nat.zero_le 1)], by linarith [hs.1]⟩

private theorem alternating_gapDif {A a b : ℝ} (hA : 0 < A) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ a+2) (N : ℕ) : |∑ i ∈ range N, (-1:ℝ)^i * gapDif A a b i| ≤ tailGap A a b := by
  have he (x : ℝ) (hx : 0 < x) :
      (∑ i ∈ range N, (-1:ℝ)^i * tailGap ((2:ℝ)^i*x) a b) ∈ Icc 0 (tailGap x a b) := by
    simpa only [pow_zero, one_mul] using alternating_bounds (f := fun i => tailGap ((2:ℝ)^i*x) a b)
      (fun i j hij => tailGap_antitone (by positivity)
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hij) hx.le) ha hab hb)
      (fun i => tailGap_nonneg (by positivity) ha hab) N
  simp only [gapDif, mul_sub, sum_sub_distrib]
  have hs := he A hA
  have ht := he (A+1) (by linarith)
  have hu : tailGap (A+1) a b ≤ tailGap A a b := tailGap_antitone hA (by linarith) ha hab hb
  exact abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [ht.1, hs.2]⟩

private theorem alternating_delta_le {A t : ℝ} (hA : 0 < A) (ht : t ∈ Icc (0:ℝ) 1) (N : ℕ) :
    |∑ i ∈ range N, (-1:ℝ)^i * deltaMesh A i t| ≤ (2*A+t)⁻¹ := by
  simp only [deltaMesh_eq_tail hA ht, mul_sub, sum_sub_distrib]
  obtain ⟨ht0, ht1⟩ := ht
  calc
    _ ≤ _ := abs_sub _ _
    _ ≤ tailGap A t (2*t) + tailGap A (2*t) (t+1) := add_le_add
      (alternating_gapDif hA ht0 (by linarith) (by linarith) N)
      (alternating_gapDif hA (by linarith) (by linarith) (by linarith) N)
    _ = tailGap A t (t+1) := tailGap_add hA ht0 (by linarith) (by linarith) (by linarith)
    _ ≤ _ := Real.tsum_le_of_sum_range_le (fun j => gap_nonneg (by positivity) ht0 (by linarith))
      (sum_gap_le hA ht0 (by linarith) (by linarith))

private theorem summable_deltas {A t : ℝ} (hA : 0 < A) (ht : t ∈ Icc (0:ℝ) 1) :
    Summable (fun n : ℕ => (-1:ℝ)^n * deltaMesh A n t) := by
  apply Summable.of_norm_bounded (g := fun n => ((1/2:ℝ)^n) * (2*A)⁻¹)
    ((summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖ < 1)).mul_right _)
  intro n
  have ht0 := ht.1
  have ht1 := ht.2
  let v := (2:ℝ)^n*A
  have hv : 0 < v := by dsimp [v]; positivity
  have hval : deltaMesh A n t = ∑ j ∈ range (2^n), (gap (v+j) t (2*t) - gap (v+j) (2*t) (t+1)) :=
    deltaMesh_eq _ _ _
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hval]
  calc
    _ ≤ ∑ j ∈ range (2^n), gap (v+j) t (t+1) := by
      apply le_trans (abs_sum_le_sum_abs _ _)
      apply sum_le_sum
      intro j _
      have h₁ := gap_nonneg (show 0 < v+j by positivity) ht0 (show t ≤ 2*t by linarith)
      have h₂ := gap_nonneg (show 0 < v+j by positivity) (show 0 ≤ 2*t by linarith) (show 2*t ≤ t+1 by linarith)
      have he : gap (v+j) t (t+1) = gap (v+j) t (2*t) + gap (v+j) (2*t) (t+1) := by unfold gap; ring
      rw [he]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ ≤ _ := sum_gap_le hv ht0 (by linarith) (by linarith) _
    _ ≤ (2*v)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    _ = _ := by dsimp [v]; simp [one_div, inv_pow, mul_inv_rev]; ring

private def correction (A t : ℝ) := ∑' n : ℕ, (-1:ℝ)^n * deltaMesh A n t

/-- There is a positive bounded density k such that k + Lk is the logarithmic weight,
where L averages over the two inverse branches of interval doubling. -/
theorem exists_log_transfer_density {A : ℝ} (hA : 0 < A) :
    ∃ k : ℝ → ℝ, Measurable k ∧ ∀ t ∈ Set.Icc (0:ℝ) 1,
      0 < k t ∧ k t ≤ A⁻¹ ∧ k t + (k (t/2) + k ((t+1)/2))/2 = (A+t)⁻¹ := by
  let k (t : ℝ) := ((A+t)⁻¹ - correction A t)/2
  refine ⟨k, ?_, ?_⟩
  · dsimp [k, correction, deltaMesh, mesh]
    fun_prop
  intro t ht
  have hs (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) := summable_deltas hA hx
  have bound : |correction A t| ≤ (2*A+t)⁻¹ :=
    le_of_tendsto' (hs t ht).tendsto_sum_tsum_nat.abs (alternating_delta_le hA ht)
  have ht0 := ht.1
  have ht1 := ht.2
  have hi : (2*A+t)⁻¹ < (A+t)⁻¹ := inv_strictAnti₀ (by positivity) (by linarith)
  have hi' : (A+t)⁻¹ ≤ A⁻¹ := inv_anti₀ hA (by linarith)
  refine ⟨by dsimp [k]; linarith [(abs_le.mp bound).2], by dsimp [k]; linarith [(abs_le.mp bound).1], ?_⟩
  have htl : t/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have htr : (t+1)/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have he (n : ℕ) : deltaMesh A n (t/2) + deltaMesh A n ((t+1)/2) = 2 * deltaMesh A (n+1) t := by
    have h₁ := mesh_transfer A n t
    have h₂ := mesh_transfer A (n+1) t
    dsimp only [transfer] at h₁ h₂
    unfold deltaMesh
    linarith
  have hsum : correction A (t/2) + correction A ((t+1)/2) =
      -2 * (correction A t - deltaMesh A 0 t) := by
    have htseries := (hs t ht).tsum_eq_zero_add
    change correction A t = _ at htseries
    have hhalf : correction A (t/2) + correction A ((t+1)/2) =
        -2 * ∑' n : ℕ, (-1:ℝ)^(n+1) * deltaMesh A (n+1) t := by
      rw [correction, correction, ← (hs _ htl).tsum_add (hs _ htr), ← tsum_mul_left]
      congr 1
      ext n
      rw [← mul_add, he n, pow_succ]
      ring
    rw [hhalf, htseries, pow_zero, one_mul]
    ring
  have hzero : mesh A 0 t = (A+t)⁻¹ := by simp [mesh]
  have h₁ := mesh_transfer A 0 t
  simp only [deltaMesh, hzero, transfer] at hsum h₁
  have hv (u : ℝ) : mesh A 0 u = (A+u)⁻¹ := by simp [mesh]
  simp only [hv] at h₁
  dsimp only [k]
  linarith

end
end Submission.Lib.LogMean
