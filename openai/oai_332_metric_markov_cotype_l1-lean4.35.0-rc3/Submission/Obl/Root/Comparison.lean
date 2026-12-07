import Submission.Obl.Root.Geometric
import Submission.Obl.Root.Energy

set_option autoImplicit false

namespace Submission.Obl.Root

open Finset

lemma sum_Icc_one (D : ℕ → ℝ) (t : ℕ) :
    (∑ s ∈ Icc 1 t, D s) = ∑ r ∈ range t, D (r+1) := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

/-- Lemma 4.1 of the paper, reduced to scalar endpoint costs. -/
lemma geometric_comparison_scalar (D : ℕ → ℝ) (hD : ∀ s, 0 ≤ D s) (hzero : D 0 = 0)
    (t : ℕ) (ht : 1 ≤ t)
    (hdouble : ∀ r s, D (r+s) ≤ 2*D r+2*D s)
    (hmultiple : ∀ j, D (j*t) ≤ (j : ℝ)^2*D t)
    (hsum : Summable (fun s => kill t*survive t^s*D s)) :
    (∑' s : ℕ, kill t*survive t^s*D s) ≤
      28*((t : ℝ)⁻¹*∑ s ∈ Icc 1 t, D s) := by
  have ht0 : 0 < (t : ℝ) := by exact_mod_cast ht
  have htne : (t : ℝ) ≠ 0 := ne_of_gt ht0
  let T := ∑ r ∈ range t, D (r+1)
  let U := ∑ r ∈ range t, D r
  let W := T/(t : ℝ)
  have hT : 0 ≤ T := sum_nonneg fun r _ => hD _
  have hU : 0 ≤ U := sum_nonneg fun r _ => hD _
  have hW : 0 ≤ W := div_nonneg hT ht0.le
  have hWT : (t : ℝ)*W = T := by dsimp [W]; field_simp
  have hUT : U ≤ T := by
    have h1 := sum_range_succ D t
    have h2 := sum_range_succ' D t
    rw [hzero] at h2
    change (∑ r ∈ range (t+1), D r) = T+0 at h2
    change (∑ r ∈ range (t+1), D r) = U+D t at h1
    linarith [hD t]
  have hDt : D t ≤ 4*W := by
    have h := sum_le_sum fun r (hr : r ∈ range t) =>
      hdouble (r+1) (t-1-r)
    have hidx : ∀ r ∈ range t, r+1+(t-1-r) = t := by
      intro r hr
      have := mem_range.mp hr
      omega
    have hleft : (∑ r ∈ range t, D (r+1+(t-1-r))) = (t : ℝ)*D t := by
      rw [sum_congr rfl (fun r hr => congrArg D (hidx r hr))]
      simp
    have hright : (∑ r ∈ range t, (2*D (r+1)+2*D (t-1-r))) = 2*T+2*U := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_range_reflect]
    have hh : (t : ℝ)*D t ≤ 4*((t : ℝ)*W) := by
      rw [hWT]
      linarith [hleft, hright]
    exact le_of_mul_le_mul_left (by nlinarith [hh] : (t : ℝ)*D t ≤ (t : ℝ)*(4*W)) ht0
  have hmod : ∀ s, D (s%t) ≤ U := by
    intro s
    exact single_le_sum (fun r _ => hD r) (mem_range.mpr (Nat.mod_lt s (by omega)))
  have hRsum : Summable (fun s : ℕ => kill t*survive t^s*D (s%t)) := by
    exact Summable.of_nonneg_of_le
      (fun s => mul_nonneg (mul_nonneg (kill_nonneg t) (pow_nonneg (survive_nonneg t) s)) (hD _))
      (fun s => mul_le_mul_of_nonneg_left (hmod s)
        (mul_nonneg (kill_nonneg t) (pow_nonneg (survive_nonneg t) s)))
      ((geometric_hasSum t).summable.mul_right U)
  let H := ∑' s : ℕ, kill t*survive t^s*D (s%t)
  have hH0 : 0 ≤ H := tsum_nonneg fun s =>
    mul_nonneg (mul_nonneg (kill_nonneg t) (pow_nonneg (survive_nonneg t) s)) (hD _)
  have hrec : H = (∑ r ∈ range t, kill t*survive t^r*D r)+survive t^t*H := by
    have h := hRsum.sum_add_tsum_nat_add t
    have hpref : (∑ r ∈ range t, kill t*survive t^r*D (r%t)) =
        ∑ r ∈ range t, kill t*survive t^r*D r := by
      apply sum_congr rfl
      intro r hr
      rw [Nat.mod_eq_of_lt (mem_range.mp hr)]
    have htail : (∑' s : ℕ, kill t*survive t^(s+t)*D ((s+t)%t)) = survive t^t*H := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro s
      rw [pow_add, Nat.add_mod_right]
      ring
    rw [hpref, htail] at h
    exact h.symm
  have hpref : (∑ r ∈ range t, kill t*survive t^r*D r) ≤ kill t*U := by
    rw [mul_sum]
    apply sum_le_sum
    intro r _
    have hpow : survive t^r ≤ 1 := pow_le_one₀ (survive_nonneg t) (survive_lt_one t).le
    nlinarith [mul_nonneg (kill_nonneg t) (hD r),
      mul_le_mul_of_nonneg_right hpow (mul_nonneg (kill_nonneg t) (hD r))]
  have hH : H ≤ 2*W := by
    calc
      _ ≤ 2*kill t*U := by
        nlinarith [survive_pow_le_half t ht,
          mul_le_mul_of_nonneg_right (survive_pow_le_half t ht) hH0]
      _ ≤ 2*kill t*T := mul_le_mul_of_nonneg_left hUT (mul_nonneg (by norm_num) (kill_nonneg t))
      _ = 2*survive t*W := by rw [← hWT, survive_eq]; ring
      _ ≤ 2*W := by nlinarith [mul_le_mul_of_nonneg_right (survive_lt_one t).le hW]
  have h2 := (geometric_second_moment t).div_const ((t : ℝ)^2)
  have h2' : HasSum (fun s : ℕ => kill t*survive t^s*((s : ℝ)/(t : ℝ))^2)
      ((2*(t : ℝ)^2+(t : ℝ))/(t : ℝ)^2) := by
    simpa only [div_pow, mul_div_assoc] using h2
  have h2bound : (2*(t : ℝ)^2+(t : ℝ))/(t : ℝ)^2 ≤ 3 := by
    apply (div_le_iff₀ (sq_pos_of_pos ht0)).mpr
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
    nlinarith
  have hblock : ∀ s : ℕ, D s ≤ 2*D t*((s : ℝ)/(t : ℝ))^2+2*D (s%t) := by
    intro s
    have h := hdouble ((s/t)*t) (s%t)
    have hs : (s/t)*t+s%t = s := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod s t
    rw [hs] at h
    have hj := hmultiple (s/t)
    have hjbound : ((s/t : ℕ) : ℝ)^2 ≤ ((s : ℝ)/(t : ℝ))^2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) Nat.cast_div_le 2
    have hmul := mul_le_mul_of_nonneg_left hjbound (hD t)
    nlinarith
  have hboundSum := (h2'.summable.mul_left (2*D t)).add (hRsum.mul_left 2)
  have hmain := hasSum_le (fun s : ℕ => show kill t*survive t^s*D s ≤
      2*D t*(kill t*survive t^s*((s : ℝ)/(t : ℝ))^2)+
        2*(kill t*survive t^s*D (s%t)) by
      have h := mul_le_mul_of_nonneg_left (hblock s)
        (mul_nonneg (kill_nonneg t) (pow_nonneg (survive_nonneg t) s))
      nlinarith) hsum.hasSum hboundSum.hasSum
  rw [Summable.tsum_add (h2'.summable.mul_left (2*D t)) (hRsum.mul_left 2),
    tsum_mul_left, tsum_mul_left, h2'.tsum_eq] at hmain
  have hfinal : (∑' s : ℕ, kill t*survive t^s*D s) ≤ 28*W := by
    have hm := mul_le_mul_of_nonneg_left h2bound (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hD t))
    change _ ≤ 2*D t*((2*(t : ℝ)^2+(t : ℝ))/(t : ℝ)^2)+2*H at hmain
    nlinarith
  simpa only [W, T, div_eq_mul_inv, sum_Icc_one, mul_comm] using hfinal

noncomputable section

open Matrix MetricMarkovCotype

variable {I X : Type*} [Fintype I] [DecidableEq I] [PseudoMetricSpace X]

lemma endpointCost_smul (π : I → ℝ) (P : Matrix I I ℝ) (x : I → X) (a : ℝ) :
    endpointCost π (a • P) x = a*endpointCost π P x := by
  simp only [endpointCost, Matrix.smul_apply, smul_eq_mul, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

lemma endpointCost_sum {J : Type*} (S : Finset J) (π : I → ℝ)
    (P : J → Matrix I I ℝ) (x : I → X) :
    endpointCost π (∑ s ∈ S, P s) x = ∑ s ∈ S, endpointCost π (P s) x := by
  classical
  simp only [endpointCost, Matrix.sum_apply, mul_sum, sum_mul]
  calc
    (∑ i, ∑ j, ∑ s ∈ S, π i*P s i j*dist (x i) (x j)^2) =
        ∑ i, ∑ s ∈ S, ∑ j, π i*P s i j*dist (x i) (x j)^2 := by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = _ := by rw [sum_comm]

lemma cesaro_endpointCost (π : I → ℝ) (A : Matrix I I ℝ) (x : I → X) (t : ℕ) :
    endpointCost π (cesaroAverage A t) x = (t : ℝ)⁻¹*∑ s ∈ Icc 1 t, walkCost π A x s := by
  rw [cesaroAverage, endpointCost_smul, endpointCost_sum]
  rfl

lemma geometric_endpoint_comparison {π : I → ℝ} (hπ : ∀ i, 0 ≤ π i)
    {A : Matrix I I ℝ} (hA : A ∈ rowStochastic ℝ I)
    (hstat : ∀ j, ∑ i, π i*A i j = π j) (x : I → X) (t : ℕ) (ht : 1 ≤ t) :
    endpointCost π (geom A t) x ≤ 28*endpointCost π (cesaroAverage A t) x := by
  rw [geom_endpointCost hA, cesaro_endpointCost]
  exact geometric_comparison_scalar (walkCost π A x) (walkCost_nonneg hπ hA x)
    (walkCost_zero π A x) t ht (walkCost_double hπ hA hstat x)
    (walkCost_multiple hπ hA hstat x t) (walkCost_geom_summable hA π x t)

end
end Submission.Obl.Root
