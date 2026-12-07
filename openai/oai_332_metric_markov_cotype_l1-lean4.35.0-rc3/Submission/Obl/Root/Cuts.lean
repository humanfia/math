import Submission.Obl.Root.Flat

set_option autoImplicit false

namespace Submission.Obl.Root

open Finset MetricMarkovCotype

noncomputable section

/-- Binary cut coordinate. -/
def bit {I : Type*} [DecidableEq I] (B : Finset I) (i : I) : ℝ := if i ∈ B then 1 else 0

lemma bit_binary {I : Type*} [DecidableEq I] (B : Finset I) (i : I) :
    bit B i = 0 ∨ bit B i = 1 := by
  classical
  by_cases h : i ∈ B <;> simp [bit, h]

lemma bit_bounds {I : Type*} [DecidableEq I] (B : Finset I) (i : I) :
    bit B i ∈ Set.Icc 0 1 := by rcases bit_binary B i with h|h <;> simp [h]

lemma bit_sq_abs {I : Type*} [DecidableEq I] (B : Finset I) (i j : I) :
    (bit B i-bit B j)^2 = |bit B i-bit B j| := by
  rcases bit_binary B i with h|h <;> rcases bit_binary B j with h'|h' <;> norm_num [h,h']

/-- Telescoping the successive gaps below one position in a sorted tuple. -/
lemma sum_gaps_below {n : ℕ} (f : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    (∑ r : Fin n, if r.val < i.val then f r.succ-f r.castSucc else 0) = f i-f 0 := by
  induction n with
  | zero =>
    have hi : i = 0 := by ext; omega
    subst i
    simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    by_cases hi : i = Fin.last (n+1)
    · subst i
      simp only [Fin.val_last, Fin.val_castSucc, Nat.lt_succ_self, ite_true]
      have hfull := ih (fun j => f j.castSucc) (Fin.last n)
      simp only [Fin.val_last, Fin.is_lt, ite_true, Fin.castSucc_zero,
        Fin.castSucc_succ] at hfull
      simp only [Fin.is_lt, Nat.lt_succ_of_lt, ite_true]
      rw [hfull]
      simp only [Fin.succ_last]
      ring
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
      have hlast : ¬ n < j.castSucc.val := by
        simpa using Nat.not_lt.mpr (Nat.le_of_lt_succ j.isLt)
      simp only [Fin.val_last, hlast, ite_false, add_zero]
      simpa only [Fin.val_castSucc, Fin.castSucc_succ, Fin.castSucc_zero] using
        ih (fun j => f j.castSucc) j

variable {n : ℕ}

def sortedValues (f : Fin (n+1) → ℝ) : Fin (n+1) → ℝ := f ∘ Tuple.sort f

def cutAt (f : Fin (n+1) → ℝ) (r : Fin n) : Finset (Fin (n+1)) :=
  univ.filter fun i => r.val < ((Tuple.sort f).symm i).val

def gapAt (f : Fin (n+1) → ℝ) (r : Fin n) : ℝ :=
  sortedValues f r.succ - sortedValues f r.castSucc

def atom (f : Fin (n+1) → ℝ) (B : Finset (Fin (n+1))) : ℝ :=
  ∑ r : Fin n, if cutAt f r = B then gapAt f r else 0

lemma gapAt_nonneg (f : Fin (n+1) → ℝ) (r : Fin n) : 0 ≤ gapAt f r := by
  apply sub_nonneg.mpr
  exact Tuple.monotone_sort f (by simp [Fin.le_def])

lemma atom_nonneg (f : Fin (n+1) → ℝ) (B : Finset (Fin (n+1))) : 0 ≤ atom f B := by
  exact sum_nonneg fun r _ => by split_ifs <;> first | exact gapAt_nonneg f r | rfl

lemma sum_atom_mul (f : Fin (n+1) → ℝ) (c : Finset (Fin (n+1)) → ℝ) :
    ∑ B, atom f B * c B = ∑ r : Fin n, gapAt f r * c (cutAt f r) := by
  classical
  simp only [atom, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  simp only [ite_mul, zero_mul]
  simp

lemma reconstruct_scalar (f : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    sortedValues f 0 + ∑ B, atom f B * bit B i = f i := by
  rw [sum_atom_mul]
  have h := sum_gaps_below (sortedValues f) ((Tuple.sort f).symm i)
  have hs : (∑ r : Fin n, gapAt f r * bit (cutAt f r) i) =
      ∑ r : Fin n, if r.val < ((Tuple.sort f).symm i).val then
        sortedValues f r.succ-sortedValues f r.castSucc else 0 := by
    apply sum_congr rfl
    intro r _
    simp [bit, cutAt, gapAt]
  rw [hs, h]
  simp [sortedValues]

lemma scalar_cut_distance (f : Fin (n+1) → ℝ) (i j : Fin (n+1)) :
    ∑ B, atom f B * |bit B i-bit B j| = |f i-f j| := by
  classical
  wlog hij : ((Tuple.sort f).symm i).val ≤ ((Tuple.sort f).symm j).val generalizing i j
  · simpa only [abs_sub_comm] using this j i (le_of_not_ge hij)
  have hbits : ∀ r : Fin n, bit (cutAt f r) i ≤ bit (cutAt f r) j := by
    intro r
    simp only [bit, cutAt, mem_filter, mem_univ, true_and]
    split_ifs <;> norm_num <;> omega
  have hsum := reconstruct_scalar f j
  have hsum' := reconstruct_scalar f i
  have hdist : f i ≤ f j := by
    have h := Tuple.monotone_sort f (show (Tuple.sort f).symm i ≤ (Tuple.sort f).symm j from hij)
    simpa [Function.comp_def] using h
  rw [sum_atom_mul]
  simp_rw [abs_of_nonpos (sub_nonpos.mpr (hbits _))]
  have heq : (∑ r : Fin n, gapAt f r * -(bit (cutAt f r) i-bit (cutAt f r) j)) =
      (∑ B, atom f B * bit B j)-(∑ B, atom f B * bit B i) := by
    rw [sum_atom_mul, sum_atom_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro r _
    ring
  rw [heq, abs_of_nonpos (sub_nonpos.mpr hdist)]
  linarith

lemma atom_le (f : Fin (n+1) → ℝ) (B : Finset (Fin (n+1))) :
    atom f B ≤ 2 * ∑ i, |f i| := by
  have hsum : ∑ r : Fin n, gapAt f r =
      sortedValues f (Fin.last n)-sortedValues f 0 := by
    have h := sum_gaps_below (sortedValues f) (Fin.last n)
    simpa only [Fin.val_last, Fin.is_lt, ite_true, gapAt] using h
  have h1 : atom f B ≤ ∑ r : Fin n, gapAt f r := by
    apply sum_le_sum
    intro r _
    split_ifs <;> first | rfl | exact gapAt_nonneg f r
  have hbound : ∀ i, |sortedValues f i| ≤ ∑ j, |f j| := by
    intro i
    exact single_le_sum (fun j _ => abs_nonneg (f j)) (mem_univ (Tuple.sort f i))
  rw [hsum] at h1
  linarith [le_abs_self (sortedValues f (Fin.last n)),
    neg_le_abs (sortedValues f 0), hbound (Fin.last n), hbound 0]

lemma l1_summable (x : L1) : Summable (fun k => |x k|) := by
  simpa using (lp.memℓp x).summable (by norm_num : 0 < (1 : ENNReal).toReal)

lemma l1_norm (x : L1) : ‖x‖ = ∑' k, |x k| := by
  simpa using lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ENNReal).toReal) x

def makeL1 (f : ℕ → ℝ) (hf : Summable (fun k => |f k|)) : L1 :=
  ⟨f, memℓp_gen (by simpa using hf)⟩

lemma sum_abs_summable (x : Fin (n+1) → L1) :
    Summable (fun k => ∑ i, |x i k|) := summable_sum fun i _ => l1_summable (x i)

lemma base_summable (x : Fin (n+1) → L1) :
    Summable (fun k => |sortedValues (fun i => x i k) 0|) := by
  apply Summable.of_nonneg_of_le (fun k => abs_nonneg _) _ (sum_abs_summable x)
  intro k
  exact single_le_sum (fun i _ => abs_nonneg (x i k))
    (mem_univ (Tuple.sort (fun i => x i k) 0))

lemma atom_summable (x : Fin (n+1) → L1) (B : Finset (Fin (n+1))) :
    Summable (fun k => |atom (fun i => x i k) B|) := by
  simp_rw [abs_of_nonneg (atom_nonneg _ _)]
  exact Summable.of_nonneg_of_le (fun k => atom_nonneg _ _) (fun k => atom_le _ _)
    ((sum_abs_summable x).mul_left 2)

def cutBase (x : Fin (n+1) → L1) : L1 :=
  makeL1 (fun k => sortedValues (fun i => x i k) 0) (base_summable x)

def cutVector (x : Fin (n+1) → L1) (B : Finset (Fin (n+1))) : L1 :=
  makeL1 (fun k => atom (fun i => x i k) B) (atom_summable x B)

def cutWeight (x : Fin (n+1) → L1) (B : Finset (Fin (n+1))) : ℝ := ‖cutVector x B‖

def reconstruct (x : Fin (n+1) → L1) (u : Finset (Fin (n+1)) → ℝ) : L1 :=
  cutBase x + ∑ B, u B • cutVector x B

lemma reconstruct_bits (x : Fin (n+1) → L1) (i : Fin (n+1)) :
    reconstruct x (fun B => bit B i) = x i := by
  apply lp.ext
  funext k
  simp only [reconstruct, lp.coeFn_add, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change sortedValues (fun i => x i k) 0 +
    (∑ B, bit B i*atom (fun i => x i k) B) = x i k
  simpa only [mul_comm] using reconstruct_scalar (fun i => x i k) i

lemma reconstruct_contraction (x : Fin (n+1) → L1) (u v : Finset (Fin (n+1)) → ℝ) :
    dist (reconstruct x u) (reconstruct x v) ≤ wnorm (cutWeight x) (u-v) := by
  rw [dist_eq_norm]
  have heq : reconstruct x u-reconstruct x v = ∑ B, (u B-v B) • cutVector x B := by
    simp only [reconstruct, sub_smul, sum_sub_distrib]
    abel
  rw [heq]
  calc
    _ ≤ ∑ B, ‖(u B-v B) • cutVector x B‖ := norm_sum_le _ _
    _ = wnorm (cutWeight x) (u-v) := by
      simp only [norm_smul, Real.norm_eq_abs, wnorm, cutWeight, Pi.sub_apply, mul_comm]

lemma cut_distance (x : Fin (n+1) → L1) (i j : Fin (n+1)) :
    wnorm (cutWeight x) (fun B => bit B i-bit B j) = dist (x i) (x j) := by
  have hn (B : Finset (Fin (n+1))) :
      cutWeight x B = ∑' k, atom (fun i => x i k) B := by
    rw [cutWeight, l1_norm]
    change (∑' k, |atom (fun i => x i k) B|) = _
    simp only [abs_of_nonneg (atom_nonneg _ _)]
  simp only [wnorm, hn, ← tsum_mul_right]
  rw [← Summable.tsum_finsetSum]
  · simp_rw [scalar_cut_distance]
    rw [dist_eq_norm, l1_norm]
    rfl
  · intro B _
    have h := atom_summable x B
    simp_rw [abs_of_nonneg (atom_nonneg _ _)] at h
    exact h.mul_right _

lemma cut_quadratic_distance (x : Fin (n+1) → L1) (i j : Fin (n+1)) :
    quadratic (cutWeight x) (fun B => bit B i-bit B j) = dist (x i) (x j) := by
  simpa only [quadratic, bit_sq_abs, wnorm] using cut_distance x i j

end
end Submission.Obl.Root
