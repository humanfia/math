import Submission.Obl.br3_regular_small_sum_tree_inverse.Pruning

namespace Submission.Obl.br3_regular_small_sum_tree_inverse

open Finset

/-- Each integer block cell has at most the radix many child labels.
Adapted from IntegerTree.lean on the tree's origin/split/s080 branch. -/
theorem integer_children_card (m l : ℕ) {j : ℕ} (hj : j < l)
    (S : Finset ℤ) (z : ℤ) :
    (children S (fun y => y / (2 : ℤ) ^ (m * (l-j)))
      (fun y => y / (2 : ℤ) ^ (m * (l-(j+1)))) z).card ≤ 2 ^ m := by
  have hstep : m * (l-j) = m * (l-(j+1)) + m := by
    have h : l-j = (l-(j+1)) + 1 := by omega
    rw [h, Nat.mul_add, Nat.mul_one]
  have hparent (y : ℤ) : y / (2 : ℤ) ^ (m * (l-(j+1))) / (2 : ℤ) ^ m =
      y / (2 : ℤ) ^ (m * (l-j)) := by
    rw [Int.ediv_ediv_of_nonneg (by positivity), ← pow_add, ← hstep]
  let Q : ℤ := (2 : ℤ) ^ m
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hsub : children S (fun y => y / (2 : ℤ) ^ (m * (l-j)))
      (fun y => y / (2 : ℤ) ^ (m * (l-(j+1)))) z ⊆ Ico (z * Q) ((z+1)*Q) := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hw
    have hyparent : y / (2 : ℤ) ^ (m * (l-(j+1))) / Q = z :=
      (hparent y).trans (mem_filter.mp hy).2
    apply mem_Ico.mpr
    constructor
    · exact (Int.le_ediv_iff_mul_le hQ).mp (by omega)
    · exact (Int.ediv_lt_iff_lt_mul hQ).mp (by omega)
  have hlength : (Ico (z * Q) ((z+1)*Q)).card = 2 ^ m := by
    rw [Int.card_Ico]
    have h : (z+1)*Q-z*Q = Q := by ring
    rw [h]
    norm_cast
  exact (card_le_card hsub).trans_eq hlength

/-- Trim a branching-level set to a cardinality budget, then collapse the
discarded levels. All analytic input is the displayed power inequality. -/
theorem trim_tree (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ < 1)
    (m l : ℕ) (hdepth : 2 ≤ σ * l) (hthree : 3 ≤ (2 : ℝ) ^ (σ*m))
    (A B : Finset ℤ) (hA : A.Nonempty) (H : Finset ℕ)
    (hH : H ⊆ range l)
    (hbranch : ∀ j ∈ range l, j ∉ H → ∀ z : ℤ,
      ((children B (fun y => y / (2 : ℤ) ^ (m * (l-j)))
        (fun y => y / (2 : ℤ) ^ (m * (l-(j+1)))) z).card : ℝ) ≤ 3)
    (hbudget : (2 : ℝ) ^ ((1-σ/8)*m*H.card-2*(σ/8)*m*l) ≤ A.card) :
    ∃ T : Finset ℤ, T ⊆ B ∧
      (2 : ℝ) ^ (-σ*(m*l)) * B.card ≤ (T.card : ℝ) ∧
      ∃ J : Finset ℕ, J ⊆ range l ∧
        (2 : ℝ) ^ ((1-σ)*m*J.card) ≤ A.card ∧
        ∀ j ∈ range l, j ∉ J → ∀ z : ℤ,
          ((children T (fun y => y / (2 : ℤ) ^ (m * (l-j)))
            (fun y => y / (2 : ℤ) ^ (m * (l-(j+1)))) z).card : ℝ) ≤
              (2 : ℝ) ^ (σ*m) := by
  classical
  let D : ℕ := ⌊σ * l⌋₊
  obtain ⟨J, hJH, hJcard⟩ := exists_subset_card_eq (Nat.sub_le H.card D)
  let E := H \ J
  have hE : E ⊆ range l := sdiff_subset.trans hH
  have hDle : (D : ℝ) ≤ σ * l := Nat.floor_le (by positivity)
  have hDlo : σ * l / 2 ≤ (D : ℝ) := by
    have h := Nat.lt_floor_add_one (σ * l)
    dsimp [D]
    linarith
  have hEcard : E.card ≤ D := by
    dsimp [E]
    rw [card_sdiff_of_subset hJH, hJcard]
    omega
  have hEreal : (E.card : ℝ) ≤ σ * l :=
    (Nat.cast_le.mpr hEcard).trans hDle
  have hJbudget : (2 : ℝ) ^ ((1-σ)*m*J.card) ≤ A.card := by
    by_cases hHD : H.card ≤ D
    · have hJzero : J.card = 0 := by rw [hJcard]; omega
      rw [hJzero]
      simp only [Nat.cast_zero, mul_zero, Real.rpow_zero]
      exact_mod_cast hA.card_pos
    · have hHD' : D ≤ H.card := by omega
      have hcards : (H.card : ℝ) = J.card + D := by
        have h := Nat.sub_add_cancel hHD'
        rw [← hJcard] at h
        exact_mod_cast h.symm
      apply le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_) hbudget
      rw [hcards]
      have hm : (0 : ℝ) ≤ m := by positivity
      have hj : (0 : ℝ) ≤ J.card := by positivity
      have hDnonneg : (0 : ℝ) ≤ D := by positivity
      have hDcost : 2*(σ/8)*l ≤ (1-σ/8)*D := by
        have h := mul_nonneg (show (0 : ℝ) ≤ 1/2-σ/8 by linarith) hDnonneg
        nlinarith
      have hbase : (1-σ)*J.card ≤ (1-σ/8)*(J.card+D)-2*(σ/8)*l := by
        have h := mul_nonneg (show (0 : ℝ) ≤ σ-σ/8 by linarith) hj
        nlinarith
      convert mul_le_mul_of_nonneg_left hbase hm using 1 <;> ring
  obtain ⟨T, hTB, hret, hsingle⟩ := prune_levels E B
    (fun j y => y / (2 : ℤ) ^ (m * (l-j)))
    (fun j y => y / (2 : ℤ) ^ (m * (l-(j+1)))) (2^m)
    (fun j hj z => integer_children_card m l (mem_range.mp (hE hj)) B z)
  have hretR : (B.card : ℝ) ≤ (2 : ℝ) ^ (m * E.card) * T.card := by
    have h := Nat.cast_le (α := ℝ).mpr hret
    push_cast at h
    simpa only [← pow_mul] using h
  have hmass : (2 : ℝ) ^ (-σ*(m*l)) * B.card ≤ (T.card : ℝ) := by
    have hpow : (2 : ℝ) ^ (-σ*(m*l)) * (2 : ℝ) ^ (m*E.card) ≤ 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      push_cast
      nlinarith
    calc
      _ ≤ (2 : ℝ) ^ (-σ*(m*l)) * ((2 : ℝ) ^ (m*E.card) * T.card) := by
        gcongr
      _ = ((2 : ℝ) ^ (-σ*(m*l)) * (2 : ℝ) ^ (m*E.card)) * T.card := by ring
      _ ≤ 1 * T.card := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = _ := one_mul _
  refine ⟨T, hTB, hmass, J, hJH.trans hH, hJbudget, ?_⟩
  intro j hj hjJ z
  by_cases hjH : j ∈ H
  · have hjE : j ∈ E := mem_sdiff.mpr ⟨hjH, hjJ⟩
    have hs := hsingle j hjE z
    have hsR : ((children T (fun y => y / (2 : ℤ) ^ (m * (l-j)))
        (fun y => y / (2 : ℤ) ^ (m * (l-(j+1)))) z).card : ℝ) ≤ 1 :=
      by exact_mod_cast hs
    exact hsR.trans ((by norm_num : (1 : ℝ) ≤ 3).trans hthree)
  · exact (Nat.cast_le.mpr (card_le_card (children_mono hTB _ _ z))).trans
      ((hbranch j hj hjH z).trans hthree)

end Submission.Obl.br3_regular_small_sum_tree_inverse
