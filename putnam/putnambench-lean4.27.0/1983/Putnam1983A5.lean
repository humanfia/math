import Mathlib

open Nat

open Set

noncomputable section

namespace Putnam1983A5

private abbrev margin : ℝ := (9 : ℝ) / 10

private def stage (n : ℕ) : Set ℝ :=
  ⋃ m ∈ Finset.Icc (0 : ℤ) ⌈(6 : ℝ) ^ n⌉,
    {α : ℝ | Even (m - (n : ℤ)) ∧ (m : ℝ) ≤ α ^ n ∧ α ^ n ≤ (m : ℝ) + margin}

private def cumulative (N : ℕ) : Set ℝ :=
  Icc (5 : ℝ) 6 ∩ ⋂ n ∈ Finset.Icc 1 N, stage n

private lemma exists_even_shifted_int (k : ℤ) (x : ℝ) :
    ∃ m : ℤ, Even (m - k) ∧ x ≤ (m : ℝ) ∧ (m : ℝ) + margin ≤ x + 3 := by
  let z : ℤ := ⌈x⌉
  by_cases hz : Even (z - k)
  · refine ⟨z, hz, ?_, ?_⟩
    · exact Int.le_ceil x
    · have hzlt : (z : ℝ) < x + 1 := Int.ceil_lt_add_one x
      norm_num [margin]
      linarith
  · refine ⟨z + 1, ?_, ?_, ?_⟩
    · have hodd : Odd (z - k) := Int.not_even_iff_odd.mp hz
      have hnext : Even ((z - k) + 1) := hodd.add_one
      convert hnext using 1
      ring
    · have hzle : x ≤ (z : ℝ) := Int.le_ceil x
      norm_num
      linarith
    · have hzlt : (z : ℝ) < x + 1 := Int.ceil_lt_add_one x
      norm_num [margin]
      linarith

private lemma stage_isClosed (n : ℕ) : IsClosed (stage n) := by
  unfold stage
  apply isClosed_biUnion_finset
  intro m hm
  by_cases hpar : Even (m - (n : ℤ))
  · have hclosed₁ : IsClosed {α : ℝ | (m : ℝ) ≤ α ^ n} :=
      isClosed_le continuous_const (continuous_pow n)
    have hclosed₂ : IsClosed {α : ℝ | α ^ n ≤ (m : ℝ) + margin} :=
      isClosed_le (continuous_pow n) continuous_const
    convert hclosed₁.inter hclosed₂ using 1
    ext α
    simp [hpar]
  · convert isClosed_empty using 1
    ext α
    simp [hpar]

private lemma cumulative_isClosed (N : ℕ) : IsClosed (cumulative N) := by
  unfold cumulative
  exact isClosed_Icc.inter (isClosed_biInter fun n _ => stage_isClosed n)

private lemma pow_succ_length_lower {u v : ℝ} {N : ℕ}
    (hu_nonneg : 0 ≤ u) (huv : u ≤ v) :
    u * (v ^ N - u ^ N) ≤ v ^ (N + 1) - u ^ (N + 1) := by
  have hv_nonneg : 0 ≤ v := hu_nonneg.trans huv
  calc
    u * (v ^ N - u ^ N) = u * v ^ N - u * u ^ N := by ring
    _ ≤ v * v ^ N - u * u ^ N := by
      gcongr
    _ = v ^ (N + 1) - u ^ (N + 1) := by
      rw [pow_succ, pow_succ]
      ring

private lemma pow_mem_stage {n : ℕ} {m : ℤ} {α : ℝ}
    (hm_nonneg : (0 : ℤ) ≤ m)
    (hm_upper : m ≤ ⌈(6 : ℝ) ^ n⌉)
    (hm_even : Even (m - (n : ℤ)))
    (hlo : (m : ℝ) ≤ α ^ n)
    (hhi : α ^ n ≤ (m : ℝ) + margin) :
    α ∈ stage n := by
  unfold stage
  refine mem_iUnion.mpr ⟨m, ?_⟩
  refine mem_iUnion.mpr ⟨?_, ?_⟩
  · exact Finset.mem_Icc.mpr ⟨hm_nonneg, hm_upper⟩
  · exact ⟨hm_even, hlo, hhi⟩

private lemma band_floor_even {n : ℕ} {m : ℤ} {α : ℝ}
    (hm_even : Even (m - (n : ℤ)))
    (hlo : (m : ℝ) ≤ α ^ n)
    (hhi : α ^ n ≤ (m : ℝ) + margin) :
    Even (⌊α ^ n⌋ - n) := by
  have hlt : α ^ n < (m : ℝ) + 1 := by
    have hmargin : (m : ℝ) + margin < (m : ℝ) + 1 := by norm_num [margin]
    exact lt_of_le_of_lt hhi hmargin
  have hfloor : ⌊α ^ n⌋ = m := by
    exact Int.floor_eq_iff.mpr ⟨hlo, hlt⟩
  simpa [hfloor] using hm_even

private structure GoodInterval (N : ℕ) where
  left : ℝ
  right : ℝ
  left_le_right : left ≤ right
  five_le_left : (5 : ℝ) ≤ left
  right_le_six : right ≤ 6
  pow_length : right ^ N - left ^ N = margin
  all_stage : ∀ ⦃α : ℝ⦄, α ∈ Icc left right → ∀ n : ℕ, 0 < n → n ≤ N → α ∈ stage n

private def base_goodInterval : GoodInterval 1 where
  left := 5
  right := (59 : ℝ) / 10
  left_le_right := by norm_num
  five_le_left := by norm_num
  right_le_six := by norm_num
  pow_length := by norm_num [margin]
  all_stage := by
    intro α hα n hnpos hnle
    have hn : n = 1 := by omega
    subst n
    have hm_nonneg : (0 : ℤ) ≤ 5 := by norm_num
    have hm_upper : (5 : ℤ) ≤ ⌈(6 : ℝ) ^ 1⌉ := by norm_num
    have hm_even : Even ((5 : ℤ) - (1 : ℤ)) := by norm_num
    have hlo : ((5 : ℤ) : ℝ) ≤ α ^ 1 := by simpa using hα.1
    have hhi : α ^ 1 ≤ ((5 : ℤ) : ℝ) + margin := by
      have htarget : ((5 : ℤ) : ℝ) + margin = (59 : ℝ) / 10 := by norm_num [margin]
      rw [htarget]
      simpa using hα.2
    exact pow_mem_stage hm_nonneg hm_upper hm_even hlo hhi

private def goodInterval_succ {N : ℕ} (I : GoodInterval (N + 1)) :
    GoodInterval (N + 2) := by
  let A : ℝ := I.left ^ (N + 2)
  let B : ℝ := I.right ^ (N + 2)
  have hleft_nonneg : 0 ≤ I.left := by linarith [I.five_le_left]
  have hright_nonneg : 0 ≤ I.right := hleft_nonneg.trans I.left_le_right
  have hlen_lower :
      I.left * (I.right ^ (N + 1) - I.left ^ (N + 1)) ≤
        I.right ^ (N + 2) - I.left ^ (N + 2) := by
    simpa [Nat.add_assoc] using
      pow_succ_length_lower (u := I.left) (v := I.right) (N := N + 1)
        hleft_nonneg I.left_le_right
  have hlen : A + 3 ≤ B := by
    have hmain : (5 : ℝ) * margin ≤ B - A := by
      calc
        (5 : ℝ) * margin ≤ I.left * margin := by
          gcongr
          exact I.five_le_left
        _ = I.left * (I.right ^ (N + 1) - I.left ^ (N + 1)) := by
          rw [I.pow_length]
        _ ≤ B - A := by
          simpa [A, B, Nat.add_assoc] using hlen_lower
    norm_num [margin] at hmain ⊢
    linarith
  let m : ℤ := Classical.choose (exists_even_shifted_int ((N + 2 : ℕ) : ℤ) A)
  have hm_spec := Classical.choose_spec (exists_even_shifted_int ((N + 2 : ℕ) : ℤ) A)
  rcases hm_spec with ⟨hm_even, hmA, hmB₀⟩
  have hmB : (m : ℝ) + margin ≤ B := by
    exact hmB₀.trans hlen
  have hm_le_B : (m : ℝ) ≤ B := by
    have hmargin_nonneg : 0 ≤ margin := by norm_num [margin]
    linarith
  have hm_mem : (m : ℝ) ∈ Icc (I.left ^ (N + 2)) (I.right ^ (N + 2)) := by
    exact ⟨by simpa [A] using hmA, by simpa [B] using hm_le_B⟩
  have hmc_mem : (m : ℝ) + margin ∈ Icc (I.left ^ (N + 2)) (I.right ^ (N + 2)) := by
    have hmargin_nonneg : 0 ≤ margin := by norm_num [margin]
    exact ⟨by linarith, by simpa [B] using hmB⟩
  have hcont : ContinuousOn (fun x : ℝ => x ^ (N + 2)) (Icc I.left I.right) :=
    (continuous_pow (N + 2)).continuousOn
  let u : ℝ := Classical.choose (intermediate_value_Icc I.left_le_right hcont hm_mem)
  have hu_spec := Classical.choose_spec (intermediate_value_Icc I.left_le_right hcont hm_mem)
  rcases hu_spec with ⟨huI, hu_eq⟩
  change u ∈ Icc I.left I.right at huI
  change u ^ (N + 2) = (m : ℝ) at hu_eq
  let v : ℝ := Classical.choose (intermediate_value_Icc I.left_le_right hcont hmc_mem)
  have hv_spec := Classical.choose_spec (intermediate_value_Icc I.left_le_right hcont hmc_mem)
  rcases hv_spec with ⟨hvI, hv_eq⟩
  change v ∈ Icc I.left I.right at hvI
  change v ^ (N + 2) = (m : ℝ) + margin at hv_eq
  have hu_nonneg : 0 ≤ u := by linarith [I.five_le_left, huI.1]
  have hv_nonneg : 0 ≤ v := by linarith [I.five_le_left, hvI.1]
  have huv : u ≤ v := by
    apply (pow_le_pow_iff_left₀ hu_nonneg hv_nonneg (by omega : N + 2 ≠ 0)).mp
    rw [hu_eq, hv_eq]
    norm_num [margin]
  have hm_nonneg : (0 : ℤ) ≤ m := by
    have hreal_nonneg : (0 : ℝ) ≤ (m : ℝ) := by
      have hpow_nonneg : 0 ≤ I.left ^ (N + 2) := pow_nonneg hleft_nonneg _
      linarith [hmA, hpow_nonneg]
    exact_mod_cast hreal_nonneg
  have hm_upper : m ≤ ⌈(6 : ℝ) ^ (N + 2)⌉ := by
    have hreal : (m : ℝ) ≤ (⌈(6 : ℝ) ^ (N + 2)⌉ : ℝ) := by
      have hB_le : B ≤ (6 : ℝ) ^ (N + 2) := by
        exact pow_le_pow_left₀ hright_nonneg I.right_le_six _
      exact hm_le_B.trans (hB_le.trans (Int.le_ceil _))
    exact_mod_cast hreal
  refine
    { left := u
      right := v
      left_le_right := huv
      five_le_left := by linarith [I.five_le_left, huI.1]
      right_le_six := by linarith [I.right_le_six, hvI.2]
      pow_length := ?_
      all_stage := ?_ }
  · rw [hv_eq, hu_eq]
    ring
  · intro α hα n hnpos hnle
    rcases lt_or_eq_of_le hnle with hnlt | rfl
    · have hnle_old : n ≤ N + 1 := by omega
      apply I.all_stage
      · exact ⟨le_trans huI.1 hα.1, le_trans hα.2 hvI.2⟩
      · exact hnpos
      · exact hnle_old
    · have hα_nonneg : 0 ≤ α := by linarith [hu_nonneg, hα.1]
      have hlo : (m : ℝ) ≤ α ^ (N + 2) := by
        rw [← hu_eq]
        exact pow_le_pow_left₀ hu_nonneg hα.1 _
      have hhi : α ^ (N + 2) ≤ (m : ℝ) + margin := by
        rw [← hv_eq]
        exact pow_le_pow_left₀ hα_nonneg hα.2 _
      exact pow_mem_stage hm_nonneg hm_upper hm_even hlo hhi

private def goodInterval : (N : ℕ) → 0 < N → GoodInterval N
  | 0, h => (Nat.not_lt_zero _ h).elim
  | 1, _ => base_goodInterval
  | N + 2, _ => goodInterval_succ (goodInterval (N + 1) (Nat.succ_pos _))

private lemma cumulative_nonempty (N : ℕ) : (cumulative N).Nonempty := by
  by_cases hN : N = 0
  · subst N
    refine ⟨5, ?_⟩
    unfold cumulative
    constructor
    · norm_num
    · refine mem_iInter.mpr ?_
      intro n
      refine mem_iInter.mpr ?_
      intro hn
      have hn' := Finset.mem_Icc.mp hn
      omega
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    let I := goodInterval N hNpos
    refine ⟨I.left, ?_⟩
    unfold cumulative
    constructor
    · exact ⟨I.five_le_left, I.left_le_right.trans I.right_le_six⟩
    · refine mem_iInter.mpr ?_
      intro n
      refine mem_iInter.mpr ?_
      intro hnmem
      have hnpos : 0 < n := (Finset.mem_Icc.mp hnmem).1
      have hnle : n ≤ N := (Finset.mem_Icc.mp hnmem).2
      exact I.all_stage ⟨le_rfl, I.left_le_right⟩ n hnpos hnle

private lemma cumulative_antitone : ∀ N : ℕ, cumulative (N + 1) ⊆ cumulative N := by
  intro N α hα
  unfold cumulative at hα ⊢
  constructor
  · exact hα.1
  · refine mem_iInter.mpr ?_
    intro n
    refine mem_iInter.mpr ?_
    intro hn
    have hn_bounds := Finset.mem_Icc.mp hn
    have hn_new : n ∈ Finset.Icc 1 (N + 1) :=
      Finset.mem_Icc.mpr ⟨hn_bounds.1, Nat.le_succ_of_le hn_bounds.2⟩
    exact mem_iInter.mp (mem_iInter.mp hα.2 n) hn_new

private lemma exists_good_alpha :
    ∃ α : ℝ, α > 0 ∧ ∀ n : ℕ, n > 0 → Even (⌊α ^ n⌋ - n) := by
  have hcompact0 : IsCompact (cumulative 0) :=
    isCompact_Icc.of_isClosed_subset (cumulative_isClosed 0) (by
      intro α hα
      exact hα.1)
  obtain ⟨α, hα_all⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      cumulative cumulative_antitone cumulative_nonempty hcompact0 cumulative_isClosed
  refine ⟨α, ?_, ?_⟩
  · have hα0 : α ∈ cumulative 0 := mem_iInter.mp hα_all 0
    unfold cumulative at hα0
    linarith [hα0.1.1]
  · intro n hnpos
    have hαn : α ∈ cumulative n := mem_iInter.mp hα_all n
    unfold cumulative at hαn
    have hstage : α ∈ stage n := by
      exact mem_iInter.mp (mem_iInter.mp hαn.2 n) (Finset.mem_Icc.mpr ⟨hnpos, le_rfl⟩)
    unfold stage at hstage
    rcases mem_iUnion.mp hstage with ⟨m, hmrest⟩
    rcases mem_iUnion.mp hmrest with ⟨hmfin, hmprop⟩
    exact band_floor_even hmprop.1 hmprop.2.1 hmprop.2.2

end Putnam1983A5

abbrev putnam_1983_a5_solution : Prop := True
-- True
/--
Prove or disprove that there exists a positive real number $\alpha$ such that $[\alpha_n] - n$ is even for all integers $n > 0$. (Here $[x]$ denotes the greatest integer less than or equal to $x$.)
-/
theorem putnam_1983_a5 :
    (∃ α : ℝ, α > 0 ∧ ∀ n : ℕ, n > 0 → Even (⌊α ^ n⌋ - n)) ↔ putnam_1983_a5_solution :=
  ⟨fun _ => trivial, fun _ => Putnam1983A5.exists_good_alpha⟩
