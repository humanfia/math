import Mathlib

open RingHom Set Nat Filter Topology

noncomputable section

open scoped Nat

private def putnam_1977_b3_block (k : ℕ) : ℕ :=
  (k + 2)! - 1

private def putnam_1977_b3_special (m : ℕ) : Prop :=
  ∃ k : ℕ, m = putnam_1977_b3_block k

noncomputable local instance putnam_1977_b3_specialDecidable (m : ℕ) :
    Decidable (putnam_1977_b3_special m) :=
  Classical.propDecidable _

private noncomputable def putnam_1977_b3_tailTerm (m : ℕ) : ℝ :=
  if putnam_1977_b3_special m then ((8 : ℝ) ^ (m + 1))⁻¹ else 0

private noncomputable def putnam_1977_b3_tail : ℝ :=
  ∑' m : ℕ, putnam_1977_b3_tailTerm m

private noncomputable def putnam_1977_b3_owner (n : ℕ) : Fin 3 :=
  if putnam_1977_b3_special (n / 3) then
    Fin.ofNat 3 (n % 3 + 2)
  else
    Fin.ofNat 3 (n % 3)

private noncomputable def putnam_1977_b3_bit (j : Fin 3) (n : ℕ) : Fin 2 :=
  if putnam_1977_b3_owner n = j then 1 else 0

private noncomputable def putnam_1977_b3_coord (j : Fin 3) (n : ℕ) : ℝ :=
  Real.ofDigits (b := 2) fun i => putnam_1977_b3_bit j (n + i)

private noncomputable def putnam_1977_b3_state (n : ℕ) : ℝ × ℝ × ℝ :=
  (putnam_1977_b3_coord 0 n, putnam_1977_b3_coord 1 n, putnam_1977_b3_coord 2 n)

private noncomputable def putnam_1977_b3_balMap : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  fun t =>
    (ite (t.1 > 1 / 2) (2 * t.1 - 1) (2 * t.1),
      ite (t.2.1 > 1 / 2) (2 * t.2.1 - 1) (2 * t.2.1),
      ite (t.2.2 > 1 / 2) (2 * t.2.2 - 1) (2 * t.2.2))

private lemma putnam_1977_b3_block_injective :
    Function.Injective putnam_1977_b3_block := by
  intro a b h
  have hfac : (a + 2)! = (b + 2)! := by
    have h1 := congrArg Nat.succ h
    simpa [putnam_1977_b3_block, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (Nat.factorial_pos _)] using h1
  have hab : a ≤ b := by
    by_contra hle
    have hba : b < a := Nat.lt_of_not_ge hle
    have hltfac : (b + 2)! < (a + 2)! :=
      (Nat.factorial_lt (by omega : 0 < b + 2)).2 (by omega)
    exact (Nat.ne_of_lt hltfac) hfac.symm
  have hba : b ≤ a := by
    by_contra hle
    have hab' : a < b := Nat.lt_of_not_ge hle
    have hltfac : (a + 2)! < (b + 2)! :=
      (Nat.factorial_lt (by omega : 0 < a + 2)).2 (by omega)
    exact (Nat.ne_of_lt hltfac) hfac
  exact le_antisymm hab hba

private lemma putnam_1977_b3_tail_hasSum :
    HasSum putnam_1977_b3_tailTerm (LiouvilleNumber.remainder (8 : ℝ) 1) := by
  let f : ℕ → ℝ := putnam_1977_b3_tailTerm
  have hzero : ∀ m ∉ Set.range putnam_1977_b3_block, f m = 0 := by
    intro m hm
    have hnot : ¬ putnam_1977_b3_special m := by
      rintro ⟨k, hk⟩
      exact hm ⟨k, hk.symm⟩
    simp [f, putnam_1977_b3_tailTerm, hnot]
  have hcomp : (f ∘ putnam_1977_b3_block) =
      fun k : ℕ => 1 / (8 : ℝ) ^ (k + 2)! := by
    ext k
    have hpos : 1 ≤ (k + 2)! := Nat.succ_le_of_lt (Nat.factorial_pos _)
    have hs : putnam_1977_b3_special (putnam_1977_b3_block k) := ⟨k, rfl⟩
    change putnam_1977_b3_tailTerm (putnam_1977_b3_block k) = 1 / 8 ^ (k + 2)!
    rw [putnam_1977_b3_tailTerm, if_pos hs]
    simp [putnam_1977_b3_block, Nat.sub_add_cancel hpos, one_div]
  have hhas : HasSum (f ∘ putnam_1977_b3_block)
      (LiouvilleNumber.remainder (8 : ℝ) 1) := by
    rw [hcomp]
    exact (LiouvilleNumber.remainder_summable (m := (8 : ℝ)) (by norm_num) 1).hasSum
  simpa [f] using
    (Function.Injective.hasSum_iff putnam_1977_b3_block_injective hzero).mp hhas

private lemma putnam_1977_b3_tail_eq_remainder :
    putnam_1977_b3_tail = LiouvilleNumber.remainder (8 : ℝ) 1 :=
  putnam_1977_b3_tail_hasSum.tsum_eq

private lemma putnam_1977_b3_tail_summable :
    Summable putnam_1977_b3_tailTerm :=
  putnam_1977_b3_tail_hasSum.summable

private lemma putnam_1977_b3_tail_irrational : Irrational putnam_1977_b3_tail := by
  rw [putnam_1977_b3_tail_eq_remainder]
  let S : ℝ := LiouvilleNumber.remainder (8 : ℝ) 1
  have hL : Irrational (liouvilleNumber (8 : ℝ)) :=
    (liouville_liouvilleNumber (m := 8) (by norm_num)).irrational
  have hEq : ((1 / 4 : ℚ) : ℝ) + S = liouvilleNumber (8 : ℝ) := by
    have h := LiouvilleNumber.partialSum_add_remainder (m := (8 : ℝ)) (by norm_num) 1
    norm_num [LiouvilleNumber.partialSum, S] at h ⊢
    exact h
  apply Irrational.of_ratCast_add (q := (1 / 4 : ℚ))
  rw [hEq]
  exact hL

private lemma putnam_1977_b3_owner_special0 (m : ℕ) (h : putnam_1977_b3_special m) :
    putnam_1977_b3_owner (m * 3) = (2 : Fin 3) := by
  rw [putnam_1977_b3_owner]
  have hdiv : (m * 3) / 3 = m := by omega
  have hmod : (m * 3) % 3 = 0 := by omega
  rw [hdiv, hmod, if_pos h]
  decide

private lemma putnam_1977_b3_owner_special1 (m : ℕ) (h : putnam_1977_b3_special m) :
    putnam_1977_b3_owner (m * 3 + 1) = (0 : Fin 3) := by
  rw [putnam_1977_b3_owner]
  have hdiv : (m * 3 + 1) / 3 = m := by omega
  have hmod : (m * 3 + 1) % 3 = 1 := by omega
  rw [hdiv, hmod, if_pos h]
  decide

private lemma putnam_1977_b3_owner_special2 (m : ℕ) (h : putnam_1977_b3_special m) :
    putnam_1977_b3_owner (m * 3 + 2) = (1 : Fin 3) := by
  rw [putnam_1977_b3_owner]
  have hdiv : (m * 3 + 2) / 3 = m := by omega
  have hmod : (m * 3 + 2) % 3 = 2 := by omega
  rw [hdiv, hmod, if_pos h]
  decide

private lemma putnam_1977_b3_owner_normal0 (m : ℕ) (h : ¬ putnam_1977_b3_special m) :
    putnam_1977_b3_owner (m * 3) = (0 : Fin 3) := by
  rw [putnam_1977_b3_owner]
  have hdiv : (m * 3) / 3 = m := by omega
  have hmod : (m * 3) % 3 = 0 := by omega
  rw [hdiv, hmod, if_neg h]
  decide

private lemma putnam_1977_b3_owner_normal1 (m : ℕ) (h : ¬ putnam_1977_b3_special m) :
    putnam_1977_b3_owner (m * 3 + 1) = (1 : Fin 3) := by
  rw [putnam_1977_b3_owner]
  have hdiv : (m * 3 + 1) / 3 = m := by omega
  have hmod : (m * 3 + 1) % 3 = 1 := by omega
  rw [hdiv, hmod, if_neg h]
  decide

private lemma putnam_1977_b3_owner_normal2 (m : ℕ) (h : ¬ putnam_1977_b3_special m) :
    putnam_1977_b3_owner (m * 3 + 2) = (2 : Fin 3) := by
  rw [putnam_1977_b3_owner]
  have hdiv : (m * 3 + 2) / 3 = m := by omega
  have hmod : (m * 3 + 2) % 3 = 2 := by omega
  rw [hdiv, hmod, if_neg h]
  decide

private lemma putnam_1977_b3_owner_block_complete (m : ℕ) (j : Fin 3) :
    putnam_1977_b3_owner (m * 3) = j ∨
      putnam_1977_b3_owner (m * 3 + 1) = j ∨
      putnam_1977_b3_owner (m * 3 + 2) = j := by
  by_cases h : putnam_1977_b3_special m
  · fin_cases j <;>
      simp [putnam_1977_b3_owner_special0 m h, putnam_1977_b3_owner_special1 m h,
        putnam_1977_b3_owner_special2 m h]
  · fin_cases j <;>
      simp [putnam_1977_b3_owner_normal0 m h, putnam_1977_b3_owner_normal1 m h,
        putnam_1977_b3_owner_normal2 m h]

private lemma putnam_1977_b3_owner_exists_ge (j : Fin 3) (n : ℕ) :
    ∃ k : ℕ, putnam_1977_b3_owner (n + k) = j := by
  let m := n / 3 + 1
  have hcover := putnam_1977_b3_owner_block_complete m j
  rcases hcover with h0 | h1 | h2
  · have hle : n ≤ m * 3 := by
      have hmod : n % 3 < 3 := Nat.mod_lt n (by norm_num)
      have hdecomp : n = n / 3 * 3 + n % 3 := (Nat.div_add_mod' n 3).symm
      omega
    refine ⟨m * 3 - n, ?_⟩
    rwa [Nat.add_sub_of_le hle]
  · have hle : n ≤ m * 3 + 1 := by
      have hmod : n % 3 < 3 := Nat.mod_lt n (by norm_num)
      have hdecomp : n = n / 3 * 3 + n % 3 := (Nat.div_add_mod' n 3).symm
      omega
    refine ⟨m * 3 + 1 - n, ?_⟩
    rwa [Nat.add_sub_of_le hle]
  · have hle : n ≤ m * 3 + 2 := by
      have hmod : n % 3 < 3 := Nat.mod_lt n (by norm_num)
      have hdecomp : n = n / 3 * 3 + n % 3 := (Nat.div_add_mod' n 3).symm
      omega
    refine ⟨m * 3 + 2 - n, ?_⟩
    rwa [Nat.add_sub_of_le hle]

private lemma putnam_1977_b3_coord_pos (j : Fin 3) (n : ℕ) :
    0 < putnam_1977_b3_coord j n := by
  rcases putnam_1977_b3_owner_exists_ge j n with ⟨k, hk⟩
  dsimp [putnam_1977_b3_coord, Real.ofDigits]
  refine Real.summable_ofDigitsTerm.tsum_pos (fun i => Real.ofDigitsTerm_nonneg) k ?_
  simp [Real.ofDigitsTerm, putnam_1977_b3_bit, hk]

private lemma putnam_1977_b3_coord_le_one (j : Fin 3) (n : ℕ) :
    putnam_1977_b3_coord j n ≤ 1 :=
  Real.ofDigits_le_one _

private lemma putnam_1977_b3_coord_shift (j : Fin 3) (n : ℕ) :
    putnam_1977_b3_coord j n =
      (((putnam_1977_b3_bit j n : Fin 2) : ℝ) / 2) +
        (1 / 2 : ℝ) * putnam_1977_b3_coord j (n + 1) := by
  dsimp [putnam_1977_b3_coord]
  rw [Real.ofDigits_eq_sum_add_ofDigits (b := 2)
    (fun i => putnam_1977_b3_bit j (n + i)) 1]
  simp [Real.ofDigitsTerm]
  ring_nf

private lemma putnam_1977_b3_coord_map (j : Fin 3) (n : ℕ) :
    (if putnam_1977_b3_coord j n > 1 / 2 then
        2 * putnam_1977_b3_coord j n - 1
      else
        2 * putnam_1977_b3_coord j n) =
      putnam_1977_b3_coord j (n + 1) := by
  by_cases h : putnam_1977_b3_owner n = j
  · have hbit : (((putnam_1977_b3_bit j n : Fin 2) : ℝ) : ℝ) = 1 := by
      simp [putnam_1977_b3_bit, h]
    have hcoord := putnam_1977_b3_coord_shift j n
    rw [hbit] at hcoord
    have hgt : putnam_1977_b3_coord j n > 1 / 2 := by
      rw [hcoord]
      have hp := putnam_1977_b3_coord_pos j (n + 1)
      nlinarith
    rw [if_pos hgt, hcoord]
    ring
  · have hbit : (((putnam_1977_b3_bit j n : Fin 2) : ℝ) : ℝ) = 0 := by
      simp [putnam_1977_b3_bit, h]
    have hcoord := putnam_1977_b3_coord_shift j n
    rw [hbit] at hcoord
    have hle : putnam_1977_b3_coord j n ≤ 1 / 2 := by
      rw [hcoord]
      have hl := putnam_1977_b3_coord_le_one j (n + 1)
      nlinarith
    rw [if_neg (not_lt_of_ge hle), hcoord]
    ring

private lemma putnam_1977_b3_balMap_state (n : ℕ) :
    putnam_1977_b3_balMap (putnam_1977_b3_state n) = putnam_1977_b3_state (n + 1) := by
  ext
  · simpa [putnam_1977_b3_balMap, putnam_1977_b3_state, gt_iff_lt] using
      putnam_1977_b3_coord_map 0 n
  · simpa [putnam_1977_b3_balMap, putnam_1977_b3_state, gt_iff_lt] using
      putnam_1977_b3_coord_map 1 n
  · simpa [putnam_1977_b3_balMap, putnam_1977_b3_state, gt_iff_lt] using
      putnam_1977_b3_coord_map 2 n

private lemma putnam_1977_b3_bit_sum (n : ℕ) :
    (((putnam_1977_b3_bit 0 n : Fin 2) : ℝ) +
        ((putnam_1977_b3_bit 1 n : Fin 2) : ℝ) +
        ((putnam_1977_b3_bit 2 n : Fin 2) : ℝ)) = 1 := by
  unfold putnam_1977_b3_bit
  generalize putnam_1977_b3_owner n = o
  fin_cases o <;> simp

private lemma putnam_1977_b3_coord_sum (n : ℕ) :
    putnam_1977_b3_coord 0 n + putnam_1977_b3_coord 1 n +
      putnam_1977_b3_coord 2 n = 1 := by
  let d0 : ℕ → Fin 2 := fun i => putnam_1977_b3_bit 0 (n + i)
  let d1 : ℕ → Fin 2 := fun i => putnam_1977_b3_bit 1 (n + i)
  let d2 : ℕ → Fin 2 := fun i => putnam_1977_b3_bit 2 (n + i)
  have h0 : Summable (Real.ofDigitsTerm d0) := Real.summable_ofDigitsTerm
  have h1 : Summable (Real.ofDigitsTerm d1) := Real.summable_ofDigitsTerm
  have h2 : Summable (Real.ofDigitsTerm d2) := Real.summable_ofDigitsTerm
  have hsum :
      (∑' i : ℕ,
        ((Real.ofDigitsTerm d0 i + Real.ofDigitsTerm d1 i) + Real.ofDigitsTerm d2 i)) =
        ∑' i : ℕ, Real.ofDigitsTerm (fun _ : ℕ => (1 : Fin 2)) i := by
    apply tsum_congr
    intro i
    simp only [Real.ofDigitsTerm, d0, d1, d2]
    set r : ℝ := ((2 : ℝ) ^ (i + 1))⁻¹
    change
      (((putnam_1977_b3_bit 0 (n + i) : Fin 2) : ℝ) * r +
          ((putnam_1977_b3_bit 1 (n + i) : Fin 2) : ℝ) * r) +
          ((putnam_1977_b3_bit 2 (n + i) : Fin 2) : ℝ) * r =
        (((1 : Fin 2) : ℝ) * r)
    norm_num
    calc
      (((putnam_1977_b3_bit 0 (n + i) : Fin 2) : ℝ) * r +
          ((putnam_1977_b3_bit 1 (n + i) : Fin 2) : ℝ) * r) +
          ((putnam_1977_b3_bit 2 (n + i) : Fin 2) : ℝ) * r
          =
          (((putnam_1977_b3_bit 0 (n + i) : Fin 2) : ℝ) +
              ((putnam_1977_b3_bit 1 (n + i) : Fin 2) : ℝ) +
              ((putnam_1977_b3_bit 2 (n + i) : Fin 2) : ℝ)) * r := by
            ring
      _ = 1 * r := by rw [putnam_1977_b3_bit_sum (n + i)]
      _ = r := by ring
  calc
    putnam_1977_b3_coord 0 n + putnam_1977_b3_coord 1 n +
        putnam_1977_b3_coord 2 n
        =
        ((∑' i : ℕ, Real.ofDigitsTerm d0 i) +
          (∑' i : ℕ, Real.ofDigitsTerm d1 i)) +
          (∑' i : ℕ, Real.ofDigitsTerm d2 i) := by
            simp [putnam_1977_b3_coord, Real.ofDigits, d0, d1, d2, add_assoc]
    _ = (∑' i : ℕ, (Real.ofDigitsTerm d0 i + Real.ofDigitsTerm d1 i)) +
          (∑' i : ℕ, Real.ofDigitsTerm d2 i) := by
            rw [h0.tsum_add h1]
    _ = ∑' i : ℕ,
          (((Real.ofDigitsTerm d0 i + Real.ofDigitsTerm d1 i) + Real.ofDigitsTerm d2 i)) := by
            rw [(h0.add h1).tsum_add h2]
    _ = ∑' i : ℕ, Real.ofDigitsTerm (fun _ : ℕ => (1 : Fin 2)) i := hsum
    _ = 1 := by
            exact Real.ofDigits_const_last_eq_one' (b := 2) (by norm_num)

private lemma putnam_1977_b3_block0 (m : ℕ) :
    (∑ r : Fin 3, Real.ofDigitsTerm (fun i => putnam_1977_b3_bit 0 i) (m * 3 + r)) =
      if putnam_1977_b3_special m then ((2 : ℝ) ^ (3 * m + 2))⁻¹
      else ((2 : ℝ) ^ (3 * m + 1))⁻¹ := by
  by_cases h : putnam_1977_b3_special m
  · rw [if_pos h, Fin.sum_univ_three]
    simp [Real.ofDigitsTerm, putnam_1977_b3_bit, putnam_1977_b3_owner_special0 m h,
      putnam_1977_b3_owner_special1 m h, putnam_1977_b3_owner_special2 m h]
    ring_nf
  · rw [if_neg h, Fin.sum_univ_three]
    simp [Real.ofDigitsTerm, putnam_1977_b3_bit, putnam_1977_b3_owner_normal0 m h,
      putnam_1977_b3_owner_normal1 m h, putnam_1977_b3_owner_normal2 m h]
    ring_nf

private lemma putnam_1977_b3_block1 (m : ℕ) :
    (∑ r : Fin 3, Real.ofDigitsTerm (fun i => putnam_1977_b3_bit 1 i) (m * 3 + r)) =
      if putnam_1977_b3_special m then ((2 : ℝ) ^ (3 * m + 3))⁻¹
      else ((2 : ℝ) ^ (3 * m + 2))⁻¹ := by
  by_cases h : putnam_1977_b3_special m
  · rw [if_pos h, Fin.sum_univ_three]
    simp [Real.ofDigitsTerm, putnam_1977_b3_bit, putnam_1977_b3_owner_special0 m h,
      putnam_1977_b3_owner_special1 m h, putnam_1977_b3_owner_special2 m h]
    ring_nf
  · rw [if_neg h, Fin.sum_univ_three]
    simp [Real.ofDigitsTerm, putnam_1977_b3_bit, putnam_1977_b3_owner_normal0 m h,
      putnam_1977_b3_owner_normal1 m h, putnam_1977_b3_owner_normal2 m h]
    ring_nf

private lemma putnam_1977_b3_block2 (m : ℕ) :
    (∑ r : Fin 3, Real.ofDigitsTerm (fun i => putnam_1977_b3_bit 2 i) (m * 3 + r)) =
      if putnam_1977_b3_special m then ((2 : ℝ) ^ (3 * m + 1))⁻¹
      else ((2 : ℝ) ^ (3 * m + 3))⁻¹ := by
  by_cases h : putnam_1977_b3_special m
  · rw [if_pos h, Fin.sum_univ_three]
    simp [Real.ofDigitsTerm, putnam_1977_b3_bit, putnam_1977_b3_owner_special0 m h,
      putnam_1977_b3_owner_special1 m h, putnam_1977_b3_owner_special2 m h]
    ring_nf
  · rw [if_neg h, Fin.sum_univ_three]
    simp [Real.ofDigitsTerm, putnam_1977_b3_bit, putnam_1977_b3_owner_normal0 m h,
      putnam_1977_b3_owner_normal1 m h, putnam_1977_b3_owner_normal2 m h]
    ring_nf

private lemma putnam_1977_b3_coord_zero_eq_tsum_blocks (j : Fin 3) :
    putnam_1977_b3_coord j 0 =
      ∑' m : ℕ, ∑ r : Fin 3,
        Real.ofDigitsTerm (fun i => putnam_1977_b3_bit j i) (m * 3 + r) := by
  let d : ℕ → Fin 2 := fun i => putnam_1977_b3_bit j i
  let f : ℕ → ℝ := Real.ofDigitsTerm d
  have hf : Summable f := Real.summable_ofDigitsTerm
  calc
    putnam_1977_b3_coord j 0 = ∑' n : ℕ, f n := by
      simp [putnam_1977_b3_coord, Real.ofDigits, d, f]
    _ = ∑' p : ℕ × Fin 3, f ((Nat.divModEquiv 3).symm p) := by
      exact ((Nat.divModEquiv 3).symm.tsum_eq f).symm
    _ = ∑' m : ℕ, ∑' r : Fin 3, f ((Nat.divModEquiv 3).symm (m, r)) := by
      exact (hf.comp_injective (Nat.divModEquiv 3).symm.injective).tsum_prod
    _ = ∑' m : ℕ, ∑ r : Fin 3, f ((Nat.divModEquiv 3).symm (m, r)) := by
      simp [tsum_fintype]
    _ = ∑' m : ℕ, ∑ r : Fin 3,
          Real.ofDigitsTerm (fun i => putnam_1977_b3_bit j i) (m * 3 + r) := by
      apply tsum_congr
      intro m
      apply Finset.sum_congr rfl
      intro r hr
      simp [f, d, Nat.divModEquiv_symm_apply]

private lemma putnam_1977_b3_bitgeo0 (m : ℕ) :
    ((2 : ℝ) ^ (3 * m + 1))⁻¹ = (1 / 2 : ℝ) * ((1 / 8 : ℝ) ^ m) := by
  rw [pow_add, pow_mul]
  norm_num
  simp [one_div]

private lemma putnam_1977_b3_bitgeo1 (m : ℕ) :
    ((2 : ℝ) ^ (3 * m + 2))⁻¹ = (1 / 4 : ℝ) * ((1 / 8 : ℝ) ^ m) := by
  rw [pow_add, pow_mul]
  norm_num
  simp [one_div]

private lemma putnam_1977_b3_bitgeo2 (m : ℕ) :
    ((2 : ℝ) ^ (3 * m + 3))⁻¹ = (1 / 8 : ℝ) * ((1 / 8 : ℝ) ^ m) := by
  rw [pow_add, pow_mul]
  norm_num
  simp [one_div]

private lemma putnam_1977_b3_bitpow0 (m : ℕ) :
    ((2 : ℝ) ^ (3 * m + 1))⁻¹ = 4 * ((8 : ℝ) ^ (m + 1))⁻¹ := by
  norm_num [pow_add, pow_mul, pow_succ, one_div]
  simp [one_div]
  ring

private lemma putnam_1977_b3_bitpow1 (m : ℕ) :
    ((2 : ℝ) ^ (3 * m + 2))⁻¹ = 2 * ((8 : ℝ) ^ (m + 1))⁻¹ := by
  norm_num [pow_add, pow_mul, pow_succ, one_div]
  simp [one_div]
  ring

private lemma putnam_1977_b3_bitpow2 (m : ℕ) :
    ((2 : ℝ) ^ (3 * m + 3))⁻¹ = ((8 : ℝ) ^ (m + 1))⁻¹ := by
  norm_num [pow_add, pow_mul, pow_succ, one_div]
  simp [one_div]
  ring

private lemma putnam_1977_b3_geo0 :
    (∑' m : ℕ, ((2 : ℝ) ^ (3 * m + 1))⁻¹) = 4 / 7 := by
  calc
    (∑' m : ℕ, ((2 : ℝ) ^ (3 * m + 1))⁻¹) =
        ∑' m : ℕ, (1 / 2 : ℝ) * ((1 / 8 : ℝ) ^ m) := by
          apply tsum_congr
          intro m
          exact putnam_1977_b3_bitgeo0 m
    _ = (1 / 2 : ℝ) * (∑' m : ℕ, (1 / 8 : ℝ) ^ m) := by
      rw [tsum_mul_left]
    _ = 4 / 7 := by
      rw [tsum_geometric_of_lt_one] <;> norm_num

private lemma putnam_1977_b3_geo1 :
    (∑' m : ℕ, ((2 : ℝ) ^ (3 * m + 2))⁻¹) = 2 / 7 := by
  calc
    (∑' m : ℕ, ((2 : ℝ) ^ (3 * m + 2))⁻¹) =
        ∑' m : ℕ, (1 / 4 : ℝ) * ((1 / 8 : ℝ) ^ m) := by
          apply tsum_congr
          intro m
          exact putnam_1977_b3_bitgeo1 m
    _ = (1 / 4 : ℝ) * (∑' m : ℕ, (1 / 8 : ℝ) ^ m) := by
      rw [tsum_mul_left]
    _ = 2 / 7 := by
      rw [tsum_geometric_of_lt_one] <;> norm_num

private lemma putnam_1977_b3_geo2 :
    (∑' m : ℕ, ((2 : ℝ) ^ (3 * m + 3))⁻¹) = 1 / 7 := by
  calc
    (∑' m : ℕ, ((2 : ℝ) ^ (3 * m + 3))⁻¹) =
        ∑' m : ℕ, (1 / 8 : ℝ) * ((1 / 8 : ℝ) ^ m) := by
          apply tsum_congr
          intro m
          exact putnam_1977_b3_bitgeo2 m
    _ = (1 / 8 : ℝ) * (∑' m : ℕ, (1 / 8 : ℝ) ^ m) := by
      rw [tsum_mul_left]
    _ = 1 / 7 := by
      rw [tsum_geometric_of_lt_one] <;> norm_num

private lemma putnam_1977_b3_summable_geo0 :
    Summable fun m : ℕ => ((2 : ℝ) ^ (3 * m + 1))⁻¹ := by
  have h : (fun m : ℕ => ((2 : ℝ) ^ (3 * m + 1))⁻¹) =
      fun m : ℕ => (1 / 2 : ℝ) * ((1 / 8 : ℝ) ^ m) := by
    ext m
    exact putnam_1977_b3_bitgeo0 m
  rw [h]
  exact (summable_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 8 by norm_num)
    (show (1 / 8 : ℝ) < 1 by norm_num)).mul_left _

private lemma putnam_1977_b3_summable_geo1 :
    Summable fun m : ℕ => ((2 : ℝ) ^ (3 * m + 2))⁻¹ := by
  have h : (fun m : ℕ => ((2 : ℝ) ^ (3 * m + 2))⁻¹) =
      fun m : ℕ => (1 / 4 : ℝ) * ((1 / 8 : ℝ) ^ m) := by
    ext m
    exact putnam_1977_b3_bitgeo1 m
  rw [h]
  exact (summable_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 8 by norm_num)
    (show (1 / 8 : ℝ) < 1 by norm_num)).mul_left _

private lemma putnam_1977_b3_summable_geo2 :
    Summable fun m : ℕ => ((2 : ℝ) ^ (3 * m + 3))⁻¹ := by
  have h : (fun m : ℕ => ((2 : ℝ) ^ (3 * m + 3))⁻¹) =
      fun m : ℕ => (1 / 8 : ℝ) * ((1 / 8 : ℝ) ^ m) := by
    ext m
    exact putnam_1977_b3_bitgeo2 m
  rw [h]
  exact (summable_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 8 by norm_num)
    (show (1 / 8 : ℝ) < 1 by norm_num)).mul_left _

private lemma putnam_1977_b3_coord0_eq :
    putnam_1977_b3_coord 0 0 = (4 / 7 : ℝ) - 2 * putnam_1977_b3_tail := by
  have hblockfun :
      (fun m : ℕ =>
        if putnam_1977_b3_special m then ((2 : ℝ) ^ (3 * m + 2))⁻¹
        else ((2 : ℝ) ^ (3 * m + 1))⁻¹) =
        fun m : ℕ => ((2 : ℝ) ^ (3 * m + 1))⁻¹ -
          2 * putnam_1977_b3_tailTerm m := by
    ext m
    by_cases h : putnam_1977_b3_special m
    · rw [if_pos h]
      simp [putnam_1977_b3_tailTerm, h]
      rw [putnam_1977_b3_bitpow0 m, putnam_1977_b3_bitpow1 m]
      ring
    · rw [if_neg h]
      simp [putnam_1977_b3_tailTerm, h]
  calc
    putnam_1977_b3_coord 0 0 =
        ∑' m : ℕ, ∑ r : Fin 3,
          Real.ofDigitsTerm (fun i => putnam_1977_b3_bit 0 i) (m * 3 + r) :=
            putnam_1977_b3_coord_zero_eq_tsum_blocks 0
    _ = ∑' m : ℕ,
          (if putnam_1977_b3_special m then ((2 : ℝ) ^ (3 * m + 2))⁻¹
          else ((2 : ℝ) ^ (3 * m + 1))⁻¹) := by
            apply tsum_congr
            exact putnam_1977_b3_block0
    _ = ∑' m : ℕ, (((2 : ℝ) ^ (3 * m + 1))⁻¹ -
          2 * putnam_1977_b3_tailTerm m) := by
            rw [hblockfun]
    _ = (∑' m : ℕ, ((2 : ℝ) ^ (3 * m + 1))⁻¹) -
          (∑' m : ℕ, 2 * putnam_1977_b3_tailTerm m) := by
            exact putnam_1977_b3_summable_geo0.tsum_sub
              (putnam_1977_b3_tail_summable.mul_left 2)
    _ = (4 / 7 : ℝ) - 2 * putnam_1977_b3_tail := by
      rw [putnam_1977_b3_geo0, tsum_mul_left]
      rfl

private lemma putnam_1977_b3_coord1_eq :
    putnam_1977_b3_coord 1 0 = (2 / 7 : ℝ) - putnam_1977_b3_tail := by
  have hblockfun :
      (fun m : ℕ =>
        if putnam_1977_b3_special m then ((2 : ℝ) ^ (3 * m + 3))⁻¹
        else ((2 : ℝ) ^ (3 * m + 2))⁻¹) =
        fun m : ℕ => ((2 : ℝ) ^ (3 * m + 2))⁻¹ -
          putnam_1977_b3_tailTerm m := by
    ext m
    by_cases h : putnam_1977_b3_special m
    · rw [if_pos h]
      simp [putnam_1977_b3_tailTerm, h]
      rw [putnam_1977_b3_bitpow1 m, putnam_1977_b3_bitpow2 m]
      ring
    · rw [if_neg h]
      simp [putnam_1977_b3_tailTerm, h]
  calc
    putnam_1977_b3_coord 1 0 =
        ∑' m : ℕ, ∑ r : Fin 3,
          Real.ofDigitsTerm (fun i => putnam_1977_b3_bit 1 i) (m * 3 + r) :=
            putnam_1977_b3_coord_zero_eq_tsum_blocks 1
    _ = ∑' m : ℕ,
          (if putnam_1977_b3_special m then ((2 : ℝ) ^ (3 * m + 3))⁻¹
          else ((2 : ℝ) ^ (3 * m + 2))⁻¹) := by
            apply tsum_congr
            exact putnam_1977_b3_block1
    _ = ∑' m : ℕ, (((2 : ℝ) ^ (3 * m + 2))⁻¹ -
          putnam_1977_b3_tailTerm m) := by
            rw [hblockfun]
    _ = (∑' m : ℕ, ((2 : ℝ) ^ (3 * m + 2))⁻¹) -
          (∑' m : ℕ, putnam_1977_b3_tailTerm m) := by
            exact putnam_1977_b3_summable_geo1.tsum_sub
              putnam_1977_b3_tail_summable
    _ = (2 / 7 : ℝ) - putnam_1977_b3_tail := by
      rw [putnam_1977_b3_geo1]
      rfl

private lemma putnam_1977_b3_coord2_eq :
    putnam_1977_b3_coord 2 0 = (1 / 7 : ℝ) + 3 * putnam_1977_b3_tail := by
  have hblockfun :
      (fun m : ℕ =>
        if putnam_1977_b3_special m then ((2 : ℝ) ^ (3 * m + 1))⁻¹
        else ((2 : ℝ) ^ (3 * m + 3))⁻¹) =
        fun m : ℕ => ((2 : ℝ) ^ (3 * m + 3))⁻¹ +
          3 * putnam_1977_b3_tailTerm m := by
    ext m
    by_cases h : putnam_1977_b3_special m
    · rw [if_pos h]
      simp [putnam_1977_b3_tailTerm, h]
      rw [putnam_1977_b3_bitpow0 m, putnam_1977_b3_bitpow2 m]
      ring
    · rw [if_neg h]
      simp [putnam_1977_b3_tailTerm, h]
  calc
    putnam_1977_b3_coord 2 0 =
        ∑' m : ℕ, ∑ r : Fin 3,
          Real.ofDigitsTerm (fun i => putnam_1977_b3_bit 2 i) (m * 3 + r) :=
            putnam_1977_b3_coord_zero_eq_tsum_blocks 2
    _ = ∑' m : ℕ,
          (if putnam_1977_b3_special m then ((2 : ℝ) ^ (3 * m + 1))⁻¹
          else ((2 : ℝ) ^ (3 * m + 3))⁻¹) := by
            apply tsum_congr
            exact putnam_1977_b3_block2
    _ = ∑' m : ℕ, (((2 : ℝ) ^ (3 * m + 3))⁻¹ +
          3 * putnam_1977_b3_tailTerm m) := by
            rw [hblockfun]
    _ = (∑' m : ℕ, ((2 : ℝ) ^ (3 * m + 3))⁻¹) +
          (∑' m : ℕ, 3 * putnam_1977_b3_tailTerm m) := by
            exact putnam_1977_b3_summable_geo2.tsum_add
              (putnam_1977_b3_tail_summable.mul_left 3)
    _ = (1 / 7 : ℝ) + 3 * putnam_1977_b3_tail := by
      rw [putnam_1977_b3_geo2, tsum_mul_left]
      rfl

private lemma putnam_1977_b3_coord0_irrational :
    Irrational (putnam_1977_b3_coord 0 0) := by
  rw [putnam_1977_b3_coord0_eq]
  have hm : Irrational (((-2 : ℚ) : ℝ) * putnam_1977_b3_tail) :=
    putnam_1977_b3_tail_irrational.ratCast_mul (by norm_num)
  have h := hm.ratCast_add (q := (4 / 7 : ℚ))
  simpa [sub_eq_add_neg, mul_assoc] using h

private lemma putnam_1977_b3_coord1_irrational :
    Irrational (putnam_1977_b3_coord 1 0) := by
  rw [putnam_1977_b3_coord1_eq]
  have hm : Irrational (((-1 : ℚ) : ℝ) * putnam_1977_b3_tail) :=
    putnam_1977_b3_tail_irrational.ratCast_mul (by norm_num)
  have h := hm.ratCast_add (q := (2 / 7 : ℚ))
  simpa [sub_eq_add_neg] using h

private lemma putnam_1977_b3_coord2_irrational :
    Irrational (putnam_1977_b3_coord 2 0) := by
  rw [putnam_1977_b3_coord2_eq]
  have hm : Irrational (((3 : ℚ) : ℝ) * putnam_1977_b3_tail) :=
    putnam_1977_b3_tail_irrational.ratCast_mul (by norm_num)
  have h := hm.ratCast_add (q := (1 / 7 : ℚ))
  simpa [mul_assoc] using h

private lemma putnam_1977_b3_coord_high_of_owner (j : Fin 3) (n : ℕ)
    (h : putnam_1977_b3_owner n = j) :
    1 / 2 < putnam_1977_b3_coord j n := by
  have hbit : (((putnam_1977_b3_bit j n : Fin 2) : ℝ) : ℝ) = 1 := by
    simp [putnam_1977_b3_bit, h]
  have hcoord := putnam_1977_b3_coord_shift j n
  rw [hbit] at hcoord
  rw [hcoord]
  have hp := putnam_1977_b3_coord_pos j (n + 1)
  nlinarith

private lemma putnam_1977_b3_state_not_balanced (n : ℕ) :
    ¬ (putnam_1977_b3_coord 0 n < 1 / 2 ∧
      putnam_1977_b3_coord 1 n < 1 / 2 ∧
      putnam_1977_b3_coord 2 n < 1 / 2) := by
  intro hb
  generalize hown : putnam_1977_b3_owner n = j
  fin_cases j
  · have hh := putnam_1977_b3_coord_high_of_owner 0 n hown
    linarith [hb.1, hh]
  · have hh := putnam_1977_b3_coord_high_of_owner 1 n hown
    linarith [hb.2.1, hh]
  · have hh := putnam_1977_b3_coord_high_of_owner 2 n hown
    linarith [hb.2.2, hh]

-- False
/--
An ordered triple $(a, b, c)$ of positive irrational numbers with $a + b + c = 1$ is considered $\textit{balanced}$ if all three elements are less than $\frac{1}{2}$. If a triple is not balanced, we can perform a ``balancing act'' $B$ defined by $B(a, b, c) = (f(a), f(b), f(c))$, where $f(x) = 2x - 1$ if $x > 1/2$ and $f(x) = 2x$ otherwise. Will finitely many iterations of this balancing act always eventually produce a balanced triple?
-/
theorem putnam_1977_b3
(P balanced: ℝ × ℝ × ℝ → Prop)
(B : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
(hP : P = fun (a, b, c) => Irrational a ∧ Irrational b ∧ Irrational c ∧ a > 0 ∧ b > 0 ∧ c > 0 ∧ a + b + c = 1)
(hbalanced : balanced = fun (a, b, c) => a < 1/2 ∧ b < 1/2 ∧ c < 1/2)
(hB : B = fun (a, b, c) => (ite (a > 1/2) (2*a - 1) (2*a), ite (b > 1/2) (2*b - 1) (2*b), ite (c > 1/2) (2*c - 1) (2*c)))
: (∀ t : ℝ × ℝ × ℝ, P t → ∃ n : ℕ, balanced (B^[n] t)) ↔ ((False) : Prop ) := by
  constructor
  · intro hall
    have hP0 : P (putnam_1977_b3_state 0) := by
      rw [hP]
      dsimp [putnam_1977_b3_state]
      exact ⟨putnam_1977_b3_coord0_irrational, putnam_1977_b3_coord1_irrational,
        putnam_1977_b3_coord2_irrational, putnam_1977_b3_coord_pos 0 0,
        putnam_1977_b3_coord_pos 1 0, putnam_1977_b3_coord_pos 2 0,
        putnam_1977_b3_coord_sum 0⟩
    have hiter : ∀ n : ℕ, B^[n] (putnam_1977_b3_state 0) = putnam_1977_b3_state n := by
      intro n
      induction n with
      | zero =>
          simp
      | succ n ih =>
          rw [Function.iterate_succ_apply']
          rw [ih]
          rw [hB]
          simpa [putnam_1977_b3_balMap] using putnam_1977_b3_balMap_state n
    rcases hall (putnam_1977_b3_state 0) hP0 with ⟨n, hn⟩
    have hbcoords :
        putnam_1977_b3_coord 0 n < 1 / 2 ∧
          putnam_1977_b3_coord 1 n < 1 / 2 ∧
          putnam_1977_b3_coord 2 n < 1 / 2 := by
      have hb := hn
      rw [hbalanced] at hb
      rw [hiter n] at hb
      simpa [putnam_1977_b3_state] using hb
    exact putnam_1977_b3_state_not_balanced n hbcoords
  · intro h
    exact False.elim h
