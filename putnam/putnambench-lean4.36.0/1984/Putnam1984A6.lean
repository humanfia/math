import Mathlib

open Topology Filter Function Nat

-- Note: uses `0` to indicate not periodic.
abbrev putnam_1984_a6_solution : ℕ := 4
-- 4

private def putnam_1984_a6_cycle (s : ℕ) : ℕ :=
  match s % 4 with
  | 0 => 6
  | 1 => 2
  | 2 => 4
  | _ => 8

private def putnam_1984_a6_g (s : ℕ) : ℕ :=
  if s = 0 then 1 else putnam_1984_a6_cycle s

private lemma putnam_1984_a6_g_ne_zero (s : ℕ) : putnam_1984_a6_g s ≠ 0 := by
  by_cases hs : s = 0
  · simp [putnam_1984_a6_g, hs]
  · simp [putnam_1984_a6_g, hs, putnam_1984_a6_cycle]
    have hlt : s % 4 < 4 := Nat.mod_lt s (by norm_num)
    interval_cases s % 4 <;> norm_num

private def putnam_1984_a6_block (j : ℕ) : ℕ :=
  (5 * j + 1) * (5 * j + 2) * (5 * j + 3) * (5 * j + 4)

private def putnam_1984_a6_halfBlock (j : ℕ) : ℕ :=
  putnam_1984_a6_block j / 2

private lemma putnam_1984_a6_block_even (j : ℕ) : 2 ∣ putnam_1984_a6_block j := by
  rcases Nat.even_or_odd j with ⟨t, ht⟩ | ⟨t, ht⟩
  · subst j
    use (10 * t + 1) * (5 * t + 1) * (10 * t + 3) * (10 * t + 4)
    unfold putnam_1984_a6_block
    ring_nf
  · subst j
    use (5 * t + 3) * (10 * t + 7) * (10 * t + 8) * (10 * t + 9)
    unfold putnam_1984_a6_block
    ring_nf

private lemma putnam_1984_a6_block_eq_two_halfBlock (j : ℕ) :
    putnam_1984_a6_block j = 2 * putnam_1984_a6_halfBlock j := by
  unfold putnam_1984_a6_halfBlock
  rw [mul_comm]
  exact (Nat.div_mul_cancel (putnam_1984_a6_block_even j)).symm

private lemma putnam_1984_a6_halfBlock_mod (j : ℕ) :
    putnam_1984_a6_halfBlock j % 10 = 2 := by
  rcases Nat.even_or_odd j with ⟨t, ht⟩ | ⟨t, ht⟩
  · subst j
    have hB :
        putnam_1984_a6_halfBlock (t + t) =
          (10 * t + 1) * (5 * t + 1) * (10 * t + 3) * (10 * t + 4) := by
      unfold putnam_1984_a6_halfBlock putnam_1984_a6_block
      have h :
          (5 * (t + t) + 1) * (5 * (t + t) + 2) *
              (5 * (t + t) + 3) * (5 * (t + t) + 4) =
            2 * ((10 * t + 1) * (5 * t + 1) * (10 * t + 3) * (10 * t + 4)) := by
        ring_nf
      rw [h]
      rw [Nat.mul_div_right _ (by norm_num : 0 < 2)]
    rw [hB]
    have h :
        (10 * t + 1) * (5 * t + 1) * (10 * t + 3) * (10 * t + 4) =
          10 * (500 * t ^ 4 + 500 * t ^ 3 + 175 * t ^ 2 + 25 * t + 1) + 2 := by
      ring_nf
    rw [h]
    omega
  · subst j
    have hB :
        putnam_1984_a6_halfBlock (2 * t + 1) =
          (5 * t + 3) * (10 * t + 7) * (10 * t + 8) * (10 * t + 9) := by
      unfold putnam_1984_a6_halfBlock putnam_1984_a6_block
      have h :
          (5 * (2 * t + 1) + 1) * (5 * (2 * t + 1) + 2) *
              (5 * (2 * t + 1) + 3) * (5 * (2 * t + 1) + 4) =
            2 * ((5 * t + 3) * (10 * t + 7) * (10 * t + 8) * (10 * t + 9)) := by
        ring_nf
      rw [h]
      rw [Nat.mul_div_right _ (by norm_num : 0 < 2)]
    rw [hB]
    have h :
        (5 * t + 3) * (10 * t + 7) * (10 * t + 8) * (10 * t + 9) =
          10 * (500 * t ^ 4 + 1500 * t ^ 3 + 1675 * t ^ 2 + 825 * t + 151) + 2 := by
      ring_nf
    rw [h]
    omega

private lemma putnam_1984_a6_prod_halfBlock_mod (q : ℕ) :
    (∏ j ∈ Finset.range q, putnam_1984_a6_halfBlock j) % 10 = (2 ^ q) % 10 := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [Finset.prod_range_succ]
      rw [Nat.mul_mod, ih, putnam_1984_a6_halfBlock_mod]
      rw [Nat.pow_succ]
      omega

private lemma putnam_1984_a6_factorial_five_mul (q : ℕ) :
    (5 * q).factorial =
      q.factorial * 10 ^ q * (∏ j ∈ Finset.range q, putnam_1984_a6_halfBlock j) := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [Finset.prod_range_succ]
      have hfac :
          (5 * (q + 1)).factorial =
            (5 * q).factorial *
              ((5 * q + 1) * (5 * q + 2) * (5 * q + 3) * (5 * q + 4) *
                (5 * (q + 1))) := by
        have hmul : 5 * (q + 1) = 5 * q + 5 := by ring
        rw [hmul]
        rw [show 5 * q + 5 = (5 * q + 4) + 1 by omega, Nat.factorial_succ]
        rw [show 5 * q + 4 = (5 * q + 3) + 1 by omega, Nat.factorial_succ]
        rw [show 5 * q + 3 = (5 * q + 2) + 1 by omega, Nat.factorial_succ]
        rw [show 5 * q + 2 = (5 * q + 1) + 1 by omega, Nat.factorial_succ]
        rw [show 5 * q + 1 = (5 * q) + 1 by omega, Nat.factorial_succ]
        ring_nf
      rw [hfac, ih]
      have hblock :
          (5 * q + 1) * (5 * q + 2) * (5 * q + 3) * (5 * q + 4) =
            2 * putnam_1984_a6_halfBlock q := by
        simpa [putnam_1984_a6_block] using putnam_1984_a6_block_eq_two_halfBlock q
      rw [hblock]
      rw [Nat.factorial_succ, pow_succ]
      ring

private def putnam_1984_a6_HasLast (n d : ℕ) : Prop :=
  ∃ e m, n.factorial = 10 ^ e * m ∧ m % 10 = d ∧ d ≠ 0

private lemma putnam_1984_a6_HasLast_zero : putnam_1984_a6_HasLast 0 1 := by
  refine ⟨0, 1, ?_, ?_, by norm_num⟩ <;> norm_num

private lemma putnam_1984_a6_HasLast_one : putnam_1984_a6_HasLast 1 1 := by
  refine ⟨0, 1, ?_, ?_, by norm_num⟩ <;> norm_num

private lemma putnam_1984_a6_mul_mod10_reduce_right (d c : ℕ) :
    (d * (c % 10)) % 10 = (d * c) % 10 := by
  apply Nat.ModEq.eq_of_lt_of_lt
  · exact (Nat.mod_modEq (d * (c % 10)) 10).trans
      ((Nat.mod_modEq c 10).mul_left d |>.trans (Nat.mod_modEq (d * c) 10).symm)
  · exact Nat.mod_lt _ (by norm_num)
  · exact Nat.mod_lt _ (by norm_num)

private lemma putnam_1984_a6_HasLast_five {q d : ℕ}
    (h : putnam_1984_a6_HasLast q d) (hnew : (d * 2 ^ q) % 10 ≠ 0) :
    putnam_1984_a6_HasLast (5 * q) ((d * 2 ^ q) % 10) := by
  rcases h with ⟨e, m, hfact, hmod, _hd0⟩
  refine ⟨e + q, m * (∏ j ∈ Finset.range q, putnam_1984_a6_halfBlock j), ?_, ?_, hnew⟩
  · rw [putnam_1984_a6_factorial_five_mul, hfact, pow_add]
    ring
  · rw [Nat.mul_mod, hmod, putnam_1984_a6_prod_halfBlock_mod]
    exact putnam_1984_a6_mul_mod10_reduce_right d (2 ^ q)

private lemma putnam_1984_a6_HasLast_succ {n d : ℕ}
    (h : putnam_1984_a6_HasLast n d) (hmod : (d * (n + 1)) % 10 = d) :
    putnam_1984_a6_HasLast (n + 1) d := by
  rcases h with ⟨e, m, hfact, hm, hd0⟩
  refine ⟨e, m * (n + 1), ?_, ?_, hd0⟩
  · rw [Nat.factorial_succ, hfact]
    ring
  · rw [Nat.mul_mod, hm]
    rw [putnam_1984_a6_mul_mod10_reduce_right]
    exact hmod

private lemma putnam_1984_a6_pow_two_mod10_cycle : ∀ q > 0, 2 ^ q % 10 = putnam_1984_a6_cycle q := by
  intro q
  induction q with
  | zero =>
      intro h
      omega
  | succ q ih =>
      intro _hq
      by_cases hq0 : q = 0
      · subst q
        norm_num [putnam_1984_a6_cycle]
      · have hqpos : q > 0 := Nat.pos_of_ne_zero hq0
        rw [pow_succ, Nat.mul_mod, ih hqpos]
        unfold putnam_1984_a6_cycle
        have hmod : (q + 1) % 4 = (q % 4 + 1) % 4 := by omega
        rw [hmod]
        have hlt : q % 4 < 4 := Nat.mod_lt q (by norm_num)
        interval_cases q % 4 <;> norm_num

private lemma putnam_1984_a6_g_update {t q c : ℕ}
    (hq : 0 < q) (hc : 0 < c) (hqc : q % 4 = c % 4) :
    (putnam_1984_a6_g t * 2 ^ q) % 10 = putnam_1984_a6_g (t + c) := by
  rw [← putnam_1984_a6_mul_mod10_reduce_right (putnam_1984_a6_g t) (2 ^ q)]
  rw [putnam_1984_a6_pow_two_mod10_cycle q hq]
  by_cases ht : t = 0
  · subst t
    have hc0 : c ≠ 0 := Nat.ne_of_gt hc
    simp [putnam_1984_a6_g, hc0]
    unfold putnam_1984_a6_cycle
    rw [hqc]
    have hclt : c % 4 < 4 := Nat.mod_lt c (by norm_num)
    interval_cases c % 4 <;> norm_num
  · have htc : t + c ≠ 0 := by omega
    have htcmod : (t + c) % 4 = (t % 4 + q % 4) % 4 := by omega
    simp [putnam_1984_a6_g, ht, putnam_1984_a6_cycle]
    rw [htcmod]
    have htlt : t % 4 < 4 := Nat.mod_lt t (by norm_num)
    have hqlt : q % 4 < 4 := Nat.mod_lt q (by norm_num)
    interval_cases t % 4 <;> interval_cases q % 4 <;> norm_num

private lemma putnam_1984_a6_g_mul_five_add_one {s q : ℕ} (hs : 0 < s) :
    (putnam_1984_a6_g s * (5 * q + 1)) % 10 = putnam_1984_a6_g s := by
  have hs0 : s ≠ 0 := Nat.ne_of_gt hs
  simp [putnam_1984_a6_g, hs0, putnam_1984_a6_cycle]
  have hfactor : (5 * q + 1) % 10 = if q % 2 = 0 then 1 else 6 := by
    rcases Nat.even_or_odd q with ⟨t, ht⟩ | ⟨t, ht⟩
    · subst q
      have hqmod : (t + t) % 2 = 0 := by omega
      simp [hqmod]
      omega
    · subst q
      have hqmod : (2 * t + 1) % 2 = 1 := by omega
      simp [hqmod]
      omega
  rw [← putnam_1984_a6_mul_mod10_reduce_right
    (match s % 4 with | 0 => 6 | 1 => 2 | 2 => 4 | _ => 8) (5 * q + 1)]
  rw [hfactor]
  have hslt : s % 4 < 4 := Nat.mod_lt s (by norm_num)
  have hqlt : q % 2 < 2 := Nat.mod_lt q (by norm_num)
  interval_cases s % 4 <;> interval_cases q % 2 <;> norm_num

private def putnam_1984_a6_powSum (S : Finset ℕ) : ℕ :=
  ∑ x ∈ S, 5 ^ x

private def putnam_1984_a6_expSum (S : Finset ℕ) : ℕ :=
  ∑ x ∈ S, x

private def putnam_1984_a6_predSet (S : Finset ℕ) : Finset ℕ :=
  (S.erase 0).image (fun x => x - 1)

private lemma putnam_1984_a6_predSet_inj (S : Finset ℕ) :
    Set.InjOn (fun x : ℕ => x - 1) ↑(S.erase 0) := by
  intro x hx y hy hxy
  have hxpos : 0 < x := Nat.pos_of_ne_zero (Finset.mem_erase.mp hx).1
  have hypos : 0 < y := Nat.pos_of_ne_zero (Finset.mem_erase.mp hy).1
  apply Nat.pred_inj hxpos hypos
  simpa [Nat.pred_eq_sub_one] using hxy

private lemma putnam_1984_a6_powSum_predSet (S : Finset ℕ) :
    5 * putnam_1984_a6_powSum (putnam_1984_a6_predSet S) =
      ∑ x ∈ S.erase 0, 5 ^ x := by
  classical
  unfold putnam_1984_a6_powSum putnam_1984_a6_predSet
  rw [Finset.sum_image (putnam_1984_a6_predSet_inj S)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro x hx
  have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
  have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
  have hxsucc : x - 1 + 1 = x := Nat.sub_one_add_one_eq_of_pos hxpos
  calc
    5 * 5 ^ (x - 1) = 5 ^ (x - 1) * 5 := by rw [mul_comm]
    _ = 5 ^ ((x - 1) + 1) := (pow_succ 5 (x - 1)).symm
    _ = 5 ^ x := by rw [hxsucc]

private lemma putnam_1984_a6_expSum_predSet_add_card (S : Finset ℕ) :
    putnam_1984_a6_expSum (putnam_1984_a6_predSet S) + (S.erase 0).card =
      ∑ x ∈ S.erase 0, x := by
  classical
  unfold putnam_1984_a6_expSum putnam_1984_a6_predSet
  rw [Finset.sum_image (putnam_1984_a6_predSet_inj S)]
  rw [Finset.card_eq_sum_ones]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro x hx
  have hxpos : 0 < x := Nat.pos_of_ne_zero (Finset.mem_erase.mp hx).1
  omega

private lemma putnam_1984_a6_powSum_predSet_mod_card (S : Finset ℕ) :
    putnam_1984_a6_powSum (putnam_1984_a6_predSet S) % 4 = (S.erase 0).card % 4 := by
  classical
  unfold putnam_1984_a6_powSum putnam_1984_a6_predSet
  rw [Finset.sum_image (putnam_1984_a6_predSet_inj S)]
  have hmodeq : (∑ x ∈ S.erase 0, 5 ^ (x - 1)) ≡ (∑ x ∈ S.erase 0, 1) [MOD 4] := by
    apply Nat.ModEq.sum
    intro x hx
    simpa using Nat.ModEq.pow (x - 1) (by norm_num : 5 ≡ 1 [MOD 4])
  have hmodeq_card :
      (∑ x ∈ S.erase 0, 5 ^ (x - 1)) ≡ (S.erase 0).card [MOD 4] := by
    rw [Finset.card_eq_sum_ones]
    exact hmodeq
  apply Nat.ModEq.eq_of_lt_of_lt
  · exact (Nat.mod_modEq (∑ x ∈ S.erase 0, 5 ^ (x - 1)) 4).trans
      (hmodeq_card.trans (Nat.mod_modEq (S.erase 0).card 4).symm)
  · exact Nat.mod_lt _ (by norm_num)
  · exact Nat.mod_lt _ (by norm_num)

private theorem putnam_1984_a6_HasLast_powSum (S : Finset ℕ) :
    putnam_1984_a6_HasLast (putnam_1984_a6_powSum S)
      (putnam_1984_a6_g (putnam_1984_a6_expSum S)) := by
  classical
  have hmain :
      ∀ N, ∀ S : Finset ℕ, putnam_1984_a6_expSum S = N →
        putnam_1984_a6_HasLast (putnam_1984_a6_powSum S)
          (putnam_1984_a6_g (putnam_1984_a6_expSum S)) := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
        intro S hSN
        by_cases hC : (S.erase 0).Nonempty
        · let T := putnam_1984_a6_predSet S
          let q := putnam_1984_a6_powSum T
          let t := putnam_1984_a6_expSum T
          let c := (S.erase 0).card
          have hcpos : 0 < c := by
            dsimp [c]
            exact Finset.card_pos.mpr hC
          have hTnonempty : T.Nonempty := by
            dsimp [T, putnam_1984_a6_predSet]
            exact hC.image (fun x => x - 1)
          have hqpos : 0 < q := by
            dsimp [q, putnam_1984_a6_powSum]
            exact Finset.sum_pos (fun y _hy => pow_pos (by norm_num : 0 < 5) y) hTnonempty
          have hsumEraseExp : (∑ x ∈ S.erase 0, x) = putnam_1984_a6_expSum S := by
            unfold putnam_1984_a6_expSum
            exact Finset.sum_erase S (by simp : (fun x : ℕ => x) 0 = 0)
          have htexp : t + c = putnam_1984_a6_expSum S := by
            dsimp [t, c, T]
            rw [putnam_1984_a6_expSum_predSet_add_card S, hsumEraseExp]
          have hlt : putnam_1984_a6_expSum T < N := by
            omega
          have hTlast : putnam_1984_a6_HasLast q (putnam_1984_a6_g t) := by
            exact ih (putnam_1984_a6_expSum T) hlt T rfl
          have hqc : q % 4 = c % 4 := by
            dsimp [q, c, T]
            exact putnam_1984_a6_powSum_predSet_mod_card S
          have hupd :
              (putnam_1984_a6_g t * 2 ^ q) % 10 = putnam_1984_a6_g (t + c) :=
            putnam_1984_a6_g_update hqpos hcpos hqc
          have hnew : (putnam_1984_a6_g t * 2 ^ q) % 10 ≠ 0 := by
            rw [hupd]
            exact putnam_1984_a6_g_ne_zero (t + c)
          have hfiveRaw :
              putnam_1984_a6_HasLast (5 * q) ((putnam_1984_a6_g t * 2 ^ q) % 10) :=
            putnam_1984_a6_HasLast_five hTlast hnew
          have hfive : putnam_1984_a6_HasLast (5 * q) (putnam_1984_a6_g (t + c)) := by
            simpa [hupd] using hfiveRaw
          have hpowErase : 5 * q = ∑ x ∈ S.erase 0, 5 ^ x := by
            dsimp [q, T]
            exact putnam_1984_a6_powSum_predSet S
          have hposSum : 0 < t + c := by omega
          by_cases h0 : 0 ∈ S
          · have hpow : putnam_1984_a6_powSum S = 5 * q + 1 := by
              unfold putnam_1984_a6_powSum
              have hs := Finset.sum_erase_add S (fun x => 5 ^ x) h0
              rw [← hpowErase] at hs
              norm_num at hs
              exact hs.symm
            have hexp : putnam_1984_a6_expSum S = t + c := htexp.symm
            rw [hpow, hexp]
            exact putnam_1984_a6_HasLast_succ hfive
              (by
                simpa [Nat.add_assoc] using
                  putnam_1984_a6_g_mul_five_add_one (s := t + c) (q := q) hposSum)
          · have hpow : putnam_1984_a6_powSum S = 5 * q := by
              unfold putnam_1984_a6_powSum
              have herase : S.erase 0 = S := Finset.erase_eq_self.mpr h0
              rw [← herase]
              exact hpowErase.symm
            have hexp : putnam_1984_a6_expSum S = t + c := htexp.symm
            rw [hpow, hexp]
            exact hfive
        · have hCempty : S.erase 0 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
          by_cases h0 : 0 ∈ S
          · have hpow : putnam_1984_a6_powSum S = 1 := by
              unfold putnam_1984_a6_powSum
              have hs := Finset.sum_erase_add S (fun x => 5 ^ x) h0
              rw [hCempty] at hs
              norm_num at hs
              exact hs.symm
            have hexp : putnam_1984_a6_expSum S = 0 := by
              unfold putnam_1984_a6_expSum
              have hs := Finset.sum_erase_add S (fun x => x) h0
              rw [hCempty] at hs
              norm_num at hs
              exact hs.symm
            rw [hpow, hexp]
            exact putnam_1984_a6_HasLast_one
          · have hSempty : S = ∅ := by
              have herase : S.erase 0 = S := Finset.erase_eq_self.mpr h0
              rw [← herase]
              exact hCempty
            rw [hSempty]
            simp [putnam_1984_a6_powSum, putnam_1984_a6_expSum, putnam_1984_a6_g]
            exact putnam_1984_a6_HasLast_zero
  exact hmain (putnam_1984_a6_expSum S) S rfl

private lemma putnam_1984_a6_find_digits_of_mod_nonzero {m d : ℕ}
    (hm : 0 < m) (hd : m % 10 = d) (hd0 : d ≠ 0) :
    (Nat.digits 10 m).find? (fun d ↦ d ≠ 0) = some d := by
  rw [Nat.digits_eq_cons_digits_div (by norm_num : 1 < 10) (Nat.ne_of_gt hm)]
  rw [hd]
  exact List.find?_cons_of_pos (by simp [hd0])

private lemma putnam_1984_a6_find_digits_pow10_mul {e m d : ℕ}
    (hm : 0 < m) (hd : m % 10 = d) (hd0 : d ≠ 0) :
    (Nat.digits 10 (10 ^ e * m)).find? (fun d ↦ d ≠ 0) = some d := by
  rw [Nat.digits_base_pow_mul (by norm_num : 1 < 10) hm]
  rw [List.find?_append]
  have hzero : (List.replicate e 0).find? (fun d : ℕ ↦ d ≠ 0) = none := by
    rw [List.find?_eq_none]
    intro x hx
    simp at hx
    simp [hx]
  rw [hzero]
  exact putnam_1984_a6_find_digits_of_mod_nonzero hm hd hd0

private lemma putnam_1984_a6_HasLast.f_eq {f : ℕ → ℕ} {n d : ℕ}
    (hf : ∀ n, some (f n) = (Nat.digits 10 (n !)).find? (fun d ↦ d ≠ 0))
    (h : putnam_1984_a6_HasLast n d) :
    f n = d := by
  rcases h with ⟨e, m, hfact, hmod, hd0⟩
  have hmne : m ≠ 0 := by
    intro hm
    rw [hm] at hmod
    exact hd0 hmod.symm
  have hmpos : 0 < m := Nat.pos_of_ne_zero hmne
  have hfind : (Nat.digits 10 (n !)).find? (fun d ↦ d ≠ 0) = some d := by
    rw [hfact]
    exact putnam_1984_a6_find_digits_pow10_mul hmpos hmod hd0
  have hf_n := hf n
  rw [hfind] at hf_n
  exact Option.some.inj hf_n

private lemma putnam_1984_a6_g_periodic :
    Periodic (putnam_1984_a6_g ∘ (· + 1)) 4 := by
  intro n
  have hmod : ((n + 4) + 1) % 4 = (n + 1) % 4 := by omega
  simp [putnam_1984_a6_g, putnam_1984_a6_cycle, hmod]

private lemma putnam_1984_a6_g_isLeast :
    IsLeast {q | 0 < q ∧ Periodic (putnam_1984_a6_g ∘ (· + 1)) q} 4 := by
  constructor
  · exact ⟨by norm_num, putnam_1984_a6_g_periodic⟩
  · intro q hq
    by_contra hle
    have hlt : q < 4 := Nat.lt_of_not_ge hle
    rcases hq with ⟨_hqpos, hper⟩
    interval_cases q
    · have h := hper 0
      norm_num [putnam_1984_a6_g, putnam_1984_a6_cycle] at h
    · have h := hper 0
      norm_num [putnam_1984_a6_g, putnam_1984_a6_cycle] at h
    · have h := hper 0
      norm_num [putnam_1984_a6_g, putnam_1984_a6_cycle] at h

/--
Let $n$ be a positive integer, and let $f(n)$ denote the last nonzero digit in the decimal expansion of $n!$. For instance, $f(5)=2$.
\begin{enumerate}
\item[(a)] Show that if $a_1,a_2,\dots,a_k$ are \emph{distinct} nonnegative integers, then $f(5^{a_1}+5^{a_2}+\dots+5^{a_k})$ depends only on the sum $a_1+a_2+\dots+a_k$.
\item[(b)] Assuming part (a), we can define $g(s)=f(5^{a_1}+5^{a_2}+\dots+5^{a_k})$, where $s=a_1+a_2+\dots+a_k$. Find the least positive integer $p$ for which $g(s)=g(s + p)$, for all $s \geq 1$, or else show that no such $p$ exists.
\end{enumerate}
-/
theorem putnam_1984_a6
    (f : ℕ → ℕ)
    (hf : ∀ n, some (f n) = (Nat.digits 10 (n !)).find? (fun d ↦ d ≠ 0))
    (IsPeriodicFrom : ℕ → (ℕ → ℕ) → ℕ → Prop)
    (IsPeriodicFrom_def : ∀ x f p, IsPeriodicFrom x f p ↔ Periodic (f ∘ (· + x)) p)
    (P : ℕ → (ℕ → ℕ) → ℕ → Prop)
    (P_def : ∀ x g p, P x g p ↔ if p = 0 then (∀ q > 0, ¬ IsPeriodicFrom x g q) else
        IsLeast {q | 0 < q ∧ IsPeriodicFrom x g q} p) :
    ∃ g : ℕ → ℕ,
      (∀ᵉ (k > 0) (a : Fin k → ℕ) (ha : Injective a), f (∑ i, 5 ^ (a i)) = g (∑ i, a i)) ∧
      P 1 g putnam_1984_a6_solution :=
by
  classical
  refine ⟨putnam_1984_a6_g, ?_, ?_⟩
  · intro k _hk a ha
    let S : Finset ℕ := Finset.univ.image a
    have hinj : Set.InjOn a (Finset.univ : Finset (Fin k)) := by
      intro x _hx y _hy hxy
      exact ha hxy
    have hpow : putnam_1984_a6_powSum S = ∑ i : Fin k, 5 ^ (a i) := by
      dsimp [S, putnam_1984_a6_powSum]
      rw [Finset.sum_image hinj]
    have hexp : putnam_1984_a6_expSum S = ∑ i : Fin k, a i := by
      dsimp [S, putnam_1984_a6_expSum]
      rw [Finset.sum_image hinj]
    have hlast := putnam_1984_a6_HasLast_powSum S
    have hf_eq := putnam_1984_a6_HasLast.f_eq hf hlast
    simpa [hpow, hexp] using hf_eq
  · have hleast :
        IsLeast {q | 0 < q ∧ IsPeriodicFrom 1 putnam_1984_a6_g q} 4 := by
      constructor
      · exact ⟨by norm_num, (IsPeriodicFrom_def 1 putnam_1984_a6_g 4).2 putnam_1984_a6_g_periodic⟩
      · intro q hq
        exact putnam_1984_a6_g_isLeast.2
          ⟨hq.1, (IsPeriodicFrom_def 1 putnam_1984_a6_g q).1 hq.2⟩
    rw [P_def]
    simpa [putnam_1984_a6_solution] using hleast
