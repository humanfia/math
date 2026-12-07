import Mathlib

open Nat Set

private lemma putnam_2002_a5_even_rat {m n : ℕ} (hm : 0 < m) (hmn : m < n) :
    ((m : ℚ) / ((n - m : ℕ) : ℚ)) /
        ((m : ℚ) / ((n - m : ℕ) : ℚ) + 1) =
      (m : ℚ) / (n : ℚ) := by
  have hsubpos : 0 < n - m := Nat.sub_pos_of_lt hmn
  have hsubne : ((n - m : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hsubpos)
  have hnne : (n : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (lt_trans hm hmn))
  field_simp [hsubne, hnne]
  exact_mod_cast (Nat.add_sub_of_le hmn.le).symm

private lemma putnam_2002_a5_odd_rat {m n : ℕ} (hn : 0 < n) (hnm : n < m) :
    (((m - n : ℕ) : ℚ) / (n : ℚ) + 1) = (m : ℚ) / (n : ℚ) := by
  have hnne : (n : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hn)
  field_simp [hnne]
  rw [Nat.cast_sub (R := ℚ) hnm.le]
  ring

private lemma putnam_2002_a5_den_ne_of_div_pos {x y : ℚ} (hpos : 0 < x / y) :
    y ≠ 0 := by
  intro hy
  simp [hy] at hpos

private lemma putnam_2002_a5_nat_rep
    (a : ℕ → ℚ)
    (ha : a 0 = 1 ∧ ∀ n : ℕ,
      a (2 * n + 1) = a n ∧ a (2 * n + 2) = a n + a (n + 1)) :
    ∀ m n : ℕ, 0 < m → 0 < n →
      ∃ k : ℕ, k ∈ Ici 1 ∧ a (k - 1) / a k = (m : ℚ) / (n : ℚ) := by
  have hstrong : ∀ s : ℕ, ∀ m n : ℕ, m + n = s → 0 < m → 0 < n →
      ∃ k : ℕ, k ∈ Ici 1 ∧ a (k - 1) / a k = (m : ℚ) / (n : ℚ) := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro m n hsum hm hn
      rcases lt_trichotomy m n with hmn | hmn_eq | hnm
      · have hsubpos : 0 < n - m := Nat.sub_pos_of_lt hmn
        have hsmaller : m + (n - m) < s := by omega
        obtain ⟨k, hkIci, hk⟩ :=
          ih (m + (n - m)) hsmaller m (n - m) rfl hm hsubpos
        have hkpos : 0 < k := lt_of_lt_of_le zero_lt_one hkIci
        obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
        have hk' : a t / a (t + 1) = (m : ℚ) / ((n - m : ℕ) : ℚ) := by
          simpa using hk
        have hright_pos : 0 < (m : ℚ) / ((n - m : ℕ) : ℚ) := by
          exact div_pos (by exact_mod_cast hm) (by exact_mod_cast hsubpos)
        have hden_ne : a (t + 1) ≠ 0 := by
          exact putnam_2002_a5_den_ne_of_div_pos (by rw [hk']; exact hright_pos)
        refine ⟨2 * (t + 1), ?_, ?_⟩
        · change 1 ≤ 2 * (t + 1)
          omega
        · have hidx_num : 2 * (t + 1) - 1 = 2 * t + 1 := by omega
          have hidx_den : 2 * (t + 1) = 2 * t + 2 := by omega
          rw [hidx_num, hidx_den, (ha.2 t).1, (ha.2 t).2]
          calc
            a t / (a t + a (t + 1)) =
                (a t / a (t + 1)) / (a t / a (t + 1) + 1) := by
              field_simp [hden_ne]
            _ = ((m : ℚ) / ((n - m : ℕ) : ℚ)) /
                ((m : ℚ) / ((n - m : ℕ) : ℚ) + 1) := by rw [hk']
            _ = (m : ℚ) / (n : ℚ) := putnam_2002_a5_even_rat hm hmn
      · subst n
        have ha1 : a 1 = 1 := by
          have h := (ha.2 0).1
          simpa [ha.1] using h
        refine ⟨1, by simp [Ici], ?_⟩
        have hmne : (m : ℚ) ≠ 0 := by
          exact_mod_cast (Nat.ne_of_gt hm)
        simp [ha.1, ha1, hmne]
      · have hsubpos : 0 < m - n := Nat.sub_pos_of_lt hnm
        have hsmaller : (m - n) + n < s := by omega
        obtain ⟨k, hkIci, hk⟩ :=
          ih ((m - n) + n) hsmaller (m - n) n rfl hsubpos hn
        have hkpos : 0 < k := lt_of_lt_of_le zero_lt_one hkIci
        obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
        have hk' : a t / a (t + 1) = ((m - n : ℕ) : ℚ) / (n : ℚ) := by
          simpa using hk
        have hright_pos : 0 < ((m - n : ℕ) : ℚ) / (n : ℚ) := by
          exact div_pos (by exact_mod_cast hsubpos) (by exact_mod_cast hn)
        have hden_ne : a (t + 1) ≠ 0 := by
          exact putnam_2002_a5_den_ne_of_div_pos (by rw [hk']; exact hright_pos)
        refine ⟨2 * (t + 1) + 1, ?_, ?_⟩
        · change 1 ≤ 2 * (t + 1) + 1
          omega
        · have hidx_num : 2 * (t + 1) + 1 - 1 = 2 * t + 2 := by omega
          rw [hidx_num]
          have hden_rule : a (2 * (t + 1) + 1) = a (t + 1) := (ha.2 (t + 1)).1
          rw [hden_rule, (ha.2 t).2]
          calc
            (a t + a (t + 1)) / a (t + 1) = a t / a (t + 1) + 1 := by
              field_simp [hden_ne]
            _ = ((m - n : ℕ) : ℚ) / (n : ℚ) + 1 := by rw [hk']
            _ = (m : ℚ) / (n : ℚ) := putnam_2002_a5_odd_rat hn hnm
  intro m n hm hn
  exact hstrong (m + n) m n rfl hm hn

/--
Define a sequence by $a_0=1$, together with the rules
$a_{2n+1} = a_n$ and $a_{2n+2} = a_n + a_{n+1}$ for each
integer $n \geq 0$. Prove that every positive rational number
appears in the set
\[
\left\{ \frac{a_{n-1}}{a_n}: n \geq 1 \right\} =
\left\{ \frac{1}{1}, \frac{1}{2}, \frac{2}{1}, \frac{1}{3},
\frac{3}{2}, \dots \right\}.
\]
-/
theorem putnam_2002_a5
(a : ℕ → ℚ)
(ha : a 0 = 1 ∧ ∀ n : ℕ, a (2*n + 1) = a n ∧ a (2*n + 2) = a n + a (n + 1))
: ∀ q : ℚ, q > 0 → q ∈ {a (n - 1) / a n | n ∈ Ici 1} :=
by
  intro q hq
  have hnumpos : 0 < q.num := Rat.num_pos.mpr hq
  have hmpos : 0 < q.num.natAbs := Int.natAbs_pos.mpr (ne_of_gt hnumpos)
  have hdenpos : 0 < q.den := q.den_pos
  obtain ⟨k, hkIci, hk⟩ :=
    putnam_2002_a5_nat_rep a ha q.num.natAbs q.den hmpos hdenpos
  refine ⟨k, hkIci, ?_⟩
  rw [hk]
  have hnum_cast : ((q.num.natAbs : ℕ) : ℚ) = (q.num : ℚ) := by
    have hnum_int : (q.num.natAbs : ℤ) = q.num :=
      Int.natAbs_of_nonneg (le_of_lt hnumpos)
    change (((q.num.natAbs : ℕ) : ℤ) : ℚ) = (q.num : ℚ)
    rw [hnum_int]
  rw [hnum_cast]
  exact Rat.num_div_den q
