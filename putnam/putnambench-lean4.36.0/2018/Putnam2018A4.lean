import Mathlib

private def putnam_2018_a4_stepNat (m n k : ℕ) : ℕ :=
  (m * k) / n - (m * (k - 1)) / n

private lemma putnam_2018_a4_floor_nat_mul_div (m n k : ℕ) :
    Int.floor ((m : ℝ) * (k : ℝ) / (n : ℝ)) =
      ((m * k) / n : ℕ) := by
  rw [show (m : ℝ) * (k : ℝ) / (n : ℝ) = ((m * k : ℕ) : ℝ) / (n : ℝ) by
    norm_num]
  rw [Int.floor_div_natCast]
  rw [show Int.floor (((m * k : ℕ) : ℝ)) = ((m * k : ℕ) : ℤ) from
    Int.floor_natCast (R := ℝ) (m * k)]
  exact (Int.natCast_ediv (m * k) n).symm

private lemma putnam_2018_a4_floor_nat_mul_pred_div (m n k : ℕ) (hk : 1 ≤ k) :
    Int.floor ((m : ℝ) * ((k : ℤ) - 1 : ℝ) / (n : ℝ)) =
      ((m * (k - 1)) / n : ℕ) := by
  have hkreal : ((k : ℤ) - 1 : ℝ) = ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (Int.natCast_sub (show 1 ≤ k by omega)).symm
  rw [show (m : ℝ) * ((k : ℤ) - 1 : ℝ) / (n : ℝ) =
      ((m * (k - 1) : ℕ) : ℝ) / (n : ℝ) by
    rw [hkreal]
    norm_num]
  rw [Int.floor_div_natCast]
  rw [show Int.floor (((m * (k - 1) : ℕ) : ℝ)) =
      ((m * (k - 1) : ℕ) : ℤ) from
    Int.floor_natCast (R := ℝ) (m * (k - 1))]
  exact (Int.natCast_ediv (m * (k - 1)) n).symm

private lemma putnam_2018_a4_div_sub_one_eq_div_of_mod_ne_zero
    {A n : ℕ} (hn : 0 < n) (hmod : A % n ≠ 0) :
    (A - 1) / n = A / n := by
  have hmodpos : 0 < A % n := Nat.pos_of_ne_zero hmod
  have hmodlt : A % n < n := Nat.mod_lt A hn
  have hdecomp : A - 1 = (A % n - 1) + (A / n) * n := by
    have hdecompA : A = (A / n) * n + A % n := by
      rw [Nat.mul_comm]
      exact (Nat.div_add_mod A n).symm
    omega
  rw [hdecomp]
  rw [Nat.add_mul_div_right _ _ hn]
  have hsmall : (A % n - 1) / n = 0 := by
    apply Nat.div_eq_of_lt
    omega
  rw [hsmall, zero_add]

private lemma putnam_2018_a4_mul_sub_one_div (A n : ℕ) (hn : 0 < n) :
    (A * n - 1) / n = A - 1 := by
  cases A with
  | zero => simp
  | succ A =>
      have hdecomp : (A + 1) * n - 1 = (n - 1) + A * n := by
        rw [Nat.succ_mul]
        omega
      rw [hdecomp]
      rw [Nat.add_mul_div_right _ _ hn]
      have hsmall : (n - 1) / n = 0 := by
        apply Nat.div_eq_of_lt
        omega
      rw [hsmall, zero_add]
      rfl

private lemma putnam_2018_a4_int_pred_div_of_pos {A n : ℕ} (hA : 1 ≤ A) :
    (((A : ℤ) - 1) / (n : ℤ)) = (((A - 1) / n : ℕ) : ℤ) := by
  have hsub : (A : ℤ) - 1 = ((A - 1 : ℕ) : ℤ) := by
    exact (Int.natCast_sub hA).symm
  rw [hsub]
  exact Int.ofNat_ediv_ofNat

private lemma putnam_2018_a4_int_neg_one_div {n : ℕ} (hn : 0 < n) :
    ((-1 : ℤ) / (n : ℤ)) = -1 := by
  have hnz : (n : ℤ) ≠ 0 := by omega
  calc
    ((-1 : ℤ) / (n : ℤ)) =
        (((n : ℤ) - 1 + (-1) * (n : ℤ)) / (n : ℤ)) := by
          congr 1
          omega
    _ = ((n : ℤ) - 1) / (n : ℤ) + (-1) := by
          rw [Int.add_mul_ediv_right]
          exact hnz
    _ = -1 := by
          have hsmall : ((n : ℤ) - 1) / (n : ℤ) = 0 := by
            apply Int.ediv_eq_zero_of_lt_abs
            · omega
            · rw [abs_of_pos (by omega : (0 : ℤ) < n)]
              omega
          rw [hsmall]
          omega

private def putnam_2018_a4_intStep (m n : ℕ) (t : ℤ) : ℤ :=
  ((m : ℤ) * t) / (n : ℤ) - ((m : ℤ) * (t - 1)) / (n : ℤ)

private def putnam_2018_a4_shiftIdx (n x k : ℕ) : ℕ :=
  ((k + n - x - 1) % n) + 1

private lemma putnam_2018_a4_intStep_nat
    (m n k : ℕ) (hk : 1 ≤ k) :
    putnam_2018_a4_intStep m n (k : ℤ) =
      (putnam_2018_a4_stepNat m n k : ℤ) := by
  unfold putnam_2018_a4_intStep putnam_2018_a4_stepNat
  have hpred :
      ((m : ℤ) * ((k : ℤ) - 1)) / (n : ℤ) =
        ((m * (k - 1) / n : ℕ) : ℤ) := by
    have hsub : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by
      exact (Int.natCast_sub hk).symm
    rw [hsub]
    rw [← Int.natCast_mul]
    exact Int.ofNat_ediv_ofNat
  rw [show ((m : ℤ) * (k : ℤ)) / (n : ℤ) =
      ((m * k / n : ℕ) : ℤ) by
    rw [← Int.natCast_mul]
    exact Int.ofNat_ediv_ofNat]
  rw [hpred]
  exact (Int.natCast_sub
    (Nat.div_le_div_right (Nat.mul_le_mul_left m (Nat.sub_le k 1)))).symm

private lemma putnam_2018_a4_intStep_periodic
    (m n : ℕ) (hn : 0 < n) (t : ℤ) :
    putnam_2018_a4_intStep m n (t + n) =
      putnam_2018_a4_intStep m n t := by
  unfold putnam_2018_a4_intStep
  have hnz : (n : ℤ) ≠ 0 := by omega
  have h1 :
      ((m : ℤ) * (t + n)) / (n : ℤ) =
        ((m : ℤ) * t) / (n : ℤ) + (m : ℤ) := by
    calc
      ((m : ℤ) * (t + n)) / (n : ℤ) =
          (((m : ℤ) * t + (m : ℤ) * (n : ℤ)) / (n : ℤ)) := by
            ring_nf
      _ = ((m : ℤ) * t) / (n : ℤ) + (m : ℤ) := by
            rw [Int.add_mul_ediv_right]
            exact hnz
  have h2 :
      ((m : ℤ) * (t + n - 1)) / (n : ℤ) =
        ((m : ℤ) * (t - 1)) / (n : ℤ) + (m : ℤ) := by
    calc
      ((m : ℤ) * (t + n - 1)) / (n : ℤ) =
          (((m : ℤ) * (t - 1) + (m : ℤ) * (n : ℤ)) / (n : ℤ)) := by
            ring_nf
      _ = ((m : ℤ) * (t - 1)) / (n : ℤ) + (m : ℤ) := by
            rw [Int.add_mul_ediv_right]
            exact hnz
  rw [h1, h2]
  omega

private lemma putnam_2018_a4_shiftIdx_mem
    {n x k : ℕ} (hn : 0 < n) :
    putnam_2018_a4_shiftIdx n x k ∈ Set.Icc 1 n := by
  unfold putnam_2018_a4_shiftIdx
  constructor
  · omega
  · have hlt : (k + n - x - 1) % n < n := Nat.mod_lt _ hn
    omega

private lemma putnam_2018_a4_shiftIdx_list
    (n x : ℕ) (hxpos : 0 < x) (hxle : x ≤ n) :
    (List.Ico 1 (n + 1)).map (putnam_2018_a4_shiftIdx n x) =
      List.Ico (n + 1 - x) (n + 1) ++ List.Ico 1 (n + 1 - x) := by
  have hnpos : 0 < n := lt_of_lt_of_le hxpos hxle
  have hsplit :
      List.Ico 1 (n + 1) =
        List.Ico 1 (x + 1) ++ List.Ico (x + 1) (n + 1) := by
    exact (List.Ico.append_consecutive
      (by omega : 1 ≤ x + 1) (by omega : x + 1 ≤ n + 1)).symm
  rw [hsplit, List.map_append]
  have hleft :
      (List.Ico 1 (x + 1)).map (putnam_2018_a4_shiftIdx n x) =
        List.Ico (n + 1 - x) (n + 1) := by
    calc
      (List.Ico 1 (x + 1)).map (putnam_2018_a4_shiftIdx n x)
          = (List.Ico 1 (x + 1)).map (fun k => (n - x) + k) := by
              apply List.map_congr_left
              intro k hk
              rw [List.Ico.mem] at hk
              unfold putnam_2018_a4_shiftIdx
              have hval : k + n - x - 1 = (n - x) + k - 1 := by omega
              have hlt2 : (n - x) + k - 1 < n := by omega
              rw [hval, Nat.mod_eq_of_lt hlt2]
              omega
      _ = List.Ico (1 + (n - x)) (x + 1 + (n - x)) := by
              exact List.Ico.map_add 1 (x + 1) (n - x)
      _ = List.Ico (n + 1 - x) (n + 1) := by
              have hlow : 1 + (n - x) = n + 1 - x := by omega
              have hhigh : x + 1 + (n - x) = n + 1 := by omega
              rw [hlow, hhigh]
  have hright :
      (List.Ico (x + 1) (n + 1)).map (putnam_2018_a4_shiftIdx n x) =
        List.Ico 1 (n + 1 - x) := by
    calc
      (List.Ico (x + 1) (n + 1)).map (putnam_2018_a4_shiftIdx n x)
          = (List.Ico (x + 1) (n + 1)).map (fun k => k - x) := by
              apply List.map_congr_left
              intro k hk
              rw [List.Ico.mem] at hk
              unfold putnam_2018_a4_shiftIdx
              have hdecomp : k + n - x - 1 = (k - x - 1) + 1 * n := by
                omega
              have hsmall : k - x - 1 < n := by omega
              rw [hdecomp]
              rw [Nat.add_mul_mod_self_right]
              rw [Nat.mod_eq_of_lt hsmall]
              omega
      _ = List.Ico (x + 1 - x) (n + 1 - x) := by
              exact List.Ico.map_sub (x + 1) (n + 1) x (by omega)
      _ = List.Ico 1 (n + 1 - x) := by
              have hlow : x + 1 - x = 1 := by omega
              rw [hlow]
  rw [hleft, hright]

private lemma putnam_2018_a4_mod_ne_zero
    (m n k : ℕ) (hgcd : Nat.gcd m n = 1) (hkpos : 0 < k) (hklt : k < n) :
    (m * k) % n ≠ 0 := by
  intro hmod
  have hdiv : n ∣ m * k := Nat.dvd_of_mod_eq_zero hmod
  have hcop : n.Coprime m := by
    exact Nat.coprime_comm.mp hgcd
  have hnk : n ∣ k := hcop.dvd_of_dvd_mul_left hdiv
  rcases hnk with ⟨c, rfl⟩
  cases c with
  | zero => omega
  | succ c =>
      have : n ≤ n * (c + 1) := Nat.le_mul_of_pos_right n (Nat.succ_pos c)
      omega

private lemma putnam_2018_a4_shift_intStep
    (m n x c k : ℕ) (hn : 0 < n) (hk : 1 ≤ k)
    (hmx : m * x = c * n + 1) :
    putnam_2018_a4_intStep m n ((k : ℤ) - (x : ℤ)) =
      (((m * k : ℕ) : ℤ) - 1) / (n : ℤ) -
        ((((m * (k - 1) : ℕ) : ℤ) - 1) / (n : ℤ)) := by
  unfold putnam_2018_a4_intStep
  have hnz : (n : ℤ) ≠ 0 := by omega
  have hmxz : (m : ℤ) * (x : ℤ) = (c : ℤ) * (n : ℤ) + 1 := by
    exact_mod_cast hmx
  have h1num :
      (m : ℤ) * ((k : ℤ) - (x : ℤ)) =
        (((m * k : ℕ) : ℤ) - 1 + (-(c : ℤ)) * (n : ℤ)) := by
    calc
      (m : ℤ) * ((k : ℤ) - (x : ℤ)) =
          (m : ℤ) * (k : ℤ) - (m : ℤ) * (x : ℤ) := by
            ring_nf
      _ = (m : ℤ) * (k : ℤ) - ((c : ℤ) * (n : ℤ) + 1) := by
            rw [hmxz]
      _ = (((m * k : ℕ) : ℤ) - 1 + (-(c : ℤ)) * (n : ℤ)) := by
            norm_num
            ring_nf
  have h2num :
      (m : ℤ) * (((k : ℤ) - (x : ℤ)) - 1) =
        (((m * (k - 1) : ℕ) : ℤ) - 1 + (-(c : ℤ)) * (n : ℤ)) := by
    have hkz : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by
      exact (Int.natCast_sub hk).symm
    calc
      (m : ℤ) * (((k : ℤ) - (x : ℤ)) - 1) =
          (m : ℤ) * (((k : ℤ) - 1) - (x : ℤ)) := by
            ring_nf
      _ = (m : ℤ) * (((k - 1 : ℕ) : ℤ) - (x : ℤ)) := by
            rw [hkz]
      _ = (m : ℤ) * (((k - 1 : ℕ) : ℤ)) - (m : ℤ) * (x : ℤ) := by
            ring_nf
      _ = (m : ℤ) * (((k - 1 : ℕ) : ℤ)) - ((c : ℤ) * (n : ℤ) + 1) := by
            rw [hmxz]
      _ = (((m * (k - 1) : ℕ) : ℤ) - 1 + (-(c : ℤ)) * (n : ℤ)) := by
            norm_num
            ring_nf
  rw [h1num, h2num]
  rw [Int.add_mul_ediv_right, Int.add_mul_ediv_right]
  · ring
  · exact hnz
  · exact hnz

private lemma putnam_2018_a4_shift_step_one
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hgcd : Nat.gcd m n = 1) (hn1 : 1 < n) :
    (((m * 1 : ℕ) : ℤ) - 1) / (n : ℤ) -
      ((((m * (1 - 1) : ℕ) : ℤ) - 1) / (n : ℤ)) =
        putnam_2018_a4_intStep m n 1 + 1 := by
  have hmod : m % n ≠ 0 := by
    intro hzero
    have hdiv : n ∣ m := Nat.dvd_of_mod_eq_zero hzero
    have hg : n ∣ Nat.gcd m n := Nat.dvd_gcd hdiv (dvd_refl n)
    rw [hgcd] at hg
    have : n ≤ 1 := Nat.le_of_dvd (by omega) hg
    omega
  rw [show m * 1 = m by omega]
  rw [putnam_2018_a4_int_pred_div_of_pos (A := m) (by omega)]
  rw [putnam_2018_a4_div_sub_one_eq_div_of_mod_ne_zero hn hmod]
  rw [show 1 - 1 = 0 by omega]
  simp [putnam_2018_a4_intStep]
  rw [putnam_2018_a4_int_neg_one_div hn]
  omega

private lemma putnam_2018_a4_shift_step_middle
    (m n k : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hgcd : Nat.gcd m n = 1) (hk1 : 1 < k) (hkn : k < n) :
    (((m * k : ℕ) : ℤ) - 1) / (n : ℤ) -
      ((((m * (k - 1) : ℕ) : ℤ) - 1) / (n : ℤ)) =
        putnam_2018_a4_intStep m n k := by
  have hmodk : (m * k) % n ≠ 0 :=
    putnam_2018_a4_mod_ne_zero m n k hgcd (by omega) hkn
  have hmodpred : (m * (k - 1)) % n ≠ 0 :=
    putnam_2018_a4_mod_ne_zero m n (k - 1) hgcd (by omega) (by omega)
  rw [putnam_2018_a4_int_pred_div_of_pos (A := m * k)
    (Nat.succ_le_of_lt (Nat.mul_pos hm (by omega)))]
  rw [putnam_2018_a4_div_sub_one_eq_div_of_mod_ne_zero hn hmodk]
  rw [putnam_2018_a4_int_pred_div_of_pos (A := m * (k - 1))
    (Nat.succ_le_of_lt (Nat.mul_pos hm (by omega)))]
  rw [putnam_2018_a4_div_sub_one_eq_div_of_mod_ne_zero hn hmodpred]
  rw [putnam_2018_a4_intStep_nat m n k (by omega)]
  unfold putnam_2018_a4_stepNat
  exact (Int.natCast_sub
    (Nat.div_le_div_right (Nat.mul_le_mul_left m (Nat.sub_le k 1)))).symm

private lemma putnam_2018_a4_shift_step_last
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hgcd : Nat.gcd m n = 1) (hn1 : 1 < n) :
    (((m * n : ℕ) : ℤ) - 1) / (n : ℤ) -
      ((((m * (n - 1) : ℕ) : ℤ) - 1) / (n : ℤ)) + 1 =
        putnam_2018_a4_intStep m n n := by
  have hmod : (m * (n - 1)) % n ≠ 0 :=
    putnam_2018_a4_mod_ne_zero m n (n - 1) hgcd (by omega) (by omega)
  rw [putnam_2018_a4_int_pred_div_of_pos (A := m * n)
    (Nat.succ_le_of_lt (Nat.mul_pos hm hn))]
  rw [putnam_2018_a4_mul_sub_one_div m n hn]
  rw [putnam_2018_a4_int_pred_div_of_pos (A := m * (n - 1))
    (Nat.succ_le_of_lt (Nat.mul_pos hm (by omega)))]
  rw [putnam_2018_a4_div_sub_one_eq_div_of_mod_ne_zero hn hmod]
  unfold putnam_2018_a4_intStep
  rw [show ((m : ℤ) * (n : ℤ)) / (n : ℤ) = (m : ℤ) by
    rw [← Int.natCast_mul]
    exact_mod_cast (by rw [mul_comm, Nat.mul_div_right m hn])]
  rw [show ((m : ℤ) * ((n : ℤ) - 1)) / (n : ℤ) =
      ((m * (n - 1) / n : ℕ) : ℤ) by
    have hsub : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by
      exact (Int.natCast_sub (by omega : 1 ≤ n)).symm
    rw [hsub, ← Int.natCast_mul]
    exact Int.ofNat_ediv_ofNat]
  omega

private lemma putnam_2018_a4_shiftIdx_intStep
    (m n x k : ℕ) (hn : 0 < n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hxpos : 0 < x) (hxle : x ≤ n) :
    putnam_2018_a4_intStep m n (putnam_2018_a4_shiftIdx n x k : ℤ) =
      putnam_2018_a4_intStep m n ((k : ℤ) - (x : ℤ)) := by
  by_cases hkx : k ≤ x
  · have hidx : putnam_2018_a4_shiftIdx n x k = k + n - x := by
      unfold putnam_2018_a4_shiftIdx
      have hlt : k + n - x - 1 < n := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
    rw [hidx]
    have hcast : ((k + n - x : ℕ) : ℤ) =
        (k : ℤ) - (x : ℤ) + (n : ℤ) := by
      omega
    rw [hcast]
    exact putnam_2018_a4_intStep_periodic m n hn ((k : ℤ) - (x : ℤ))
  · have hidx : putnam_2018_a4_shiftIdx n x k = k - x := by
      unfold putnam_2018_a4_shiftIdx
      have hdecomp : k + n - x - 1 = (k - x - 1) + 1 * n := by omega
      have hsmall : k - x - 1 < n := by omega
      rw [hdecomp]
      rw [Nat.add_mul_mod_self_right]
      rw [Nat.mod_eq_of_lt hsmall]
      omega
    rw [hidx]
    have hcast : ((k - x : ℕ) : ℤ) = (k : ℤ) - (x : ℤ) := by omega
    rw [hcast]

-- Note: uses (ℕ → ℕ) instead of (Set.Icc 1 n → ℕ)
/--
Let $m$ and $n$ be positive integers with $\gcd(m,n)=1$, and let $a_k=\left\lfloor \frac{mk}{n} \right\rfloor - \left\lfloor \frac{m(k-1)}{n} \right\rfloor$ for $k=1,2,\dots,n$. Suppose that $g$ and $h$ are elements in a group $G$ and that $gh^{a_1}gh^{a_2} \cdots gh^{a_n}=e$, where $e$ is the identity element. Show that $gh=hg$. (As usual, $\lfloor x \rfloor$ denotes the greatest integer less than or equal to $x$.)
-/
theorem putnam_2018_a4
(m n : ℕ)
(a : ℕ → ℤ)
(G : Type*) [Group G]
(g h : G)
(mnpos : m > 0 ∧ n > 0)
(mngcd : Nat.gcd m n = 1)
(ha : ∀ k : Set.Icc 1 n, a k = Int.floor (m * k / (n : ℝ)) - Int.floor (m * ((k : ℤ) - 1) / (n : ℝ)))
(ghprod : ((List.Ico 1 (n + 1)).map (fun k : ℕ => g * h ^ (a k))).prod = 1)
: g * h = h * g :=
by
  classical
  by_cases hn_eq_one : n = 1
  · subst n
    have hprod1 : g * h ^ (a 1) = 1 := by
      simpa using ghprod
    have hg : g = (h ^ (a 1))⁻¹ := by
      calc
        g = (g * h ^ (a 1)) * (h ^ (a 1))⁻¹ := by group
        _ = (h ^ (a 1))⁻¹ := by rw [hprod1]; simp
    rw [hg]
    rw [← zpow_neg]
    calc
      h ^ (-(a 1)) * h = h ^ (-(a 1)) * h ^ (1 : ℤ) := by rw [zpow_one]
      _ = h ^ (1 : ℤ) * h ^ (-(a 1)) := zpow_mul_comm h (-(a 1)) 1
      _ = h * h ^ (-(a 1)) := by rw [zpow_one]
  have hmpos : 0 < m := mnpos.1
  have hnpos : 0 < n := mnpos.2
  have hn1 : 1 < n := by omega
  rcases Nat.exists_mul_mod_eq_one_of_coprime (k := n) (n := m)
      (show m.Coprime n from mngcd) hn1 with
    ⟨x, hxlt, hxmod⟩
  have hxpos : 0 < x := by
    by_contra hx
    have hx0 : x = 0 := by omega
    subst x
    simp at hxmod
  have hxle : x ≤ n := le_of_lt hxlt
  set c : ℕ := (m * x) / n
  have hmx : m * x = c * n + 1 := by
    have h := (Nat.div_add_mod (m * x) n).symm
    rw [hxmod] at h
    rw [Nat.mul_comm n (m * x / n)] at h
    exact h
  set f : ℕ → G := fun k => g * h ^ (a k)
  set pref : List ℕ := List.Ico 1 (n + 1 - x)
  set suff : List ℕ := List.Ico (n + 1 - x) (n + 1)
  have hsplit :
      List.Ico 1 (n + 1) = pref ++ suff := by
    dsimp [pref, suff]
    exact (List.Ico.append_consecutive (by omega : 1 ≤ n + 1 - x)
      (by omega : n + 1 - x ≤ n + 1)).symm
  have hAB : ((pref.map f).prod) * ((suff.map f).prod) = 1 := by
    simpa [f, pref, suff, hsplit, List.map_append, List.prod_append] using ghprod
  have hBA : ((suff.map f).prod) * ((pref.map f).prod) = 1 := by
    calc
      (suff.map f).prod * (pref.map f).prod =
          (suff.map f).prod * (((pref.map f).prod * (suff.map f).prod) *
            ((suff.map f).prod)⁻¹) := by group
      _ = 1 := by rw [hAB]; simp
  have hshift_one :
      ((List.Ico 1 (n + 1)).map
        (fun k : ℕ => g * h ^ (a (putnam_2018_a4_shiftIdx n x k)))).prod = 1 := by
    have hidx := putnam_2018_a4_shiftIdx_list n x hxpos hxle
    calc
      ((List.Ico 1 (n + 1)).map
          (fun k : ℕ => g * h ^ (a (putnam_2018_a4_shiftIdx n x k)))).prod
          = (((List.Ico 1 (n + 1)).map (putnam_2018_a4_shiftIdx n x)).map f).prod := by
              simp [f, List.map_map, Function.comp_def]
      _ = ((suff ++ pref).map f).prod := by
              rw [hidx]
      _ = ((suff.map f).prod) * ((pref.map f).prod) := by
              simp [List.map_append, List.prod_append]
      _ = 1 := hBA
  have ha_step : ∀ k : ℕ, k ∈ Set.Icc 1 n →
      a k = (putnam_2018_a4_stepNat m n k : ℤ) := by
    intro k hk
    have hraw := ha ⟨k, hk⟩
    rw [putnam_2018_a4_floor_nat_mul_div m n k,
      putnam_2018_a4_floor_nat_mul_pred_div m n k hk.1] at hraw
    rw [hraw]
    unfold putnam_2018_a4_stepNat
    exact (Int.natCast_sub
      (Nat.div_le_div_right (Nat.mul_le_mul_left m (Nat.sub_le k 1)))).symm
  have hshift_exp : ∀ k : ℕ, k ∈ List.Ico 1 (n + 1) →
      a (putnam_2018_a4_shiftIdx n x k) =
        if k = 1 then a 1 + 1 else if k = n then a n - 1 else a k := by
    intro k hk
    rw [List.Ico.mem] at hk
    have hkSet : k ∈ Set.Icc 1 n := by
      constructor <;> omega
    have hidxSet : putnam_2018_a4_shiftIdx n x k ∈ Set.Icc 1 n :=
      putnam_2018_a4_shiftIdx_mem (n := n) (x := x) (k := k) hnpos
    have hidx_to_shift :
        putnam_2018_a4_intStep m n (putnam_2018_a4_shiftIdx n x k : ℤ) =
          putnam_2018_a4_intStep m n ((k : ℤ) - (x : ℤ)) :=
      putnam_2018_a4_shiftIdx_intStep m n x k hnpos (by omega) (by omega) hxpos hxle
    have hdec :
        putnam_2018_a4_intStep m n ((k : ℤ) - (x : ℤ)) =
          (((m * k : ℕ) : ℤ) - 1) / (n : ℤ) -
            ((((m * (k - 1) : ℕ) : ℤ) - 1) / (n : ℤ)) :=
      putnam_2018_a4_shift_intStep m n x c k hnpos (by omega) hmx
    have hidxa :
        a (putnam_2018_a4_shiftIdx n x k) =
          putnam_2018_a4_intStep m n (putnam_2018_a4_shiftIdx n x k : ℤ) := by
      rw [ha_step (putnam_2018_a4_shiftIdx n x k) hidxSet,
        ← putnam_2018_a4_intStep_nat m n (putnam_2018_a4_shiftIdx n x k)
          hidxSet.1]
    have hka : a k = putnam_2018_a4_intStep m n k := by
      rw [ha_step k hkSet, ← putnam_2018_a4_intStep_nat m n k hkSet.1]
    by_cases hk_one : k = 1
    · subst k
      simp only [if_true]
      calc
        a (putnam_2018_a4_shiftIdx n x 1)
            = putnam_2018_a4_intStep m n (putnam_2018_a4_shiftIdx n x 1 : ℤ) := hidxa
        _ = putnam_2018_a4_intStep m n ((1 : ℤ) - (x : ℤ)) := hidx_to_shift
        _ = (((m * 1 : ℕ) : ℤ) - 1) / (n : ℤ) -
              ((((m * (1 - 1) : ℕ) : ℤ) - 1) / (n : ℤ)) := hdec
        _ = putnam_2018_a4_intStep m n 1 + 1 :=
              putnam_2018_a4_shift_step_one m n hmpos hnpos mngcd hn1
        _ = a 1 + 1 := by rw [hka]; norm_num
    · simp only [hk_one, if_false]
      by_cases hk_last : k = n
      · subst k
        simp only [if_true]
        calc
          a (putnam_2018_a4_shiftIdx n x n)
              = putnam_2018_a4_intStep m n (putnam_2018_a4_shiftIdx n x n : ℤ) := hidxa
          _ = putnam_2018_a4_intStep m n ((n : ℤ) - (x : ℤ)) := hidx_to_shift
          _ = (((m * n : ℕ) : ℤ) - 1) / (n : ℤ) -
                ((((m * (n - 1) : ℕ) : ℤ) - 1) / (n : ℤ)) := hdec
          _ = putnam_2018_a4_intStep m n n - 1 := by
                have hlast := putnam_2018_a4_shift_step_last m n hmpos hnpos mngcd hn1
                omega
          _ = a n - 1 := by rw [hka]
      · simp only [hk_last, if_false]
        calc
          a (putnam_2018_a4_shiftIdx n x k)
              = putnam_2018_a4_intStep m n (putnam_2018_a4_shiftIdx n x k : ℤ) := hidxa
          _ = putnam_2018_a4_intStep m n ((k : ℤ) - (x : ℤ)) := hidx_to_shift
          _ = (((m * k : ℕ) : ℤ) - 1) / (n : ℤ) -
                ((((m * (k - 1) : ℕ) : ℤ) - 1) / (n : ℤ)) := hdec
          _ = putnam_2018_a4_intStep m n k :=
                putnam_2018_a4_shift_step_middle m n k hmpos hnpos mngcd
                  (by omega) (by omega)
          _ = a k := by rw [hka]
  set middle : List ℕ := List.Ico 2 n
  have hfullsplit : List.Ico 1 (n + 1) = [1] ++ middle ++ [n] := by
    dsimp [middle]
    rw [List.Ico.eq_cons (by omega : 1 < n + 1)]
    have htail : List.Ico 2 (n + 1) = List.Ico 2 n ++ [n] := by
      exact List.Ico.succ_top (by omega : 2 ≤ n)
    rw [htail]
  have hmiddle_shift :
      (middle.map (fun k : ℕ => g * h ^ (a (putnam_2018_a4_shiftIdx n x k)))) =
        middle.map f := by
    apply List.map_congr_left
    intro k hk
    dsimp [f]
    have hkI : k ∈ List.Ico 1 (n + 1) := by
      rw [List.Ico.mem] at hk ⊢
      omega
    rw [hshift_exp k hkI]
    have hk_ne_one : k ≠ 1 := by
      rw [List.Ico.mem] at hk
      omega
    have hk_ne_n : k ≠ n := by
      rw [List.Ico.mem] at hk
      omega
    simp [hk_ne_one, hk_ne_n]
  have horig_split :
      (g * h ^ (a 1)) * (middle.map f).prod * (g * h ^ (a n)) = 1 := by
    have htmp : g * h ^ (a 1) * ((middle.map f).prod * (g * h ^ (a n))) = 1 := by
      simpa [f, middle, hfullsplit, List.map_append, List.prod_append] using ghprod
    calc
      (g * h ^ (a 1)) * (middle.map f).prod * (g * h ^ (a n)) =
          g * h ^ (a 1) * ((middle.map f).prod * (g * h ^ (a n))) := by
            group
      _ = 1 := htmp
  have hshift_comm :
      ((List.Ico 1 (n + 1)).map
        (fun k : ℕ => g * h ^ (a (putnam_2018_a4_shiftIdx n x k)))).prod =
          g * h * g⁻¹ * h⁻¹ := by
    calc
      ((List.Ico 1 (n + 1)).map
        (fun k : ℕ => g * h ^ (a (putnam_2018_a4_shiftIdx n x k)))).prod
          =
        (g * h ^ (a 1 + 1)) * (middle.map f).prod * (g * h ^ (a n - 1)) := by
          rw [hfullsplit]
          simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append,
            List.prod_cons, List.prod_nil, mul_one]
          rw [hmiddle_shift]
          have h1 : a (putnam_2018_a4_shiftIdx n x 1) = a 1 + 1 := by
            simpa using hshift_exp 1 (by
              rw [List.Ico.mem]
              omega : 1 ∈ List.Ico 1 (n + 1))
          have hn : a (putnam_2018_a4_shiftIdx n x n) = a n - 1 := by
            have hnmem : n ∈ List.Ico 1 (n + 1) := by
              rw [List.Ico.mem]
              omega
            simpa [hn_eq_one] using hshift_exp n hnmem
          rw [h1, hn]
      _ = g * h * g⁻¹ * h⁻¹ := by
          have hbracket : h ^ (a 1) * (middle.map f).prod * (g * h ^ (a n)) = g⁻¹ := by
            calc
              h ^ (a 1) * (middle.map f).prod * (g * h ^ (a n)) =
                  g⁻¹ * ((g * h ^ (a 1)) * (middle.map f).prod * (g * h ^ (a n))) := by
                    group
              _ = g⁻¹ := by rw [horig_split]; simp
          rw [show h ^ (a 1 + 1) = h * h ^ (a 1) by
            rw [zpow_add_one]
            simpa [zpow_one] using (zpow_mul_comm h (a 1) 1)]
          rw [show h ^ (a n - 1) = h ^ (a n) * h⁻¹ by
            rw [zpow_sub, zpow_one]]
          calc
            (g * (h * h ^ (a 1))) * (middle.map f).prod *
                (g * (h ^ (a n) * h⁻¹)) =
                g * h * (h ^ (a 1) * (middle.map f).prod *
                  (g * h ^ (a n))) * h⁻¹ := by
                  group
            _ = g * h * g⁻¹ * h⁻¹ := by rw [hbracket]
  have hcommutator : g * h * g⁻¹ * h⁻¹ = 1 := by
    rw [← hshift_comm]
    exact hshift_one
  calc
    g * h = (g * h * g⁻¹ * h⁻¹) * (h * g) := by group
    _ = h * g := by rw [hcommutator]; simp
