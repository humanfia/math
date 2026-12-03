import Mathlib

open Filter Topology

abbrev putnam_1997_a6_solution : ℤ → ℤ → ℝ :=
  fun n k => (Nat.choose (n.toNat - 1) (k.toNat - 1) : ℝ)

private noncomputable def putnam_1997_a6_seq (a c : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | k + 2 =>
      (c * putnam_1997_a6_seq a c (k + 1) -
        (a - k) * putnam_1997_a6_seq a c k) / (k + 1)

private noncomputable def putnam_1997_a6_norm (N : ℕ) (c : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => c / ((N : ℝ) - 1)
  | k + 2 =>
      (c * putnam_1997_a6_norm N c (k + 1) -
        ((k : ℝ) + 1) * putnam_1997_a6_norm N c k) /
        ((N : ℝ) - 1 - (k + 1))

private lemma putnam_1997_a6_choose_succ_cast (N m : ℕ) (hm : m + 1 ≤ N) :
    (Nat.choose (N - 1) (m + 1) : ℝ) * ((m : ℝ) + 1) =
      (Nat.choose (N - 1) m : ℝ) * ((N : ℝ) - (m + 1)) := by
  have hcast :
      ((Nat.choose (N - 1) (m + 1) * (m + 1) : ℕ) : ℝ) =
        ((Nat.choose (N - 1) m * (N - 1 - m) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq (N - 1) m
  have hsub : ((N - 1 - m : ℕ) : ℝ) = (N : ℝ) - (m + 1) := by
    have hNat : N - 1 - m = N - (m + 1) := by omega
    rw [hNat]
    norm_num [Nat.cast_sub hm]
  simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one, hsub] using hcast

private lemma putnam_1997_a6_choose_two_step_cast (N m : ℕ) (hm : m + 2 ≤ N) :
    (Nat.choose (N - 1) (m + 2) : ℝ) * ((m : ℝ) + 2) =
      (Nat.choose (N - 1) (m + 1) : ℝ) * ((N : ℝ) - (m + 2)) := by
  have h := putnam_1997_a6_choose_succ_cast N (m + 1) hm
  rw [show m + 1 + 1 = m + 2 by omega] at h
  have hm_real : (((m + 1 : ℕ) : ℝ) + 1) = (m : ℝ) + 2 := by
    norm_num [Nat.cast_add, Nat.cast_one]
    ring
  rw [hm_real] at h
  exact h

private lemma putnam_1997_a6_norm_den_pos (N m : ℕ) (hm : m + 2 < N) :
    0 < (N : ℝ) - 1 - (m + 1) := by
  have hm_real : ((m + 2 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast hm
  norm_num [Nat.cast_add, Nat.cast_one] at hm_real
  linarith

private lemma putnam_1997_a6_choose_step (N m : ℕ) (hm : m + 2 ≤ N) :
    (((N : ℝ) - 1) * (Nat.choose (N - 1) (m + 1) : ℝ) -
        ((N : ℝ) - (m + 1)) * (Nat.choose (N - 1) m : ℝ)) / ((m : ℝ) + 2) =
      (Nat.choose (N - 1) (m + 2) : ℝ) := by
  have hden : (m : ℝ) + 2 ≠ 0 := by positivity
  have h1 :
      (Nat.choose (N - 1) (m + 1) : ℝ) * ((m : ℝ) + 1) =
        (Nat.choose (N - 1) m : ℝ) * ((N : ℝ) - (m + 1)) := by
    exact putnam_1997_a6_choose_succ_cast N m (by omega)
  have h2 :
      (Nat.choose (N - 1) (m + 2) : ℝ) * ((m : ℝ) + 2) =
        (Nat.choose (N - 1) (m + 1) : ℝ) * ((N : ℝ) - (m + 2)) := by
    exact putnam_1997_a6_choose_two_step_cast N m hm
  field_simp [hden]
  nlinarith

private lemma putnam_1997_a6_seq_at_root (N : ℕ) :
    ∀ m ≤ N,
      putnam_1997_a6_seq (N : ℝ) ((N : ℝ) - 1) (m + 1) =
        (Nat.choose (N - 1) m : ℝ) := by
  intro m
  induction m using Nat.twoStepInduction with
  | zero =>
      intro _hm
      simp [putnam_1997_a6_seq]
  | one =>
      intro hm
      cases N with
      | zero => omega
      | succ M =>
          simp [putnam_1997_a6_seq, Nat.choose_one_right]
  | more m ih0 ih1 =>
      intro hm
      have hm0 : m ≤ N := by omega
      have hm1 : m + 1 ≤ N := by omega
      have hrec :
          putnam_1997_a6_seq (N : ℝ) ((N : ℝ) - 1) (m + 2 + 1) =
            (((N : ℝ) - 1) *
                putnam_1997_a6_seq (N : ℝ) ((N : ℝ) - 1) (m + 1 + 1) -
              ((N : ℝ) - (m + 1)) *
                putnam_1997_a6_seq (N : ℝ) ((N : ℝ) - 1) (m + 1)) /
              ((m : ℝ) + 2) := by
        simp [putnam_1997_a6_seq, Nat.cast_add, Nat.cast_one]
        ring_nf
      rw [hrec, ih1 hm1, ih0 hm0]
      exact putnam_1997_a6_choose_step N m hm

private lemma putnam_1997_a6_norm_mono (N : ℕ) (hN : 2 ≤ N) {c : ℝ}
    (hc : (N : ℝ) - 1 < c) :
    ∀ m, m + 1 ≤ N - 1 →
      0 < putnam_1997_a6_norm N c m ∧
        putnam_1997_a6_norm N c m < putnam_1997_a6_norm N c (m + 1) := by
  intro m
  induction m with
  | zero =>
      intro _hm
      have hden : 0 < (N : ℝ) - 1 := by
        have hNreal : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
        linarith
      constructor
      · simp [putnam_1997_a6_norm]
      · simp [putnam_1997_a6_norm]
        rw [lt_div_iff₀ hden]
        linarith
  | succ m ih =>
      intro hm
      have hm_prev : m + 1 ≤ N - 1 := by omega
      rcases ih hm_prev with ⟨hpos, hinc⟩
      have hpos_next : 0 < putnam_1997_a6_norm N c (m + 1) := lt_trans hpos hinc
      constructor
      · exact hpos_next
      · have hden : 0 < (N : ℝ) - 1 - (m + 1) := by
          exact putnam_1997_a6_norm_den_pos N m (by omega)
        simp [putnam_1997_a6_norm]
        rw [lt_div_iff₀ hden]
        nlinarith

private lemma putnam_1997_a6_seq_eq_choose_mul_norm (N : ℕ) (hN : 2 ≤ N)
    (c : ℝ) :
    ∀ m ≤ N - 1,
      putnam_1997_a6_seq (N : ℝ) c (m + 1) =
        (Nat.choose (N - 1) m : ℝ) * putnam_1997_a6_norm N c m := by
  intro m
  induction m using Nat.twoStepInduction with
  | zero =>
      intro _hm
      simp [putnam_1997_a6_seq, putnam_1997_a6_norm]
  | one =>
      intro _hm
      have hden : (N : ℝ) - 1 ≠ 0 := by
        have hNreal : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
        linarith
      simp [putnam_1997_a6_seq, putnam_1997_a6_norm, Nat.choose_one_right]
      field_simp [hden]
      norm_num [Nat.cast_sub (by omega : 1 ≤ N)]
  | more m ih0 ih1 =>
      intro hm
      have hm0 : m ≤ N - 1 := by omega
      have hm1 : m + 1 ≤ N - 1 := by omega
      have hdenm : (m : ℝ) + 2 ≠ 0 := by positivity
      have hdenN : (N : ℝ) - 1 - (m + 1) ≠ 0 := by
        exact ne_of_gt (putnam_1997_a6_norm_den_pos N m (by omega))
      have hC1 :
          (Nat.choose (N - 1) (m + 1) : ℝ) * ((m : ℝ) + 1) =
            (Nat.choose (N - 1) m : ℝ) * ((N : ℝ) - (m + 1)) := by
        exact putnam_1997_a6_choose_succ_cast N m (by omega)
      have hC2 :
          (Nat.choose (N - 1) (m + 2) : ℝ) * ((m : ℝ) + 2) =
            (Nat.choose (N - 1) (m + 1) : ℝ) *
              ((N : ℝ) - 1 - (m + 1)) := by
        have h := putnam_1997_a6_choose_two_step_cast N m (by omega)
        have hN_real :
            (N : ℝ) - ((m : ℝ) + 2) =
              (N : ℝ) - 1 - (m + 1) := by
          ring
        rw [hN_real] at h
        exact h
      have hseqtop :
          putnam_1997_a6_seq (N : ℝ) c (m + 2 + 1) =
            (c * putnam_1997_a6_seq (N : ℝ) c (m + 1 + 1) -
              ((N : ℝ) - (m + 1)) *
                putnam_1997_a6_seq (N : ℝ) c (m + 1)) / ((m : ℝ) + 2) := by
        rw [show m + 2 + 1 = (m + 1) + 2 by omega]
        simp [putnam_1997_a6_seq, Nat.cast_add, Nat.cast_one]
        ring_nf
      have hnormtop :
          putnam_1997_a6_norm N c (m + 2) =
            (c * putnam_1997_a6_norm N c (m + 1) -
              ((m : ℝ) + 1) * putnam_1997_a6_norm N c m) /
              ((N : ℝ) - 1 - (m + 1)) := by
        simp [putnam_1997_a6_norm]
      rw [hseqtop, hnormtop, ih1 hm1, ih0 hm0]
      let C0 : ℝ := Nat.choose (N - 1) m
      let C1 : ℝ := Nat.choose (N - 1) (m + 1)
      let C2 : ℝ := Nat.choose (N - 1) (m + 2)
      let r0 : ℝ := putnam_1997_a6_norm N c m
      let r1 : ℝ := putnam_1997_a6_norm N c (m + 1)
      let denm : ℝ := (m : ℝ) + 2
      let denN : ℝ := (N : ℝ) - 1 - (m + 1)
      have hdenm' : denm ≠ 0 := by simpa [denm] using hdenm
      have hdenN' : denN ≠ 0 := by simpa [denN] using hdenN
      have hnum :
          c * (C1 * r1) - ((N : ℝ) - (m + 1)) * (C0 * r0) =
            C1 * (c * r1 - ((m : ℝ) + 1) * r0) := by
        calc
          c * (C1 * r1) - ((N : ℝ) - (m + 1)) * (C0 * r0)
              = c * C1 * r1 - (C0 * ((N : ℝ) - (m + 1))) * r0 := by ring
          _ = c * C1 * r1 - (C1 * ((m : ℝ) + 1)) * r0 := by rw [← hC1]
          _ = C1 * (c * r1 - ((m : ℝ) + 1) * r0) := by ring
      have hC2div : C2 = C1 * denN / denm := by
        rw [eq_div_iff]
        · exact hC2
        · exact hdenm'
      calc
        (c * (C1 * r1) - ((N : ℝ) - (m + 1)) * (C0 * r0)) / denm
            = C1 * (c * r1 - ((m : ℝ) + 1) * r0) / denm := by rw [hnum]
        _ = (C1 * denN / denm) *
            ((c * r1 - ((m : ℝ) + 1) * r0) / denN) := by
          field_simp [hdenm', hdenN']
        _ = C2 * ((c * r1 - ((m : ℝ) + 1) * r0) / denN) := by rw [hC2div]

private lemma putnam_1997_a6_seq_above_pos (N : ℕ) (hN : 0 < N) {c : ℝ}
    (hc : (N : ℝ) - 1 < c) :
    0 < putnam_1997_a6_seq (N : ℝ) c (N + 1) := by
  by_cases hN2 : 2 ≤ N
  · rcases putnam_1997_a6_norm_mono N hN2 hc (N - 2) (by omega) with
      ⟨hpos_prev, hinc⟩
    have hNm2_add : N - 2 + 1 = N - 1 := by omega
    have hinc_last :
        putnam_1997_a6_norm N c (N - 2) <
          putnam_1997_a6_norm N c (N - 1) := by
      simpa [hNm2_add] using hinc
    have hpos_last : 0 < putnam_1997_a6_norm N c (N - 1) :=
      lt_trans hpos_prev hinc_last
    have hseqN :
        putnam_1997_a6_seq (N : ℝ) c N = putnam_1997_a6_norm N c (N - 1) := by
      have h := putnam_1997_a6_seq_eq_choose_mul_norm N hN2 c (N - 1) (by omega)
      simpa [Nat.choose_self, Nat.sub_add_cancel (by omega : 1 ≤ N)] using h
    have hchoose_prev : Nat.choose (N - 1) (N - 2) = N - 1 := by
      have hsym : Nat.choose (N - 1) (N - 2) = Nat.choose (N - 1) 1 := by
        exact Nat.choose_symm_of_eq_add (by omega : N - 1 = (N - 2) + 1)
      rw [hsym, Nat.choose_one_right]
    have hseqPrev :
        putnam_1997_a6_seq (N : ℝ) c (N - 1) =
          ((N : ℝ) - 1) * putnam_1997_a6_norm N c (N - 2) := by
      have h := putnam_1997_a6_seq_eq_choose_mul_norm N hN2 c (N - 2) (by omega)
      simpa [hNm2_add, hchoose_prev, Nat.sub_add_cancel (by omega : 1 ≤ N),
        Nat.cast_sub (by omega : 1 ≤ N)] using h
    have hrec :
        putnam_1997_a6_seq (N : ℝ) c (N + 1) =
          (c * putnam_1997_a6_seq (N : ℝ) c N -
            putnam_1997_a6_seq (N : ℝ) c (N - 1)) / (N : ℝ) := by
      rw [show N + 1 = (N - 1) + 2 by omega]
      simp [putnam_1997_a6_seq, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      rw [show N - 1 + 1 = N by omega]
    rw [hrec, hseqN, hseqPrev]
    have hNden : 0 < (N : ℝ) := by exact_mod_cast hN
    have hNm1pos : 0 < (N : ℝ) - 1 := by
      have hNreal : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
      linarith
    have hmul1 :
        ((N : ℝ) - 1) * putnam_1997_a6_norm N c (N - 2) <
          ((N : ℝ) - 1) * putnam_1997_a6_norm N c (N - 1) :=
      mul_lt_mul_of_pos_left hinc_last hNm1pos
    have hmul2 :
        ((N : ℝ) - 1) * putnam_1997_a6_norm N c (N - 1) <
          c * putnam_1997_a6_norm N c (N - 1) :=
      mul_lt_mul_of_pos_right hc hpos_last
    have hnum :
        0 < c * putnam_1997_a6_norm N c (N - 1) -
          ((N : ℝ) - 1) * putnam_1997_a6_norm N c (N - 2) := by
      linarith [lt_trans hmul1 hmul2]
    exact div_pos hnum hNden
  · have hN_eq : N = 1 := by omega
    subst N
    simpa [putnam_1997_a6_seq] using hc

private lemma putnam_1997_a6_x_eq_seq
    (n : ℤ)
    (x : ℝ → (ℤ → ℝ))
    (hx0 : ∀ c, x c 0 = 0)
    (hx1 : ∀ c, x c 1 = 1)
    (hxk : ∀ c, ∀ k ≥ 0,
      x c (k + 2) = (c*(x c (k + 1)) - (n - k)*(x c k))/(k + 1))
    (c : ℝ) :
    ∀ m : ℕ, x c (m : ℤ) = putnam_1997_a6_seq (n : ℝ) c m := by
  intro m
  induction m using Nat.twoStepInduction with
  | zero =>
      simpa [putnam_1997_a6_seq] using hx0 c
  | one =>
      simpa [putnam_1997_a6_seq] using hx1 c
  | more m ih0 ih1 =>
      have hrec := hxk c (m : ℤ) (by exact_mod_cast Nat.zero_le m)
      calc
        x c ((m + 2 : ℕ) : ℤ) =
            (c * x c ((m + 1 : ℕ) : ℤ) -
              (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * x c (m : ℤ)) /
              (((m : ℤ) + 1 : ℤ) : ℝ) := by
          simpa [Nat.cast_add, Nat.cast_one] using hrec
        _ = putnam_1997_a6_seq (n : ℝ) c (m + 2) := by
          rw [ih1, ih0]
          simp [putnam_1997_a6_seq]
/--
For a positive integer $n$ and any real number $c$, define $x_k$ recursively by $x_0=0$, $x_1=1$, and for $k\geq 0$, \[x_{k+2}=\frac{cx_{k+1}-(n-k)x_k}{k+1}.\] Fix $n$ and then take $c$ to be the largest value for which $x_{n+1}=0$. Find $x_k$ in terms of $n$ and $k$, $1\leq k\leq n$.
-/
theorem putnam_1997_a6
  (n : ℤ)
  (hn : n > 0)
  (x : ℝ → (ℤ → ℝ))
  (hx0 : ∀ c, x c 0 = 0)
  (hx1 : ∀ c, x c 1 = 1)
  (hxk : ∀ c, ∀ k ≥ 0, x c (k + 2) = (c*(x c (k + 1)) - (n - k)*(x c k))/(k + 1))
  (S : Set ℝ)
  (hS : S = {c : ℝ | x c (n + 1) = 0}) :
  ∀ k : Set.Icc 1 n, x (sSup S) k = putnam_1997_a6_solution n k :=
by
  classical
  let N : ℕ := n.toNat
  have hn_nonneg : 0 ≤ n := le_of_lt hn
  have hn_cast : (N : ℤ) = n := by
    simpa [N] using Int.toNat_of_nonneg hn_nonneg
  have hn_real : (n : ℝ) = (N : ℝ) := by
    exact_mod_cast hn_cast.symm
  have hN_pos : 0 < N := by
    have hN_int : (0 : ℤ) < (N : ℤ) := by
      simpa [hn_cast] using hn
    exact_mod_cast hN_int
  have hxseqN : ∀ c (m : ℕ), x c (m : ℤ) = putnam_1997_a6_seq (N : ℝ) c m := by
    intro c m
    have h := putnam_1997_a6_x_eq_seq n x hx0 hx1 hxk c m
    simpa [hn_real] using h
  have hindexN1 : ((N + 1 : ℕ) : ℤ) = n + 1 := by
    rw [← hn_cast]
    norm_num
  have hroot_seq :
      putnam_1997_a6_seq (N : ℝ) ((N : ℝ) - 1) (N + 1) = 0 := by
    have h := putnam_1997_a6_seq_at_root N N le_rfl
    have hchoose : Nat.choose (N - 1) N = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    simpa [hchoose] using h
  have hmem : ((N : ℝ) - 1) ∈ S := by
    rw [hS]
    have hxv := hxseqN ((N : ℝ) - 1) (N + 1)
    rw [← hindexN1]
    change x ((N : ℝ) - 1) ((N + 1 : ℕ) : ℤ) = 0
    rw [hxv]
    exact hroot_seq
  have hupper : ∀ c ∈ S, c ≤ (N : ℝ) - 1 := by
    intro c hcS
    by_contra hc_le
    have hcgt : (N : ℝ) - 1 < c := lt_of_not_ge hc_le
    have hpos := putnam_1997_a6_seq_above_pos N hN_pos hcgt
    rw [hS] at hcS
    rw [← hindexN1] at hcS
    change x c ((N + 1 : ℕ) : ℤ) = 0 at hcS
    have hxv := hxseqN c (N + 1)
    rw [hxv] at hcS
    exact (ne_of_gt hpos) hcS
  have hbdd : BddAbove S := ⟨(N : ℝ) - 1, hupper⟩
  have hsnonempty : S.Nonempty := ⟨(N : ℝ) - 1, hmem⟩
  have hsSup_eq : sSup S = (N : ℝ) - 1 := by
    exact le_antisymm (csSup_le hsnonempty hupper) (le_csSup hbdd hmem)
  intro k
  let K : ℕ := (k : ℤ).toNat
  have hk_nonneg : 0 ≤ (k : ℤ) := by
    exact le_trans (by norm_num) k.2.1
  have hK_cast : (K : ℤ) = (k : ℤ) := by
    simpa [K] using Int.toNat_of_nonneg hk_nonneg
  have hK_one : 1 ≤ K := by
    have hK_one_int : (1 : ℤ) ≤ (K : ℤ) := by
      rw [hK_cast]
      exact k.2.1
    exact_mod_cast hK_one_int
  have hK_le : K ≤ N := by
    have hK_le_int : (K : ℤ) ≤ (N : ℤ) := by
      rw [hK_cast, hn_cast]
      exact k.2.2
    exact_mod_cast hK_le_int
  have hseqK :
      putnam_1997_a6_seq (N : ℝ) ((N : ℝ) - 1) K =
        (Nat.choose (N - 1) (K - 1) : ℝ) := by
    have h := putnam_1997_a6_seq_at_root N (K - 1) (by omega)
    simpa [Nat.sub_add_cancel hK_one] using h
  calc
    x (sSup S) (k : ℤ) =
        x ((N : ℝ) - 1) ((K : ℕ) : ℤ) := by
      rw [hsSup_eq, hK_cast]
    _ = putnam_1997_a6_seq (N : ℝ) ((N : ℝ) - 1) K := by
      exact hxseqN ((N : ℝ) - 1) K
    _ = (Nat.choose (N - 1) (K - 1) : ℝ) := hseqK
    _ = putnam_1997_a6_solution n k := by
      simp [putnam_1997_a6_solution, N, K]
