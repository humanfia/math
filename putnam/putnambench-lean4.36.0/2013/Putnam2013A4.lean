import Mathlib

open Function Set

private lemma putnam_2013_a4_fin2_zero_one (x : Fin 2) :
    ((if x = 0 then (1 : ℤ) else 0) + (if x = 1 then (1 : ℤ) else 0)) = 1 := by
  fin_cases x <;> norm_num

private lemma putnam_2013_a4_length_card {n : ℕ} (m : Fin (n + 1)) :
    (({x : Fin n | x.1 < m.1} : Finset (Fin n)).card = m.1) := by
  have hm : m.1 ≤ n := Nat.lt_succ_iff.mp m.2
  let p : Fin n → Prop := fun x => x.1 < m.1
  have hsub : (Finset.univ.subtype p).card = m.1 := by
    simpa [p] using Fintype.card_fin_lt_of_le (m := m.1) (n := n) hm
  have hfilter : (Finset.univ.filter p).card = m.1 := by
    rw [← Finset.card_subtype p Finset.univ]
    exact hsub
  simpa [p] using hfilter

private lemma putnam_2013_a4_sum_rotate
    {n : ℕ} [NeZero n] (circle : Fin n → Fin 2) (l : Fin n) (a : Fin 2) :
    (∑ s : Fin n, (if circle (s + l) = a then (1 : ℤ) else 0)) =
      ∑ s : Fin n, (if circle s = a then (1 : ℤ) else 0) := by
  exact
    (Equiv.sum_comp (Equiv.addRight l) (fun s : Fin n =>
      (if circle s = a then (1 : ℤ) else 0)))

/--
A finite collection of digits $0$ and $1$ is written around a circle. An \emph{arc} of length $L \geq 0$ consists of $L$ consecutive digits around the circle. For each arc $w$, let $Z(w)$ and $N(w)$ denote the number of $0$'s in $w$ and the number of $1$'s in $w$, respectively. Assume that $|Z(w)-Z(w')| \leq 1$ for any two arcs $w,w'$ of the same length. Suppose that some arcs $w_1,\dots,w_k$ have the property that $Z=\frac{1}{k}\sum_{j=1}^k Z(w_j)$ and $N=\frac{1}{k}\sum_{j=1}^k N(w_j)$ are both integers. Prove that there exists an arc $w$ with $Z(w)=Z$ and $N(w)=N$.
-/
theorem putnam_2013_a4
(n k : ℕ)
(circle : Fin n → Fin 2)
(Z N : Fin n × Fin (n + 1) → ℤ)
(ws : Fin k → Fin n × Fin (n + 1))
(Zsum Nsum : ℤ)
(npos : n ≥ 1) (kpos : k ≥ 1)
(hZ : ∀ w, Z w = ∑ l ∈ {x : Fin n | x.1 < w.2.1}, if (circle (w.1 + l) = 0) then 1 else 0)
(hN : ∀ w, N w = ∑ l ∈ {x : Fin n | x.1 < w.2.1}, if (circle (w.1 + l) = 1) then 1 else 0)
(Zle1 : ∀ w w', w.2 = w'.2 → |(Z w : ℤ) - Z w'| ≤ 1)
(hZsum : Zsum = ((1 : ℝ) / k) * ∑ j : Fin k, Z (ws j))
(hNsum : Nsum = ((1 : ℝ) / k) * ∑ j : Fin k, N (ws j)) :
∃ w, Z w = Zsum ∧ N w = Nsum :=
by
  classical
  haveI : NeZero n := ⟨by omega⟩
  haveI : NeZero k := ⟨by omega⟩
  let zbit : Fin n → ℤ := fun i => if circle i = 0 then 1 else 0
  let totalZ : ℤ := ∑ i : Fin n, zbit i
  have hZN_len : ∀ w : Fin n × Fin (n + 1), Z w + N w = (w.2.1 : ℤ) := by
    intro w
    rw [hZ w, hN w, ← Finset.sum_add_distrib]
    calc
      (∑ l ∈ {x : Fin n | x.1 < w.2.1},
          ((if circle (w.1 + l) = 0 then (1 : ℤ) else 0) +
            if circle (w.1 + l) = 1 then (1 : ℤ) else 0)) =
          ∑ _l ∈ {x : Fin n | x.1 < w.2.1}, (1 : ℤ) := by
            refine Finset.sum_congr rfl ?_
            intro l _hl
            exact putnam_2013_a4_fin2_zero_one (circle (w.1 + l))
      _ = (w.2.1 : ℤ) := by
            simp [Finset.sum_const, putnam_2013_a4_length_card]
  have hZ_total (m : Fin (n + 1)) :
      (∑ s : Fin n, (Z (s, m) : ℤ)) = (m.1 : ℤ) * totalZ := by
    calc
      (∑ s : Fin n, (Z (s, m) : ℤ)) =
          ∑ s : Fin n, ∑ l ∈ {x : Fin n | x.1 < m.1}, zbit (s + l) := by
            refine Finset.sum_congr rfl ?_
            intro s _hs
            simp [zbit, hZ (s, m)]
      _ = ∑ l ∈ {x : Fin n | x.1 < m.1}, ∑ s : Fin n, zbit (s + l) := by
            rw [Finset.sum_comm]
      _ = ∑ _l ∈ {x : Fin n | x.1 < m.1}, totalZ := by
            refine Finset.sum_congr rfl ?_
            intro l _hl
            simpa [zbit, totalZ] using putnam_2013_a4_sum_rotate circle l 0
      _ = (m.1 : ℤ) * totalZ := by
            simp [Finset.sum_const, putnam_2013_a4_length_card]
  have havg_close (m : Fin (n + 1)) (s0 : Fin n) :
      |((Z (s0, m) : ℤ) : ℝ) -
          ((1 : ℝ) / n) * ∑ s : Fin n, ((Z (s, m) : ℤ) : ℝ)| < 1 := by
    let x : Fin n → ℝ := fun s => ((Z (s, m) : ℤ) : ℝ)
    have hpair : ∀ s : Fin n, |x s0 - x s| ≤ (1 : ℝ) := by
      intro s
      have hz := Zle1 (s0, m) (s, m) rfl
      have hzreal : ((|(Z (s0, m) - Z (s, m))| : ℤ) : ℝ) ≤ (1 : ℝ) := by
        exact_mod_cast hz
      simpa [x] using hzreal
    have hupper_terms :
        ∀ s ∈ (Finset.univ.erase s0), x s ≤ x s0 + 1 := by
      intro s _hs
      have hs := hpair s
      rw [abs_sub_le_iff] at hs
      linarith
    have hlower_terms :
        ∀ s ∈ (Finset.univ.erase s0), x s0 - 1 ≤ x s := by
      intro s _hs
      have hs := hpair s
      rw [abs_sub_le_iff] at hs
      linarith
    have hsum_upper :
        ∑ s : Fin n, x s ≤ x s0 + (Finset.univ.erase s0).card * (x s0 + 1) := by
      rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (s := Finset.univ) (i := s0) (by simp)]
      rw [show (Finset.univ \ {s0} : Finset (Fin n)) = Finset.univ.erase s0 by
        ext s
        simp]
      have hsmul :
          (Finset.univ.erase s0).card • (x s0 + 1) =
            (Finset.univ.erase s0).card * (x s0 + 1) := by
        simp [nsmul_eq_mul]
        ring
      have herase :
          ∑ s ∈ Finset.univ.erase s0, x s ≤
            (Finset.univ.erase s0).card * (x s0 + 1) := by
        rw [← hsmul]
        exact (Finset.univ.erase s0).sum_le_card_nsmul x (x s0 + 1) hupper_terms
      nlinarith
    have hsum_lower :
        x s0 + (Finset.univ.erase s0).card * (x s0 - 1) ≤ ∑ s : Fin n, x s := by
      rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (s := Finset.univ) (i := s0) (by simp)]
      rw [show (Finset.univ \ {s0} : Finset (Fin n)) = Finset.univ.erase s0 by
        ext s
        simp]
      have hsmul :
          (Finset.univ.erase s0).card • (x s0 - 1) =
            (Finset.univ.erase s0).card * (x s0 - 1) := by
        simp [nsmul_eq_mul]
      have herase :
          (Finset.univ.erase s0).card * (x s0 - 1) ≤
            ∑ s ∈ Finset.univ.erase s0, x s := by
        rw [← hsmul]
        exact (Finset.univ.erase s0).card_nsmul_le_sum x (x s0 - 1) hlower_terms
      nlinarith
    have herase_card : ((Finset.univ.erase s0).card : ℝ) = (n : ℝ) - 1 := by
      have hnat : (Finset.univ.erase s0).card = n - 1 := by
        simp [Finset.card_erase_of_mem]
      exact_mod_cast hnat
    have hupper :
        ((1 : ℝ) / n) * ∑ s : Fin n, x s < x s0 + 1 := by
      have hnpos : (0 : ℝ) < n := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsum_upper (by positivity : (0 : ℝ) ≤ (1 / n))
      have hcalc :
          ((1 : ℝ) / n) * (x s0 + (Finset.univ.erase s0).card * (x s0 + 1))
            = x s0 + 1 - (1 / n) := by
        rw [herase_card]
        field_simp [hnpos.ne']
        ring
      have hinvpos : (0 : ℝ) < 1 / n := by positivity
      nlinarith
    have hlower :
        x s0 - 1 < ((1 : ℝ) / n) * ∑ s : Fin n, x s := by
      have hnpos : (0 : ℝ) < n := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsum_lower (by positivity : (0 : ℝ) ≤ (1 / n))
      have hcalc :
          ((1 : ℝ) / n) * (x s0 + (Finset.univ.erase s0).card * (x s0 - 1))
            = x s0 - 1 + (1 / n) := by
        rw [herase_card]
        field_simp [hnpos.ne']
        ring
      have hinvpos : (0 : ℝ) < 1 / n := by positivity
      nlinarith
    rw [abs_sub_lt_iff]
    constructor <;> linarith
  have hZ_len_close (w : Fin n × Fin (n + 1)) :
      |((Z w : ℤ) : ℝ) - ((w.2.1 : ℝ) * (totalZ : ℝ) / n)| < 1 := by
    rcases w with ⟨s0, m⟩
    have h := havg_close m s0
    have hsum_real :
        (∑ s : Fin n, ((Z (s, m) : ℤ) : ℝ)) =
          (((m.1 : ℤ) * totalZ : ℤ) : ℝ) := by
      exact_mod_cast hZ_total m
    rw [hsum_real] at h
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  have hZsum_real :
      (Zsum : ℝ) = ((1 : ℝ) / k) * ∑ j : Fin k, ((Z (ws j) : ℤ) : ℝ) := by
    simpa using hZsum
  have hNsum_real :
      (Nsum : ℝ) = ((1 : ℝ) / k) * ∑ j : Fin k, ((N (ws j) : ℤ) : ℝ) := by
    simpa using hNsum
  let Lint : ℤ := Zsum + Nsum
  have hlen_avg_real :
      (Lint : ℝ) =
        ((1 : ℝ) / k) * ∑ j : Fin k, (((ws j).2.1 : ℤ) : ℝ) := by
    have hsum_len :
        (∑ j : Fin k, ((ws j).2.1 : ℤ)) =
          ∑ j : Fin k, (Z (ws j) + N (ws j)) := by
      refine Finset.sum_congr rfl ?_
      intro j _hj
      exact (hZN_len (ws j)).symm
    have hsum_len_real :
        (∑ j : Fin k, (((ws j).2.1 : ℤ) : ℝ)) =
          ((∑ j : Fin k, (Z (ws j) : ℤ)) : ℝ) +
            ((∑ j : Fin k, (N (ws j) : ℤ)) : ℝ) := by
      calc
        (∑ j : Fin k, (((ws j).2.1 : ℤ) : ℝ)) =
            ((∑ j : Fin k, ((ws j).2.1 : ℤ)) : ℝ) := by simp
        _ = ((∑ j : Fin k, (Z (ws j) + N (ws j))) : ℝ) := by
            exact_mod_cast hsum_len
        _ = ((∑ j : Fin k, (Z (ws j) : ℤ)) : ℝ) +
              ((∑ j : Fin k, (N (ws j) : ℤ)) : ℝ) := by
            rw [Finset.sum_add_distrib]
    calc
      (Lint : ℝ) = (Zsum : ℝ) + (Nsum : ℝ) := by simp [Lint]
      _ = ((1 : ℝ) / k) * ∑ j : Fin k, ((Z (ws j) : ℤ) : ℝ) +
            ((1 : ℝ) / k) * ∑ j : Fin k, ((N (ws j) : ℤ) : ℝ) := by
              rw [hZsum_real, hNsum_real]
      _ = ((1 : ℝ) / k) *
            (∑ j : Fin k, ((Z (ws j) : ℤ) : ℝ) +
              ∑ j : Fin k, ((N (ws j) : ℤ) : ℝ)) := by
              ring_nf
      _ = ((1 : ℝ) / k) * ∑ j : Fin k, (((ws j).2.1 : ℤ) : ℝ) := by
              rw [hsum_len_real]
  have hLint_nonneg : 0 ≤ Lint := by
    have hterms_nonneg :
        ∀ j : Fin k, (0 : ℝ) ≤ (((ws j).2.1 : ℤ) : ℝ) := by
      intro j
      positivity
    have hsum_nonneg : (0 : ℝ) ≤ ∑ j : Fin k, (((ws j).2.1 : ℤ) : ℝ) :=
      Finset.sum_nonneg (fun j _ => hterms_nonneg j)
    have hreal : (0 : ℝ) ≤ (Lint : ℝ) := by
      rw [hlen_avg_real]
      positivity
    exact_mod_cast hreal
  have hLint_le_n : Lint ≤ n := by
    have hterms_le :
        ∀ j : Fin k, (((ws j).2.1 : ℤ) : ℝ) ≤ (n : ℝ) := by
      intro j
      exact_mod_cast Nat.lt_succ_iff.mp (ws j).2.2
    have hsum_le :
        ∑ j : Fin k, (((ws j).2.1 : ℤ) : ℝ) ≤ ∑ _j : Fin k, (n : ℝ) :=
      Finset.sum_le_sum (fun j _ => hterms_le j)
    have hkpos : (0 : ℝ) < k := by positivity
    have hreal : (Lint : ℝ) ≤ (n : ℝ) := by
      rw [hlen_avg_real]
      calc
        ((1 : ℝ) / k) * ∑ j : Fin k, (((ws j).2.1 : ℤ) : ℝ) ≤
            ((1 : ℝ) / k) * ∑ _j : Fin k, (n : ℝ) := by
              gcongr
        _ = (n : ℝ) := by
              simp [Finset.sum_const, nsmul_eq_mul]
              field_simp [hkpos.ne']
    exact_mod_cast hreal
  let L : Fin (n + 1) := ⟨Int.toNat Lint, by
    have hto : Int.toNat Lint ≤ n := by
      have hto_int : ((Int.toNat Lint : ℕ) : ℤ) ≤ (n : ℤ) := by
        rw [Int.toNat_of_nonneg hLint_nonneg]
        exact hLint_le_n
      exact_mod_cast hto_int
    omega⟩
  have hL_val_int : (L.1 : ℤ) = Lint := by
    simp [L, Int.toNat_of_nonneg hLint_nonneg]
  have hL_val_real : (L.1 : ℝ) = (Lint : ℝ) := by
    exact_mod_cast hL_val_int
  have hlen_avg_nat :
      (Lint : ℝ) =
        ((1 : ℝ) / k) * ∑ j : Fin k, ((ws j).2.1 : ℝ) := by
    simpa using hlen_avg_real
  have htarget_close :
      |(Zsum : ℝ) - ((L.1 : ℝ) * (totalZ : ℝ) / n)| < 1 := by
    let err : Fin k → ℝ := fun j =>
      ((Z (ws j) : ℤ) : ℝ) - (((ws j).2.1 : ℝ) * (totalZ : ℝ) / n)
    have herr : ∀ j : Fin k, |err j| < 1 := by
      intro j
      exact hZ_len_close (ws j)
    have herr_upper :
        ∑ j : Fin k, err j < ∑ _j : Fin k, (1 : ℝ) := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty ?_
      intro j _hj
      exact (abs_lt.mp (herr j)).2
    have herr_lower :
        ∑ _j : Fin k, (-1 : ℝ) < ∑ j : Fin k, err j := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty ?_
      intro j _hj
      exact (abs_lt.mp (herr j)).1
    have hsum_err :
        ∑ j : Fin k, err j =
          (∑ j : Fin k, ((Z (ws j) : ℤ) : ℝ)) -
            ((totalZ : ℝ) / n) * ∑ j : Fin k, ((ws j).2.1 : ℝ) := by
      rw [Finset.sum_sub_distrib]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _hj
      ring
    have htarget_eq :
        (Zsum : ℝ) - ((L.1 : ℝ) * (totalZ : ℝ) / n) =
          ((1 : ℝ) / k) * ∑ j : Fin k, err j := by
      rw [hsum_err, hZsum_real, hL_val_real]
      rw [hlen_avg_nat]
      ring_nf
    have hkpos : (0 : ℝ) < k := by positivity
    have hones : (∑ _j : Fin k, (1 : ℝ)) = (k : ℝ) := by simp
    have hnegones : (∑ _j : Fin k, (-1 : ℝ)) = -(k : ℝ) := by simp
    rw [htarget_eq, abs_lt]
    constructor
    · have hdiv : (-1 : ℝ) < ((1 : ℝ) / k) * ∑ j : Fin k, err j := by
        have hmul := mul_lt_mul_of_pos_left herr_lower (by positivity : (0 : ℝ) < 1 / k)
        have hleft : ((1 : ℝ) / k) * ∑ _j : Fin k, (-1 : ℝ) = -1 := by
          rw [hnegones]
          field_simp [hkpos.ne']
        nlinarith
      exact hdiv
    · have hdiv : ((1 : ℝ) / k) * ∑ j : Fin k, err j < (1 : ℝ) := by
        have hmul := mul_lt_mul_of_pos_left herr_upper (by positivity : (0 : ℝ) < 1 / k)
        have hright : ((1 : ℝ) / k) * ∑ _j : Fin k, (1 : ℝ) = 1 := by
          rw [hones]
          field_simp [hkpos.ne']
        nlinarith
      exact hdiv
  have hexactZ : ∃ s : Fin n, Z (s, L) = Zsum := by
    by_contra hno
    have hlt_or_gt : ∀ s : Fin n, Z (s, L) < Zsum ∨ Zsum < Z (s, L) := by
      intro s
      have hne : Z (s, L) ≠ Zsum := by
        intro h
        exact hno ⟨s, h⟩
      exact lt_or_gt_of_ne hne
    by_cases hlt_all : ∀ s : Fin n, Z (s, L) < Zsum
    · have hsum_le :
          ∑ s : Fin n, ((Z (s, L) : ℤ) : ℝ) ≤ ∑ _s : Fin n, ((Zsum - 1 : ℤ) : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro s _hs
        have hslt := hlt_all s
        have hsle : Z (s, L) ≤ Zsum - 1 := by omega
        exact_mod_cast hsle
      have havg_le :
          ((L.1 : ℝ) * (totalZ : ℝ) / n) ≤ (Zsum : ℝ) - 1 := by
        have htotal := hZ_total L
        have hnpos : (0 : ℝ) < n := by positivity
        have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / n)
        have hsum_real :
            (∑ s : Fin n, ((Z (s, L) : ℤ) : ℝ)) =
              (((L.1 : ℤ) * totalZ : ℤ) : ℝ) := by
          exact_mod_cast htotal
        rw [hsum_real] at hmul
        have hconst : ((1 : ℝ) / n) * ∑ _s : Fin n, ((Zsum - 1 : ℤ) : ℝ) =
            (Zsum : ℝ) - 1 := by
          simp
          field_simp [hnpos.ne']
        have hleft :
            ((1 : ℝ) / n) * (((L.1 : ℤ) * totalZ : ℤ) : ℝ) =
              (L.1 : ℝ) * (totalZ : ℝ) / n := by
          norm_num [div_eq_mul_inv]
          ring
        nlinarith
      have hclose_high := (abs_lt.mp htarget_close).2
      linarith
    · push_neg at hlt_all
      rcases hlt_all with ⟨s_hi, hs_hi_not_lt⟩
      have hs_hi : Zsum < Z (s_hi, L) := by
        rcases hlt_or_gt s_hi with hlt | hgt
        · exact False.elim ((not_lt_of_ge hs_hi_not_lt) hlt)
        · exact hgt
      by_cases hgt_all : ∀ s : Fin n, Zsum < Z (s, L)
      · have hsum_ge :
            ∑ _s : Fin n, ((Zsum + 1 : ℤ) : ℝ) ≤ ∑ s : Fin n, ((Z (s, L) : ℤ) : ℝ) := by
          refine Finset.sum_le_sum ?_
          intro s _hs
          have hslt := hgt_all s
          have hsle : Zsum + 1 ≤ Z (s, L) := by omega
          exact_mod_cast hsle
        have havg_ge :
            (Zsum : ℝ) + 1 ≤ ((L.1 : ℝ) * (totalZ : ℝ) / n) := by
          have htotal := hZ_total L
          have hnpos : (0 : ℝ) < n := by positivity
          have hmul := mul_le_mul_of_nonneg_left hsum_ge (by positivity : (0 : ℝ) ≤ 1 / n)
          have hsum_real :
              (∑ s : Fin n, ((Z (s, L) : ℤ) : ℝ)) =
                (((L.1 : ℤ) * totalZ : ℤ) : ℝ) := by
            exact_mod_cast htotal
          rw [hsum_real] at hmul
          have hconst : ((1 : ℝ) / n) * ∑ _s : Fin n, ((Zsum + 1 : ℤ) : ℝ) =
              (Zsum : ℝ) + 1 := by
            simp
            field_simp [hnpos.ne']
          have hleft :
              ((1 : ℝ) / n) * (((L.1 : ℤ) * totalZ : ℤ) : ℝ) =
                (L.1 : ℝ) * (totalZ : ℝ) / n := by
            norm_num [div_eq_mul_inv]
            ring
          nlinarith
        have hclose_low := (abs_lt.mp htarget_close).1
        linarith
      · push_neg at hgt_all
        rcases hgt_all with ⟨s_lo, hs_lo_not_gt⟩
        have hs_lo : Z (s_lo, L) < Zsum := by
          rcases hlt_or_gt s_lo with hlt | hgt
          · exact hlt
          · exact False.elim ((not_lt_of_ge hs_lo_not_gt) hgt)
        have hdiff : |(Z (s_hi, L) : ℤ) - Z (s_lo, L)| ≥ 2 := by
          have : (Z (s_hi, L) : ℤ) - Z (s_lo, L) ≥ 2 := by omega
          rw [abs_of_nonneg (by omega)]
          exact this
        have hle := Zle1 (s_hi, L) (s_lo, L) rfl
        omega
  rcases hexactZ with ⟨s, hsZ⟩
  refine ⟨(s, L), hsZ, ?_⟩
  have hlen := hZN_len (s, L)
  rw [hsZ, hL_val_int] at hlen
  omega
