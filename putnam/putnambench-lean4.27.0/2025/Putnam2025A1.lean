import Mathlib

set_option maxHeartbeats 800000

lemma putnam2025A1_reduced_fraction_eq_div_gcd {a b c d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hcop : Nat.Coprime c d)
    (h : (c : ℚ) / (d : ℚ) = (a : ℚ) / (b : ℚ)) :
    c = a / Nat.gcd a b ∧ d = b / Nat.gcd a b := by
  let g := Nat.gcd a b
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hgdvd_a : g ∣ a := Nat.gcd_dvd_left a b
  have hgdvd_b : g ∣ b := Nat.gcd_dvd_right a b
  have hgaQ : (g : ℚ) ≠ 0 := by exact_mod_cast hgpos.ne'
  have hbdivpos : 0 < b / g := Nat.div_pos (Nat.le_of_dvd hb hgdvd_b) hgpos
  have hright : (a : ℚ) / (b : ℚ) = ((a / g : ℕ) : ℚ) / ((b / g : ℕ) : ℚ) := by
    rw [Nat.cast_div_charZero hgdvd_a, Nat.cast_div_charZero hgdvd_b]
    field_simp [hgaQ]
  have heq : ((c : ℤ) : ℚ) / ((d : ℤ) : ℚ) =
      (((a / g : ℕ) : ℤ) : ℚ) / (((b / g : ℕ) : ℤ) : ℚ) := by
    norm_num
    exact h.trans hright
  have hdZ : 0 < (d : ℤ) := by exact_mod_cast hd
  have hbdivZ : 0 < ((b / g : ℕ) : ℤ) := by exact_mod_cast hbdivpos
  have hcopZ : ((c : ℤ).natAbs).Coprime ((d : ℤ).natAbs) := by
    simpa using hcop
  have hcopRight : ((((a / g : ℕ) : ℤ).natAbs).Coprime
      (((b / g : ℕ) : ℤ).natAbs)) := by
    simpa using Nat.coprime_div_gcd_div_gcd (m := a) (n := b) hgpos
  have hinj := Rat.div_int_inj hdZ hbdivZ hcopZ hcopRight heq
  constructor
  · exact_mod_cast hinj.1
  · exact_mod_cast hinj.2

lemma putnam2025A1_finite_descents_of_antitone {a : ℕ → ℕ} (hanti : Antitone a) :
    {k : ℕ | a (k + 1) < a k}.Finite := by
  let S : Set ℕ := {k : ℕ | a (k + 1) < a k}
  have himage : (a '' S).Finite := by
    refine (Set.finite_le_nat (a 0)).subset ?_
    intro x hx
    rcases hx with ⟨k, hk, rfl⟩
    exact hanti (Nat.zero_le k)
  have hinj : Set.InjOn a S := by
    intro k hk l hl hkl
    have hk' : a (k + 1) < a k := by simpa [S] using hk
    have hl' : a (l + 1) < a l := by simpa [S] using hl
    rcases lt_trichotomy k l with hlt | heq | hgt
    · have hle : a l ≤ a (k + 1) := hanti (Nat.succ_le_of_lt hlt)
      have hlt' : a (k + 1) < a l := by simpa [hkl] using hk'
      exact False.elim ((lt_irrefl (a l)) (lt_of_le_of_lt hle hlt'))
    · exact heq
    · have hle : a k ≤ a (l + 1) := hanti (Nat.succ_le_of_lt hgt)
      have hlt' : a (l + 1) < a k := by simpa [hkl] using hl'
      exact False.elim ((lt_irrefl (a k)) (lt_of_le_of_lt hle hlt'))
  simpa [S] using Set.Finite.of_finite_image himage hinj

lemma putnam2025A1_ordCompl_eq_of_mul {g s t : ℕ} (h : g * t = 2 * s)
    (hodd : ¬ 2 ∣ g) :
    g * (ordCompl[2] t) = (ordCompl[2] s) := by
  have hcongr := congrArg (fun x : ℕ => (ordCompl[2] x)) h
  change (ordCompl[2] (g * t)) = (ordCompl[2] (2 * s)) at hcongr
  rw [Nat.ordCompl_mul, Nat.ordCompl_mul] at hcongr
  have hgcompl : (ordCompl[2] g) = g := by
    rw [show (ordCompl[2] g) = g / 2 ^ g.factorization 2 by rfl]
    rw [Nat.factorization_eq_zero_of_not_dvd hodd]
    simp
  have h2compl : (ordCompl[2] 2) = 1 := by
    norm_num [Nat.prime_two.factorization_self]
  simpa [hgcompl, h2compl] using hcongr

/--
Let $m_0$ and $n_0$ be distinct positive integers. For every positive integer $k$,
define $m_k$ and $n_k$ to be the relatively prime positive integers such that
$$\frac{m_k}{n_k} = \frac{2m_{k-1} + 1}{2n_{k-1} + 1}.$$
Prove that $2m_k + 1$ and $2n_k + 1$ are relatively prime for all but finitely many
positive integers $k$.
-/
theorem putnam_2025_a1
  (m n : ℕ → ℕ)
  (hm : ∀ k : ℕ, 0 < m k)
  (hn : ∀ k : ℕ, 0 < n k)
  (h_distinct : m 0 ≠ n 0)
  (h_coprime : ∀ k : ℕ, 0 < k → Nat.Coprime (m k) (n k))
  (h_recurrence : ∀ k : ℕ,
    (m (k + 1) : ℚ) / (n (k + 1) : ℚ) = (2 * (m k : ℚ) + 1) / (2 * (n k : ℚ) + 1)) :
  {k : ℕ | ¬Nat.Coprime (2 * m k + 1) (2 * n k + 1)}.Finite :=
by
  let rawM : ℕ → ℕ := fun k => 2 * m k + 1
  let rawN : ℕ → ℕ := fun k => 2 * n k + 1
  let gcdRaw : ℕ → ℕ := fun k => Nat.gcd (rawM k) (rawN k)
  let diff : ℕ → ℕ := fun k => Nat.dist (m k) (n k)
  let oddDiff : ℕ → ℕ := fun k => ordCompl[2] (diff k)
  have hred : ∀ k, m (k + 1) = rawM k / gcdRaw k ∧
      n (k + 1) = rawN k / gcdRaw k := by
    intro k
    have hrawMpos : 0 < rawM k := by simp [rawM]
    have hrawNpos : 0 < rawN k := by simp [rawN]
    have hq : (m (k + 1) : ℚ) / (n (k + 1) : ℚ) =
        ((rawM k : ℕ) : ℚ) / ((rawN k : ℕ) : ℚ) := by
      simpa [rawM, rawN, Nat.cast_add, Nat.cast_mul] using h_recurrence k
    simpa [gcdRaw] using
      putnam2025A1_reduced_fraction_eq_div_gcd hrawMpos hrawNpos (hn (k + 1))
        (h_coprime (k + 1) (Nat.succ_pos k)) hq
  have hgcd_pos : ∀ k, 0 < gcdRaw k := by
    intro k
    have hmk := hm k
    have hrawMpos : 0 < rawM k := by
      dsimp [rawM]
      omega
    simpa [gcdRaw] using Nat.gcd_pos_of_pos_left (rawN k) hrawMpos
  have hdist_rel : ∀ k, gcdRaw k * diff (k + 1) = 2 * diff k := by
    intro k
    have hgdvdM : gcdRaw k ∣ rawM k := by
      simpa [gcdRaw] using Nat.gcd_dvd_left (rawM k) (rawN k)
    have hgdvdN : gcdRaw k ∣ rawN k := by
      simpa [gcdRaw] using Nat.gcd_dvd_right (rawM k) (rawN k)
    have hmul : gcdRaw k * diff (k + 1) = Nat.dist (rawM k) (rawN k) := by
      change gcdRaw k * Nat.dist (m (k + 1)) (n (k + 1)) =
        Nat.dist (rawM k) (rawN k)
      rw [(hred k).1, (hred k).2]
      calc
        gcdRaw k * Nat.dist (rawM k / gcdRaw k) (rawN k / gcdRaw k)
            = Nat.dist (gcdRaw k * (rawM k / gcdRaw k))
                (gcdRaw k * (rawN k / gcdRaw k)) := by
              exact (Nat.dist_mul_left (gcdRaw k) (rawM k / gcdRaw k)
                (rawN k / gcdRaw k)).symm
        _ = Nat.dist (rawM k) (rawN k) := by
              rw [Nat.mul_div_cancel' hgdvdM, Nat.mul_div_cancel' hgdvdN]
    have hrawdist : Nat.dist (rawM k) (rawN k) = 2 * diff k := by
      calc
        Nat.dist (rawM k) (rawN k)
            = Nat.dist (2 * m k + 1) (2 * n k + 1) := by simp [rawM, rawN]
        _ = Nat.dist (2 * m k) (2 * n k) := by
              simpa using (Nat.dist_add_add_right (2 * m k) 1 (2 * n k))
        _ = 2 * Nat.dist (m k) (n k) := by
              simpa using (Nat.dist_mul_left 2 (m k) (n k))
        _ = 2 * diff k := by simp [diff]
    exact hmul.trans hrawdist
  have hdiff_pos : ∀ k, 0 < diff k := by
    intro k
    induction k with
    | zero =>
        simpa [diff] using Nat.dist_pos_of_ne h_distinct
    | succ k ih =>
        by_contra hnot
        have hzero : diff (k + 1) = 0 := Nat.eq_zero_of_not_pos hnot
        have hrel := hdist_rel k
        rw [hzero, mul_zero] at hrel
        omega
  have hodd_eq : ∀ k, gcdRaw k * oddDiff (k + 1) = oddDiff k := by
    intro k
    have hnot2 : ¬ 2 ∣ gcdRaw k := by
      intro h2
      have hleft : 2 ∣ rawM k :=
        h2.trans (by simpa [gcdRaw] using Nat.gcd_dvd_left (rawM k) (rawN k))
      simp [rawM] at hleft
    simpa [oddDiff, diff] using putnam2025A1_ordCompl_eq_of_mul (hdist_rel k) hnot2
  have hodd_step : ∀ k, oddDiff (k + 1) ≤ oddDiff k := by
    intro k
    have hgpos : 0 < gcdRaw k := hgcd_pos k
    calc
      oddDiff (k + 1) ≤ gcdRaw k * oddDiff (k + 1) :=
        Nat.le_mul_of_pos_left (oddDiff (k + 1)) hgpos
      _ = oddDiff k := hodd_eq k
  have hdesc_finite : {k : ℕ | oddDiff (k + 1) < oddDiff k}.Finite :=
    putnam2025A1_finite_descents_of_antitone (antitone_nat_of_succ_le hodd_step)
  refine hdesc_finite.subset ?_
  intro k hkbad
  have hgpos : 0 < gcdRaw k := hgcd_pos k
  have hg_ne_one : gcdRaw k ≠ 1 := by
    intro hg
    apply hkbad
    simpa [gcdRaw, rawM, rawN, Nat.Coprime] using hg
  have hg_gt_one : 1 < gcdRaw k := by omega
  have hnext_pos : 0 < oddDiff (k + 1) := by
    have hdnz : diff (k + 1) ≠ 0 := (hdiff_pos (k + 1)).ne'
    simpa [oddDiff] using Nat.ordCompl_pos (p := 2) hdnz
  have hmul_lt : oddDiff (k + 1) < gcdRaw k * oddDiff (k + 1) := by
    simpa using Nat.mul_lt_mul_of_pos_right hg_gt_one hnext_pos
  simpa [hodd_eq k] using hmul_lt
