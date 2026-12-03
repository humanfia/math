import Mathlib

open Nat Topology Filter Finset
open scoped BigOperators

private def putnam_2004_b6_cnt (A : Set ℕ) [DecidablePred (fun a => a ∈ A)] (n K : ℕ) : ℕ :=
  ((Finset.Ioc n (n + K)).filter (fun a => a ∈ A)).card

private lemma putnam_2004_b6_cnt_zero (A : Set ℕ) [DecidablePred (fun a => a ∈ A)] (n : ℕ) :
    putnam_2004_b6_cnt A n 0 = 0 := by
  simp [putnam_2004_b6_cnt]

private lemma putnam_2004_b6_cnt_le_len (A : Set ℕ) [DecidablePred (fun a => a ∈ A)] (n K : ℕ) :
    putnam_2004_b6_cnt A n K ≤ K := by
  unfold putnam_2004_b6_cnt
  calc
    ((Finset.Ioc n (n + K)).filter (fun a => a ∈ A)).card ≤ (Finset.Ioc n (n + K)).card :=
      Finset.card_filter_le _ _
    _ = K := by simp [Nat.card_Ioc]

private lemma putnam_2004_b6_cnt_mono_len (A : Set ℕ) [DecidablePred (fun a => a ∈ A)]
    {n K L : ℕ} (hKL : K ≤ L) :
    putnam_2004_b6_cnt A n K ≤ putnam_2004_b6_cnt A n L := by
  unfold putnam_2004_b6_cnt
  apply Finset.card_le_card
  intro x hx
  simp at hx ⊢
  rcases hx with ⟨⟨hxn, hxK⟩, hxA⟩
  exact ⟨⟨hxn, le_trans hxK (Nat.add_le_add_left hKL n)⟩, hxA⟩

private lemma putnam_2004_b6_cnt_split (A : Set ℕ) [DecidablePred (fun a => a ∈ A)]
    (n K L : ℕ) :
    putnam_2004_b6_cnt A n (K + L) =
      putnam_2004_b6_cnt A n K + putnam_2004_b6_cnt A (n + K) L := by
  unfold putnam_2004_b6_cnt
  have hU : Finset.Ioc n (n + (K + L)) =
      Finset.Ioc n (n + K) ∪ Finset.Ioc (n + K) (n + K + L) := by
    ext x
    simp
    omega
  rw [hU, Finset.filter_union]
  have hdisj : Disjoint ((Finset.Ioc n (n + K)).filter (fun a => a ∈ A))
      ((Finset.Ioc (n + K) (n + K + L)).filter (fun a => a ∈ A)) := by
    rw [Finset.disjoint_left]
    intro x hx hx2
    simp at hx hx2
    omega
  rw [Finset.card_union_of_disjoint hdisj]

private lemma putnam_2004_b6_cnt_mul_le_sum (A : Set ℕ) [DecidablePred (fun a => a ∈ A)]
    (n K m : ℕ) :
    putnam_2004_b6_cnt A n (m * K) ≤
      ∑ j ∈ Finset.range m, putnam_2004_b6_cnt A (n + j * K) K := by
  induction m with
  | zero => simp [putnam_2004_b6_cnt_zero]
  | succ m ih =>
      rw [Finset.sum_range_succ]
      have hs := putnam_2004_b6_cnt_split A n (m * K) K
      have harg : m * K + K = (m + 1) * K := by ring
      rw [harg] at hs
      rw [hs]
      nlinarith

private lemma putnam_2004_b6_between_consecutive_not_mem
    {B : Set ℕ} {b : ℕ → ℕ}
    (hbB : Set.range b = B ∧ ∀ i : ℕ, b i < b (i + 1))
    {i d : ℕ} (hlo : b i < d) (hhi : d < b (i + 1)) : d ∉ B := by
  intro hdB
  have hmono : StrictMono b := strictMono_nat_of_lt_succ hbB.2
  have hdRange : d ∈ Set.range b := by
    rw [hbB.1]
    exact hdB
  rcases hdRange with ⟨j, rfl⟩
  by_cases hj : j ≤ i
  · have hbji : b j ≤ b i := hmono.monotone hj
    omega
  · have hij : i + 1 ≤ j := by omega
    have hbij : b (i + 1) ≤ b j := hmono.monotone hij
    omega

private lemma putnam_2004_b6_centered_multiple_arith (x K y : ℕ) (hK : 0 < K)
    (hgap : x + 4 * K ≤ y) :
    let M := (x / K + 2) * K
    K < M ∧ x < M - K ∧ M + K < y := by
  intro M
  have hdivle : x / K * K ≤ x := Nat.div_mul_le_self x K
  have hmod : x % K < K := Nat.mod_lt x hK
  have hdecomp : K * (x / K) + x % K = x := Nat.div_add_mod x K
  have hsub : M - K = (x / K + 1) * K := by
    dsimp [M]
    rw [Nat.add_mul, Nat.add_mul]
    omega
  have hMadd_le : M + K ≤ x + 3 * K := by
    dsimp [M]
    nlinarith [hdivle]
  have hKltM : K < M := by
    dsimp [M]
    have : 1 < x / K + 2 := Nat.succ_lt_succ (Nat.succ_pos (x / K))
    nlinarith [Nat.mul_lt_mul_of_pos_right this hK]
  refine ⟨hKltM, ?_, ?_⟩
  · rw [hsub]
    nlinarith [hmod, hdecomp]
  · nlinarith

private lemma putnam_2004_b6_exists_centered_missing_multiple
    {B : Set ℕ} {b : ℕ → ℕ}
    (hbB : Set.range b = B ∧ ∀ i : ℕ, b i < b (i + 1))
    (hunbounded : ∀ r : ℕ, ∃ i : ℕ, b (i + 1) - b i ≥ r)
    {K : ℕ} (hK : 0 < K) :
    ∃ M m : ℕ, K < M ∧ M = m * K ∧
      ∀ d : ℕ, M - K < d → d < M + K → d ∉ B := by
  obtain ⟨i, hi⟩ := hunbounded (4 * K)
  have hgapadd : b i + 4 * K ≤ b (i + 1) := by
    have hlt := hbB.2 i
    omega
  let m := b i / K + 2
  let M := m * K
  have harith : K < M ∧ b i < M - K ∧ M + K < b (i + 1) := by
    simpa [M, m] using putnam_2004_b6_centered_multiple_arith (b i) K (b (i + 1)) hK hgapadd
  refine ⟨M, m, harith.1, rfl, ?_⟩
  intro d hdlo hdhi
  exact putnam_2004_b6_between_consecutive_not_mem hbB (i := i) (d := d)
    (lt_trans harith.2.1 hdlo) (lt_trans hdhi harith.2.2)

private lemma putnam_2004_b6_pair_empty_of_missing
    (A B : Set ℕ) [DecidablePred (fun a => a ∈ A)]
    (hB : B = {b' > 0 | ∃ a ∈ A, ∃ a' ∈ A, b' = a - a'})
    {n K M j : ℕ} (hKM : K < M)
    (hmissing : ∀ d : ℕ, M - K < d → d < M + K → d ∉ B) :
    putnam_2004_b6_cnt A (n + j * K) K = 0 ∨
      putnam_2004_b6_cnt A (n + M + j * K) K = 0 := by
  classical
  by_contra h
  push_neg at h
  obtain ⟨x, hxmem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h.1)
  obtain ⟨y, hymem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h.2)
  simp at hxmem hymem
  rcases hxmem with ⟨⟨hxlo, hxhi⟩, hxA⟩
  rcases hymem with ⟨⟨hylo, hyhi⟩, hyA⟩
  have hyx : x < y := by omega
  let d := y - x
  have hdpos : 0 < d := by omega
  have hdlo : M - K < d := by
    dsimp [d]
    omega
  have hdhi : d < M + K := by
    dsimp [d]
    omega
  have hdB : d ∈ B := by
    rw [hB]
    refine ⟨hdpos, y, hyA, x, hxA, rfl⟩
  exact hmissing d hdlo hdhi hdB

private lemma putnam_2004_b6_pair_count_le_of_missing
    (A B : Set ℕ) [DecidablePred (fun a => a ∈ A)]
    (hB : B = {b' > 0 | ∃ a ∈ A, ∃ a' ∈ A, b' = a - a'})
    {k n K M j : ℕ}
    (hgood : ∀ n : ℕ, (putnam_2004_b6_cnt A n K : ℝ) ≤ (K : ℝ) / (2 : ℝ)^k)
    (hKM : K < M)
    (hmissing : ∀ d : ℕ, M - K < d → d < M + K → d ∉ B) :
    ((putnam_2004_b6_cnt A (n + j * K) K +
        putnam_2004_b6_cnt A (n + M + j * K) K : ℕ) : ℝ) ≤
      (K : ℝ) / (2 : ℝ)^k := by
  classical
  have hempty := putnam_2004_b6_pair_empty_of_missing A B hB (n := n) (K := K) (M := M)
    (j := j) hKM hmissing
  rcases hempty with h0 | h0
  · have := hgood (n + M + j * K)
    simp [h0] at this ⊢
    exact this
  · have := hgood (n + j * K)
    simp [h0] at this ⊢
    exact this

private lemma putnam_2004_b6_good_succ_step
    (A B : Set ℕ) [DecidablePred (fun a => a ∈ A)]
    (hB : B = {b' > 0 | ∃ a ∈ A, ∃ a' ∈ A, b' = a - a'})
    {k K M m : ℕ}
    (hKpos : 0 < K)
    (hKM : K < M)
    (hM : M = m * K)
    (hgood : ∀ n : ℕ, (putnam_2004_b6_cnt A n K : ℝ) ≤ (K : ℝ) / (2 : ℝ)^k)
    (hmissing : ∀ d : ℕ, M - K < d → d < M + K → d ∉ B) :
    ∀ n : ℕ, (putnam_2004_b6_cnt A n (M + M) : ℝ) ≤
      ((M + M : ℕ) : ℝ) / (2 : ℝ)^(k + 1) := by
  classical
  intro n
  have hsplit := putnam_2004_b6_cnt_split A n M M
  have hfirst : putnam_2004_b6_cnt A n M ≤
      ∑ j ∈ Finset.range m, putnam_2004_b6_cnt A (n + j * K) K := by
    rw [hM]
    exact putnam_2004_b6_cnt_mul_le_sum A n K m
  have hsecond : putnam_2004_b6_cnt A (n + M) M ≤
      ∑ j ∈ Finset.range m, putnam_2004_b6_cnt A (n + M + j * K) K := by
    simpa [hM] using (putnam_2004_b6_cnt_mul_le_sum A (n + M) K m)
  have hnat : putnam_2004_b6_cnt A n (M + M) ≤
      (∑ j ∈ Finset.range m, putnam_2004_b6_cnt A (n + j * K) K) +
        (∑ j ∈ Finset.range m, putnam_2004_b6_cnt A (n + M + j * K) K) := by
    rw [hsplit]
    exact Nat.add_le_add hfirst hsecond
  have hcast : (putnam_2004_b6_cnt A n (M + M) : ℝ) ≤
      ((∑ j ∈ Finset.range m, putnam_2004_b6_cnt A (n + j * K) K) : ℝ) +
        ((∑ j ∈ Finset.range m, putnam_2004_b6_cnt A (n + M + j * K) K) : ℝ) := by
    exact_mod_cast hnat
  have hsum_pair :
      ((∑ j ∈ Finset.range m, putnam_2004_b6_cnt A (n + j * K) K) : ℝ) +
        ((∑ j ∈ Finset.range m, putnam_2004_b6_cnt A (n + M + j * K) K) : ℝ)
        = ∑ j ∈ Finset.range m,
            ((putnam_2004_b6_cnt A (n + j * K) K +
              putnam_2004_b6_cnt A (n + M + j * K) K : ℕ) : ℝ) := by
    simp [Finset.sum_add_distrib]
  rw [hsum_pair] at hcast
  have hsum_bound :
      (∑ j ∈ Finset.range m,
            ((putnam_2004_b6_cnt A (n + j * K) K +
              putnam_2004_b6_cnt A (n + M + j * K) K : ℕ) : ℝ)) ≤
        ∑ j ∈ Finset.range m, (K : ℝ) / (2 : ℝ)^k := by
    refine Finset.sum_le_sum ?_
    intro j hj
    exact putnam_2004_b6_pair_count_le_of_missing A B hB (k := k) (n := n) (K := K)
      (M := M) (j := j) hgood hKM hmissing
  have hconst : (∑ j ∈ Finset.range m, (K : ℝ) / (2 : ℝ)^k) =
      (m : ℝ) * ((K : ℝ) / (2 : ℝ)^k) := by
    simp
  have htargeteq : (m : ℝ) * ((K : ℝ) / (2 : ℝ)^k) =
      ((M + M : ℕ) : ℝ) / (2 : ℝ)^(k + 1) := by
    subst M
    rw [pow_succ]
    push_cast
    field_simp [pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  exact hcast.trans (hsum_bound.trans (by rw [hconst, htargeteq]))

private lemma putnam_2004_b6_exists_good
    (A B : Set ℕ) [DecidablePred (fun a => a ∈ A)]
    (b : ℕ → ℕ)
    (hB : B = {b' > 0 | ∃ a ∈ A, ∃ a' ∈ A, b' = a - a'})
    (hbB : Set.range b = B ∧ ∀ i : ℕ, b i < b (i + 1))
    (hunbounded : ∀ r : ℕ, ∃ i : ℕ, b (i + 1) - b i ≥ r) :
    ∀ k : ℕ, ∃ K : ℕ, 0 < K ∧
      ∀ n : ℕ, (putnam_2004_b6_cnt A n K : ℝ) ≤ (K : ℝ) / (2 : ℝ)^k := by
  intro k
  induction k with
  | zero =>
      refine ⟨1, by norm_num, ?_⟩
      intro n
      have h := putnam_2004_b6_cnt_le_len A n 1
      norm_num
      exact_mod_cast h
  | succ k ih =>
      rcases ih with ⟨K, hKpos, hgood⟩
      rcases putnam_2004_b6_exists_centered_missing_multiple hbB hunbounded hKpos with
        ⟨M, m, hKM, hM, hmissing⟩
      refine ⟨M + M, by omega, ?_⟩
      exact putnam_2004_b6_good_succ_step A B hB hKpos hKM hM hgood hmissing

private lemma putnam_2004_b6_div_add_one_mul_self_ge (n K : ℕ) (hK : 0 < K) :
    n ≤ (n / K + 1) * K := by
  have hmod : n % K < K := Nat.mod_lt n hK
  have hdecomp : K * (n / K) + n % K = n := Nat.div_add_mod n K
  nlinarith

private lemma putnam_2004_b6_prefix_count_bound
    (A : Set ℕ) [DecidablePred (fun a => a ∈ A)]
    {k K : ℕ} (hK : 0 < K)
    (hgood : ∀ n : ℕ, (putnam_2004_b6_cnt A n K : ℝ) ≤ (K : ℝ) / (2 : ℝ)^k) :
    ∀ n : ℕ, (putnam_2004_b6_cnt A 0 n : ℝ) ≤ (n : ℝ) / (2 : ℝ)^k + K := by
  intro n
  let q := n / K + 1
  have hnle : n ≤ q * K := by
    simpa [q] using putnam_2004_b6_div_add_one_mul_self_ge n K hK
  have hmono : putnam_2004_b6_cnt A 0 n ≤ putnam_2004_b6_cnt A 0 (q * K) :=
    putnam_2004_b6_cnt_mono_len A hnle
  have hblocks : putnam_2004_b6_cnt A 0 (q * K) ≤
      ∑ j ∈ Finset.range q, putnam_2004_b6_cnt A (0 + j * K) K :=
    putnam_2004_b6_cnt_mul_le_sum A 0 K q
  have hnat : putnam_2004_b6_cnt A 0 n ≤
      ∑ j ∈ Finset.range q, putnam_2004_b6_cnt A (0 + j * K) K := hmono.trans hblocks
  have hcast : (putnam_2004_b6_cnt A 0 n : ℝ) ≤
      ∑ j ∈ Finset.range q, (putnam_2004_b6_cnt A (0 + j * K) K : ℝ) := by
    exact_mod_cast hnat
  have hsum : (∑ j ∈ Finset.range q, (putnam_2004_b6_cnt A (0 + j * K) K : ℝ)) ≤
      ∑ j ∈ Finset.range q, (K : ℝ) / (2 : ℝ)^k := by
    refine Finset.sum_le_sum ?_
    intro j hj
    exact hgood (0 + j * K)
  have hconst : (∑ j ∈ Finset.range q, (K : ℝ) / (2 : ℝ)^k) =
      (q : ℝ) * ((K : ℝ) / (2 : ℝ)^k) := by simp
  have hqKle : q * K ≤ n + K := by
    dsimp [q]
    nlinarith [Nat.div_mul_le_self n K]
  have hqreal : (q : ℝ) * ((K : ℝ) / (2 : ℝ)^k) ≤ ((n + K : ℕ) : ℝ) / (2 : ℝ)^k := by
    have hden_nonneg : 0 ≤ (2 : ℝ)^k := pow_nonneg (by norm_num) k
    have hqcast : ((q * K : ℕ) : ℝ) ≤ ((n + K : ℕ) : ℝ) := by exact_mod_cast hqKle
    calc
      (q : ℝ) * ((K : ℝ) / (2 : ℝ)^k) = ((q * K : ℕ) : ℝ) / (2 : ℝ)^k := by
        push_cast
        ring
      _ ≤ ((n + K : ℕ) : ℝ) / (2 : ℝ)^k := div_le_div_of_nonneg_right hqcast hden_nonneg
  have hlast : ((n + K : ℕ) : ℝ) / (2 : ℝ)^k ≤ (n : ℝ) / (2 : ℝ)^k + K := by
    push_cast
    have hden_ge : (1 : ℝ) ≤ (2 : ℝ)^k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hKdiv : (K : ℝ) / (2 : ℝ)^k ≤ K := div_le_self (by positivity) hden_ge
    calc
      (↑n + ↑K) / (2 : ℝ)^k = (n : ℝ) / (2 : ℝ)^k + (K : ℝ) / (2 : ℝ)^k := by ring
      _ ≤ (n : ℝ) / (2 : ℝ)^k + K := by linarith
  exact hcast.trans (hsum.trans (by rw [hconst]; exact hqreal.trans hlast))

private lemma putnam_2004_b6_N_le_cnt_floor
    (A : Set ℕ) [DecidablePred (fun a => a ∈ A)]
    (N : ℝ → ℕ)
    (Apos : ∀ a ∈ A, a > 0)
    (hN : ∀ x : ℝ, N x = Set.encard {a : A | a ≤ x})
    (x : ℝ) :
    N x ≤ putnam_2004_b6_cnt A 0 ⌊x⌋₊ := by
  let S : Set A := {a : A | (a : ℕ) ≤ x}
  let T : Set ℕ := ((Finset.Ioc 0 ⌊x⌋₊).filter (fun a => a ∈ A) : Set ℕ)
  have hNn : N x = S.ncard := by
    have h := congrArg ENat.toNat (hN x)
    simpa [S, Set.ncard] using h
  have himg : Subtype.val '' S ⊆ T := by
    rintro y ⟨a, haS, rfl⟩
    have hayA : (a : ℕ) ∈ A := a.property
    have haypos : 0 < (a : ℕ) := Apos a a.property
    have hayfloor : (a : ℕ) ≤ ⌊x⌋₊ := Nat.le_floor haS
    simp [T, hayA, haypos, hayfloor]
  have hinj : Set.InjOn (Subtype.val : A → ℕ) S := Set.injOn_of_injective Subtype.val_injective
  have hcardimg : (Subtype.val '' S).ncard = S.ncard := Set.ncard_image_of_injOn hinj
  have hle : S.ncard ≤ T.ncard := by
    rw [← hcardimg]
    exact Set.ncard_le_ncard himg
  have hT : T.ncard = putnam_2004_b6_cnt A 0 ⌊x⌋₊ := by
    simpa [T, putnam_2004_b6_cnt] using
      (Set.ncard_coe_finset ((Finset.Ioc 0 ⌊x⌋₊).filter (fun a => a ∈ A)))
  omega

private lemma putnam_2004_b6_exists_pow_small {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, (1 : ℝ) / (2 : ℝ)^k < ε / 2 := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 / ε) (by norm_num : (1 : ℝ) < 2)
  refine ⟨k, ?_⟩
  have hpowpos : 0 < (2 : ℝ)^k := pow_pos (by norm_num) k
  have hmul : 2 < ε * (2 : ℝ)^k := by
    have := mul_lt_mul_of_pos_left hk hε
    field_simp [ne_of_gt hε] at this
    linarith
  rw [div_lt_div_iff₀ hpowpos (by norm_num : (0 : ℝ) < 2)]
  nlinarith

/--
Let $\mathcal{A}$ be a non-empty set of positive integers, and let $N(x)$ denote the number of elements of $\mathcal{A}$ not exceeding $x$. Let $\mathcal{B}$ denote the set of positive integers $b$ that can be written in the form $b=a-a'$ with $a \in \mathcal{A}$ and $a' \in \mathcal{A}$. Let $b_1< b_2<\cdots$ be the members of $\mathcal{B}$, listed in increasing order. Show that if the sequence $b_{i+1}-b_i$ is unbounded, then $\lim_{x \to\infty} N(x)/x=0$.
-/
theorem putnam_2004_b6
  (A B : Set ℕ)
  (N : ℝ → ℕ)
  (b : ℕ → ℕ)
  (Anempty : A.Nonempty)
  (Apos : ∀ a ∈ A, a > 0)
  (hN : ∀ x : ℝ, N x = Set.encard {a : A | a ≤ x})
  (hB : B = {b' > 0 | ∃ a ∈ A, ∃ a' ∈ A, b' = a - a'})
  (hbB : Set.range b = B ∧ ∀ i : ℕ, b i < b (i + 1)) :
  (∀ r : ℕ, ∃ i : ℕ, (b (i + 1) - b i) ≥ r) → Tendsto (fun x => N x / x) atTop (𝓝 0) := by
  classical
  intro hunbounded
  have _hAnempty := Anempty
  rw [Metric.tendsto_nhds]
  intro ε hε
  rcases putnam_2004_b6_exists_pow_small hε with ⟨k, hkε⟩
  rcases putnam_2004_b6_exists_good A B b hB hbB hunbounded k with ⟨K, hKpos, hgood⟩
  have hprefix := putnam_2004_b6_prefix_count_bound A hKpos hgood
  refine Filter.eventually_atTop.2 ?_
  refine ⟨max 1 ((2 * (K : ℝ)) / ε + 1), ?_⟩
  intro x hxlarge
  have hxge1 : (1 : ℝ) ≤ x := le_trans (le_max_left _ _) hxlarge
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hxge1
  have hxKlarge : (2 * (K : ℝ)) / ε + 1 ≤ x := le_trans (le_max_right _ _) hxlarge
  have hKdivlt : (K : ℝ) / x < ε / 2 := by
    have hxgt : (2 * (K : ℝ)) / ε < x := by linarith
    have hmul : 2 * (K : ℝ) < ε * x := by
      have := mul_lt_mul_of_pos_left hxgt hε
      field_simp [ne_of_gt hε] at this
      linarith
    rw [div_lt_div_iff₀ hxpos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hNleNat : N x ≤ putnam_2004_b6_cnt A 0 ⌊x⌋₊ :=
    putnam_2004_b6_N_le_cnt_floor A N Apos hN x
  have hNle : (N x : ℝ) ≤ (putnam_2004_b6_cnt A 0 ⌊x⌋₊ : ℝ) := by exact_mod_cast hNleNat
  have hcntbound : (putnam_2004_b6_cnt A 0 ⌊x⌋₊ : ℝ) ≤
      (⌊x⌋₊ : ℝ) / (2 : ℝ)^k + K := hprefix ⌊x⌋₊
  have hdenpos : 0 < (2 : ℝ)^k := pow_pos (by norm_num) k
  have hfloorle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (le_of_lt hxpos)
  have hratio_le : (N x : ℝ) / x ≤ (1 : ℝ) / (2 : ℝ)^k + (K : ℝ) / x := by
    calc
      (N x : ℝ) / x ≤ ((putnam_2004_b6_cnt A 0 ⌊x⌋₊ : ℝ)) / x :=
        div_le_div_of_nonneg_right hNle (le_of_lt hxpos)
      _ ≤ (((⌊x⌋₊ : ℝ) / (2 : ℝ)^k + K) / x) :=
        div_le_div_of_nonneg_right hcntbound (le_of_lt hxpos)
      _ ≤ (x / (2 : ℝ)^k + K) / x := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hxpos)
        have hfdiv : (⌊x⌋₊ : ℝ) / (2 : ℝ)^k ≤ x / (2 : ℝ)^k :=
          div_le_div_of_nonneg_right hfloorle (le_of_lt hdenpos)
        linarith
      _ = (1 : ℝ) / (2 : ℝ)^k + (K : ℝ) / x := by
        field_simp [ne_of_gt hxpos, ne_of_gt hdenpos]
  have hnonneg : 0 ≤ (N x : ℝ) / x := div_nonneg (by positivity) (le_of_lt hxpos)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith
