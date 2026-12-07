import Mathlib

private noncomputable def w (i : ℕ) : ℝ := (1 / 2 : ℝ) ^ (i + 1)
private noncomputable def tail (K : ℕ) : ℝ := (8 / 7 : ℝ) * w (3 * K)
private noncomputable def block (bit : ℕ → ℝ) (K : ℕ) : ℝ :=
  bit (3*K) * w (3*K) + bit (3*K+1) * w (3*K+1) + bit (3*K+2) * w (3*K+2)
private noncomputable def actualPrefix (bit : ℕ → ℝ) (K : ℕ) : ℝ :=
  ∑ j ∈ Finset.range K, block bit j
private noncomputable def targetPrefix (K : ℕ) : ℝ :=
  ∑ j ∈ Finset.range K, w (3*j)
private def prefixExact (bit : ℕ → ℝ) (K : ℕ) : Prop :=
  ∀ j < K, bit (3*j) = 1 ∧ bit (3*j+1) = 0 ∧ bit (3*j+2) = 0

private lemma actualPrefix_succ (bit : ℕ → ℝ) (K : ℕ) :
    actualPrefix bit (K+1) = actualPrefix bit K + block bit K := by
  unfold actualPrefix
  exact Finset.sum_range_succ (fun j => block bit j) K

private lemma targetPrefix_succ (K : ℕ) :
    targetPrefix (K+1) = targetPrefix K + w (3*K) := by
  unfold targetPrefix
  exact Finset.sum_range_succ (fun j => w (3*j)) K

private lemma tail_succ (K : ℕ) : tail K = w (3*K) + tail (K+1) := by
  unfold tail w
  ring_nf

private lemma tail_succ_le_w2 (K : ℕ) : tail (K+1) ≤ w (3*K+2) := by
  unfold tail w
  rw [show 3 * (K + 1) + 1 = (3 * K + 2 + 1) + 1 by omega]
  rw [pow_add]
  have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ (3 * K + 2 + 1) := by positivity
  nlinarith

private lemma tail_succ_le_w1 (K : ℕ) : tail (K+1) ≤ w (3*K+1) := by
  unfold tail w
  rw [show 3 * (K + 1) + 1 = (3 * K + 1 + 1) + 2 by omega]
  rw [pow_add]
  have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ (3 * K + 1 + 1) := by positivity
  nlinarith

private lemma w_nonneg (i : ℕ) : 0 ≤ w i := by
  unfold w
  positivity

private lemma actual_eq_target_of_prefix {bit : ℕ → ℝ} {K : ℕ}
    (hp : prefixExact bit K) : actualPrefix bit K = targetPrefix K := by
  unfold actualPrefix targetPrefix
  apply Finset.sum_congr rfl
  intro j hj
  have h := hp j (Finset.mem_range.mp hj)
  simp [block, h.1, h.2.1, h.2.2]

private lemma prefixExact_succ {bit : ℕ → ℝ} {K : ℕ}
    (hp : prefixExact bit K)
    (h0 : bit (3*K) = 1) (h1 : bit (3*K+1) = 0) (h2 : bit (3*K+2) = 0) :
    prefixExact bit (K+1) := by
  intro j hj
  by_cases hjK : j < K
  · exact hp j hjK
  · have hjeq : j = K := by omega
    subst hjeq
    exact ⟨h0, h1, h2⟩

private lemma prefix_invariant {bit : ℕ → ℝ}
    (hbit : ∀ i, bit i = 0 ∨ bit i = 1)
    (hnext : ∀ K, prefixExact bit K → bit (3*K) = 1) :
    ∀ K, prefixExact bit K ∨ targetPrefix K + tail K ≤ actualPrefix bit K
  | 0 => by
      left
      intro j hj
      omega
  | K+1 => by
      rcases prefix_invariant hbit hnext K with hp | hle
      · have h0 : bit (3*K) = 1 := hnext K hp
        rcases hbit (3*K+1) with h1zero | h1one
        · rcases hbit (3*K+2) with h2zero | h2one
          · left
            exact prefixExact_succ hp h0 h1zero h2zero
          · right
            have hprev := actual_eq_target_of_prefix hp
            have htail := tail_succ_le_w2 K
            rw [actualPrefix_succ, targetPrefix_succ, hprev]
            unfold block
            rw [h0, h1zero, h2one]
            nlinarith
        · right
          have hprev := actual_eq_target_of_prefix hp
          have htail := tail_succ_le_w1 K
          have h2nonneg : 0 ≤ bit (3*K+2) * w (3*K+2) := by
            rcases hbit (3*K+2) with h2zero | h2one
            · rw [h2zero]
              simp
            · rw [h2one]
              simpa using w_nonneg (3*K+2)
          rw [actualPrefix_succ, targetPrefix_succ, hprev]
          unfold block
          rw [h0, h1one]
          nlinarith
      · right
        have htail_eq := tail_succ K
        rw [actualPrefix_succ, targetPrefix_succ]
        have hblock_nonneg : 0 ≤ block bit K := by
          unfold block
          rcases hbit (3*K) with h0 | h0 <;>
          rcases hbit (3*K+1) with h1 | h1 <;>
          rcases hbit (3*K+2) with h2 | h2 <;>
          rw [h0, h1, h2] <;>
          simp only [zero_mul, one_mul, zero_add] <;>
          nlinarith [w_nonneg (3*K), w_nonneg (3*K+1), w_nonneg (3*K+2)]
        nlinarith

private lemma target_le_actual {bit : ℕ → ℝ}
    (hbit : ∀ i, bit i = 0 ∨ bit i = 1)
    (hnext : ∀ K, prefixExact bit K → bit (3*K) = 1) (K : ℕ) :
    targetPrefix K ≤ actualPrefix bit K := by
  rcases prefix_invariant hbit hnext K with hp | hle
  · rw [actual_eq_target_of_prefix hp]
  · have ht : 0 ≤ tail K := by unfold tail w; positivity
    linarith

private noncomputable def parityBit (x : ℝ) (i : ℕ) : ℝ :=
  if Even (⌊(((i+1 : ℕ) : ℝ) * x)⌋ : ℤ) then 1 else 0
private lemma parityBit_eq_one {x : ℝ} {i : ℕ} :
    parityBit x i = 1 ↔ Even (⌊(((i+1 : ℕ) : ℝ) * x)⌋ : ℤ) := by
  unfold parityBit
  by_cases h : Even (⌊(((i+1 : ℕ) : ℝ) * x)⌋ : ℤ)
  · simp
  · simp

private lemma parityBit_eq_zero {x : ℝ} {i : ℕ} :
    parityBit x i = 0 ↔ ¬ Even (⌊(((i+1 : ℕ) : ℝ) * x)⌋ : ℤ) := by
  unfold parityBit
  by_cases h : Even (⌊(((i+1 : ℕ) : ℝ) * x)⌋ : ℤ)
  · simp
  · simp

private lemma floor_one_mul_eq_zero {x : ℝ} (hx : x ∈ Set.Ico (0:ℝ) 1) :
    (⌊((1 : ℕ) : ℝ) * x⌋ : ℤ) = 0 := by
  rw [Int.floor_eq_iff]
  simp only [Nat.cast_one, one_mul, Int.cast_zero]
  simpa [Set.mem_Ico] using hx

private lemma odd_eq_two_mul_add_one_of_bounds (z : ℤ) (K : ℕ) (hzodd : Odd z)
    (hlo : 2 * (K : ℤ) ≤ z) (hhi : z ≤ 2 * (K : ℤ) + 1) :
    z = 2 * (K : ℤ) + 1 := by
  obtain ⟨m, hm⟩ := hzodd
  omega

private lemma floor_values_of_prefix {x : ℝ} (hx : x ∈ Set.Ico (0:ℝ) 1) :
    ∀ K, prefixExact (parityBit x) K →
      ∀ j < K,
        (⌊(((3*j+1 : ℕ) : ℝ) * x)⌋ : ℤ) = (2*j : ℕ) ∧
        (⌊(((3*j+2 : ℕ) : ℝ) * x)⌋ : ℤ) = (2*j+1 : ℕ) ∧
        (⌊(((3*j+3 : ℕ) : ℝ) * x)⌋ : ℤ) = (2*j+1 : ℕ) := by
  intro K
  induction K with
  | zero =>
      intro hp j hj
      omega
  | succ K ih =>
      intro hp j hj
      by_cases hjK : j < K
      · exact ih (fun a ha => hp a (by omega)) j hjK
      · have hjeq : j = K := by omega
        subst j
        have hpK : prefixExact (parityBit x) K := fun a ha => hp a (by omega)
        have hprev := ih hpK
        have hfloor1 : (⌊(((3*K+1 : ℕ) : ℝ) * x)⌋ : ℤ) = (2*K : ℕ) := by
          cases K with
          | zero =>
              simpa using floor_one_mul_eq_zero hx
          | succ K' =>
              have hlast := hprev K' (by omega)
              have hbase := hprev 0 (by omega)
              have h2x : (1 : ℝ) ≤ 2 * x := by
                have hle := (Int.floor_eq_iff.mp hbase.2.1).1
                norm_num at hle ⊢
                exact hle
              have hlowprev := (Int.floor_eq_iff.mp hlast.2.1).1
              have hupprev := (Int.floor_eq_iff.mp hlast.2.2).2
              rw [Int.floor_eq_iff]
              constructor
              · norm_num at hlowprev ⊢
                nlinarith
              · norm_num at hupprev ⊢
                have hKpos : (0 : ℝ) < K' + 1 := by positivity
                nlinarith
        have hnot2 : ¬ Even (⌊(((3*K+2 : ℕ) : ℝ) * x)⌋ : ℤ) := by
          exact parityBit_eq_zero.mp (hp K (by omega)).2.1
        have hnot3 : ¬ Even (⌊(((3*K+3 : ℕ) : ℝ) * x)⌋ : ℤ) := by
          exact parityBit_eq_zero.mp (hp K (by omega)).2.2
        have hfloor2 : (⌊(((3*K+2 : ℕ) : ℝ) * x)⌋ : ℤ) = (2*K+1 : ℕ) := by
          have h1bounds := Int.floor_eq_iff.mp hfloor1
          have hlo_real : ((2*K : ℕ) : ℝ) ≤ (((3*K+2 : ℕ) : ℝ) * x) := by
            norm_num at h1bounds ⊢
            nlinarith [hx.1]
          have hlo : (2 * (K : ℤ)) ≤ (⌊(((3*K+2 : ℕ) : ℝ) * x)⌋ : ℤ) := by
            exact Int.le_floor.mpr (by norm_num at hlo_real ⊢; exact hlo_real)
          have hlt_real : (((3*K+2 : ℕ) : ℝ) * x) < ((2*K+2 : ℕ) : ℝ) := by
            norm_num at h1bounds ⊢
            nlinarith [hx.2]
          have hlt : (⌊(((3*K+2 : ℕ) : ℝ) * x)⌋ : ℤ) < (2 * (K : ℤ) + 2) := by
            exact Int.floor_lt.mpr (by norm_num at hlt_real ⊢; exact hlt_real)
          have hhi : (⌊(((3*K+2 : ℕ) : ℝ) * x)⌋ : ℤ) ≤ 2 * (K : ℤ) + 1 := by omega
          have hodd := Int.not_even_iff_odd.mp hnot2
          have hz := odd_eq_two_mul_add_one_of_bounds _ K hodd hlo hhi
          omega
        have hfloor3 : (⌊(((3*K+3 : ℕ) : ℝ) * x)⌋ : ℤ) = (2*K+1 : ℕ) := by
          have h2bounds := Int.floor_eq_iff.mp hfloor2
          have hlo_real : ((2*K+1 : ℕ) : ℝ) ≤ (((3*K+3 : ℕ) : ℝ) * x) := by
            norm_num at h2bounds ⊢
            nlinarith [hx.1]
          have hlo : (2 * (K : ℤ) + 1) ≤ (⌊(((3*K+3 : ℕ) : ℝ) * x)⌋ : ℤ) := by
            exact Int.le_floor.mpr (by norm_num at hlo_real ⊢; exact hlo_real)
          have hlt_real : (((3*K+3 : ℕ) : ℝ) * x) < ((2*K+3 : ℕ) : ℝ) := by
            norm_num at h2bounds ⊢
            nlinarith [hx.2]
          have hlt : (⌊(((3*K+3 : ℕ) : ℝ) * x)⌋ : ℤ) < (2 * (K : ℤ) + 3) := by
            exact Int.floor_lt.mpr (by norm_num at hlt_real ⊢; exact hlt_real)
          have hhi : (⌊(((3*K+3 : ℕ) : ℝ) * x)⌋ : ℤ) ≤ 2 * (K : ℤ) + 2 := by omega
          have hodd := Int.not_even_iff_odd.mp hnot3
          -- Odd and between 2K+1 and 2K+2, where 2K+2 is even.
          obtain ⟨m, hm⟩ := hodd
          have hz : (⌊(((3*K+3 : ℕ) : ℝ) * x)⌋ : ℤ) = 2 * (K : ℤ) + 1 := by omega
          omega
        exact ⟨hfloor1, hfloor2, hfloor3⟩

private lemma next_bit_one {x : ℝ} (hx : x ∈ Set.Ico (0:ℝ) 1) (K : ℕ)
    (hp : prefixExact (parityBit x) K) : parityBit x (3*K) = 1 := by
  rw [parityBit_eq_one]
  cases K with
  | zero =>
      rw [show 3 * 0 = 0 by norm_num]
      rw [show ((0 + 1 : ℕ) : ℝ) * x = ((1 : ℕ) : ℝ) * x by norm_num]
      rw [floor_one_mul_eq_zero hx]
      exact ⟨0, by ring⟩
  | succ K' =>
      have hvals := floor_values_of_prefix hx (K'+1) hp
      have hlast := hvals K' (by omega)
      have hbase := hvals 0 (by omega)
      have h2x : (1 : ℝ) ≤ 2 * x := by
        have hle := (Int.floor_eq_iff.mp hbase.2.1).1
        norm_num at hle ⊢
        exact hle
      have hlowprev := (Int.floor_eq_iff.mp hlast.2.1).1
      have hupprev := (Int.floor_eq_iff.mp hlast.2.2).2
      have hfloor : (⌊(((3*(K'+1)+1 : ℕ) : ℝ) * x)⌋ : ℤ) = (2*(K'+1) : ℕ) := by
        rw [Int.floor_eq_iff]
        constructor
        · norm_num at hlowprev ⊢
          nlinarith
        · norm_num at hupprev ⊢
          have hKpos : (0 : ℝ) < K' + 1 := by positivity
          nlinarith
      rw [show 3 * Nat.succ K' = 3 * (K' + 1) by omega]
      rw [hfloor]
      exact ⟨(K' + 1 : ℤ), by omega⟩



private noncomputable def seriesTerm (x : ℝ) (z : ℤ) : ℝ :=
  if 0 < z ∧ Even (⌊(z : ℝ) * x⌋ : ℤ) then 1 / (2 : ℝ) ^ z else 0

private lemma nat_weight_eq (n : ℕ) :
    1 / (2 : ℝ) ^ ((n : ℕ) : ℤ) = (1 / 2 : ℝ) ^ n := by
  simp [zpow_natCast, one_div, inv_pow]


private lemma seriesTerm_nonneg (x : ℝ) (z : ℤ) : 0 ≤ seriesTerm x z := by
  unfold seriesTerm
  split_ifs with h
  · positivity
  · rfl

private lemma seriesTerm_nat_succ (x : ℝ) (i : ℕ) :
    seriesTerm x ((i + 1 : ℕ) : ℤ) = parityBit x i * w i := by
  unfold seriesTerm parityBit w
  have hpos : (0 : ℤ) < ((i + 1 : ℕ) : ℤ) := by omega
  simp only [hpos, true_and]
  have harg : (((i + 1 : ℕ) : ℤ) : ℝ) * x = ((i + 1 : ℕ) : ℝ) * x := by norm_num
  rw [harg]
  change (if Even (⌊(((i+1 : ℕ) : ℝ) * x)⌋ : ℤ) then 1 / (2 : ℝ) ^ (((i+1 : ℕ) : ℤ)) else 0) =
    (if Even (⌊(((i+1 : ℕ) : ℝ) * x)⌋ : ℤ) then 1 else 0) * ((1 / 2 : ℝ) ^ (i+1))
  by_cases h : Even (⌊(((i+1 : ℕ) : ℝ) * x)⌋ : ℤ)
  · simp only [h, ite_true, one_mul]
    have hpoweq : (2 : ℝ) ^ (((i + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (i + 1) := by
      rw [zpow_natCast]
    rw [hpoweq]
    simp [one_div, inv_pow]
  · simp only [h, ite_false, zero_mul]


private lemma seriesTerm_neg_nat (x : ℝ) (i : ℕ) : seriesTerm x (-((i : ℕ) : ℤ)) = 0 := by
  unfold seriesTerm
  split_ifs with h
  · omega
  · rfl

private lemma seriesTerm_zero (x : ℝ) : seriesTerm x 0 = 0 := by
  unfold seriesTerm
  simp

private lemma summable_seriesTerm (x : ℝ) : Summable (seriesTerm x) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine Summable.of_nonneg_of_le (fun n => seriesTerm_nonneg x n) ?_ summable_geometric_two
    intro n
    unfold seriesTerm
    split_ifs with h
    · rw [nat_weight_eq]
    · positivity
  · simpa [seriesTerm_neg_nat] using summable_zero

private lemma tsum_seriesTerm_eq_nat (x : ℝ) :
    (∑' z : ℤ, seriesTerm x z) = ∑' i : ℕ, parityBit x i * w i := by
  have hs := summable_seriesTerm x
  rw [tsum_int_eq_zero_add_tsum_pnat hs]
  simp [seriesTerm_zero, seriesTerm_neg_nat]
  rw [show (∑' (n : ℕ+), seriesTerm x ↑↑n) = ∑' (i : ℕ), seriesTerm x ((i + 1 : ℕ) : ℤ) by
    simpa using (tsum_pnat_eq_tsum_succ (f := fun n : ℕ => seriesTerm x (n : ℤ)))]
  apply tsum_congr
  intro i
  simpa using seriesTerm_nat_succ x i

private noncomputable def natPrefix (bit : ℕ → ℝ) (K : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (3*K), bit i * w i

private lemma natPrefix_succ (bit : ℕ → ℝ) (K : ℕ) :
    natPrefix bit (K+1) = natPrefix bit K + block bit K := by
  unfold natPrefix block
  rw [show 3 * (K + 1) = 3 * K + 3 by omega]
  rw [show 3 * K + 3 = (3 * K + 2) + 1 by omega]
  rw [Finset.sum_range_succ]
  rw [show 3 * K + 2 = (3 * K + 1) + 1 by omega]
  rw [Finset.sum_range_succ]
  rw [show 3 * K + 1 = (3 * K) + 1 by omega]
  rw [Finset.sum_range_succ]
  ring


private lemma natPrefix_eq_actualPrefix (bit : ℕ → ℝ) (K : ℕ) :
    natPrefix bit K = actualPrefix bit K := by
  induction K with
  | zero => simp [natPrefix, actualPrefix]
  | succ K ih =>
      rw [natPrefix_succ, actualPrefix_succ, ih]

private lemma target_le_natPrefix {bit : ℕ → ℝ}
    (hbit : ∀ i, bit i = 0 ∨ bit i = 1)
    (hnext : ∀ K, prefixExact bit K → bit (3*K) = 1) (K : ℕ) :
    targetPrefix K ≤ natPrefix bit K := by
  rw [natPrefix_eq_actualPrefix]
  exact target_le_actual hbit hnext K

private lemma tail_eq_geom (K : ℕ) : tail K = (4 / 7 : ℝ) * (1 / 8 : ℝ) ^ K := by
  unfold tail w
  rw [show 3*K + 1 = 1 + 3*K by omega]
  rw [pow_add]
  rw [show (1 / 2 : ℝ) ^ (3*K) = ((1 / 2 : ℝ)^3)^K by rw [← pow_mul]]
  norm_num
  ring

private lemma tendsto_tail_zero : Filter.Tendsto (fun K : ℕ => tail K) Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun K : ℕ => (1 / 8 : ℝ) ^ K) Filter.atTop (nhds 0) := by
    exact tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  convert hpow.const_mul (4 / 7 : ℝ) using 1
  · ext K
    exact tail_eq_geom K
  · simp

private lemma target_add_tail (K : ℕ) : targetPrefix K + tail K = (4 / 7 : ℝ) := by
  induction K with
  | zero =>
      simp [targetPrefix, tail, w]
      norm_num
  | succ K ih =>
      rw [targetPrefix_succ]
      have ht := tail_succ K
      linarith

private lemma summable_nat_bits (x : ℝ) : Summable (fun i : ℕ => parityBit x i * w i) := by
  have hgeom : Summable (fun i : ℕ => w i) := by
    unfold w
    simpa using ((summable_nat_add_iff (f := fun n : ℕ => (1 / 2 : ℝ) ^ n) 1).2 summable_geometric_two)
  refine Summable.of_nonneg_of_le (fun i => ?_) ?_ hgeom
  · unfold parityBit
    split_ifs <;> simp [w]
  · intro i
    unfold parityBit
    split_ifs <;> simp [w]

private lemma natPrefix_le_tsum (x : ℝ) (K : ℕ) :
    natPrefix (parityBit x) K ≤ ∑' i : ℕ, parityBit x i * w i := by
  exact (summable_nat_bits x).sum_le_tsum (Finset.range (3*K)) (by
    intro i hi
    unfold parityBit
    split_ifs <;> simp [w])

private lemma f_eq_tsum_nat
    (S : ℝ → Set ℤ) (f : ℝ → ℝ)
    (hS : S = fun (x : ℝ) ↦ {n : ℤ | n > 0 ∧ Even ⌊n * x⌋})
    (hf : f = fun (x : ℝ) ↦ ∑' n : S x, 1 / 2 ^ (n : ℤ))
    (x : ℝ) : f x = ∑' i : ℕ, parityBit x i * w i := by
  subst f
  change (∑' n : S x, (1 : ℝ) / (2 : ℝ) ^ ((n : ℤ) : ℤ)) = ∑' i : ℕ, parityBit x i * w i
  rw [show (∑' n : S x, (1 : ℝ) / (2 : ℝ) ^ ((n : ℤ) : ℤ)) =
      ∑' z : ℤ, (S x).indicator (fun z : ℤ => (1 : ℝ) / (2 : ℝ) ^ z) z by
    exact tsum_subtype (S x) (fun z : ℤ => (1 : ℝ) / (2 : ℝ) ^ z)]
  trans ∑' z : ℤ, seriesTerm x z
  · apply tsum_congr
    intro z
    have hmem : z ∈ S x ↔ 0 < z ∧ Even (⌊(z : ℝ) * x⌋ : ℤ) := by
      subst S
      simp [mul_comm]
    by_cases hz : 0 < z ∧ Even (⌊(z : ℝ) * x⌋ : ℤ)
    · have hzmem : z ∈ S x := hmem.mpr hz
      simp [Set.indicator_of_mem hzmem, seriesTerm, hz]
    · have hznmem : z ∉ S x := fun h => hz ((hmem.mp h))
      simp [Set.indicator_of_notMem hznmem, seriesTerm, hz]
  · exact tsum_seriesTerm_eq_nat x

private lemma lower_bound_f
    (S : ℝ → Set ℤ) (f : ℝ → ℝ)
    (hS : S = fun (x : ℝ) ↦ {n : ℤ | n > 0 ∧ Even ⌊n * x⌋})
    (hf : f = fun (x : ℝ) ↦ ∑' n : S x, 1 / 2 ^ (n : ℤ))
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (4 / 7 : ℝ) ≤ f x := by
  have hfx := f_eq_tsum_nat S f hS hf x
  have hprefix : ∀ K, targetPrefix K ≤ f x := by
    intro K
    have hbit : ∀ i, parityBit x i = 0 ∨ parityBit x i = 1 := by
      intro i
      unfold parityBit
      split_ifs <;> simp
    have hnext : ∀ K, prefixExact (parityBit x) K → parityBit x (3*K) = 1 := by
      intro K hp
      exact next_bit_one hx K hp
    have htarget := target_le_natPrefix hbit hnext K
    have hnat := natPrefix_le_tsum x K
    rw [hfx]
    linarith
  have hseq_le : ∀ᶠ K in Filter.atTop, (4 / 7 : ℝ) - tail K ≤ f x := by
    filter_upwards [] with K
    have ht := hprefix K
    have htailid := target_add_tail K
    linarith
  have hlim : Filter.Tendsto (fun K : ℕ => (4 / 7 : ℝ) - tail K) Filter.atTop (nhds (4 / 7 : ℝ)) := by
    simpa using tendsto_const_nhds.sub tendsto_tail_zero
  exact le_of_tendsto hlim hseq_le

private noncomputable def nearTwoThird (K : ℕ) : ℝ :=
  (2 / 3 : ℝ) - 1 / (9 * (K + 1 : ℝ))

private lemma nearTwoThird_mem_Ico (K : ℕ) : nearTwoThird K ∈ Set.Ico (0 : ℝ) 1 := by
  unfold nearTwoThird
  have hδpos : 0 < (1 / (9 * (K + 1 : ℝ)) : ℝ) := by positivity
  have hδle : (1 / (9 * (K + 1 : ℝ)) : ℝ) ≤ 1 / 9 := by
    have hdenpos1 : 0 < (9 : ℝ) := by norm_num
    have hdenpos2 : 0 < 9 * (K + 1 : ℝ) := by positivity
    rw [one_div_le_one_div hdenpos2 hdenpos1]
    nlinarith [show (0 : ℝ) ≤ K by positivity]
  constructor <;> nlinarith


private lemma nearTwoThird_prefix (K : ℕ) : prefixExact (parityBit (nearTwoThird K)) K := by
  intro j hj
  let δ : ℝ := 1 / (9 * (K + 1 : ℝ))
  have hxdef : nearTwoThird K = (2 / 3 : ℝ) - δ := rfl
  have hδpos : 0 < δ := by unfold δ; positivity
  have hjle : (j : ℝ) + 1 ≤ K := by exact_mod_cast Nat.succ_le_of_lt hj
  have hdenpos : 0 < 9 * (K + 1 : ℝ) := by positivity
  have hprod1 : (3 * (j : ℝ) + 1) * δ ≤ 2 / 3 := by
    unfold δ
    rw [show (3 * (j : ℝ) + 1) * (1 / (9 * (K + 1 : ℝ))) =
        (3 * (j : ℝ) + 1) / (9 * (K + 1 : ℝ)) by ring]
    rw [div_le_iff₀ hdenpos]
    nlinarith
  have hprod2 : (3 * (j : ℝ) + 2) * δ ≤ 1 / 3 := by
    unfold δ
    rw [show (3 * (j : ℝ) + 2) * (1 / (9 * (K + 1 : ℝ))) =
        (3 * (j : ℝ) + 2) / (9 * (K + 1 : ℝ)) by ring]
    rw [div_le_iff₀ hdenpos]
    nlinarith
  have hprod3 : (3 * (j : ℝ) + 3) * δ ≤ 1 := by
    unfold δ
    rw [show (3 * (j : ℝ) + 3) * (1 / (9 * (K + 1 : ℝ))) =
        (3 * (j : ℝ) + 3) / (9 * (K + 1 : ℝ)) by ring]
    rw [div_le_iff₀ hdenpos]
    nlinarith
  have hprodpos1 : 0 < (3 * (j : ℝ) + 1) * δ := by positivity
  have hprodpos2 : 0 < (3 * (j : ℝ) + 2) * δ := by positivity
  have hprodpos3 : 0 < (3 * (j : ℝ) + 3) * δ := by positivity
  have hfloor1 : (⌊(((3*j+1 : ℕ) : ℝ) * nearTwoThird K)⌋ : ℤ) = (2*j : ℕ) := by
    rw [Int.floor_eq_iff]
    rw [hxdef]
    constructor <;> norm_num <;> nlinarith [hprod1, hprodpos1]
  have hfloor2 : (⌊(((3*j+2 : ℕ) : ℝ) * nearTwoThird K)⌋ : ℤ) = (2*j+1 : ℕ) := by
    rw [Int.floor_eq_iff]
    rw [hxdef]
    constructor <;> norm_num <;> nlinarith [hprod2, hprodpos2]
  have hfloor3 : (⌊(((3*j+3 : ℕ) : ℝ) * nearTwoThird K)⌋ : ℤ) = (2*j+1 : ℕ) := by
    rw [Int.floor_eq_iff]
    rw [hxdef]
    constructor <;> norm_num <;> nlinarith [hprod3, hprodpos3]
  constructor
  · rw [parityBit_eq_one]
    rw [hfloor1]
    exact ⟨(j : ℤ), by omega⟩
  constructor
  · rw [parityBit_eq_zero]
    rw [hfloor2]
    intro h
    obtain ⟨m, hm⟩ := h
    omega
  · rw [parityBit_eq_zero]
    rw [hfloor3]
    intro h
    obtain ⟨m, hm⟩ := h
    omega


private lemma tsum_w_nat_add (K : ℕ) :
    (∑' i : ℕ, w (i + 3*K)) = 2 * w (3*K) := by
  unfold w
  simp_rw [show ∀ i : ℕ, i + 3 * K + 1 = (3 * K + 1) + i by intro i; omega]
  simp_rw [pow_add]
  rw [tsum_mul_left]
  rw [tsum_geometric_two]
  ring

private lemma upper_bound_near
    (S : ℝ → Set ℤ) (f : ℝ → ℝ)
    (hS : S = fun (x : ℝ) ↦ {n : ℤ | n > 0 ∧ Even ⌊n * x⌋})
    (hf : f = fun (x : ℝ) ↦ ∑' n : S x, 1 / 2 ^ (n : ℤ))
    (K : ℕ) :
    f (nearTwoThird K) ≤ (4 / 7 : ℝ) + 2 * w (3*K) := by
  let x := nearTwoThird K
  have hfx := f_eq_tsum_nat S f hS hf x
  have hs := summable_nat_bits x
  have hsplit := (hs.sum_add_tsum_nat_add (3*K)).symm
  have hgeom_tail : Summable (fun i : ℕ => w (i + 3*K)) := by
    unfold w
    simpa using! ((summable_nat_add_iff (f := fun n : ℕ => (1 / 2 : ℝ) ^ n) (3*K+1)).2 summable_geometric_two)
  have hbits_tail : Summable (fun i : ℕ => parityBit x (i + 3*K) * w (i + 3*K)) := by
    refine Summable.of_nonneg_of_le (fun i => ?_) ?_ hgeom_tail
    · unfold parityBit
      split_ifs <;> simp [w]
    · intro i
      unfold parityBit
      split_ifs <;> simp [w]
  have htail_le : (∑' i : ℕ, parityBit x (i + 3*K) * w (i + 3*K)) ≤
      ∑' i : ℕ, w (i + 3*K) := by
    exact Summable.tsum_le_tsum (fun i => by
      unfold parityBit
      split_ifs <;> simp [w]) hbits_tail hgeom_tail
  have hprefixeq : natPrefix (parityBit x) K = targetPrefix K := by
    rw [natPrefix_eq_actualPrefix]
    exact actual_eq_target_of_prefix (nearTwoThird_prefix K)
  rw [hfx]
  calc
    (∑' i : ℕ, parityBit x i * w i)
        = natPrefix (parityBit x) K + ∑' i : ℕ, parityBit x (i + 3*K) * w (i + 3*K) := by
          simpa [natPrefix] using hsplit
    _ ≤ targetPrefix K + ∑' i : ℕ, w (i + 3*K) := by linarith
    _ = targetPrefix K + 2 * w (3*K) := by rw [tsum_w_nat_add]
    _ ≤ (4 / 7 : ℝ) + 2 * w (3*K) := by
      have htail_nonneg : 0 ≤ tail K := by unfold tail w; positivity
      have htailid := target_add_tail K
      linarith

private lemma tendsto_upper_error_zero :
    Filter.Tendsto (fun K : ℕ => (2 : ℝ) * w (3*K)) Filter.atTop (nhds 0) := by
  have htaillim := tendsto_tail_zero
  have hrel : ∀ K, (2 : ℝ) * w (3*K) = (7 / 4 : ℝ) * tail K := by
    intro K
    unfold tail
    ring
  convert htaillim.const_mul (7 / 4 : ℝ) using 1
  · ext K
    exact hrel K
  · simp

noncomputable abbrev putnam_2015_a4_solution : ℝ := 4 / 7
-- 4 / 7
/--
For each real number $x$, let
\[
f(x) = \sum_{n\in S_x} \frac{1}{2^n},
\]
where $S_x$ is the set of positive integers $n$ for which $\lfloor nx \rfloor$ is even. What is the largest real number $L$ such that $f(x) \geq L$ for all $x \in [0,1)$? (As usual, $\lfloor z \rfloor$ denotes the greatest integer less than or equal to $z$.)
-/
theorem putnam_2015_a4
(S : ℝ → Set ℤ)
(f : ℝ → ℝ)
(p : ℝ → Prop)
(hS : S = fun (x : ℝ) ↦ {n : ℤ | n > 0 ∧ Even ⌊n * x⌋})
(hf : f = fun (x : ℝ) ↦ ∑' n : S x, 1 / 2 ^ (n : ℤ))
(hp : ∀ l, p l ↔ ∀ x ∈ Set.Ico 0 1, f x ≥ l)
: IsGreatest {l : ℝ | p l} putnam_2015_a4_solution := by
  constructor
  · change p putnam_2015_a4_solution
    rw [(hp putnam_2015_a4_solution)]
    intro x hx
    simpa [putnam_2015_a4_solution] using lower_bound_f S f hS hf hx
  · intro y hy
    have hy_lb : ∀ x ∈ Set.Ico (0 : ℝ) 1, f x ≥ y := (hp y).mp hy
    have hle_seq : ∀ K : ℕ, y ≤ (4 / 7 : ℝ) + 2 * w (3*K) := by
      intro K
      have hxmem := nearTwoThird_mem_Ico K
      have hyx := hy_lb (nearTwoThird K) hxmem
      have hupper := upper_bound_near S f hS hf K
      linarith
    have hlim : Filter.Tendsto (fun K : ℕ => (4 / 7 : ℝ) + 2 * w (3*K)) Filter.atTop (nhds (4 / 7 : ℝ)) := by
      simpa using tendsto_const_nhds.add tendsto_upper_error_zero
    have hy_le : y ≤ (4 / 7 : ℝ) := ge_of_tendsto hlim (by
      filter_upwards [] with K
      exact hle_seq K)
    simpa [putnam_2015_a4_solution] using hy_le
