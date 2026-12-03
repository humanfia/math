import Mathlib

private lemma putnam_2003_a1_mono_from_adjacent {a : ℕ → ℤ} {k i j : ℕ}
    (hmono : ∀ t : Fin (k - 1), a t ≤ a (t + 1))
    (hij : i ≤ j) (hj : j < k) : a i ≤ a j := by
  induction j generalizing i with
  | zero =>
      have hi0 : i = 0 := by omega
      simp [hi0]
  | succ j ih =>
      by_cases hi : i = j + 1
      · simp [hi]
      · have hij' : i ≤ j := by omega
        have hjk : j < k - 1 := by omega
        exact le_trans (ih hij' (by omega)) (by simpa using hmono ⟨j, hjk⟩)

private lemma putnam_2003_a1_value_cases {a : ℕ → ℤ} {k i : ℕ}
    (hk : 0 < k)
    (hmono : ∀ t : Fin (k - 1), a t ≤ a (t + 1))
    (hlast : a (k - 1) ≤ a 0 + 1)
    (hi : i < k) : a i = a 0 ∨ a i = a 0 + 1 := by
  have hlow : a 0 ≤ a i := putnam_2003_a1_mono_from_adjacent hmono (Nat.zero_le i) hi
  have hlelast : a i ≤ a (k - 1) := by
    exact putnam_2003_a1_mono_from_adjacent hmono (by omega) (by omega)
  have hhigh : a i ≤ a 0 + 1 := le_trans hlelast hlast
  omega

private lemma putnam_2003_a1_length_le_sum_nat {n k : ℕ} {a : ℕ → ℤ}
    (hsum : (∑ i : Fin k, a i) = (n : ℤ))
    (hpos : ∀ i : Fin k, a i > 0) : k ≤ n := by
  have hone : ∀ i : Fin k, (1 : ℤ) ≤ a i := by
    intro i
    have := hpos i
    omega
  have hle : (∑ _i : Fin k, (1 : ℤ)) ≤ ∑ i : Fin k, a i := by
    exact Finset.sum_le_sum (by intro i _hi; exact hone i)
  have hki : (k : ℤ) ≤ (n : ℤ) := by
    simpa [hsum] using hle
  exact_mod_cast hki

private lemma putnam_2003_a1_length_unique {a : ℕ → ℤ} {k l : ℕ}
    (hposk : ∀ i : Fin k, a i > 0)
    (htailk : ∀ i ≥ k, a i = 0)
    (hposl : ∀ i : Fin l, a i > 0)
    (htaill : ∀ i ≥ l, a i = 0) : k = l := by
  have hnotkl : ¬ k < l := by
    intro hkl
    have hp : a k > 0 := by simpa using hposl ⟨k, hkl⟩
    have hz : a k = 0 := htailk k (le_rfl)
    omega
  have hnotlk : ¬ l < k := by
    intro hlk
    have hp : a l > 0 := by simpa using hposk ⟨l, hlk⟩
    have hz : a l = 0 := htaill l (le_rfl)
    omega
  omega

private lemma putnam_2003_a1_first_eq_of_same_length_sum {a b : ℕ → ℤ} {k : ℕ}
    (hk : 0 < k)
    (hmonoA : ∀ t : Fin (k - 1), a t ≤ a (t + 1))
    (hlastA : a (k - 1) ≤ a 0 + 1)
    (hmonoB : ∀ t : Fin (k - 1), b t ≤ b (t + 1))
    (hlastB : b (k - 1) ≤ b 0 + 1)
    (hsum : (∑ i : Fin k, a i) = ∑ i : Fin k, b i) : a 0 = b 0 := by
  have hnotlt : ¬ a 0 < b 0 := by
    intro hlt
    have hle_all : ∀ i : Fin k, a i ≤ b i := by
      intro i
      have ha := putnam_2003_a1_value_cases hk hmonoA hlastA i.2
      have hb_low : b 0 ≤ b i :=
        putnam_2003_a1_mono_from_adjacent hmonoB (Nat.zero_le i.1) i.2
      rcases ha with ha | ha <;> omega
    have hlt_sum : (∑ i : Fin k, a i) < ∑ i : Fin k, b i := by
      refine Finset.sum_lt_sum ?_ ?_
      · intro i _hi
        exact hle_all i
      · refine ⟨⟨0, hk⟩, by simp, ?_⟩
        simpa using hlt
    exact (ne_of_lt hlt_sum) hsum
  have hnotgt : ¬ b 0 < a 0 := by
    intro hlt
    have hle_all : ∀ i : Fin k, b i ≤ a i := by
      intro i
      have hb := putnam_2003_a1_value_cases hk hmonoB hlastB i.2
      have ha_low : a 0 ≤ a i :=
        putnam_2003_a1_mono_from_adjacent hmonoA (Nat.zero_le i.1) i.2
      rcases hb with hb | hb <;> omega
    have hlt_sum : (∑ i : Fin k, b i) < ∑ i : Fin k, a i := by
      refine Finset.sum_lt_sum ?_ ?_
      · intro i _hi
        exact hle_all i
      · refine ⟨⟨0, hk⟩, by simp, ?_⟩
        simpa using hlt
    exact (ne_of_lt hlt_sum) hsum.symm
  omega

private lemma putnam_2003_a1_fixed_length_unique_aux {a b : ℕ → ℤ} {k : ℕ}
    (hk : 0 < k)
    (hmonoA : ∀ t : Fin (k - 1), a t ≤ a (t + 1))
    (hlastA : a (k - 1) ≤ a 0 + 1)
    (hmonoB : ∀ t : Fin (k - 1), b t ≤ b (t + 1))
    (hlastB : b (k - 1) ≤ b 0 + 1)
    (hfirst : a 0 = b 0)
    (hsum : (∑ i : Fin k, a i) = ∑ i : Fin k, b i) :
    ∀ i < k, a i = b i := by
  induction k with
  | zero => omega
  | succ l ih =>
      by_cases hl0 : l = 0
      · intro i hi
        have hi0 : i = 0 := by omega
        simp [hi0, hfirst]
      · have hlpos : 0 < l := by omega
        have hkfull : 0 < l + 1 := by omega
        have hlast_eq : a l = b l := by
          have ha_case :=
            putnam_2003_a1_value_cases hkfull hmonoA hlastA (by omega : l < l + 1)
          have hb_case :=
            putnam_2003_a1_value_cases hkfull hmonoB hlastB (by omega : l < l + 1)
          have hnotlt : ¬ a l < b l := by
            intro hlt
            have hal : a l = a 0 := by
              rcases ha_case with ha | ha <;> rcases hb_case with hb | hb <;> omega
            have hle_all : ∀ i : Fin (l + 1), a i ≤ b i := by
              intro i
              have hai : a i ≤ a l :=
                putnam_2003_a1_mono_from_adjacent (a := a) (k := l + 1) (i := i)
                  (j := l) hmonoA (by omega) (by omega)
              have hbi : b 0 ≤ b i :=
                putnam_2003_a1_mono_from_adjacent (a := b) (k := l + 1) (i := 0)
                  (j := i) hmonoB (Nat.zero_le i.1) i.2
              omega
            have hlt_sum : (∑ i : Fin (l + 1), a i) < ∑ i : Fin (l + 1), b i := by
              refine Finset.sum_lt_sum ?_ ?_
              · intro i _hi
                exact hle_all i
              · refine ⟨⟨l, by omega⟩, by simp, ?_⟩
                simpa using hlt
            exact (ne_of_lt hlt_sum) hsum
          have hnotgt : ¬ b l < a l := by
            intro hlt
            have hbl : b l = b 0 := by
              rcases hb_case with hb | hb <;> rcases ha_case with ha | ha <;> omega
            have hle_all : ∀ i : Fin (l + 1), b i ≤ a i := by
              intro i
              have hbi : b i ≤ b l :=
                putnam_2003_a1_mono_from_adjacent (a := b) (k := l + 1) (i := i)
                  (j := l) hmonoB (by omega) (by omega)
              have hai : a 0 ≤ a i :=
                putnam_2003_a1_mono_from_adjacent (a := a) (k := l + 1) (i := 0)
                  (j := i) hmonoA (Nat.zero_le i.1) i.2
              omega
            have hlt_sum : (∑ i : Fin (l + 1), b i) < ∑ i : Fin (l + 1), a i := by
              refine Finset.sum_lt_sum ?_ ?_
              · intro i _hi
                exact hle_all i
              · refine ⟨⟨l, by omega⟩, by simp, ?_⟩
                simpa using hlt
            exact (ne_of_lt hlt_sum) hsum.symm
          omega
        have hsumA_split :
            (∑ i : Fin (l + 1), a i) = (∑ i : Fin l, a i) + a l := by
          simpa using (Fin.sum_univ_castSucc (fun i : Fin (l + 1) => a i))
        have hsumB_split :
            (∑ i : Fin (l + 1), b i) = (∑ i : Fin l, b i) + b l := by
          simpa using (Fin.sum_univ_castSucc (fun i : Fin (l + 1) => b i))
        have hsum_prefix : (∑ i : Fin l, a i) = ∑ i : Fin l, b i := by
          omega
        have hmonoA' : ∀ t : Fin (l - 1), a t ≤ a (t + 1) := by
          intro t
          have ht : (t : ℕ) < l := by omega
          simpa using hmonoA ⟨t, ht⟩
        have hmonoB' : ∀ t : Fin (l - 1), b t ≤ b (t + 1) := by
          intro t
          have ht : (t : ℕ) < l := by omega
          simpa using hmonoB ⟨t, ht⟩
        have hlastA' : a (l - 1) ≤ a 0 + 1 := by
          have hle : a (l - 1) ≤ a l :=
            putnam_2003_a1_mono_from_adjacent (a := a) (k := l + 1) (i := l - 1)
              (j := l) hmonoA (by omega) (by omega)
          exact le_trans hle hlastA
        have hlastB' : b (l - 1) ≤ b 0 + 1 := by
          have hle : b (l - 1) ≤ b l :=
            putnam_2003_a1_mono_from_adjacent (a := b) (k := l + 1) (i := l - 1)
              (j := l) hmonoB (by omega) (by omega)
          exact le_trans hle hlastB
        have hprefix := ih hlpos hmonoA' hlastA' hmonoB' hlastB' hsum_prefix
        intro i hi
        by_cases hil : i = l
        · simp [hil, hlast_eq]
        · exact hprefix i (by omega)

private lemma putnam_2003_a1_fixed_length_unique {a b : ℕ → ℤ} {n k : ℕ}
    (hk : 0 < k)
    (hsumA : (∑ i : Fin k, a i) = (n : ℤ))
    (hmonoA : ∀ t : Fin (k - 1), a t ≤ a (t + 1))
    (hlastA : a (k - 1) ≤ a 0 + 1)
    (htailA : ∀ i ≥ k, a i = 0)
    (hsumB : (∑ i : Fin k, b i) = (n : ℤ))
    (hmonoB : ∀ t : Fin (k - 1), b t ≤ b (t + 1))
    (hlastB : b (k - 1) ≤ b 0 + 1)
    (htailB : ∀ i ≥ k, b i = 0) : a = b := by
  have hsum : (∑ i : Fin k, a i) = ∑ i : Fin k, b i := by rw [hsumA, hsumB]
  have hfirst :=
    putnam_2003_a1_first_eq_of_same_length_sum hk hmonoA hlastA hmonoB hlastB hsum
  have hinside :=
    putnam_2003_a1_fixed_length_unique_aux hk hmonoA hlastA hmonoB hlastB hfirst hsum
  funext i
  by_cases hi : i < k
  · exact hinside i hi
  · have ha0 : a i = 0 := htailA i (by omega)
    have hb0 : b i = 0 := htailB i (by omega)
    rw [ha0, hb0]

private def putnam_2003_a1_seq (n k : ℕ) : ℕ → ℤ :=
  fun i => if i < k then
    if i < k - n % k then (n / k : ℤ) else (n / k : ℤ) + 1
  else 0

private lemma putnam_2003_a1_range_filter_lt_card {c k : ℕ} (hck : c ≤ k) :
    ((Finset.range k).filter fun i => i < c).card = c := by
  have hfilter : ((Finset.range k).filter fun i => i < c) = Finset.range c := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilter, Finset.card_range]

private lemma putnam_2003_a1_range_filter_not_lt_card {c k : ℕ} (hck : c ≤ k) :
    ((Finset.range k).filter fun i => ¬ i < c).card = k - c := by
  have hadd := Finset.card_filter_add_card_filter_not (s := Finset.range k) (p := fun i => i < c)
  have hc : ((Finset.range k).filter fun i => i < c).card = c :=
    putnam_2003_a1_range_filter_lt_card hck
  have hr : (Finset.range k).card = k := Finset.card_range k
  omega

private lemma putnam_2003_a1_seq_sum {n k : ℕ} (hk : 0 < k) :
    (∑ i : Fin k, putnam_2003_a1_seq n k i) = (n : ℤ) := by
  let q := n / k
  let r := n % k
  let c := k - r
  have hrlt : r < k := by simpa [r] using Nat.mod_lt n hk
  have hcle : c ≤ k := by simp [c]
  have hc1 : ((Finset.range k).filter fun i => i < c).card = c :=
    putnam_2003_a1_range_filter_lt_card hcle
  have hc2 : ((Finset.range k).filter fun i => ¬ i < c).card = k - c :=
    putnam_2003_a1_range_filter_not_lt_card hcle
  have hsum_range :
      (∑ i ∈ Finset.range k, (if i < c then (q : ℤ) else (q : ℤ) + 1))
        = (c : ℤ) * q + ((k - c : ℕ) : ℤ) * (q + 1) := by
    rw [Finset.sum_ite]
    rw [Finset.sum_const, Finset.sum_const, hc1, hc2]
    simp
  have hfin : (∑ i : Fin k, putnam_2003_a1_seq n k i) =
      ∑ i ∈ Finset.range k, (if i < c then (q : ℤ) else (q : ℤ) + 1) := by
    rw [Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hik : i < k := by simpa using hi
    simp [putnam_2003_a1_seq, q, r, c, hik]
  have hkc : k - c = r := by omega
  have hcr : c + r = k := by omega
  have hnat : k * q + r = n := by
    simpa [q, r] using Nat.div_add_mod n k
  have hcalc : (c : ℤ) * q + ((k - c : ℕ) : ℤ) * (q + 1) = (n : ℤ) := by
    rw [hkc]
    calc
      (c : ℤ) * q + (r : ℤ) * (q + 1) =
          ((c : ℤ) + (r : ℤ)) * q + r := by ring
      _ = ((c + r : ℕ) : ℤ) * q + r := by norm_num
      _ = (k : ℤ) * q + r := by rw [hcr]
      _ = (n : ℤ) := by exact_mod_cast hnat
  exact hfin.trans (hsum_range.trans hcalc)

private lemma putnam_2003_a1_seq_pos {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    ∀ i : Fin k, putnam_2003_a1_seq n k i > 0 := by
  intro i
  have hqpos : 0 < n / k := Nat.div_pos hkn hk
  have hik : (i : ℕ) < k := i.2
  simp [putnam_2003_a1_seq, hik]
  split_ifs <;> omega

private lemma putnam_2003_a1_seq_mono {n k : ℕ} :
    ∀ i : Fin (k - 1), putnam_2003_a1_seq n k i ≤ putnam_2003_a1_seq n k (i + 1) := by
  intro i
  by_cases hk : k = 0
  · subst k
    exact Fin.elim0 i
  have hi : (i : ℕ) < k := by omega
  have his : (i : ℕ) + 1 < k := by omega
  simp [putnam_2003_a1_seq, hi, his]
  split_ifs <;> omega

private lemma putnam_2003_a1_seq_last {n k : ℕ} (hk : 0 < k) :
    putnam_2003_a1_seq n k (k - 1) ≤ putnam_2003_a1_seq n k 0 + 1 := by
  have hrlt : n % k < k := Nat.mod_lt n hk
  have hcutpos : 0 < k - n % k := by omega
  have hlastin : k - 1 < k := by omega
  simp [putnam_2003_a1_seq, hlastin, hk, hcutpos]
  split_ifs <;> omega

private lemma putnam_2003_a1_seq_tail {n k : ℕ} :
    ∀ i ≥ k, putnam_2003_a1_seq n k i = 0 := by
  intro i hi
  simp [putnam_2003_a1_seq, not_lt.mpr hi]

private lemma putnam_2003_a1_seq_mem {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    putnam_2003_a1_seq n k ∈ {a : ℕ → ℤ |
      ∃ k > 0, (∑ i : Fin k, a i = n) ∧
        (∀ i : Fin k, a i > 0) ∧
        (∀ i : Fin (k - 1), a i ≤ a (i + 1)) ∧
        a (k - 1) ≤ a 0 + 1 ∧ (∀ i ≥ k, a i = 0)} := by
  exact ⟨k, hk, putnam_2003_a1_seq_sum hk, putnam_2003_a1_seq_pos hk hkn,
    putnam_2003_a1_seq_mono, putnam_2003_a1_seq_last hk, putnam_2003_a1_seq_tail⟩

-- Note: uses (ℕ → ℤ) instead of (Fin k → ℤ)
abbrev putnam_2003_a1_solution : ℕ → ℕ := fun n => n
/--
Let $n$ be a fixed positive integer. How many ways are there to write $n$ as a sum of positive integers, \[ n = a_1 + a_2 + \dots + a_k, \] with $k$ an arbitrary positive integer and $a_1 \leq a_2 \leq \dots \leq a_k \leq a_1 + 1$? For example, with $n = 4$, there are four ways: $4, 2 + 2, 1 + 1 + 2, 1 + 1 + 1 + 1$
-/
theorem putnam_2003_a1
(n : ℕ) (hn : n > 0)
: Set.encard {a : ℕ → ℤ |
  ∃ k > 0, (∑ i : Fin k, a i = n) ∧
    (∀ i : Fin k, a i > 0) ∧
    (∀ i : Fin (k - 1), a i ≤ a (i + 1)) ∧
    a (k - 1) ≤ a 0 + 1 ∧ (∀ i ≥ k, a i = 0)}
  = putnam_2003_a1_solution n := by
  classical
  let S : Set (ℕ → ℤ) := {a : ℕ → ℤ |
    ∃ k > 0, (∑ i : Fin k, a i = n) ∧
      (∀ i : Fin k, a i > 0) ∧
      (∀ i : Fin (k - 1), a i ≤ a (i + 1)) ∧
      a (k - 1) ≤ a 0 + 1 ∧ (∀ i ≥ k, a i = 0)}
  change S.encard = (n : ℕ∞)
  let make : Fin n → ℕ → ℤ := fun j => putnam_2003_a1_seq n (j + 1)
  have hmake_maps : Set.MapsTo make Set.univ S := by
    intro j _hj
    exact putnam_2003_a1_seq_mem (by omega) (by omega)
  have hmake_inj : Set.InjOn make Set.univ := by
    intro x _hx y _hy hxy
    have hxpos : ∀ i : Fin ((x : ℕ) + 1), make x i > 0 :=
      putnam_2003_a1_seq_pos (by omega) (by omega)
    have hxtail : ∀ i ≥ (x : ℕ) + 1, make x i = 0 := putnam_2003_a1_seq_tail
    have hypos : ∀ i : Fin ((y : ℕ) + 1), make x i > 0 := by
      have hypos_y : ∀ i : Fin ((y : ℕ) + 1), make y i > 0 :=
        putnam_2003_a1_seq_pos (by omega) (by omega)
      simpa [hxy] using hypos_y
    have hytail : ∀ i ≥ (y : ℕ) + 1, make x i = 0 := by
      have hytail_y : ∀ i ≥ (y : ℕ) + 1, make y i = 0 := putnam_2003_a1_seq_tail
      simpa [hxy] using hytail_y
    have hk_eq : (x : ℕ) + 1 = (y : ℕ) + 1 :=
      putnam_2003_a1_length_unique hxpos hxtail hypos hytail
    apply Fin.ext
    omega
  have hlower : (Set.univ : Set (Fin n)).encard ≤ S.encard :=
    Set.encard_le_encard_of_injOn hmake_maps hmake_inj
  let lenIndex : (ℕ → ℤ) → Fin n := fun a =>
    if ha : a ∈ S then
      let k := Classical.choose ha
      have hspec := Classical.choose_spec ha
      have hsum : (∑ i : Fin k, a i) = (n : ℤ) := hspec.2.1
      have hpos : ∀ i : Fin k, a i > 0 := hspec.2.2.1
      have hle : k ≤ n := putnam_2003_a1_length_le_sum_nat hsum hpos
      ⟨k - 1, by omega⟩
    else
      ⟨0, hn⟩
  have hlen_maps : Set.MapsTo lenIndex S (Set.univ : Set (Fin n)) := by
    intro _a _ha
    simp
  have hlen_inj : Set.InjOn lenIndex S := by
    intro a ha b hb hidx
    set ka : ℕ := Classical.choose ha with hka_def
    set kb : ℕ := Classical.choose hb with hkb_def
    have hspeca : ka > 0 ∧ (∑ i : Fin ka, a i = n) ∧
        (∀ i : Fin ka, a i > 0) ∧
        (∀ i : Fin (ka - 1), a i ≤ a (i + 1)) ∧
        a (ka - 1) ≤ a 0 + 1 ∧ (∀ i ≥ ka, a i = 0) := by
      simpa [hka_def] using Classical.choose_spec ha
    have hkapos : 0 < ka := hspeca.1
    have hka_sum : (∑ i : Fin ka, a i) = (n : ℤ) := hspeca.2.1
    have hka_mono : ∀ i : Fin (ka - 1), a i ≤ a (i + 1) := hspeca.2.2.2.1
    have hka_last : a (ka - 1) ≤ a 0 + 1 := hspeca.2.2.2.2.1
    have hka_tail : ∀ i ≥ ka, a i = 0 := hspeca.2.2.2.2.2
    have hidx_val : ka - 1 = kb - 1 := by
      have := congrArg Fin.val hidx
      simpa [lenIndex, ha, hb, hka_def, hkb_def] using this
    have hkbpos : 0 < kb := by
      simpa [hkb_def] using (Classical.choose_spec hb).1
    have hkeq : ka = kb := by omega
    have hchooseb : Classical.choose hb = ka := by
      rw [← hkb_def, ← hkeq]
    have hspecb : ka > 0 ∧ (∑ i : Fin ka, b i = n) ∧
        (∀ i : Fin ka, b i > 0) ∧
        (∀ i : Fin (ka - 1), b i ≤ b (i + 1)) ∧
        b (ka - 1) ≤ b 0 + 1 ∧ (∀ i ≥ ka, b i = 0) := by
      rw [← hchooseb]
      exact Classical.choose_spec hb
    have hkb_sum : (∑ i : Fin ka, b i) = (n : ℤ) := hspecb.2.1
    have hkb_mono : ∀ i : Fin (ka - 1), b i ≤ b (i + 1) := hspecb.2.2.2.1
    have hkb_last : b (ka - 1) ≤ b 0 + 1 := hspecb.2.2.2.2.1
    have hkb_tail : ∀ i ≥ ka, b i = 0 := hspecb.2.2.2.2.2
    exact putnam_2003_a1_fixed_length_unique hkapos hka_sum hka_mono hka_last hka_tail
      hkb_sum hkb_mono hkb_last hkb_tail
  have hupper : S.encard ≤ (Set.univ : Set (Fin n)).encard :=
    Set.encard_le_encard_of_injOn hlen_maps hlen_inj
  have huniv : (Set.univ : Set (Fin n)).encard = (n : ℕ∞) := by simp
  exact le_antisymm (by simpa [huniv] using hupper) (by simpa [huniv] using hlower)
