import Mathlib

-- 508536
/--
Find the number of positive integers $N$ satisfying: (i) $N$ is divisible by $2020$, (ii) $N$ has at most $2020$ decimal digits, (iii) The decimal digits of $N$ are a string of consecutive ones followed by a string of consecutive zeros.
-/
theorem putnam_2020_a1
: Set.ncard {x : ℕ | (2020 ∣ x) ∧ (Nat.log 10 x) + 1 ≤ 2020 ∧ (∃ k l, k ≥ l ∧ x = ∑ i ∈ Finset.range (k-l+1), 10 ^ (i+l))} = ((508536) : ℕ ) := by
  classical
  let block : ℕ → ℕ → ℕ := fun l m => ∑ i ∈ Finset.range m, 10 ^ (i + l)
  let rep : ℕ → ℕ := fun m => ∑ i ∈ Finset.range m, 10 ^ i
  have block_mul : ∀ l m : ℕ, block l m = 10 ^ l * rep m := by
    intro l m
    dsimp [block, rep]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← pow_add]
    ring_nf
  have rep_one : ∀ m : ℕ, Nat.ofDigits 10 (List.replicate m 1) = rep m := by
    intro m
    induction m with
    | zero => simp [rep]
    | succ m ih =>
        dsimp [rep] at ih ⊢
        rw [List.replicate_succ, Nat.ofDigits_cons, ih, Finset.sum_range_succ']
        simp_rw [Nat.pow_succ]
        rw [Finset.mul_sum]
        ring_nf
  have block_ofDigits : ∀ l m : ℕ,
      Nat.ofDigits 10 (List.replicate l 0 ++ List.replicate m 1) = block l m := by
    intro l m
    rw [Nat.ofDigits_append, Nat.ofDigits_replicate_zero, rep_one, block_mul]
    simp
  have block_digits : ∀ l m : ℕ, 0 < m →
      Nat.digits 10 (block l m) = List.replicate l 0 ++ List.replicate m 1 := by
    intro l m hm
    rw [← block_ofDigits]
    apply Nat.digits_ofDigits
    · norm_num
    · intro d hd
      simp at hd
      rcases hd with h | h <;> omega
    · intro _
      have htail : List.replicate m 1 ≠ [] := by
        simp [Nat.ne_of_gt hm]
      rw [List.getLast_append_of_right_ne_nil _ _ htail]
      simp
  have block_ne_zero : ∀ l m : ℕ, 0 < m → block l m ≠ 0 := by
    intro l m hm
    have hnonempty : Nat.digits 10 (block l m) ≠ [] := by
      rw [block_digits l m hm]
      simp [Nat.ne_of_gt hm]
    exact Nat.digits_ne_nil_iff_ne_zero.mp hnonempty
  have block_log : ∀ l m : ℕ, 0 < m → Nat.log 10 (block l m) + 1 = l + m := by
    intro l m hm
    have hne := block_ne_zero l m hm
    rw [← Nat.length_digits 10 (block l m) (by norm_num) hne, block_digits l m hm]
    simp
  have rep_dvd101 : ∀ m : ℕ, (101 ∣ rep m) ↔ 4 ∣ m := by
    intro m
    haveI : Fact (Nat.Prime 101) := ⟨by norm_num⟩
    have horder : orderOf (10 : ZMod 101) = 4 := by
      rw [orderOf_eq_iff (by norm_num : 0 < 4)]
      constructor
      · have h' : ((10000 : ℕ) : ZMod 101) = (1 : ZMod 101) :=
          (ZMod.natCast_eq_natCast_iff 10000 1 101).2 (by decide)
        rw [show (10000 : ℕ) = 10 ^ 4 by norm_num] at h'
        exact_mod_cast h'
      · intro n hn hn0
        interval_cases n
        · intro h
          have hmod := (ZMod.natCast_eq_natCast_iff 10 1 101).1 h
          norm_num [Nat.ModEq] at hmod
        · intro h
          have hh : ((100 : ℕ) : ZMod 101) = (1 : ZMod 101) := by
            rw [show (100 : ℕ) = 10 ^ 2 by norm_num]
            exact_mod_cast h
          have hmod := (ZMod.natCast_eq_natCast_iff 100 1 101).1 hh
          norm_num [Nat.ModEq] at hmod
        · intro h
          have hh : ((1000 : ℕ) : ZMod 101) = (1 : ZMod 101) := by
            norm_num [pow_succ] at h ⊢
            exact h
          have hmod := (ZMod.natCast_eq_natCast_iff 1000 1 101).1 hh
          norm_num [Nat.ModEq] at hmod
    have hcast : (((rep m : ℕ) : ZMod 101) =
        ∑ i ∈ Finset.range m, (10 : ZMod 101) ^ i) := by
      dsimp [rep]
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp
    have hgeom : (((rep m : ℕ) : ZMod 101) = 0) ↔
        (10 : ZMod 101) ^ m = 1 := by
      have hg := geom_sum_mul (10 : ZMod 101) m
      norm_num at hg
      constructor
      · intro h
        have hzsum : (∑ i ∈ Finset.range m, (10 : ZMod 101) ^ i) = 0 := by
          rw [← hcast]
          exact h
        have : (10 : ZMod 101) ^ m - 1 = 0 := by
          rw [← hg, hzsum]
          norm_num
        exact sub_eq_zero.mp this
      · intro hpow
        have h9 : ((9 : ℕ) : ZMod 101) ≠ 0 := by
          intro h
          have hmod := (ZMod.natCast_eq_natCast_iff 9 0 101).1 h
          norm_num [Nat.ModEq] at hmod
        have hzsum : (∑ i ∈ Finset.range m, (10 : ZMod 101) ^ i) = 0 := by
          apply mul_right_cancel₀ h9
          calc
            (∑ i ∈ Finset.range m, (10 : ZMod 101) ^ i) * ((9 : ℕ) : ZMod 101)
                = (10 : ZMod 101) ^ m - 1 := by simpa using hg
            _ = 0 * ((9 : ℕ) : ZMod 101) := by rw [hpow]; norm_num
        rw [hcast]
        exact hzsum
    rw [← ZMod.natCast_eq_zero_iff]
    rw [hgeom, ← orderOf_dvd_iff_pow_eq_one, horder]
  have block_mod2_l0 : ∀ m : ℕ, 0 < m → (((block 0 m : ℕ) : ZMod 2) = 1) := by
    intro m hm
    rcases m with _ | m
    · omega
    · dsimp [block]
      rw [Nat.cast_sum, Finset.sum_range_succ']
      simp_rw [Nat.cast_pow]
      have h10 : (((10 : ℕ) : ZMod 2) = 0) := by
        exact (ZMod.natCast_eq_zero_iff 10 2).2 (by decide)
      have zsum2 : ∀ n : ℕ, (∑ x ∈ Finset.range n, ((10 : ℕ) : ZMod 2) ^ (x + 1 + 0)) = 0 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
            rw [Finset.sum_range_succ, ih]
            have hpow : ((10 : ℕ) : ZMod 2) ^ (n + 1 + 0) = 0 := by
              rw [show n + 1 + 0 = n + 1 by omega, pow_succ, h10, mul_zero]
            rw [hpow, add_zero]
      rw [zsum2 m]
      change (0 : ZMod 2) + ((1 : ℕ) : ZMod 2) = (1 : ZMod 2)
      simp
  have block_mod4_l1 : ∀ m : ℕ, 0 < m → (((block 1 m : ℕ) : ZMod 4) = 2) := by
    intro m hm
    rcases m with _ | m
    · omega
    · dsimp [block]
      rw [Nat.cast_sum, Finset.sum_range_succ']
      simp_rw [Nat.cast_pow]
      have h100 : (((10 : ℕ) : ZMod 4) * ((10 : ℕ) : ZMod 4)) = 0 := by
        change ((100 : ℕ) : ZMod 4) = 0
        exact (ZMod.natCast_eq_zero_iff 100 4).2 (by decide)
      have zsum4 : ∀ n : ℕ, (∑ x ∈ Finset.range n, ((10 : ℕ) : ZMod 4) ^ (x + 1 + 1)) = 0 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
            rw [Finset.sum_range_succ, ih]
            rw [pow_succ, pow_succ]
            rw [mul_assoc, h100, mul_zero, add_zero]
      rw [zsum4 m]
      change (0 : ZMod 4) + ((10 : ℕ) : ZMod 4) = (2 : ZMod 4)
      rw [zero_add]
      exact (ZMod.natCast_eq_natCast_iff 10 2 4).2 (by decide)
  have block_dvd2020 : ∀ l m : ℕ, 0 < m → (2020 ∣ block l m ↔ 2 ≤ l ∧ 4 ∣ m) := by
    intro l m hm
    constructor
    · intro hdiv
      have h4block : 4 ∣ block l m := dvd_trans (by norm_num : 4 ∣ 2020) hdiv
      have hl2 : 2 ≤ l := by
        by_contra hnot
        have hlcase : l = 0 ∨ l = 1 := by omega
        rcases hlcase with rfl | rfl
        · have h2block : 2 ∣ block 0 m := dvd_trans (by norm_num : 2 ∣ 4) h4block
          have hz0 : (((block 0 m : ℕ) : ZMod 2) = 0) := (ZMod.natCast_eq_zero_iff _ _).2 h2block
          have hz1 := block_mod2_l0 m hm
          rw [hz1] at hz0
          have hneq : (1 : ZMod 2) ≠ 0 := by
            intro h
            have hmod := (ZMod.natCast_eq_natCast_iff 1 0 2).1 h
            norm_num [Nat.ModEq] at hmod
          exact hneq hz0
        · have hz0 : (((block 1 m : ℕ) : ZMod 4) = 0) := (ZMod.natCast_eq_zero_iff _ _).2 h4block
          have hz2 := block_mod4_l1 m hm
          rw [hz2] at hz0
          have hneq : (2 : ZMod 4) ≠ 0 := by
            intro h
            have hmod := (ZMod.natCast_eq_natCast_iff 2 0 4).1 h
            norm_num [Nat.ModEq] at hmod
          exact hneq hz0
      have h101block : 101 ∣ block l m := dvd_trans (by norm_num : 101 ∣ 2020) hdiv
      have h101rep : 101 ∣ rep m := by
        rw [block_mul] at h101block
        exact ((Nat.Coprime.pow_right l (by norm_num : Nat.Coprime 101 10)).dvd_mul_left).1 h101block
      exact ⟨hl2, (rep_dvd101 m).1 h101rep⟩
    · rintro ⟨hl2, hm4⟩
      have h20pow : 20 ∣ 10 ^ l := by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hl2
        rw [pow_add]
        exact dvd_mul_of_dvd_left (by norm_num : 20 ∣ 10 ^ 2) (10 ^ r)
      have h20block : 20 ∣ block l m := by
        rw [block_mul]
        exact dvd_mul_of_dvd_left h20pow (rep m)
      have h101rep : 101 ∣ rep m := (rep_dvd101 m).2 hm4
      have h101block : 101 ∣ block l m := by
        rw [block_mul]
        exact dvd_mul_of_dvd_right h101rep (10 ^ l)
      have h201 : 20 * 101 ∣ block l m :=
        (by norm_num : Nat.Coprime 20 101).mul_dvd_of_dvd_of_dvd h20block h101block
      simpa using h201
  let T : Set (ℕ × ℕ) := {p | 2 ≤ p.1 ∧ 0 < p.2 ∧ 4 ∣ p.2 ∧ p.1 + p.2 ≤ 2020}
  let f : ℕ × ℕ → ℕ := fun p => block p.1 p.2
  have f_injOn : Set.InjOn f T := by
    intro p hp q hq heq
    rcases p with ⟨l, m⟩
    rcases q with ⟨l', m'⟩
    rcases hp with ⟨_, hmpos, _, _⟩
    rcases hq with ⟨_, hmpos', _, _⟩
    dsimp [f] at heq
    have hlist : List.replicate l 0 ++ List.replicate m 1 =
        List.replicate l' 0 ++ List.replicate m' 1 := by
      calc
        List.replicate l 0 ++ List.replicate m 1 = Nat.digits 10 (block l m) :=
          (block_digits l m hmpos).symm
        _ = Nat.digits 10 (block l' m') := by rw [heq]
        _ = List.replicate l' 0 ++ List.replicate m' 1 := block_digits l' m' hmpos'
    have hl : l = l' := by
      have hc := congrArg (List.count 0) hlist
      simpa [List.count_append, List.count_replicate] using hc
    have hm : m = m' := by
      have hlen := congrArg List.length hlist
      simp [hl] at hlen
      omega
    ext <;> assumption
  have set_as_image :
      ({x : ℕ | (2020 ∣ x) ∧ (Nat.log 10 x) + 1 ≤ 2020 ∧
          (∃ k l, k ≥ l ∧ x = ∑ i ∈ Finset.range (k - l + 1), 10 ^ (i + l))} : Set ℕ) =
        f '' T := by
    ext x
    constructor
    · intro hx
      rcases hx with ⟨hdiv, hlog, hrepr⟩
      rcases hrepr with ⟨k, l, hkl, hxsum⟩
      let m := k - l + 1
      have hmpos : 0 < m := by dsimp [m]; omega
      have hxblock : x = block l m := by
        simpa [block, m] using hxsum
      have hdivblock : 2020 ∣ block l m := by
        rwa [← hxblock]
      have hgood := (block_dvd2020 l m hmpos).1 hdivblock
      have hlogeq := block_log l m hmpos
      have hlm : l + m ≤ 2020 := by
        have hxlog : Nat.log 10 x + 1 = l + m := by
          rw [hxblock, hlogeq]
        omega
      refine ⟨(l, m), ?_, ?_⟩
      · exact ⟨hgood.1, hmpos, hgood.2, hlm⟩
      · exact hxblock.symm
    · intro hx
      rcases hx with ⟨p, hp, rfl⟩
      rcases p with ⟨l, m⟩
      rcases hp with ⟨hl2, hmpos, hm4, hlm⟩
      refine ⟨?_, ?_, ?_⟩
      · exact (block_dvd2020 l m hmpos).2 ⟨hl2, hm4⟩
      · have hlogeq := block_log l m hmpos
        have hxlog : Nat.log 10 (f (l, m)) + 1 = l + m := by
          simpa [f] using hlogeq
        omega
      · refine ⟨l + m - 1, l, by omega, ?_⟩
        try dsimp only [block]
        have hlen : l + m - 1 - l + 1 = m := by omega
        rw [hlen]
  have T_card : Set.ncard T = 508536 := by
    let A := Σ j : Fin 504, Fin (2019 - 4 * (j.1 + 1))
    let enc : A → ℕ × ℕ := fun a => (a.2.1 + 2, 4 * (a.1.1 + 1))
    have henc_inj : Function.Injective enc := by
      intro a b h
      rcases a with ⟨j, t⟩
      rcases b with ⟨j', t'⟩
      simp only [enc] at h
      have hfst : t.1 + 2 = t'.1 + 2 := congrArg Prod.fst h
      have hsnd : 4 * (j.1 + 1) = 4 * (j'.1 + 1) := congrArg Prod.snd h
      have hjval : j.1 = j'.1 := by omega
      have hj : j = j' := Fin.ext hjval
      subst j'
      have htval : t.1 = t'.1 := by omega
      have ht : t = t' := Fin.ext htval
      subst t'
      rfl
    have hTimage : T = enc '' Set.univ := by
      ext p
      constructor
      · intro hp
        rcases p with ⟨l, m⟩
        rcases hp with ⟨hl2, hmpos, hm4, hlm⟩
        rcases hm4 with ⟨q, rfl⟩
        have hqpos : 0 < q := by omega
        let j : Fin 504 := ⟨q - 1, by omega⟩
        let t : Fin (2019 - 4 * (j.1 + 1)) := ⟨l - 2, by dsimp [j]; omega⟩
        refine ⟨⟨j, t⟩, by simp, ?_⟩
        ext <;> dsimp [enc, j, t] <;> omega
      · intro hp
        rcases hp with ⟨a, -, rfl⟩
        rcases a with ⟨j, t⟩
        dsimp [T, enc]
        constructor
        · omega
        constructor
        · positivity
        constructor
        · exact ⟨j.1 + 1, rfl⟩
        have ht : t.1 < 2019 - 4 * (j.1 + 1) := t.2
        have hta : t.1 + 4 * (j.1 + 1) < 2019 := Nat.add_lt_of_lt_sub ht
        have hnorm : t.1 + 2 + 4 * (j.1 + 1) = t.1 + 4 * (j.1 + 1) + 2 := by omega
        rw [hnorm]
        omega
    rw [hTimage]
    rw [Set.ncard_image_of_injective]
    · rw [Set.ncard_univ]
      change Nat.card A = 508536
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
      simp only [Fintype.card_fin]
      have hsum := Fin.sum_univ_eq_sum_range (fun i : ℕ => 2019 - 4 * (i + 1)) 504
      rw [hsum]
      norm_num [Finset.sum_range_id]
    · exact henc_inj
  rw [set_as_image]
  rw [Set.InjOn.ncard_image f_injOn]
  exact T_card
