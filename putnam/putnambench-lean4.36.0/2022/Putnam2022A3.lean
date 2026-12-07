import Mathlib

private def putnam_2022_a3_valid {K : Type*} [Zero K] [One K] [Add K] [Mul K]
    (a : ℕ → K) : Prop :=
  ∀ n : ℕ, a n ≠ 0 ∧ a n * a (n + 2) = 1 + a (n + 1)

private noncomputable def putnam_2022_a3_seq5 {K : Type*} [Field K]
    (x y : K) (n : ℕ) : K :=
  match n % 5 with
  | 0 => x
  | 1 => y
  | 2 => (1 + y) / x
  | 3 => (1 + x + y) / (x * y)
  | _ => (1 + x) / y

private lemma putnam_2022_a3_seq5_valid {K : Type*} [Field K] (x y : K)
    (hx : x ≠ 0) (hy : y ≠ 0) (hx1 : 1 + x ≠ 0) (hy1 : 1 + y ≠ 0)
    (hxy : 1 + x + y ≠ 0) :
    putnam_2022_a3_valid (putnam_2022_a3_seq5 x y) := by
  intro n
  have hlt : n % 5 < 5 := Nat.mod_lt n (by norm_num)
  interval_cases h : n % 5
  · have h1 : (n + 1) % 5 = 1 := by omega
    have h2 : (n + 2) % 5 = 2 := by omega
    constructor
    · simpa [putnam_2022_a3_seq5, h] using hx
    · simp [putnam_2022_a3_seq5, h, h1, h2]
      field_simp [hx]
  · have h1 : (n + 1) % 5 = 2 := by omega
    have h2 : (n + 2) % 5 = 3 := by omega
    constructor
    · simpa [putnam_2022_a3_seq5, h] using hy
    · simp [putnam_2022_a3_seq5, h, h1, h2]
      field_simp [hx, hy]
      ring
  · have h1 : (n + 1) % 5 = 3 := by omega
    have h2 : (n + 2) % 5 = 4 := by omega
    constructor
    · simp [putnam_2022_a3_seq5, h]
      exact ⟨hy1, hx⟩
    · simp [putnam_2022_a3_seq5, h, h1, h2]
      field_simp [hx, hy]
      ring
  · have h1 : (n + 1) % 5 = 4 := by omega
    have h2 : (n + 2) % 5 = 0 := by omega
    constructor
    · simp [putnam_2022_a3_seq5, h]
      exact ⟨hxy, hx, hy⟩
    · simp [putnam_2022_a3_seq5, h, h1, h2]
      field_simp [hx, hy]
      ring
  · have h1 : (n + 1) % 5 = 0 := by omega
    have h2 : (n + 2) % 5 = 1 := by omega
    constructor
    · simp [putnam_2022_a3_seq5, h]
      exact ⟨hx1, hy⟩
    · simp [putnam_2022_a3_seq5, h, h1, h2]
      field_simp [hy]

private lemma putnam_2022_a3_eq_seq5_of_valid {K : Type*} [Field K] (a : ℕ → K)
    (h : putnam_2022_a3_valid a) :
    a = putnam_2022_a3_seq5 (a 0) (a 1) := by
  have ha0 : a 0 ≠ 0 := (h 0).1
  have ha1 : a 1 ≠ 0 := (h 1).1
  have ha2 : a 2 ≠ 0 := (h 2).1
  have ha3 : a 3 ≠ 0 := (h 3).1
  have ha4 : a 4 ≠ 0 := (h 4).1
  have h2 : a 2 = (1 + a 1) / a 0 := by
    have hr : a 0 * a 2 = 1 + a 1 := by simpa [putnam_2022_a3_valid] using (h 0).2
    field_simp [ha0]
    simpa [mul_comm] using hr
  have h3 : a 3 = (1 + a 0 + a 1) / (a 0 * a 1) := by
    have hr : a 1 * a 3 = 1 + a 2 := by simpa [putnam_2022_a3_valid] using (h 1).2
    rw [h2] at hr
    field_simp [ha0, ha1]
    field_simp [ha0, ha1] at hr
    ring_nf at hr ⊢
    exact hr
  have h4 : a 4 = (1 + a 0) / a 1 := by
    have hr : a 2 * a 4 = 1 + a 3 := by simpa [putnam_2022_a3_valid] using (h 2).2
    have htarget : a 2 * ((1 + a 0) / a 1) = 1 + a 3 := by
      rw [h2, h3]
      field_simp [ha0, ha1]
      ring
    have heq : a 2 * a 4 = a 2 * ((1 + a 0) / a 1) := by rw [hr, htarget]
    exact mul_left_cancel₀ ha2 heq
  have h5 : a 5 = a 0 := by
    have hr : a 3 * a 5 = 1 + a 4 := by simpa [putnam_2022_a3_valid] using (h 3).2
    have htarget : a 3 * a 0 = 1 + a 4 := by
      rw [h3, h4]
      field_simp [ha0, ha1]
      ring
    have heq : a 3 * a 5 = a 3 * a 0 := by rw [hr, htarget]
    exact mul_left_cancel₀ ha3 heq
  have h6 : a 6 = a 1 := by
    have hr : a 4 * a 6 = 1 + a 5 := by simpa [putnam_2022_a3_valid] using (h 4).2
    have htarget : a 4 * a 1 = 1 + a 5 := by
      rw [h4, h5]
      field_simp [ha1]
    have heq : a 4 * a 6 = a 4 * a 1 := by rw [hr, htarget]
    exact mul_left_cancel₀ ha4 heq
  have hper : ∀ n, a (n + 5) = a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        rcases n with _ | _ | k
        · simpa using h5
        · simpa using h6
        · have hk : a (k + 5) = a k := ih k (by omega)
          have hk1 : a (k + 1 + 5) = a (k + 1) := ih (k + 1) (by omega)
          have hr0 : a k * a (k + 2) = 1 + a (k + 1) := by
            simpa [putnam_2022_a3_valid] using (h k).2
          have hr5 : a (k + 5) * a (k + 7) = 1 + a (k + 6) := by
            simpa [putnam_2022_a3_valid, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
              using (h (k + 5)).2
          have hr5' : a k * a (k + 7) = 1 + a (k + 1) := by
            simpa [hk, hk1, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr5
          have heq : a k * a (k + 7) = a k * a (k + 2) := by rw [hr5', hr0]
          have hcancel : a (k + 7) = a (k + 2) := mul_left_cancel₀ ((h k).1) heq
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcancel
  have hmod : ∀ n, a n = a (n % 5) := by
    intro n
    have hmul : ∀ r q, a (r + 5 * q) = a r := by
      intro r q
      induction q with
      | zero => simp
      | succ q ih =>
          have hidx : r + 5 * (q + 1) = (r + 5 * q) + 5 := by omega
          calc
            a (r + 5 * (q + 1)) = a ((r + 5 * q) + 5) := by rw [hidx]
            _ = a (r + 5 * q) := hper (r + 5 * q)
            _ = a r := ih
    have hn : n % 5 + 5 * (n / 5) = n := Nat.mod_add_div n 5
    calc
      a n = a (n % 5 + 5 * (n / 5)) := by rw [hn]
      _ = a (n % 5) := hmul (n % 5) (n / 5)
  funext n
  rw [hmod n]
  have hlt : n % 5 < 5 := Nat.mod_lt n (by norm_num)
  interval_cases hm : n % 5
  · simp [putnam_2022_a3_seq5, hm]
  · simp [putnam_2022_a3_seq5, hm]
  · simp [putnam_2022_a3_seq5, hm, h2]
  · simp [putnam_2022_a3_seq5, hm, h3]
  · simp [putnam_2022_a3_seq5, hm, h4]

private def putnam_2022_a3_goodPair {K : Type*} [Zero K] [One K] [Add K]
    (xy : K × K) : Prop :=
  xy.1 ≠ 0 ∧ 1 + xy.1 ≠ 0 ∧ xy.2 ≠ 0 ∧ 1 + xy.2 ≠ 0 ∧
    1 + xy.1 + xy.2 ≠ 0

private noncomputable def putnam_2022_a3_validSeqEquivGoodPair {K : Type*} [Field K] :
    {a : ℕ → K // putnam_2022_a3_valid a} ≃
      {xy : K × K // putnam_2022_a3_goodPair xy} where
  toFun a := by
    rcases a with ⟨a, h⟩
    have hseq := putnam_2022_a3_eq_seq5_of_valid a h
    have hx0 : a 0 ≠ 0 := (h 0).1
    have hy0 : a 1 ≠ 0 := (h 1).1
    have hy1 : 1 + a 1 ≠ 0 := by
      have hrec0 : a 0 * a 2 = 1 + a 1 := by
        simpa [putnam_2022_a3_valid] using (h 0).2
      rw [← hrec0]
      exact mul_ne_zero hx0 ((h 2).1)
    have hx1 : 1 + a 0 ≠ 0 := by
      have h4eq : a 4 = (1 + a 0) / a 1 := by
        simpa [putnam_2022_a3_seq5] using congrFun hseq 4
      intro hz
      have hzero : a 4 = 0 := by
        rw [h4eq, hz]
        simp
      exact (h 4).1 hzero
    have hxy : 1 + a 0 + a 1 ≠ 0 := by
      have h3eq : a 3 = (1 + a 0 + a 1) / (a 0 * a 1) := by
        simpa [putnam_2022_a3_seq5] using congrFun hseq 3
      intro hz
      have hzero : a 3 = 0 := by
        rw [h3eq, hz]
        simp
      exact (h 3).1 hzero
    exact ⟨(a 0, a 1), hx0, hx1, hy0, hy1, hxy⟩
  invFun xy := by
    rcases xy with ⟨⟨x, y⟩, hx0, hx1, hy0, hy1, hxy⟩
    exact ⟨putnam_2022_a3_seq5 x y, putnam_2022_a3_seq5_valid x y hx0 hy0 hx1 hy1 hxy⟩
  left_inv a := by
    apply Subtype.ext
    exact (putnam_2022_a3_eq_seq5_of_valid a.1 a.2).symm
  right_inv xy := by
    rcases xy with ⟨⟨x, y⟩, hx0, hx1, hy0, hy1, hxy⟩
    apply Subtype.ext
    simp [putnam_2022_a3_seq5]

private lemma putnam_2022_a3_card_two_exclusions {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] :
    Fintype.card {x : K // x ≠ 0 ∧ 1 + x ≠ 0} = Fintype.card K - 2 := by
  let bad : K → Prop := fun x => x = 0 ∨ x = -1
  have hbadcard : Fintype.card {x : K // bad x} = 2 := by
    simpa [bad] using (Fintype.card_subtype_eq_or_eq_of_ne (show (0 : K) ≠ -1 by simp))
  have hcompl : Fintype.card {x : K // ¬ bad x} = Fintype.card K - 2 := by
    rw [Fintype.card_subtype_compl bad]
    rw [hbadcard]
  have heqv : {x : K // x ≠ 0 ∧ 1 + x ≠ 0} ≃ {x : K // ¬ bad x} :=
    Equiv.subtypeEquivRight (fun x => by
      constructor
      · rintro ⟨hx0, hx1⟩ (rfl | hxneg)
        · exact hx0 rfl
        · apply hx1
          rw [hxneg]
          simp
      · intro hbad
        constructor
        · intro hx0
          exact hbad (Or.inl hx0)
        · intro hx1
          apply hbad
          right
          simpa using (eq_neg_of_add_eq_zero_right hx1))
  rw [Fintype.card_congr heqv]
  exact hcompl

private lemma putnam_2022_a3_card_three_exclusions {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] (x : K) (hx0 : x ≠ 0) (hx1 : 1 + x ≠ 0) :
    Fintype.card {y : K // y ≠ 0 ∧ 1 + y ≠ 0 ∧ 1 + x + y ≠ 0} =
      Fintype.card K - 3 := by
  let c : K := -(1 + x)
  let bad : K → Prop := fun y => (y = 0 ∨ y = -1) ∨ y = c
  have h0c : (0 : K) ≠ c := by
    intro h0c
    apply hx1
    have hc0 : c = 0 := h0c.symm
    have hneg : -(1 + x) = 0 := by simpa [c] using hc0
    exact neg_eq_zero.mp hneg
  have h1c : (-1 : K) ≠ c := by
    intro h1c
    apply hx0
    have hpos : (1 : K) = 1 + x := neg_injective (by simpa [c] using h1c)
    simpa using hpos
  have hpaircard : Fintype.card {y : K // y = 0 ∨ y = -1} = 2 := by
    simpa using (Fintype.card_subtype_eq_or_eq_of_ne (show (0 : K) ≠ -1 by simp))
  have hsinglecard : Fintype.card {y : K // y = c} = 1 := Fintype.card_subtype_eq c
  have hdis : Disjoint (fun y : K => y = 0 ∨ y = -1) (fun y : K => y = c) := by
    rw [disjoint_iff_inf_le]
    intro y hy
    rcases hy with ⟨hpair, hsingle⟩
    rcases hpair with h0 | hneg
    · exact (h0c (h0.symm.trans hsingle)).elim
    · exact (h1c (hneg.symm.trans hsingle)).elim
  have hbadcard : Fintype.card {y : K // bad y} = 3 := by
    have h := Fintype.card_subtype_or_disjoint (fun y : K => y = 0 ∨ y = -1)
      (fun y : K => y = c) hdis
    simpa [bad, hpaircard, hsinglecard, Nat.add_assoc] using h
  have hcompl : Fintype.card {y : K // ¬ bad y} = Fintype.card K - 3 := by
    rw [Fintype.card_subtype_compl bad]
    rw [hbadcard]
  have heqv : {y : K // y ≠ 0 ∧ 1 + y ≠ 0 ∧ 1 + x + y ≠ 0} ≃
      {y : K // ¬ bad y} :=
    Equiv.subtypeEquivRight (fun y => by
      constructor
      · rintro ⟨hy0, hy1, hyx⟩ (hpair | hyc)
        · rcases hpair with rfl | hyneg
          · exact hy0 rfl
          · apply hy1
            rw [hyneg]
            simp
        · apply hyx
          rw [hyc]
          simp [c, add_assoc]
      · intro hbad
        constructor
        · intro hy0
          exact hbad (Or.inl (Or.inl hy0))
        constructor
        · intro hy1
          apply hbad
          left; right
          simpa using (eq_neg_of_add_eq_zero_right hy1)
        · intro hyx
          apply hbad
          right
          have hyx' : (1 + x) + y = 0 := by simpa [add_assoc] using hyx
          simpa [c] using (eq_neg_of_add_eq_zero_right hyx'))
  rw [Fintype.card_congr heqv]
  exact hcompl

private lemma putnam_2022_a3_natCard_goodPair {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] :
    Nat.card {xy : K × K // putnam_2022_a3_goodPair xy} =
      (Fintype.card K - 2) * (Fintype.card K - 3) := by
  classical
  rw [Nat.card_eq_fintype_card]
  let X := {x : K // x ≠ 0 ∧ 1 + x ≠ 0}
  let Y : X → Type _ := fun x => {y : K // y ≠ 0 ∧ 1 + y ≠ 0 ∧ 1 + x.1 + y ≠ 0}
  let e : {xy : K × K // putnam_2022_a3_goodPair xy} ≃ Sigma Y := by
    refine
      { toFun := ?toFun, invFun := ?invFun, left_inv := ?left, right_inv := ?right }
    · intro xy
      rcases xy with ⟨⟨x, y⟩, hx0, hx1, hy0, hy1, hxy⟩
      exact ⟨⟨x, hx0, hx1⟩, ⟨y, hy0, hy1, hxy⟩⟩
    · intro z
      rcases z with ⟨⟨x, hx0, hx1⟩, ⟨y, hy0, hy1, hxy⟩⟩
      exact ⟨(x, y), hx0, hx1, hy0, hy1, hxy⟩
    · intro xy
      rcases xy with ⟨⟨x, y⟩, hx0, hx1, hy0, hy1, hxy⟩
      rfl
    · intro z
      rcases z with ⟨⟨x, hx0, hx1⟩, ⟨y, hy0, hy1, hxy⟩⟩
      rfl
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hY : ∀ x : X, Fintype.card (Y x) = Fintype.card K - 3 := by
    intro x
    exact putnam_2022_a3_card_three_exclusions x.1 x.2.1 x.2.2
  have hX : Fintype.card X = Fintype.card K - 2 := putnam_2022_a3_card_two_exclusions
  simp [hY, hX]

/--
Let $p$ be a prime number greater than 5. Let $f(p)$ denote the number of infinite sequences $a_1, a_2, a_3, \dots$ such that $a_n \in \{1, 2, \dots, p-1\}$ and $a_n a_{n+2} \equiv 1 + a_{n+1} \pmod{p}$ for all $n \geq 1$. Prove that $f(p)$ is congruent to 0 or 2 $\pmod{5}$.
-/
theorem putnam_2022_a3
(p f : ℕ)
(hp : Nat.Prime p ∧ p > 5)
(hf : f = {a : ℕ → (ZMod p) | ∀ n : ℕ, a n ≠ 0 ∧ a n * a (n + 2) = 1 + a (n + 1)}.ncard)
: f ≡ 0 [MOD 5] ∨ f ≡ 2 [MOD 5] :=
by
  classical
  haveI : Fact p.Prime := ⟨hp.1⟩
  have hseqSet :
      ({a : ℕ → ZMod p |
        ∀ n : ℕ, a n ≠ 0 ∧ a n * a (n + 2) = 1 + a (n + 1)}).ncard =
        Nat.card {xy : ZMod p × ZMod p // putnam_2022_a3_goodPair xy} := by
    change ({a : ℕ → ZMod p | putnam_2022_a3_valid a}).ncard =
      Nat.card {xy : ZMod p × ZMod p // putnam_2022_a3_goodPair xy}
    rw [← Nat.card_coe_set_eq
      ({a : ℕ → ZMod p | putnam_2022_a3_valid a} : Set (ℕ → ZMod p))]
    change Nat.card {a : ℕ → ZMod p // putnam_2022_a3_valid a} =
      Nat.card {xy : ZMod p × ZMod p // putnam_2022_a3_goodPair xy}
    exact Nat.card_congr (putnam_2022_a3_validSeqEquivGoodPair (K := ZMod p))
  have hgood :
      Nat.card {xy : ZMod p × ZMod p // putnam_2022_a3_goodPair xy} =
        (p - 2) * (p - 3) := by
    simpa [ZMod.card] using putnam_2022_a3_natCard_goodPair (K := ZMod p)
  have hfcount : f = (p - 2) * (p - 3) := by
    rw [hf, hseqSet, hgood]
  have hlt : p % 5 < 5 := Nat.mod_lt p (by norm_num)
  have hdecomp : p % 5 + 5 * (p / 5) = p := Nat.mod_add_div p 5
  interval_cases hpm : p % 5
  · have hdiv : 5 ∣ p := Nat.dvd_of_mod_eq_zero hpm
    have hcases := hp.1.eq_one_or_self_of_dvd 5 hdiv
    omega
  · right
    rw [hfcount, Nat.ModEq]
    have h1 : (p - 2) % 5 = 4 := by omega
    have h2 : (p - 3) % 5 = 3 := by omega
    rw [Nat.mul_mod, h1, h2]
  · left
    rw [hfcount, Nat.ModEq]
    have h1 : (p - 2) % 5 = 0 := by omega
    have h2 : (p - 3) % 5 = 4 := by omega
    rw [Nat.mul_mod, h1, h2]
  · left
    rw [hfcount, Nat.ModEq]
    have h1 : (p - 2) % 5 = 1 := by omega
    have h2 : (p - 3) % 5 = 0 := by omega
    rw [Nat.mul_mod, h1, h2]
  · right
    rw [hfcount, Nat.ModEq]
    have h1 : (p - 2) % 5 = 2 := by omega
    have h2 : (p - 3) % 5 = 1 := by omega
    rw [Nat.mul_mod, h1, h2]
