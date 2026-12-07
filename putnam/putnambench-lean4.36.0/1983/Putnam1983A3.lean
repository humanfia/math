import Mathlib

open scoped BigOperators

private lemma putnam_1983_a3_weighted_sum_identity
    {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (x - 1) * (∑ i ∈ Finset.range n, ((i + 1 : ℕ) : R) * x ^ i) =
      (n : R) * x ^ n - ∑ i ∈ Finset.range n, x ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
      norm_num [Nat.cast_add, Nat.cast_one]
      ring

private lemma putnam_1983_a3_geometric_sum_identity
    {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (x - 1) * (∑ i ∈ Finset.range n, x ^ i) = x ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring

private lemma putnam_1983_a3_eval_mul
    (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    (x - 1) * (∑ i ∈ Finset.range (p - 1), ((i + 1 : ℕ) : ZMod p) * x ^ i) =
      if x = 1 then 0 else -1 := by
  by_cases hx : x = 1
  · simp [hx]
  · simp [hx]
    let S : ZMod p :=
      ∑ i ∈ Finset.range (p - 1), ((i + 1 : ℕ) : ZMod p) * x ^ i
    let G : ZMod p := ∑ i ∈ Finset.range (p - 1), x ^ i
    have hweighted :
        (x - 1) * S = ((p - 1 : ℕ) : ZMod p) * x ^ (p - 1) - G := by
      simpa [S, G] using
        (putnam_1983_a3_weighted_sum_identity (R := ZMod p) x (p - 1))
    have hgeom : (x - 1) * G = x ^ (p - 1) - 1 := by
      simpa [G] using
        (putnam_1983_a3_geometric_sum_identity (R := ZMod p) x (p - 1))
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    have hp_pred_cast : ((p - 1 : ℕ) : ZMod p) = -1 := by
      have h : (((p - 1 : ℕ) + 1 : ℕ) : ZMod p) = 0 := by
        simp [Nat.sub_add_cancel hp_pos]
      norm_num [Nat.cast_add, Nat.cast_one] at h
      exact eq_neg_of_add_eq_zero_left h
    have hp_succ : p - 1 + 1 = p := Nat.sub_add_cancel hp_pos
    have hxpow : x ^ (p - 1 + 1) = x := by
      simp [hp_succ, ZMod.pow_card x]
    have hsq : (x - 1) * ((x - 1) * S) = (x - 1) * (-1) := by
      rw [hweighted, mul_sub, hgeom, hp_pred_cast]
      ring_nf
      rw [show x * x ^ (p - 1) = x ^ (p - 1 + 1) by rw [mul_comm, pow_succ]]
      rw [hxpow]
    have hcancel : (x - 1) * S = -1 :=
      mul_left_cancel₀ (sub_ne_zero.mpr hx) hsq
    simpa [S] using hcancel

private lemma putnam_1983_a3_eval_one
    (p : ℕ) [Fact p.Prime] (hpodd : Odd p) :
    (∑ i ∈ Finset.range (p - 1), ((i + 1 : ℕ) : ZMod p)) = 0 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have htwo_ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdiv : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).1 h2
    have hp_eq_two : p = 2 := by
      rcases (Nat.dvd_prime Nat.prime_two).1 hdiv with h1 | h2p
      · exact ((Fact.out : p.Prime).ne_one h1).elim
      · exact h2p
    subst p
    norm_num at hpodd
  have hshift :
      (∑ i ∈ Finset.range (p - 1), ((i + 1 : ℕ) : ZMod p)) =
        ∑ i ∈ Finset.range p, ((i : ℕ) : ZMod p) := by
    calc
      (∑ i ∈ Finset.range (p - 1), ((i + 1 : ℕ) : ZMod p))
          = (∑ i ∈ Finset.range (p - 1), ((i : ℕ) : ZMod p)) +
              ∑ _i ∈ Finset.range (p - 1), (1 : ZMod p) := by
              simp only [Nat.cast_add, Nat.cast_one]
              rw [Finset.sum_add_distrib]
      _ = (∑ i ∈ Finset.range (p - 1), ((i : ℕ) : ZMod p)) +
            ((p - 1 : ℕ) : ZMod p) := by
              simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ i ∈ Finset.range ((p - 1) + 1), ((i : ℕ) : ZMod p) := by
              rw [Finset.sum_range_succ]
      _ = ∑ i ∈ Finset.range p, ((i : ℕ) : ZMod p) := by
              rw [Nat.sub_add_cancel hp_pos]
  have hsum_two :
      (∑ i ∈ Finset.range p, ((i : ℕ) : ZMod p)) * (2 : ZMod p) = 0 := by
    have hnat := Finset.sum_range_id_mul_two p
    have hcast : (((∑ i ∈ Finset.range p, i) * 2 : ℕ) : ZMod p) =
        ((p * (p - 1) : ℕ) : ZMod p) := by
      rw [hnat]
    simpa [Nat.cast_sum, Nat.cast_mul] using hcast
  have hsum_zero : (∑ i ∈ Finset.range p, ((i : ℕ) : ZMod p)) = 0 := by
    exact (mul_eq_zero.mp hsum_two).resolve_right htwo_ne
  rw [hshift]
  exact hsum_zero

private lemma putnam_1983_a3_sum_eq_zero_iff
    (p : ℕ) [Fact p.Prime] (hpodd : Odd p) (x : ZMod p) :
    (∑ i ∈ Finset.range (p - 1), ((i + 1 : ℕ) : ZMod p) * x ^ i) = 0 ↔
      x = 1 := by
  let S : ZMod p → ZMod p := fun z =>
    ∑ i ∈ Finset.range (p - 1), ((i + 1 : ℕ) : ZMod p) * z ^ i
  have hSone : S 1 = 0 := by
    simpa [S] using putnam_1983_a3_eval_one p hpodd
  constructor
  · intro hzero
    by_contra hx
    have hx_mul : (x - 1) * S x = -1 := by
      simpa [S, hx] using putnam_1983_a3_eval_mul p x
    have hzeroS : S x = 0 := by
      simpa [S] using hzero
    have hbad0 : (0 : ZMod p) = -1 := by
      rw [← hx_mul, hzeroS, mul_zero]
    have hbad1 : (0 : ZMod p) = 1 := by
      simpa using congrArg Neg.neg hbad0
    exact zero_ne_one hbad1
  · intro hx
    subst x
    simpa [S] using hSone

private lemma putnam_1983_a3_zmod_injective
    (p : ℕ) [Fact p.Prime] (hpodd : Odd p) (x y : ZMod p)
    (hxy :
      (∑ i ∈ Finset.range (p - 1), ((i + 1 : ℕ) : ZMod p) * x ^ i) =
        ∑ i ∈ Finset.range (p - 1), ((i + 1 : ℕ) : ZMod p) * y ^ i) :
    x = y := by
  let S : ZMod p → ZMod p := fun z =>
    ∑ i ∈ Finset.range (p - 1), ((i + 1 : ℕ) : ZMod p) * z ^ i
  have hxyS : S x = S y := by simpa [S] using hxy
  have hzero_iff : ∀ z : ZMod p, S z = 0 ↔ z = 1 := by
    intro z
    simpa [S] using putnam_1983_a3_sum_eq_zero_iff p hpodd z
  by_cases hSx : S x = 0
  · have hx_one : x = 1 := (hzero_iff x).1 hSx
    have hy_one : y = 1 := (hzero_iff y).1 (by
      rw [← hxyS]
      exact hSx)
    rw [hx_one, hy_one]
  · have hx_ne : x ≠ 1 := by
      intro hx_one
      exact hSx ((hzero_iff x).2 hx_one)
    have hy_ne : y ≠ 1 := by
      intro hy_one
      have hSy : S y = 0 := (hzero_iff y).2 hy_one
      exact hSx (by
        rw [hxyS]
        exact hSy)
    have hx_mul : (x - 1) * S x = -1 := by
      simpa [S, hx_ne] using putnam_1983_a3_eval_mul p x
    have hy_mul : (y - 1) * S y = -1 := by
      simpa [S, hy_ne] using putnam_1983_a3_eval_mul p y
    have hy_mul_x : (y - 1) * S x = -1 := by
      rw [hxyS]
      exact hy_mul
    have hsub : x - 1 = y - 1 := by
      exact mul_right_cancel₀ hSx (by rw [hx_mul, hy_mul_x])
    exact (sub_left_inj (a := (1 : ZMod p))).1 hsub

private lemma putnam_1983_a3_nat_eq_of_zmod_eq
    {p a b : ℕ}
    (ha : a ∈ Finset.Icc 1 p) (hb : b ∈ Finset.Icc 1 p)
    (hab : (a : ZMod p) = (b : ZMod p)) :
    a = b := by
  have hmod : a ≡ b [MOD p] := (ZMod.natCast_eq_natCast_iff a b p).1 hab
  have ha_bounds : 1 ≤ a ∧ a ≤ p := by simpa [Finset.mem_Icc] using ha
  have hb_bounds : 1 ≤ b ∧ b ≤ p := by simpa [Finset.mem_Icc] using hb
  by_cases hap : a = p
  · subst a
    have hbmod0 : b % p = 0 := by
      simpa [Nat.ModEq, Nat.mod_self] using hmod.symm
    have hp_dvd_b : p ∣ b := Nat.dvd_of_mod_eq_zero hbmod0
    have hp_le_b : p ≤ b := Nat.le_of_dvd hb_bounds.1 hp_dvd_b
    omega
  · have ha_lt : a < p := lt_of_le_of_ne ha_bounds.2 hap
    by_cases hbp : b = p
    · subst b
      have hamod0 : a % p = 0 := by
        simpa [Nat.ModEq, Nat.mod_self] using hmod
      have hp_dvd_a : p ∣ a := Nat.dvd_of_mod_eq_zero hamod0
      have hp_le_a : p ≤ a := Nat.le_of_dvd ha_bounds.1 hp_dvd_a
      omega
    · have hb_lt : b < p := lt_of_le_of_ne hb_bounds.2 hbp
      exact Nat.ModEq.eq_of_lt_of_lt hmod ha_lt hb_lt

/--
Let $p$ be in the set $\{3,5,7,11,\dots\}$ of odd primes and let $F(n)=1+2n+3n^2+\dots+(p-1)n^{p-2}$. Prove that if $a$ and $b$ are distinct integers in $\{0,1,2,\dots,p-1\}$ then $F(a)$ and $F(b)$ are not congruent modulo $p$, that is, $F(a)-F(b)$ is not exactly divisible by $p$.
-/
theorem putnam_1983_a3
(p : ℕ)
(F : ℕ → ℕ)
(poddprime : Odd p ∧ p.Prime)
(hF : ∀ n : ℕ, F n = ∑ i ∈ Finset.range (p - 1), (i + 1) * n ^ i)
: ∀ a ∈ Finset.Icc 1 p, ∀ b ∈ Finset.Icc 1 p, a ≠ b → ¬(F a ≡ F b [MOD p]) :=
by
  letI : Fact p.Prime := ⟨poddprime.2⟩
  intro a ha b hb hab_ne hcong
  have hFab_zmod : ((F a : ℕ) : ZMod p) = ((F b : ℕ) : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff (F a) (F b) p).2 hcong
  have hFa_cast :
      ((F a : ℕ) : ZMod p) =
        ∑ i ∈ Finset.range (p - 1), ((i + 1 : ℕ) : ZMod p) * ((a : ℕ) : ZMod p) ^ i := by
    rw [hF a]
    simp [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  have hFb_cast :
      ((F b : ℕ) : ZMod p) =
        ∑ i ∈ Finset.range (p - 1), ((i + 1 : ℕ) : ZMod p) * ((b : ℕ) : ZMod p) ^ i := by
    rw [hF b]
    simp [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  have hsum_eq :
      (∑ i ∈ Finset.range (p - 1), ((i + 1 : ℕ) : ZMod p) * ((a : ℕ) : ZMod p) ^ i) =
        ∑ i ∈ Finset.range (p - 1), ((i + 1 : ℕ) : ZMod p) * ((b : ℕ) : ZMod p) ^ i := by
    rw [← hFa_cast, ← hFb_cast]
    exact hFab_zmod
  have hz_eq : ((a : ℕ) : ZMod p) = ((b : ℕ) : ZMod p) :=
    putnam_1983_a3_zmod_injective p poddprime.1 _ _ hsum_eq
  exact hab_ne (putnam_1983_a3_nat_eq_of_zmod_eq ha hb hz_eq)
