import Mathlib

open Filter Topology Set Nat

lemma putnam_2008_b4_eval_modEq_of_modEq {n : ℕ} {a b : ℤ} (f : Polynomial ℤ)
    (hab : a ≡ b [ZMOD n]) : f.eval a ≡ f.eval b [ZMOD n] := by
  have hx : (a : ZMod n) = b := by
    exact (ZMod.intCast_eq_intCast_iff a b n).2 hab
  have hy : Polynomial.eval₂ (Int.castRingHom (ZMod n)) ((Int.castRingHom (ZMod n)) a) f =
      Polynomial.eval₂ (Int.castRingHom (ZMod n)) ((Int.castRingHom (ZMod n)) b) f := by
    change Polynomial.eval₂ (Int.castRingHom (ZMod n)) (a : ZMod n) f =
      Polynomial.eval₂ (Int.castRingHom (ZMod n)) (b : ZMod n) f
    rw [hx]
  rw [Polynomial.eval₂_hom, Polynomial.eval₂_hom] at hy
  exact (ZMod.intCast_eq_intCast_iff (f.eval a) (f.eval b) n).1 hy

lemma putnam_2008_b4_eval_add_modeq_linear (f : Polynomial ℤ) (x y : ℤ) (n : ℕ)
    (hdvd : (n : ℤ) ∣ y ^ 2) :
    f.eval (x + y) ≡ f.eval x + f.derivative.eval x * y [ZMOD n] := by
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion f x y
  rw [hk]
  have hterm : k * y ^ 2 ≡ 0 [ZMOD n] := by
    rw [Int.modEq_zero_iff_dvd]
    exact dvd_mul_of_dvd_right hdvd k
  simpa [add_assoc] using
    (Int.ModEq.add (Int.ModEq.refl (f.eval x + f.derivative.eval x * y)) hterm)

lemma putnam_2008_b4_eval_add_prime_modeq_of_derivative_zero (p : ℕ) (f : Polynomial ℤ)
    (x : ℤ) (hder : f.derivative.eval x ≡ 0 [ZMOD p]) :
    f.eval (x + p) ≡ f.eval x [ZMOD p ^ 2] := by
  have hlin : f.eval (x + (p : ℤ)) ≡
      f.eval x + f.derivative.eval x * (p : ℤ) [ZMOD p ^ 2] := by
    apply putnam_2008_b4_eval_add_modeq_linear
    change ((p ^ 2 : ℕ) : ℤ) ∣ (p : ℤ) ^ 2
    norm_num [pow_two]
  have hderp : f.derivative.eval x * (p : ℤ) ≡ 0 [ZMOD p ^ 2] := by
    have := Int.ModEq.mul_right' (c := (p : ℤ)) hder
    simpa [pow_two] using this
  have hsum : f.eval x + f.derivative.eval x * (p : ℤ) ≡ f.eval x [ZMOD p ^ 2] := by
    simpa using (Int.ModEq.add (Int.ModEq.refl (f.eval x)) hderp)
  exact hlin.trans hsum

lemma putnam_2008_b4_derivative_not_modEq_zero_of_injective_mod_sq
    (p : ℕ) (hp : Nat.Prime p) (f : Polynomial ℤ)
    (hh : ∀ i j : Finset.range (p ^ 2),
      f.eval (i : ℤ) ≡ f.eval (j : ℤ) [ZMOD p ^ 2] → i = j)
    (x : ℕ) : ¬ f.derivative.eval (x : ℤ) ≡ 0 [ZMOD p] := by
  intro hderx
  let r : ℕ := x % p
  have hp0 : 0 < p := hp.pos
  have hrlt : r < p := Nat.mod_lt x hp0
  have hrp_lt : r + p < p ^ 2 := by
    have hle : r + p < p + p := Nat.add_lt_add_right hrlt p
    have hpp : p + p ≤ p * p := by nlinarith [hp.two_le]
    rw [pow_two]
    exact lt_of_lt_of_le hle hpp
  have hr_lt_sq : r < p ^ 2 := by
    have h : r < r + p := by omega
    exact lt_trans h hrp_lt
  let ir : Finset.range (p ^ 2) := ⟨r, Finset.mem_range.mpr hr_lt_sq⟩
  let jr : Finset.range (p ^ 2) := ⟨r + p, Finset.mem_range.mpr hrp_lt⟩
  have hder_r : f.derivative.eval (r : ℤ) ≡ 0 [ZMOD p] := by
    have hxr : (r : ℤ) ≡ (x : ℤ) [ZMOD p] := by
      exact (Int.natCast_modEq_iff).2 (Nat.mod_modEq x p)
    exact (putnam_2008_b4_eval_modEq_of_modEq f.derivative hxr).trans hderx
  have hcong0 : f.eval ((r : ℤ) + (p : ℤ)) ≡ f.eval (r : ℤ) [ZMOD p ^ 2] :=
    putnam_2008_b4_eval_add_prime_modeq_of_derivative_zero p f (r : ℤ) hder_r
  have hcong : f.eval (jr : ℤ) ≡ f.eval (ir : ℤ) [ZMOD p ^ 2] := by
    simpa [ir, jr, Nat.cast_add] using hcong0
  have heq : jr = ir := hh jr ir hcong
  have hval : r + p = r := congrArg Subtype.val heq
  omega

/--
Let $p$ be a prime number. Let $h(x)$ be a polynomial with integer coefficients such that $h(0), h(1), \dots, h(p^2-1)$ are distinct modulo $p^2$. Show that $h(0), h(1), \dots, h(p^3-1)$ are distinct modulo $p^3$.
-/
theorem putnam_2008_b4
(p : ℕ)
(hp : Nat.Prime p)
(h : Polynomial ℤ)
(hh : ∀ i j : Finset.range (p ^ 2), h.eval i ≡ h.eval j [ZMOD p ^ 2] → i = j)
: (∀ i j : Finset.range (p ^ 3), h.eval i ≡ h.eval j [ZMOD p ^ 3] → i = j) :=
by
  intro i j hij
  have hp0 : 0 < p := hp.pos
  have hp2pos : 0 < p ^ 2 := pow_pos hp0 2
  let i2 : Finset.range (p ^ 2) :=
    ⟨(i : ℕ) % (p ^ 2), Finset.mem_range.mpr (Nat.mod_lt (i : ℕ) hp2pos)⟩
  let j2 : Finset.range (p ^ 2) :=
    ⟨(j : ℕ) % (p ^ 2), Finset.mem_range.mpr (Nat.mod_lt (j : ℕ) hp2pos)⟩
  have hi2_mod : (i2 : ℤ) ≡ (i : ℤ) [ZMOD p ^ 2] := by
    have h := (Int.natCast_modEq_iff).2 (Nat.mod_modEq (i : ℕ) (p ^ 2))
    simp only [i2]
    exact_mod_cast h
  have hj2_mod : (j2 : ℤ) ≡ (j : ℤ) [ZMOD p ^ 2] := by
    have h := (Int.natCast_modEq_iff).2 (Nat.mod_modEq (j : ℕ) (p ^ 2))
    simp only [j2]
    exact_mod_cast h
  have hmod_p2 : h.eval (i : ℤ) ≡ h.eval (j : ℤ) [ZMOD p ^ 2] := by
    apply Int.ModEq.of_dvd _ hij
    use (p : ℤ)
    norm_num [pow_succ, pow_two]
  have hcong_i2j2 : h.eval (i2 : ℤ) ≡ h.eval (j2 : ℤ) [ZMOD p ^ 2] := by
    exact ((putnam_2008_b4_eval_modEq_of_modEq h hi2_mod).trans hmod_p2).trans
      (putnam_2008_b4_eval_modEq_of_modEq h hj2_mod).symm
  have hi2eqj2 : i2 = j2 := hh i2 j2 hcong_i2j2
  have hmod_nat_p2 : (i : ℕ) ≡ (j : ℕ) [MOD p ^ 2] := by
    have hvals : (i : ℕ) % (p ^ 2) = (j : ℕ) % (p ^ 2) :=
      congrArg Subtype.val hi2eqj2
    calc
      (i : ℕ) ≡ (i : ℕ) % (p ^ 2) [MOD p ^ 2] :=
        (Nat.mod_modEq (i : ℕ) (p ^ 2)).symm
      _ = (j : ℕ) % (p ^ 2) := hvals
      _ ≡ (j : ℕ) [MOD p ^ 2] := Nat.mod_modEq (j : ℕ) (p ^ 2)
  have hmod_int_p2 : (i : ℤ) ≡ (j : ℤ) [ZMOD p ^ 2] :=
    (Int.natCast_modEq_iff).2 hmod_nat_p2
  obtain ⟨t, ht⟩ := (Int.modEq_iff_add_fac).1 hmod_int_p2
  have hshift : h.eval (j : ℤ) ≡
      h.eval (i : ℤ) + h.derivative.eval (i : ℤ) * (((p ^ 2 : ℕ) : ℤ) * t)
        [ZMOD p ^ 3] := by
    have hsq : ((p ^ 3 : ℕ) : ℤ) ∣ (((p ^ 2 : ℕ) : ℤ) * t) ^ 2 := by
      use (p : ℤ) * t ^ 2
      norm_num [pow_succ, pow_two]
      ring
    simpa [ht] using
      putnam_2008_b4_eval_add_modeq_linear h (i : ℤ) (((p ^ 2 : ℕ) : ℤ) * t)
        (p ^ 3) hsq
  have hsum : h.eval (i : ℤ) +
        h.derivative.eval (i : ℤ) * (((p ^ 2 : ℕ) : ℤ) * t) ≡
      h.eval (i : ℤ) [ZMOD p ^ 3] := by
    exact (hij.trans hshift).symm
  have hder_mul_zero :
      h.derivative.eval (i : ℤ) * (((p ^ 2 : ℕ) : ℤ) * t) ≡ 0 [ZMOD p ^ 3] := by
    have hsum' : h.eval (i : ℤ) +
          h.derivative.eval (i : ℤ) * (((p ^ 2 : ℕ) : ℤ) * t) ≡
        h.eval (i : ℤ) + 0 [ZMOD p ^ 3] := by
      simpa using hsum
    exact Int.ModEq.add_left_cancel' (h.eval (i : ℤ)) hsum'
  have hmul_cancel_shape :
      (h.derivative.eval (i : ℤ) * t) * ((p ^ 2 : ℕ) : ℤ) ≡
        0 * ((p ^ 2 : ℕ) : ℤ) [ZMOD (p : ℤ) * ((p ^ 2 : ℕ) : ℤ)] := by
    simpa [pow_succ, pow_two, mul_assoc, mul_left_comm, mul_comm] using hder_mul_zero
  have hp2_ne : ((p ^ 2 : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast (pow_ne_zero 2 hp.ne_zero)
  have hdt_mod : h.derivative.eval (i : ℤ) * t ≡ 0 [ZMOD p] :=
    Int.ModEq.mul_right_cancel' hp2_ne hmul_cancel_shape
  have hp_dvd_dt : (p : ℤ) ∣ h.derivative.eval (i : ℤ) * t :=
    Int.modEq_zero_iff_dvd.mp hdt_mod
  have hder_not_mod : ¬ h.derivative.eval (i : ℤ) ≡ 0 [ZMOD p] :=
    putnam_2008_b4_derivative_not_modEq_zero_of_injective_mod_sq p hp h hh (i : ℕ)
  have hp_not_dvd_der : ¬ (p : ℤ) ∣ h.derivative.eval (i : ℤ) := by
    intro hd
    exact hder_not_mod (Int.modEq_zero_iff_dvd.mpr hd)
  have hp_dvd_t : (p : ℤ) ∣ t := by
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    exact Or.resolve_left ((Prime.dvd_mul hpz).1 hp_dvd_dt) hp_not_dvd_der
  obtain ⟨s, hs⟩ := hp_dvd_t
  have hfinal_int : (i : ℤ) ≡ (j : ℤ) [ZMOD p ^ 3] := by
    rw [Int.modEq_iff_add_fac]
    use s
    calc
      (j : ℤ) = (i : ℤ) + ((p ^ 2 : ℕ) : ℤ) * t := ht
      _ = (i : ℤ) + ((p ^ 3 : ℕ) : ℤ) * s := by
        rw [hs]
        norm_num [pow_succ, pow_two]
        ring
  have hfinal_nat : (i : ℕ) ≡ (j : ℕ) [MOD p ^ 3] :=
    (Int.natCast_modEq_iff).1 hfinal_int
  have hval : (i : ℕ) = (j : ℕ) :=
    Nat.ModEq.eq_of_lt_of_lt hfinal_nat (Finset.mem_range.mp i.property)
      (Finset.mem_range.mp j.property)
  exact Subtype.ext hval
