import Submission.DyadicPair
import Submission.ResidueReduction

namespace Submission.DyadicCover

open LeanEval.NumberTheory
open Submission.ResidueReduction

private theorem prime_mod_three_coprime
    {d : ℕ} (hd3 : d % 3 = 2) :
    (d - 1).Coprime 3 := by
  apply Nat.Coprime.symm
  apply Nat.prime_three.coprime_iff_not_dvd.mpr
  intro h
  obtain ⟨q, hq⟩ := h
  omega

/-- If `d` is prime and `d = 2 (mod 3)`, cubing is a bijection modulo
`3d`.  The factor `3` is harmless because cubing is the identity modulo
three, while the nonzero classes modulo `d` form a group of order coprime to
three. -/
theorem exists_cube_root_three_mul_prime
    (d : ℕ) (hd : d.Prime) (hd3 : d % 3 = 2)
    (r : ZMod (3 * d)) :
    ∃ u : ZMod (3 * d), u ^ 3 = r := by
  letI : Fact d.Prime := ⟨hd⟩
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3d : (3 : ℕ).Coprime d :=
    Nat.prime_three.coprime_iff_not_dvd.mpr (by
      intro h
      have hzero := Nat.mod_eq_zero_of_dvd h
      omega)
  let e : ZMod (3 * d) ≃+* ZMod 3 × ZMod d :=
    ZMod.chineseRemainder h3d
  let r3 : ZMod 3 := (e r).1
  let rd : ZMod d := (e r).2
  have hr3 : r3 ^ 3 = r3 := by
    simp [r3]
  obtain ⟨ud, hud⟩ : ∃ ud : ZMod d, ud ^ 3 = rd := by
    by_cases hrd : rd = 0
    · exact ⟨0, by simp [hrd]⟩
    · let ur : (ZMod d)ˣ := Units.mk0 rd hrd
      have hcard : (Nat.card (ZMod d)ˣ).Coprime 3 := by
        rw [Nat.card_eq_fintype_card, ZMod.card_units d]
        exact prime_mod_three_coprime hd3
      obtain ⟨v, hv⟩ :=
        hcard.pow_left_bijective.surjective ur
      refine ⟨(v : ZMod d), ?_⟩
      have hv' := congrArg (fun w : (ZMod d)ˣ ↦ (w : ZMod d)) hv
      simpa [ur] using hv'
  let u : ZMod (3 * d) := e.symm (r3, ud)
  refine ⟨u, ?_⟩
  apply e.injective
  simp [u, r3, rd, hr3, hud]

/-- On a scale `a = d 2^k`, with `d` prime and `d = 2 (mod 3)`, every
class modulo `24a` is a sum of three cubes below `a`.

One cube first represents the target modulo `3d`.  Choosing either its least
representative or that representative plus `3d` makes the remaining
two-adic target odd.  The other two cubes are a complementary pair with sum
an odd multiple of `3d`; `DyadicPair.exists_complementary_cube_pair` shows
that these pairs cover every odd class modulo `2^(k+3)`. -/
theorem three_cube_cover_dyadic
    (d k n : ℕ) (hd : d.Prime) (hd3 : d % 3 = 2)
    (hd41 : 41 ≤ d) (hk : 3 ≤ k) :
    ∃ x y z : ℕ,
      x < d * 2 ^ k ∧ y < d * 2 ^ k ∧ z < d * 2 ^ k ∧
        Nat.ModEq (24 * (d * 2 ^ k)) (x ^ 3 + y ^ 3 + z ^ 3) n ∧
          2 * (x ^ 3 + y ^ 3 + z ^ 3) + 12 * (d * 2 ^ k) ≤
            (d * 2 ^ k) ^ 3 := by
  let P := 2 ^ (k + 3)
  let Q := 3 * d
  let M := P * Q
  have hdpos : 0 < d := hd.pos
  letI : NeZero P := ⟨by positivity⟩
  letI : NeZero Q := ⟨by dsimp [Q]; omega⟩
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨tQ, htQ⟩ :=
    exists_cube_root_three_mul_prime d hd hd3 (n : ZMod Q)
  let t := tQ.val
  let z := if n % 2 = t % 2 then t + Q else t
  have hQodd : Odd Q := by
    dsimp [Q]
    exact Odd.mul (by norm_num) (hd.odd_of_ne_two (by omega))
  have hzParity : (n + z) % 2 = 1 := by
    dsimp [z]
    split
    · rw [Nat.add_mod]
      have hQmod : Q % 2 = 1 := Nat.odd_iff.mp hQodd
      omega
    · rw [Nat.add_mod]
      omega
  have hzQ : (z : ZMod Q) ^ 3 = n := by
    have htcast : (t : ZMod Q) = tQ := ZMod.natCast_zmod_val tQ
    dsimp [z]
    split
    · rw [Nat.cast_add, show (Q : ZMod Q) = 0 by simp, add_zero,
        htcast, htQ]
    · simpa only [htcast] using htQ
  let targetP : ZMod P := (n : ZMod P) - (z : ZMod P) ^ 3
  let r := targetP.val
  have hrlt : r < P := ZMod.val_lt targetP
  have htwoP : 2 ∣ P := by
    dsimp [P]
    have hone : 1 ≤ k + 3 := by omega
    simpa only [pow_one] using (pow_dvd_pow 2 hone)
  have hnz2 : (n : ZMod 2) + z = 1 := by
    rw [← Nat.cast_add]
    apply (ZMod.natCast_eq_natCast_iff _ _ 2).2
    simpa only [Nat.ModEq, Nat.one_mod] using hzParity
  have hr2 : (r : ZMod 2) = 1 := by
    have hrP : (r : ZMod P) = targetP := ZMod.natCast_zmod_val targetP
    have hmap :=
      congrArg (ZMod.castHom htwoP (ZMod 2)) hrP
    simp only [ZMod.castHom_apply, targetP, map_sub, map_pow] at hmap
    have hcast (v : ℕ) :
        (ZMod.cast (v : ZMod P) : ZMod 2) = (v : ZMod 2) :=
      ZMod.cast_natCast htwoP v
    have hmap' :
        (r : ZMod 2) = (n : ZMod 2) - (z : ZMod 2) ^ 3 := by
      simpa only [hcast] using hmap
    have hzpow : (z : ZMod 2) ^ 3 = z := by
      have hzsq : (z : ZMod 2) ^ 2 = z := by
        exact ZMod.pow_card (z : ZMod 2)
      calc
        (z : ZMod 2) ^ 3 = (z : ZMod 2) ^ 2 * z := by ring
        _ = (z : ZMod 2) * z := by rw [hzsq]
        _ = (z : ZMod 2) ^ 2 := by ring
        _ = z := hzsq
    rw [hzpow] at hmap'
    have hneg : -(z : ZMod 2) = z := by
      have hzz : (z : ZMod 2) + z = 0 :=
        CharTwo.add_self_eq_zero (z : ZMod 2)
      calc
        -(z : ZMod 2) = 0 - z := by abel
        _ = (z + z) - z := by rw [hzz]
        _ = z := by abel
    calc
      (r : ZMod 2) = (n : ZMod 2) - z := hmap'
      _ = (n : ZMod 2) + z := by rw [sub_eq_add_neg, hneg]
      _ = 1 := hnz2
  have hrodd : Odd r := by
    rw [Nat.odd_iff]
    simpa [Nat.ModEq] using (ZMod.natCast_eq_natCast_iff _ _ 2).mp hr2
  let L := 2 ^ (k - 2) - 1
  let C := L * Q
  have hLodd : Odd L := by
    dsimp [L]
    have hpowEven : Even (2 ^ (k - 2)) := by
      refine ⟨2 ^ (k - 3), ?_⟩
      calc
        2 ^ (k - 2) = 2 ^ ((k - 3) + 1) := by
          congr 1
          omega
        _ = 2 ^ (k - 3) * 2 := by rw [pow_succ]
        _ = 2 ^ (k - 3) + 2 ^ (k - 3) := by ring
    obtain ⟨j, hj⟩ := hpowEven
    rw [Nat.odd_iff]
    have hpowPos := pow_pos (by omega : 0 < (2 : ℕ)) (k - 2)
    omega
  have hCodd : Odd C := Odd.mul hLodd hQodd
  have hCbound : P ≤ C := by
    have hpow : 2 ^ (k + 3) = 32 * 2 ^ (k - 2) := by
      rw [show k + 3 = (k - 2) + 5 by omega, pow_add]
      norm_num
      ring
    have ht : 2 ≤ 2 ^ (k - 2) :=
      Nat.one_lt_pow (by omega) (by omega)
    have hbase :
        32 * 2 ^ (k - 2) ≤ 64 * (2 ^ (k - 2) - 1) := by
      omega
    have hd64 : 64 ≤ 3 * d := by omega
    have hmul := Nat.mul_le_mul_right (2 ^ (k - 2) - 1) hd64
    dsimp [C, L, P, Q]
    rw [hpow]
    calc
      32 * 2 ^ (k - 2) ≤ 64 * (2 ^ (k - 2) - 1) := hbase
      _ ≤ (2 ^ (k - 2) - 1) * (3 * d) := by
        simpa only [mul_comm] using hmul
  obtain ⟨x, y, hxP, hyC, hxy, hpair⟩ :=
    Submission.DyadicPair.exists_complementary_cube_pair
      (k + 3) C r (by omega) hCbound hCodd hrlt hrodd
  have hCscale : C < d * 2 ^ k := by
    have hpow : 2 ^ k = 4 * 2 ^ (k - 2) := by
      rw [show k = (k - 2) + 2 by omega, pow_add]
      norm_num
      ring
    have hcoef :
        3 * (2 ^ (k - 2) - 1) < 4 * 2 ^ (k - 2) := by
      have := pow_pos (by omega : 0 < (2 : ℕ)) (k - 2)
      omega
    have hmul := Nat.mul_lt_mul_of_pos_right hcoef hd.pos
    dsimp [C, L, Q]
    rw [hpow]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hmul
  have hx8 : x < 8 * 2 ^ k := by
    rw [pow_add] at hxP
    norm_num at hxP
    simpa [mul_comm] using hxP
  have hx : x < d * 2 ^ k := by
    have hmul :=
      Nat.mul_lt_mul_of_pos_right (by omega : 8 < d)
        (pow_pos (by omega : 0 < (2 : ℕ)) k)
    exact hx8.trans hmul
  have hy : y < d * 2 ^ k := hyC.trans_lt hCscale
  have hz6 : z < 6 * d := by
    have ht : t < Q := ZMod.val_lt tQ
    dsimp [z]
    split
    · dsimp [Q] at ht ⊢
      omega
    · dsimp [Q] at ht ⊢
      omega
  have hz : z < d * 2 ^ k := by
    have hpow : 8 ≤ 2 ^ k :=
      Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) hk
    have hmul := Nat.mul_le_mul_left d hpow
    omega
  have hsmall :
      2 * (x ^ 3 + y ^ 3 + z ^ 3) + 12 * (d * 2 ^ k) ≤
        (d * 2 ^ k) ^ 3 := by
    let a := d * 2 ^ k
    have ha33 : 33 ≤ a := by
      dsimp [a]
      have hpow : 8 ≤ 2 ^ k :=
        Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) hk
      have hmul := Nat.mul_le_mul hd41 hpow
      omega
    have hx5 : 5 * x ≤ a := by
      have h40 : 40 * 2 ^ k ≤ d * 2 ^ k :=
        Nat.mul_le_mul_right (2 ^ k) (by omega)
      dsimp [a]
      omega
    have hCfour : 4 * C ≤ 3 * a := by
      have hpow : 2 ^ k = 4 * 2 ^ (k - 2) := by
        rw [show k = (k - 2) + 2 by omega, pow_add]
        norm_num
        ring
      have hsub : 2 ^ (k - 2) - 1 ≤ 2 ^ (k - 2) := Nat.sub_le _ _
      have hmul := Nat.mul_le_mul_left (12 * d) hsub
      calc
        4 * C = (12 * d) * (2 ^ (k - 2) - 1) := by
          dsimp [C, L, Q]
          ring
        _ ≤ (12 * d) * 2 ^ (k - 2) := hmul
        _ = 3 * a := by
          dsimp [a]
          rw [hpow]
          ring
    have hy4 : 4 * y ≤ 3 * a :=
      (Nat.mul_le_mul_left 4 hyC).trans hCfour
    have hz4 : 4 * z ≤ 3 * a := by
      have hpow : 8 ≤ 2 ^ k :=
        Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) hk
      have hmul := Nat.mul_le_mul_left (3 * d) hpow
      calc
        4 * z ≤ (3 * d) * 8 := by omega
        _ ≤ (3 * d) * 2 ^ k := hmul
        _ = 3 * a := by
          dsimp [a]
          ring
    have hbound
        (v w : ℕ) (hv8 : 8 * v ≤ 3 * a) (hw4 : 4 * w ≤ 3 * a) :
        2 * (x ^ 3 + v ^ 3 + w ^ 3) + 12 * a ≤ a ^ 3 := by
      have hxpow := Nat.pow_le_pow_left hx5 3
      have hvpow := Nat.pow_le_pow_left hv8 3
      have hwpow := Nat.pow_le_pow_left hw4 3
      norm_num [mul_pow] at hxpow hvpow hwpow
      have hx100 : 100 * x ^ 3 ≤ a ^ 3 := by omega
      have hv16 : 16 * v ^ 3 ≤ a ^ 3 := by omega
      have hw64 : 64 * w ^ 3 ≤ 27 * a ^ 3 := hwpow
      have hx1600 : 1600 * x ^ 3 ≤ 16 * a ^ 3 := by omega
      have hv1600 : 1600 * v ^ 3 ≤ 100 * a ^ 3 := by omega
      have hw1600 : 1600 * w ^ 3 ≤ 675 * a ^ 3 := by omega
      have hsum :
          1600 * (x ^ 3 + v ^ 3 + w ^ 3) ≤ 791 * a ^ 3 := by
        omega
      have ha2 : 1067 ≤ a ^ 2 := by
        have hasquare := Nat.pow_le_pow_left ha33 2
        norm_num at hasquare
        omega
      have hcoef : 9600 ≤ 9 * a ^ 2 := by omega
      have hmargin : 9600 * a ≤ 9 * a ^ 3 := by
        calc
          9600 * a ≤ (9 * a ^ 2) * a :=
            Nat.mul_le_mul_right a hcoef
          _ = 9 * a ^ 3 := by ring
      have hscaled :
          1600 * (x ^ 3 + v ^ 3 + w ^ 3) + 9600 * a ≤
            800 * a ^ 3 := by
        calc
          1600 * (x ^ 3 + v ^ 3 + w ^ 3) + 9600 * a ≤
              791 * a ^ 3 + 9 * a ^ 3 := Nat.add_le_add hsum hmargin
          _ = 800 * a ^ 3 := by ring
      omega
    by_cases hk3 : k = 3
    · subst k
      have hy8 : 8 * y ≤ 3 * a := by
        norm_num [a, C, L, Q] at hyC ⊢
        omega
      exact hbound y z hy8 hz4
    · have hk4 : 4 ≤ k := by omega
      have hz8 : 8 * z ≤ 3 * a := by
        have hpow : 16 ≤ 2 ^ k :=
          Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) hk4
        have hmul := Nat.mul_le_mul_left (3 * d) hpow
        calc
          8 * z ≤ (3 * d) * 16 := by omega
          _ ≤ (3 * d) * 2 ^ k := hmul
          _ = 3 * a := by
            dsimp [a]
            ring
      simpa only [add_comm, add_left_comm, add_assoc] using
        hbound z y hz8 hy4
  have hmodP :
      Nat.ModEq P (x ^ 3 + y ^ 3 + z ^ 3) n := by
    rw [← ZMod.natCast_eq_natCast_iff]
    have hpairP :
        (x : ZMod P) ^ 3 + (y : ZMod P) ^ 3 = targetP := by
      have hpairCast :
          (x : ZMod P) ^ 3 + (y : ZMod P) ^ 3 = r := by
        have hcast := (ZMod.natCast_eq_natCast_iff _ _ P).2 hpair
        push_cast at hcast
        exact hcast
      rw [hpairCast, ZMod.natCast_zmod_val targetP]
    push_cast
    rw [hpairP]
    dsimp [targetP]
    abel
  have hmodQ :
      Nat.ModEq Q (x ^ 3 + y ^ 3 + z ^ 3) n := by
    rw [← ZMod.natCast_eq_natCast_iff]
    have hxyQ : (x : ZMod Q) + y = 0 := by
      rw [← Nat.cast_add, hxy]
      dsimp [C]
      simp
    have hyQ : (y : ZMod Q) = -(x : ZMod Q) := by
      linear_combination hxyQ
    push_cast
    rw [hyQ, hzQ]
    ring
  have hPQ : P.Coprime Q := by
    dsimp [P, Q]
    apply Nat.Coprime.pow_left
    exact Nat.coprime_two_left.mpr (by
      apply Odd.mul
      · norm_num
      · exact hd.odd_of_ne_two (by omega))
  have hmodM : Nat.ModEq M (x ^ 3 + y ^ 3 + z ^ 3) n := by
    dsimp only [M]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hPQ).mp ⟨hmodP, hmodQ⟩
  have hmodulus : M = 24 * (d * 2 ^ k) := by
    dsimp [M, P, Q]
    rw [pow_add]
    norm_num
    ring
  refine ⟨x, y, z, hx, hy, hz, ?_, hsmall⟩
  simpa only [hmodulus] using hmodM

theorem hasBoundedCubeCover_dyadic
    (d k : ℕ) (hd : d.Prime) (hd3 : d % 3 = 2)
    (hd41 : 41 ≤ d) (hk : 3 ≤ k) :
    HasBoundedCubeCover (d * 2 ^ k) := by
  intro n
  let a := d * 2 ^ k
  let shift := 6 * a ^ 3 + 6 * a
  obtain ⟨x, y, z, hx, hy, hz, hmod, hsmall⟩ :=
    three_cube_cover_dyadic d k (n + 24 * a - shift % (24 * a))
      hd hd3 hd41 hk
  refine ⟨x, y, z, hx, hy, hz, ?_, ?_⟩
  have hshift :
      Nat.ModEq (24 * a)
        (n + 24 * a - shift % (24 * a) + shift) n := by
    have hpos : 0 < 24 * a := by
      dsimp [a]
      exact Nat.mul_pos (by norm_num)
        (Nat.mul_pos hd.pos (pow_pos (by norm_num) k))
    have hle : shift % (24 * a) ≤ n + 24 * a := by
      have hlt := Nat.mod_lt shift hpos
      omega
    have hreduce :
        Nat.ModEq (24 * a)
          (n + 24 * a - shift % (24 * a) + shift)
          (n + 24 * a) := by
      calc
        n + 24 * a - shift % (24 * a) + shift ≡
            n + 24 * a - shift % (24 * a) + shift % (24 * a)
              [MOD 24 * a] :=
          ((Nat.mod_modEq shift (24 * a)).symm.add_left
            (n + 24 * a - shift % (24 * a)))
        _ = n + 24 * a := Nat.sub_add_cancel hle
    have hbase : Nat.ModEq (24 * a) (n + 24 * a) n := by
      rw [Nat.ModEq, Nat.add_mod]
      simp
    exact hreduce.trans hbase
  simpa only [shift, a, Nat.add_assoc] using
    ((hmod.add_right shift).trans hshift)
  simpa only [a] using hsmall

end Submission.DyadicCover
