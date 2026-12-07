import Mathlib

open Topology Filter Polynomial Set

private def putnam_2001_b4_height (q : ℚ) : ℕ :=
  max q.num.natAbs q.den

private lemma putnam_2001_b4_height_pos (q : ℚ) : 0 < putnam_2001_b4_height q := by
  exact lt_of_lt_of_le q.den_pos (le_max_right _ _)

private lemma putnam_2001_b4_height_neg (q : ℚ) :
    putnam_2001_b4_height (-q) = putnam_2001_b4_height q := by
  simp [putnam_2001_b4_height, Rat.neg_den]

private lemma putnam_2001_b4_coprime_sq_sub_sq_mul {a b : ℕ} (hab : a.Coprime b) :
    (Int.natAbs ((a : ℤ) ^ 2 - (b : ℤ) ^ 2)).Coprime (a * b) := by
  have dvd_sq (n : ℕ) : n ∣ n ^ 2 := by
    rw [pow_two]
    exact dvd_mul_right n n
  by_cases hle : a ^ 2 ≤ b ^ 2
  · have hnat : Int.natAbs ((a : ℤ) ^ 2 - (b : ℤ) ^ 2) = b ^ 2 - a ^ 2 := by
      rw [← Int.natCast_pow, ← Int.natCast_pow]
      exact Int.natAbs_natCast_sub_natCast_of_le hle
    rw [hnat]
    have hab2 : (a ^ 2).Coprime (b ^ 2) := hab.pow 2 2
    have hleft_sq : (a ^ 2).Coprime (b ^ 2 - a ^ 2) := by
      rw [Nat.coprime_sub_self_right hle]
      exact hab2
    have hleft : a.Coprime (b ^ 2 - a ^ 2) := hleft_sq.of_dvd_left (dvd_sq a)
    have hright_sq : (b ^ 2 - a ^ 2).Coprime (b ^ 2) := by
      rw [Nat.coprime_self_sub_left hle]
      exact hab2
    have hright : (b ^ 2 - a ^ 2).Coprime b := hright_sq.of_dvd_right (dvd_sq b)
    exact hleft.symm.mul_right hright
  · have hge : b ^ 2 ≤ a ^ 2 := le_of_not_ge hle
    have hnat : Int.natAbs ((a : ℤ) ^ 2 - (b : ℤ) ^ 2) = a ^ 2 - b ^ 2 := by
      rw [← Int.natCast_pow, ← Int.natCast_pow]
      exact Int.natAbs_natCast_sub_natCast_of_ge hge
    rw [hnat]
    have hab2 : (a ^ 2).Coprime (b ^ 2) := hab.pow 2 2
    have hleft_sq : (a ^ 2 - b ^ 2).Coprime (a ^ 2) := by
      rw [Nat.coprime_self_sub_left hge]
      exact hab2.symm
    have hleft : (a ^ 2 - b ^ 2).Coprime a := hleft_sq.of_dvd_right (dvd_sq a)
    have hright_sq : (b ^ 2).Coprime (a ^ 2 - b ^ 2) := by
      rw [Nat.coprime_sub_self_right hge]
      exact hab2.symm
    have hright : (a ^ 2 - b ^ 2).Coprime b :=
      hright_sq.symm.of_dvd_right (dvd_sq b)
    exact hleft.mul_right hright

private lemma putnam_2001_b4_height_nat {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hne : a ≠ b) :
    max a b < max (Int.natAbs ((a : ℤ) ^ 2 - (b : ℤ) ^ 2)) (a * b) := by
  by_cases ha1 : a = 1
  · subst a
    change max 1 b < max (Int.natAbs ((1 : ℤ) ^ 2 - (b : ℤ) ^ 2)) (1 * b)
    have hbgt : 1 < b := by omega
    have hnat : Int.natAbs ((1 : ℤ) ^ 2 - (b : ℤ) ^ 2) = b ^ 2 - 1 := by
      rw [← Int.natCast_one, ← Int.natCast_pow, ← Int.natCast_pow]
      exact Int.natAbs_natCast_sub_natCast_of_le (by nlinarith : 1 ^ 2 ≤ b ^ 2)
    rw [hnat]
    have hmax : max 1 b = b := max_eq_right (by omega)
    have hlt : b < b ^ 2 - 1 := (Nat.lt_sub_iff_add_lt).2 (by nlinarith)
    rw [hmax]
    exact lt_of_lt_of_le hlt (le_max_left _ _)
  · by_cases hb1 : b = 1
    · subst b
      change max a 1 < max (Int.natAbs ((a : ℤ) ^ 2 - (1 : ℤ) ^ 2)) (a * 1)
      have hagt : 1 < a := by omega
      have hnat : Int.natAbs ((a : ℤ) ^ 2 - (1 : ℤ) ^ 2) = a ^ 2 - 1 := by
        rw [← Int.natCast_one, ← Int.natCast_pow, ← Int.natCast_pow]
        exact Int.natAbs_natCast_sub_natCast_of_ge (by nlinarith : 1 ^ 2 ≤ a ^ 2)
      rw [hnat]
      have hmax : max a 1 = a := max_eq_left (by omega)
      have hlt : a < a ^ 2 - 1 := (Nat.lt_sub_iff_add_lt).2 (by nlinarith)
      rw [hmax]
      exact lt_of_lt_of_le hlt (le_max_left _ _)
    · have hagt : 1 < a := by omega
      have hbgt : 1 < b := by omega
      have hla : a < a * b := by nlinarith
      have hlb : b < a * b := by nlinarith
      exact lt_of_lt_of_le (max_lt hla hlb) (le_max_right _ _)

private lemma putnam_2001_b4_raw_step (q : ℚ) (hq : q ≠ 0) :
    q - 1 / q =
      ((q.num ^ 2 - (q.den : ℤ) ^ 2 : ℤ) : ℚ) /
        ((q.num * (q.den : ℤ) : ℤ) : ℚ) := by
  have hnum : (q.num : ℚ) ≠ 0 := by
    exact_mod_cast (Rat.num_ne_zero.mpr hq)
  have hden : (q.den : ℚ) ≠ 0 := by
    exact_mod_cast q.den_ne_zero
  conv_lhs => rw [← Rat.num_div_den q]
  field_simp [hnum, hden]
  norm_num
  ring

private lemma putnam_2001_b4_height_step_pos {q : ℚ} (hqpos : 0 < q) (hq1 : q ≠ 1) :
    putnam_2001_b4_height q < putnam_2001_b4_height (q - 1 / q) := by
  have hq0 : q ≠ 0 := ne_of_gt hqpos
  have hnumpos : 0 < q.num := Rat.num_pos.mpr hqpos
  have hnum_nat : (q.num.natAbs : ℤ) = q.num :=
    Int.natAbs_of_nonneg (le_of_lt hnumpos)
  have hdenpos_int : 0 < (q.den : ℤ) := by exact_mod_cast q.den_pos
  have hDpos : 0 < q.num * (q.den : ℤ) := mul_pos hnumpos hdenpos_int
  have hcop :
      (q.num ^ 2 - (q.den : ℤ) ^ 2).natAbs.Coprime
        (q.num * (q.den : ℤ)).natAbs := by
    have h0 :=
      putnam_2001_b4_coprime_sq_sub_sq_mul (a := q.num.natAbs) (b := q.den) q.reduced
    simpa [hnum_nat, Int.natAbs_mul] using h0
  have hrepr := putnam_2001_b4_raw_step q hq0
  have hnum_formula : (q - 1 / q).num = q.num ^ 2 - (q.den : ℤ) ^ 2 := by
    rw [hrepr]
    exact Rat.num_div_eq_of_coprime hDpos hcop
  have hden_formula_int : ((q - 1 / q).den : ℤ) = q.num * (q.den : ℤ) := by
    rw [hrepr]
    exact Rat.den_div_eq_of_coprime hDpos hcop
  have hden_formula : (q - 1 / q).den = q.num.natAbs * q.den := by
    have hrhs : q.num * (q.den : ℤ) = ((q.num.natAbs * q.den : ℕ) : ℤ) := by
      rw [← hnum_nat]
      simp
    exact_mod_cast hden_formula_int.trans hrhs
  have hne_num_den : q.num.natAbs ≠ q.den := by
    intro h
    have hnum_eq_den_int : q.num = (q.den : ℤ) := by
      rw [← hnum_nat, h]
    have hqeq : q = 1 := by
      rw [← Rat.num_div_den q, hnum_eq_den_int]
      field_simp [q.den_ne_zero]
      norm_num
    exact hq1 hqeq
  have hnat := putnam_2001_b4_height_nat (a := q.num.natAbs) (b := q.den)
    (Int.natAbs_pos.mpr (ne_of_gt hnumpos)) q.den_pos hne_num_den
  unfold putnam_2001_b4_height
  rw [hnum_formula, hden_formula]
  simpa [hnum_nat] using hnat

private lemma putnam_2001_b4_height_step {q : ℚ} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hqm1 : q ≠ -1) :
    putnam_2001_b4_height q < putnam_2001_b4_height (q - 1 / q) := by
  rcases lt_trichotomy 0 q with hqpos | hqzero | hqneg
  · exact putnam_2001_b4_height_step_pos hqpos hq1
  · exact (hq0 hqzero.symm).elim
  · have hneg_one : -q ≠ 1 := by
      intro h
      exact hqm1 (by linarith)
    have h := putnam_2001_b4_height_step_pos (q := -q) (neg_pos.mpr hqneg) hneg_one
    have hmap : (-q) - 1 / (-q) = -(q - 1 / q) := by
      field_simp [hq0]
      ring
    rw [putnam_2001_b4_height_neg q] at h
    rw [hmap, putnam_2001_b4_height_neg] at h
    exact h

private lemma putnam_2001_b4_subtype_ne {S : Set ℚ} (hS : S = univ \ {-1, 0, 1})
    (x : S) :
    (x : ℚ) ≠ -1 ∧ (x : ℚ) ≠ 0 ∧ (x : ℚ) ≠ 1 := by
  have hxnot : (x : ℚ) ∉ ({-1, 0, 1} : Set ℚ) := by
    have hx' : (x : ℚ) ∈ (univ \ {-1, 0, 1} : Set ℚ) := by
      simpa [hS] using x.property
    exact hx'.2
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> exact hxnot (by simp [h])

private lemma putnam_2001_b4_iter_height {S : Set ℚ} (hS : S = univ \ {-1, 0, 1})
    {f : S → S} (hf : ∀ x : S, f x = x - 1 / (x : ℚ)) :
    ∀ n (x : S),
      putnam_2001_b4_height (x : ℚ) + n ≤
        putnam_2001_b4_height ((f^[n] x : S) : ℚ)
  | 0, x => by simp
  | n + 1, x => by
      let y : S := f^[n] x
      have hyne := putnam_2001_b4_subtype_ne hS y
      have hstep0 := putnam_2001_b4_height_step hyne.2.1 hyne.2.2 hyne.1
      have hfy : ((f y : S) : ℚ) = (y : ℚ) - 1 / (y : ℚ) := hf y
      have hstep :
          putnam_2001_b4_height ((f^[n] x : S) : ℚ) <
            putnam_2001_b4_height ((f^[n + 1] x : S) : ℚ) := by
        simpa [y, Function.iterate_succ_apply', hfy] using hstep0
      have hstep_le :
          putnam_2001_b4_height ((f^[n] x : S) : ℚ) + 1 ≤
            putnam_2001_b4_height ((f^[n + 1] x : S) : ℚ) :=
        Nat.succ_le_of_lt hstep
      have hprev := putnam_2001_b4_iter_height hS hf n x
      omega

abbrev putnam_2001_b4_solution : Prop := True
-- True
/--
Let $S$ denote the set of rational numbers different from $\{-1,0,1\}$.  Define $f:S\rightarrow S$ by $f(x)=x-1/x$. Prove or disprove that \[\bigcap_{n=1}^\infty f^{(n)}(S) = \emptyset,\] where $f^{(n)}$ denotes $f$ composed with itself $n$ times.
-/
theorem putnam_2001_b4
(S : Set ℚ)
(hS : S = univ \ {-1, 0, 1})
(f : S → S)
(hf : ∀ x : S, f x = x - 1 / (x : ℚ))
: ⋂ n ∈ Ici 1, f^[n] '' univ = ∅ ↔ putnam_2001_b4_solution :=
by
  change (⋂ n ∈ Ici 1, f^[n] '' univ = ∅) ↔ True
  constructor
  · exact fun _ => trivial
  · intro _
    ext y
    constructor
    · intro hy
      exfalso
      let N := putnam_2001_b4_height (y : ℚ)
      have hNpos : 0 < N := putnam_2001_b4_height_pos (y : ℚ)
      have hyN : y ∈ f^[N] '' univ := by
        rw [Set.mem_iInter] at hy
        specialize hy N
        rw [Set.mem_iInter] at hy
        exact hy (by simpa [N, Set.mem_Ici, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero] using hNpos)
      rcases hyN with ⟨x, -, hx⟩
      have hiter := putnam_2001_b4_iter_height hS hf N x
      rw [hx] at hiter
      have hxpos : 0 < putnam_2001_b4_height (x : ℚ) := putnam_2001_b4_height_pos (x : ℚ)
      omega
    · intro hy
      cases hy
