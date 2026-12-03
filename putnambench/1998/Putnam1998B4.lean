import Mathlib

open Set Function Metric

private def putnam_1998_b4_term (a b i : ℕ) : ℤ :=
  (-1 : ℤ) ^ (i / a + i / b)

private lemma putnam_1998_b4_sum_range_mul_right {M : Type*} [AddCommMonoid M]
    (L g : ℕ) (hg : 0 < g) (f : ℕ → M) :
    (∑ i ∈ Finset.range (L * g), f i) =
      ∑ q ∈ Finset.range L, ∑ r ∈ Finset.range g, f (r + g * q) := by
  classical
  let F : ℕ × ℕ → ℕ := fun p => p.2 + g * p.1
  have hinj : Set.InjOn F (↑(Finset.range L ×ˢ Finset.range g) : Set (ℕ × ℕ)) := by
    intro p hp q hq hF
    change p ∈ Finset.range L ×ˢ Finset.range g at hp
    change q ∈ Finset.range L ×ˢ Finset.range g at hq
    rw [Finset.mem_product] at hp hq
    have hp2 := Finset.mem_range.mp hp.2
    have hq2 := Finset.mem_range.mp hq.2
    have hpdiv : F p / g = p.1 := by
      dsimp [F]
      rw [Nat.add_mul_div_left _ _ hg, Nat.div_eq_of_lt hp2, Nat.zero_add]
    have hqdiv : F q / g = q.1 := by
      dsimp [F]
      rw [Nat.add_mul_div_left _ _ hg, Nat.div_eq_of_lt hq2, Nat.zero_add]
    have hpmod : F p % g = p.2 := by
      dsimp [F]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp2]
    have hqmod : F q % g = q.2 := by
      dsimp [F]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq2]
    apply Prod.ext
    · rw [← hpdiv, ← hqdiv, hF]
    · rw [← hpmod, ← hqmod, hF]
  have himage : (Finset.range L ×ˢ Finset.range g).image F = Finset.range (L * g) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      rw [Finset.mem_product] at hp
      have hp1 := Finset.mem_range.mp hp.1
      have hp2 := Finset.mem_range.mp hp.2
      rw [Finset.mem_range]
      have hsucc : p.1 + 1 ≤ L := Nat.succ_le_of_lt hp1
      have hmul : (p.1 + 1) * g ≤ L * g := Nat.mul_le_mul_right g hsucc
      have hlt : p.2 + g * p.1 < (p.1 + 1) * g := by nlinarith [hp2]
      exact lt_of_lt_of_le hlt hmul
    · rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range,
        Finset.card_range, Finset.card_range]
  have hsum := Finset.sum_image (s := Finset.range L ×ˢ Finset.range g) (f := f) hinj
  rw [himage] at hsum
  rw [hsum, Finset.sum_product]

private lemma putnam_1998_b4_div_scaled (g a q r : ℕ) (hg : 0 < g) (hr : r < g) :
    (r + g * q) / (g * a) = q / a := by
  rw [← Nat.div_div_eq_div_mul]
  rw [Nat.add_mul_div_left _ _ hg, Nat.div_eq_of_lt hr, Nat.zero_add]

private lemma putnam_1998_b4_div_block_left (a b t s : ℕ) (ha : 0 < a) :
    (s + (a * b) * t) / a = s / a + b * t := by
  rw [show (a * b) * t = a * (b * t) by ac_rfl]
  rw [Nat.add_mul_div_left _ _ ha]

private lemma putnam_1998_b4_div_block_right (a b t s : ℕ) (hb : 0 < b) :
    (s + (a * b) * t) / b = s / b + a * t := by
  rw [show (a * b) * t = b * (a * t) by ac_rfl]
  rw [Nat.add_mul_div_left _ _ hb]

private lemma putnam_1998_b4_div_reflect (a b q : ℕ) (ha : 0 < a) (hq : q < a * b) :
    (a * b - 1 - q) / a = b - 1 - q / a := by
  have hq_lt_ba : q < b * a := by simpa [Nat.mul_comm] using hq
  have hqa : q / a < b := (Nat.div_lt_iff_lt_mul ha).2 hq_lt_ba
  have hmod : q % a < a := Nat.mod_lt q ha
  have hqeq : a * (q / a) + q % a = q := Nat.div_add_mod q a
  have hb : (b - 1 - q / a) + (q / a + 1) = b := by omega
  have haeq : (a - 1 - q % a) + (q % a + 1) = a := by omega
  have hEqAdd : (b - 1 - q / a) * a + (a - 1 - q % a) + q + 1 = a * b := by
    nlinarith [hqeq, hb, haeq]
  have hEq : a * b - 1 - q = (b - 1 - q / a) * a + (a - 1 - q % a) := by
    omega
  have hlow : (b - 1 - q / a) * a ≤ a * b - 1 - q := by
    rw [hEq]
    exact Nat.le_add_right _ _
  have hrem : a - 1 - q % a < a := by omega
  have hhi : a * b - 1 - q < (b - 1 - q / a + 1) * a := by
    rw [hEq]
    nlinarith
  exact Nat.div_eq_of_lt_le hlow hhi

private lemma putnam_1998_b4_neg_one_pow_add_eq_zero_of_odd_sum {r e : ℕ}
    (h : Odd (r + e)) :
    (-1 : ℤ) ^ r + (-1 : ℤ) ^ e = 0 := by
  rcases Nat.even_or_odd e with he | he
  · have hr : Odd r := by
      rcases he with ⟨u, hu⟩
      rcases h with ⟨v, hv⟩
      refine ⟨v - u, by omega⟩
    rw [Odd.neg_one_pow hr, Even.neg_one_pow he]
    norm_num
  · have hr : Even r := by
      rcases he with ⟨u, hu⟩
      rcases h with ⟨v, hv⟩
      refine ⟨v - u, by omega⟩
    rw [Even.neg_one_pow hr, Odd.neg_one_pow he]
    norm_num

private lemma putnam_1998_b4_term_reflect_add_eq_zero
    (a b q : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hq : q < a * b) (hab : Odd (a + b)) :
    putnam_1998_b4_term a b (a * b - 1 - q) + putnam_1998_b4_term a b q = 0 := by
  have hqa : q / a < b := by
    have : q < b * a := by simpa [Nat.mul_comm] using hq
    exact (Nat.div_lt_iff_lt_mul ha).2 this
  have hqb : q / b < a := (Nat.div_lt_iff_lt_mul hb).2 hq
  have hrefa := putnam_1998_b4_div_reflect a b q ha hq
  have hrefb0 := putnam_1998_b4_div_reflect b a q hb (by simpa [Nat.mul_comm] using hq)
  have hrefb : (a * b - 1 - q) / b = a - 1 - q / b := by
    simpa [Nat.mul_comm] using hrefb0
  have hsumOdd :
      Odd (((a * b - 1 - q) / a + (a * b - 1 - q) / b) + (q / a + q / b)) := by
    rw [hrefa, hrefb]
    rcases hab with ⟨k, hk⟩
    refine ⟨k - 1, by omega⟩
  exact putnam_1998_b4_neg_one_pow_add_eq_zero_of_odd_sum hsumOdd

private lemma putnam_1998_b4_even_mul_of_odd_add {a b : ℕ} (h : Odd (a + b)) :
    Even (a * b) := by
  rcases Nat.even_or_odd a with ha | ha
  · exact ha.mul_right b
  · have hb : Even b := by
      by_contra hbe
      have hbo : Odd b := Nat.not_even_iff_odd.mp hbe
      have hs : Even (a + b) := Odd.add_odd ha hbo
      exact Nat.not_even_iff_odd.mpr h hs
    exact hb.mul_left a

private lemma putnam_1998_b4_block_sum_zero_of_odd_add
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : Odd (a + b)) :
    (∑ q ∈ Finset.range (a * b), putnam_1998_b4_term a b q) = 0 := by
  classical
  have habpos : 0 < a * b := Nat.mul_pos ha hb
  refine Finset.sum_involution (s := Finset.range (a * b)) (f := putnam_1998_b4_term a b)
    (g := fun q _ => a * b - 1 - q) ?pair ?nofix ?mem ?invol
  · intro q hq
    simpa [add_comm] using
      putnam_1998_b4_term_reflect_add_eq_zero a b q ha hb (Finset.mem_range.mp hq) hab
  · intro q hq hne hfix
    clear hne
    have hfix0 : a * b - 1 - q = q := by simpa using hfix
    have hqle : q ≤ (a * b).pred := Nat.le_pred_of_lt (Finset.mem_range.mp hq)
    have hqle1 : q ≤ a * b - 1 := by simpa [Nat.pred_eq_sub_one] using hqle
    have heven : Even (a * b) := putnam_1998_b4_even_mul_of_odd_add hab
    rcases heven with ⟨t, ht⟩
    have hfixEq : a * b = q + q + 1 := by omega
    omega
  · intro q hq
    rw [Finset.mem_range]
    change a * b - 1 - q < a * b
    rw [Nat.sub_sub]
    exact Nat.sub_lt habpos (by omega : 0 < 1 + q)
  · intro q hq
    change a * b - 1 - (a * b - 1 - q) = q
    have hqle : q ≤ (a * b).pred := Nat.le_pred_of_lt (Finset.mem_range.mp hq)
    have hqle1 : q ≤ a * b - 1 := by simpa [Nat.pred_eq_sub_one] using hqle
    omega

private lemma putnam_1998_b4_odd_modEq_one {a : ℕ} (ha : Odd a) :
    a ≡ 1 [MOD 2] := by
  rw [Nat.ModEq, Nat.odd_iff.mp ha]

private lemma putnam_1998_b4_parity_div_add_mod (a q : ℕ) (ha : Odd a) :
    (q / a + q % a) % 2 = q % 2 := by
  have ha1 : a ≡ 1 [MOD 2] := putnam_1998_b4_odd_modEq_one ha
  have hmul : a * (q / a) ≡ 1 * (q / a) [MOD 2] := ha1.mul_right (q / a)
  have hsum : a * (q / a) + q % a ≡ 1 * (q / a) + q % a [MOD 2] :=
    hmul.add_right (q % a)
  have hqeq : a * (q / a) + q % a = q := Nat.div_add_mod q a
  rw [Nat.ModEq, hqeq] at hsum
  simpa [Nat.add_comm] using hsum.symm

private lemma putnam_1998_b4_parity_exp_residues
    (a b q : ℕ) (ha : Odd a) (hb : Odd b) :
    (q / a + q / b) % 2 = (q % a + q % b) % 2 := by
  have h1 := putnam_1998_b4_parity_div_add_mod a q ha
  have h2 := putnam_1998_b4_parity_div_add_mod b q hb
  omega

private lemma putnam_1998_b4_term_eq_residue (a b q : ℕ) (ha : Odd a) (hb : Odd b) :
    putnam_1998_b4_term a b q = (-1 : ℤ) ^ (q % a + q % b) := by
  rw [putnam_1998_b4_term, neg_one_pow_eq_pow_mod_two (R := ℤ) (q / a + q / b),
    neg_one_pow_eq_pow_mod_two (R := ℤ) (q % a + q % b),
    putnam_1998_b4_parity_exp_residues a b q ha hb]

private lemma putnam_1998_b4_block_sum_one_of_odd
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) (haodd : Odd a) (hbodd : Odd b) :
    (∑ q ∈ Finset.range (a * b), putnam_1998_b4_term a b q) = 1 := by
  classical
  let F : ℕ → ℕ × ℕ := fun q => (q % a, q % b)
  have hinj : Set.InjOn F (Finset.range (a * b) : Set ℕ) := by
    intro x hx y hy hxy
    have hxa : x % a = y % a := congrArg Prod.fst hxy
    have hxb : x % b = y % b := congrArg Prod.snd hxy
    have hmoda : x ≡ y [MOD a] := by simpa [Nat.ModEq] using hxa
    have hmodb : x ≡ y [MOD b] := by simpa [Nat.ModEq] using hxb
    have hmodab : x ≡ y [MOD a * b] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨hmoda, hmodb⟩
    rw [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hx),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hy)] at hmodab
    exact hmodab
  have himage : (Finset.range (a * b)).image F = Finset.range a ×ˢ Finset.range b := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      rw [Finset.mem_product]
      exact ⟨Finset.mem_range.mpr (Nat.mod_lt q ha),
        Finset.mem_range.mpr (Nat.mod_lt q hb)⟩
    · rw [Finset.card_product, Finset.card_range, Finset.card_range,
        Finset.card_image_of_injOn hinj, Finset.card_range]
  have hres :
      (∑ q ∈ Finset.range (a * b), (-1 : ℤ) ^ (q % a + q % b)) =
        ∑ p ∈ Finset.range a ×ˢ Finset.range b, (-1 : ℤ) ^ (p.1 + p.2) := by
    have hsum := Finset.sum_image (s := Finset.range (a * b))
      (f := fun p : ℕ × ℕ => (-1 : ℤ) ^ (p.1 + p.2)) hinj
    rw [himage] at hsum
    exact hsum.symm
  calc
    (∑ q ∈ Finset.range (a * b), putnam_1998_b4_term a b q)
        = ∑ q ∈ Finset.range (a * b), (-1 : ℤ) ^ (q % a + q % b) := by
            apply Finset.sum_congr rfl
            intro q _
            exact putnam_1998_b4_term_eq_residue a b q haodd hbodd
    _ = ∑ p ∈ Finset.range a ×ˢ Finset.range b, (-1 : ℤ) ^ (p.1 + p.2) := hres
    _ = (∑ x ∈ Finset.range a, (-1 : ℤ)^x) *
          (∑ y ∈ Finset.range b, (-1 : ℤ)^y) := by
            rw [Finset.sum_product]
            simp_rw [pow_add]
            rw [Finset.sum_mul]
            congr
            ext x
            rw [Finset.mul_sum]
    _ = 1 := by
            have hane : ¬ Even a := Nat.not_even_iff_odd.mpr haodd
            have hbne : ¬ Even b := Nat.not_even_iff_odd.mpr hbodd
            rw [neg_one_geom_sum, neg_one_geom_sum]
            simp [hane, hbne]

private lemma putnam_1998_b4_total_sum_formula
    (g a b : ℕ) (hg : 0 < g) (ha : 0 < a) (hb : 0 < b) :
    (∑ i ∈ Finset.range ((g * (a * b)) * g),
      putnam_1998_b4_term (g * a) (g * b) i) =
      (g : ℤ) * (∑ t ∈ Finset.range g, (-1 : ℤ) ^ (t * (a + b))) *
        (∑ s ∈ Finset.range (a * b), putnam_1998_b4_term a b s) := by
  have habpos : 0 < a * b := Nat.mul_pos ha hb
  calc
    (∑ i ∈ Finset.range ((g * (a * b)) * g), putnam_1998_b4_term (g * a) (g * b) i)
        = ∑ q ∈ Finset.range (g * (a * b)), ∑ r ∈ Finset.range g,
            putnam_1998_b4_term (g * a) (g * b) (r + g * q) := by
              rw [putnam_1998_b4_sum_range_mul_right (L := g * (a * b)) (g := g) hg]
    _ = ∑ q ∈ Finset.range (g * (a * b)), (g : ℤ) * putnam_1998_b4_term a b q := by
          apply Finset.sum_congr rfl
          intro q hq
          calc
            (∑ r ∈ Finset.range g,
                putnam_1998_b4_term (g * a) (g * b) (r + g * q))
                = ∑ _r ∈ Finset.range g, putnam_1998_b4_term a b q := by
                    apply Finset.sum_congr rfl
                    intro r hr
                    have hrt := Finset.mem_range.mp hr
                    simp [putnam_1998_b4_term, putnam_1998_b4_div_scaled g a q r hg hrt,
                      putnam_1998_b4_div_scaled g b q r hg hrt]
            _ = (g : ℤ) * putnam_1998_b4_term a b q := by simp
    _ = (g : ℤ) * (∑ q ∈ Finset.range (g * (a * b)), putnam_1998_b4_term a b q) := by
          rw [Finset.mul_sum]
    _ = (g : ℤ) * (∑ t ∈ Finset.range g, ∑ s ∈ Finset.range (a * b),
            putnam_1998_b4_term a b (s + (a * b) * t)) := by
          rw [putnam_1998_b4_sum_range_mul_right (L := g) (g := a * b) habpos]
    _ = (g : ℤ) * (∑ t ∈ Finset.range g, ∑ s ∈ Finset.range (a * b),
            (-1 : ℤ) ^ (t * (a + b)) * putnam_1998_b4_term a b s) := by
          congr 1
          apply Finset.sum_congr rfl
          intro t ht
          apply Finset.sum_congr rfl
          intro s hs
          rw [putnam_1998_b4_term, putnam_1998_b4_div_block_left a b t s ha,
            putnam_1998_b4_div_block_right a b t s hb]
          have hsplit : s / a + b * t + (s / b + a * t) =
              t * (a + b) + (s / a + s / b) := by ring_nf
          rw [hsplit, pow_add]
          rfl
    _ = (g : ℤ) * ((∑ t ∈ Finset.range g, (-1 : ℤ) ^ (t * (a + b))) *
            (∑ s ∈ Finset.range (a * b), putnam_1998_b4_term a b s)) := by
          congr 1
          rw [Finset.sum_mul]
          congr
          ext t
          rw [Finset.mul_sum]
    _ = (g : ℤ) * (∑ t ∈ Finset.range g, (-1 : ℤ) ^ (t * (a + b))) *
        (∑ s ∈ Finset.range (a * b), putnam_1998_b4_term a b s) := by ring

private lemma putnam_1998_b4_odd_right_of_coprime_even_left
    {a b : ℕ} (hcop : a.Coprime b) (ha : Even a) : Odd b := by
  have h2b : (2 : ℕ).Coprime b := Nat.Coprime.of_dvd_left ha.two_dvd hcop
  simpa using h2b

private lemma putnam_1998_b4_reduced_sum_zero_iff
    (g a b : ℕ) (hg : 0 < g) (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b) :
    ((∑ i ∈ Finset.range ((g * (b * a)) * g),
      putnam_1998_b4_term (g * b) (g * a) i) = 0 ↔ Even a ∨ Even b) := by
  have hformula := putnam_1998_b4_total_sum_formula g b a hg hb ha
  constructor
  · intro hsum
    by_contra hnot
    have haodd : Odd a := Nat.not_even_iff_odd.mp (by
      intro hae
      exact hnot (Or.inl hae))
    have hbodd : Odd b := Nat.not_even_iff_odd.mp (by
      intro hbe
      exact hnot (Or.inr hbe))
    have hblock :
        (∑ s ∈ Finset.range (b * a), putnam_1998_b4_term b a s) = 1 :=
      putnam_1998_b4_block_sum_one_of_odd b a hb ha hcop.symm hbodd haodd
    have hevenAdd : Even (b + a) := Odd.add_odd hbodd haodd
    have hshift : (∑ t ∈ Finset.range g, (-1 : ℤ) ^ (t * (b + a))) = (g : ℤ) := by
      calc
        (∑ t ∈ Finset.range g, (-1 : ℤ) ^ (t * (b + a)))
            = ∑ _t ∈ Finset.range g, (1 : ℤ) := by
                apply Finset.sum_congr rfl
                intro t _
                exact Even.neg_one_pow (hevenAdd.mul_left t)
        _ = (g : ℤ) := by simp
    have hnonzero : ((g : ℤ) * (g : ℤ) : ℤ) ≠ 0 := by
      have hgz : (g : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hg
      exact mul_ne_zero hgz hgz
    have hval :
        (∑ i ∈ Finset.range ((g * (b * a)) * g),
          putnam_1998_b4_term (g * b) (g * a) i) = (g : ℤ) * (g : ℤ) := by
      rw [hformula, hshift, hblock]
      ring
    exact hnonzero (by simpa [hval] using hsum)
  · intro hsol
    have hoddAdd : Odd (b + a) := by
      rcases hsol with haeven | hbeven
      · have hbodd : Odd b := putnam_1998_b4_odd_right_of_coprime_even_left hcop haeven
        exact Odd.add_even hbodd haeven
      · have haodd : Odd a := putnam_1998_b4_odd_right_of_coprime_even_left hcop.symm hbeven
        exact Even.add_odd hbeven haodd
    have hblock :
        (∑ s ∈ Finset.range (b * a), putnam_1998_b4_term b a s) = 0 :=
      putnam_1998_b4_block_sum_zero_of_odd_add b a hb ha hoddAdd
    rw [hformula, hblock]
    ring

private lemma putnam_1998_b4_sum_zero_iff (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    ((∑ i ∈ Finset.range (m * n), putnam_1998_b4_term m n i) = 0 ↔
      Even (n / Nat.gcd n m) ∨ Even (m / Nat.gcd n m)) := by
  let g := Nat.gcd n m
  let a := n / g
  let b := m / g
  have hg : 0 < g := by
    dsimp [g]
    exact Nat.gcd_pos_of_pos_left m hn
  have ha : 0 < a := by
    dsimp [a, g]
    exact Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n m)) hg
  have hb : 0 < b := by
    dsimp [b, g]
    exact Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_right n m)) hg
  have hcop : a.Coprime b := by
    dsimp [a, b, g]
    exact Nat.coprime_div_gcd_div_gcd hg
  have hn_eq : n = g * a := by
    dsimp [a, g]
    rw [Nat.mul_comm]
    exact (Nat.div_mul_cancel (Nat.gcd_dvd_left n m)).symm
  have hm_eq : m = g * b := by
    dsimp [b, g]
    rw [Nat.mul_comm]
    exact (Nat.div_mul_cancel (Nat.gcd_dvd_right n m)).symm
  have hmn_eq : m * n = (g * (b * a)) * g := by
    rw [hn_eq, hm_eq]
    ring
  change ((∑ i ∈ Finset.range (m * n), putnam_1998_b4_term m n i) = 0 ↔ Even a ∨ Even b)
  rw [hmn_eq, hm_eq, hn_eq]
  exact putnam_1998_b4_reduced_sum_zero_iff g a b hg ha hb hcop

abbrev putnam_1998_b4_solution : Set (ℕ × ℕ) :=
  {nm | let ⟨n, m⟩ := nm; Even (n / Nat.gcd n m) ∨ Even (m / Nat.gcd n m)}
-- {nm | let ⟨n,m⟩ := nm; multiplicity 2 n ≠ multiplicity 2 m}
/--
Find necessary and sufficient conditions on positive integers $m$ and $n$ so that \[\sum_{i=0}^{mn-1} (-1)^{\lfloor i/m \rfloor +\lfloor i/n\rfloor}=0.\]
-/
theorem putnam_1998_b4
  (quantity : ℕ → ℕ → ℤ)
  (hquantity : quantity = fun n m => ∑ i ∈ Finset.range (m * n), (-1)^(i/m + i/n))
  (n m : ℕ)
  (hnm : n > 0 ∧ m > 0) :
  quantity n m = 0 ↔ ⟨n, m⟩ ∈ putnam_1998_b4_solution :=
by
  subst quantity
  simpa [putnam_1998_b4_solution, putnam_1998_b4_term] using
    putnam_1998_b4_sum_zero_iff n m hnm.1 hnm.2
