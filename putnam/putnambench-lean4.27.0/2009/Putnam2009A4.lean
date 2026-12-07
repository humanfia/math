import Mathlib

open Topology MvPolynomial Filter Set

abbrev putnam_2009_a4_solution : Prop := False
-- False

private lemma putnam_2009_a4_nat_coprime_of_isCoprime {a b : ℤ} (h : IsCoprime a b) :
    a.natAbs.Coprime b.natAbs := by
  rw [Nat.coprime_iff_gcd_eq_one, ← Int.gcd_eq_natAbs, ← Int.isCoprime_iff_gcd_eq_one]
  exact h

private def putnam_2009_a4_good (x : ℚ) : Prop :=
  ∃ a b : ℤ, b ≠ 0 ∧ IsCoprime a b ∧ x = (a : ℚ) / (b : ℚ) ∧
    ((b : ZMod 5) ≠ 0 ∨ IsSquare (a : ZMod 5))

private lemma putnam_2009_a4_good_zero : putnam_2009_a4_good 0 := by
  refine ⟨0, 1, by norm_num, isCoprime_one_right, by norm_num, ?_⟩
  left
  decide

private lemma putnam_2009_a4_good_add_one {x : ℚ} (hx : putnam_2009_a4_good x) :
    putnam_2009_a4_good (x + 1) := by
  rcases hx with ⟨a, b, hb, hcop, rfl, hres⟩
  refine ⟨a + b, b, hb, ?_, ?_, ?_⟩
  · simpa [one_mul] using hcop.add_mul_right_left (1 : ℤ)
  · field_simp [hb]
    norm_num
  · by_cases hb0 : (b : ZMod 5) = 0
    · right
      have hsqa : IsSquare (a : ZMod 5) := hres.resolve_left (fun hbne => hbne hb0)
      simpa [hb0] using hsqa
    · left
      exact hb0

private lemma putnam_2009_a4_good_sub_one {x : ℚ} (hx : putnam_2009_a4_good x) :
    putnam_2009_a4_good (x - 1) := by
  rcases hx with ⟨a, b, hb, hcop, rfl, hres⟩
  refine ⟨a - b, b, hb, ?_, ?_, ?_⟩
  · simpa [sub_eq_add_neg] using hcop.add_mul_right_left (-1 : ℤ)
  · field_simp [hb]
    norm_num
  · by_cases hb0 : (b : ZMod 5) = 0
    · right
      have hsqa : IsSquare (a : ZMod 5) := hres.resolve_left (fun hbne => hbne hb0)
      simpa [sub_eq_add_neg, hb0] using hsqa
    · left
      exact hb0

private lemma putnam_2009_a4_good_recip {x : ℚ} (hx : putnam_2009_a4_good x)
    (hxnot : x ∉ ({0, 1} : Set ℚ)) : putnam_2009_a4_good (1 / (x * (x - 1))) := by
  have hx0 : x ≠ 0 := by
    intro h
    exact hxnot (by simp [h])
  have hx1 : x ≠ 1 := by
    intro h
    exact hxnot (by simp [h])
  rcases hx with ⟨a, b, hb, hcop, rfl, _hres⟩
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have ha : a ≠ 0 := by
    intro ha
    apply hx0
    simp [ha]
  have hab : a - b ≠ 0 := by
    intro hab
    apply hx1
    have hab' : a = b := sub_eq_zero.mp hab
    simp [hab', hbq]
  refine ⟨b * b, a * (a - b), mul_ne_zero ha hab, ?_, ?_, ?_⟩
  · have hba : IsCoprime b a := hcop.symm
    have hbam : IsCoprime b (a - b) := by
      simpa [sub_eq_add_neg] using hba.add_mul_right_right (-1 : ℤ)
    have hprod : IsCoprime b (a * (a - b)) := hba.mul_right hbam
    simpa [pow_two] using hprod.pow_left (m := 2)
  · have haq : (a : ℚ) ≠ 0 := by exact_mod_cast ha
    have habq : ((a : ℚ) - (b : ℚ)) ≠ 0 := by exact_mod_cast hab
    field_simp [hbq, haq, habq]
    norm_num [Int.cast_add, Int.cast_sub, Int.cast_mul]
    ring
  · by_cases hden : ((a * (a - b) : ℤ) : ZMod 5) = 0
    · right
      refine ⟨(b : ZMod 5), ?_⟩
      norm_num
    · left
      exact hden

private lemma putnam_2009_a4_not_good_two_fifths :
    ¬ putnam_2009_a4_good (2 / 5 : ℚ) := by
  rintro ⟨a, b, hb, hcop, hq, hres⟩
  have hq' : ((2 : ℤ) : ℚ) / (5 : ℤ) = (a : ℚ) / (b : ℚ) := by
    simpa using hq
  have hcopNat : a.natAbs.Coprime b.natAbs :=
    putnam_2009_a4_nat_coprime_of_isCoprime hcop
  have hcop25 : (2 : ℤ).natAbs.Coprime (5 : ℤ).natAbs := by norm_num
  rcases lt_or_gt_of_ne (Ne.symm hb) with hbpos | hbneg
  · obtain ⟨haeq, hbeq⟩ :=
      Rat.div_int_inj (a := (2 : ℤ)) (b := (5 : ℤ)) (c := a) (d := b)
        (by norm_num) hbpos hcop25 hcopNat hq'
    rcases hres with hbmod | hsqa
    · have hbzero : (b : ZMod 5) = 0 := by
        rw [← hbeq]
        decide
      exact hbmod hbzero
    · have hnot : ¬ IsSquare ((2 : ℤ) : ZMod 5) := by decide
      exact hnot (by simpa [← haeq] using hsqa)
  · have hbpos' : 0 < -b := neg_pos.mpr hbneg
    have hqneg : ((2 : ℤ) : ℚ) / (5 : ℤ) = ((-a : ℤ) : ℚ) / ((-b : ℤ) : ℚ) := by
      simpa using hq'
    have hcopNegNat : (-a).natAbs.Coprime (-b).natAbs :=
      putnam_2009_a4_nat_coprime_of_isCoprime (hcop.neg_left.neg_right)
    obtain ⟨haeq, hbeq⟩ :=
      Rat.div_int_inj (a := (2 : ℤ)) (b := (5 : ℤ)) (c := -a) (d := -b)
        (by norm_num) hbpos' hcop25 hcopNegNat hqneg
    rcases hres with hbmod | hsqa
    · have hb_eq : b = -5 := by linarith
      have hbzero : (b : ZMod 5) = 0 := by
        rw [hb_eq]
        decide
      exact hbmod hbzero
    · have ha_eq : a = -2 := by linarith
      have hnot : ¬ IsSquare ((-2 : ℤ) : ZMod 5) := by decide
      exact hnot (by simpa [ha_eq] using hsqa)

/--
Let $S$ be a set of rational numbers such that
\begin{enumerate}
\item[(a)] $0 \in S$;
\item[(b)] If $x \in S$ then $x+1\in S$ and $x-1\in S$; and
\item[(c)] If $x\in S$ and $x\not\in\{0,1\}$, then $\frac{1}{x(x-1)}\in S$.
\end{enumerate}
Must $S$ contain all rational numbers?
-/
theorem putnam_2009_a4
: ((∀ S : Set ℚ, 0 ∈ S → (∀ x ∈ S, x + 1 ∈ S ∧ x - 1 ∈ S) → (∀ x ∈ S, x ∉ ({0, 1} : Set ℚ) → 1 / (x * (x - 1)) ∈ S) → ∀ r : ℚ, r ∈ S) ↔ putnam_2009_a4_solution) :=
by
  constructor
  · intro h
    let S : Set ℚ := {x | putnam_2009_a4_good x}
    have h0 : 0 ∈ S := putnam_2009_a4_good_zero
    have hstep : ∀ x ∈ S, x + 1 ∈ S ∧ x - 1 ∈ S := by
      intro x hx
      exact ⟨putnam_2009_a4_good_add_one hx, putnam_2009_a4_good_sub_one hx⟩
    have hrecip : ∀ x ∈ S, x ∉ ({0, 1} : Set ℚ) → 1 / (x * (x - 1)) ∈ S := by
      intro x hx hxnot
      exact putnam_2009_a4_good_recip hx hxnot
    exact putnam_2009_a4_not_good_two_fifths (h S h0 hstep hrecip (2 / 5 : ℚ))
  · intro h
    cases h
