import Mathlib

open Polynomial

lemma putnam_2022_b3_prop_mid_eq {P Q R : Prop} (h : P ≠ R) : P = Q ∨ Q = R := by
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> simp [hP, hQ, hR] at *

lemma putnam_2022_b3_prop_eq_of_true {P Q : Prop} (hP : P) (hQ : Q) : P = Q :=
  by simp [hP, hQ]

lemma putnam_2022_b3_prop_eq_of_false {P Q : Prop} (hP : ¬ P) (hQ : ¬ Q) : P = Q :=
  by simp [hP, hQ]

lemma putnam_2022_b3_half_red
    (recolor : (ℝ → Prop) → (ℝ → Prop))
    (hrecolor : ∀ isred d, recolor isred d ↔
      ∃ p q : ℝ, p > 0 ∧ q > 0 ∧ p < q ∧ isred p = isred q ∧ q - p = d)
    (isred : ℝ → Prop) {a : ℝ} (ha : 0 < a) :
    ¬ recolor isred (2 * a) → recolor isred a := by
  intro hblue
  have hend_ne : isred 1 ≠ isred (1 + 2 * a) := by
    intro hend
    apply hblue
    rw [hrecolor isred (2 * a)]
    refine ⟨1, 1 + 2 * a, by norm_num, by linarith, by linarith, hend, by ring⟩
  rcases putnam_2022_b3_prop_mid_eq (P := isred 1) (Q := isred (1 + a))
      (R := isred (1 + 2 * a)) hend_ne with hleft | hright
  · rw [hrecolor isred a]
    refine ⟨1, 1 + a, by norm_num, by linarith, by linarith, hleft, by ring⟩
  · rw [hrecolor isred a]
    refine ⟨1 + a, 1 + 2 * a, by linarith, by linarith, by linarith, hright, by ring⟩

lemma putnam_2022_b3_two_steps
    (recolor : (ℝ → Prop) → (ℝ → Prop))
    (hrecolor : ∀ isred d, recolor isred d ↔
      ∃ p q : ℝ, p > 0 ∧ q > 0 ∧ p < q ∧ isred p = isred q ∧ q - p = d)
    (isred : ℝ → Prop) {d : ℝ} (hd : 0 < d) :
    recolor (recolor isred) d := by
  let R : ℝ → Prop := recolor isred
  by_contra hblue
  have hstep_ne : ∀ x : ℝ, 0 < x → R x ≠ R (x + d) := by
    intro x hx heq
    apply hblue
    rw [hrecolor R d]
    refine ⟨x, x + d, hx, by linarith, by linarith, heq, by ring⟩
  by_cases hRd : R d
  · have hR2not : ¬ R (2 * d) := by
      intro hR2
      have hR2' : R (d + d) := by
        convert hR2 using 1
        ring
      exact hstep_ne d hd (putnam_2022_b3_prop_eq_of_true hRd hR2')
    have hR3 : R (3 * d) := by
      by_contra hR3not
      have hR3not' : ¬ R (2 * d + d) := by
        intro hR3'
        apply hR3not
        convert hR3' using 1
        ring
      exact hstep_ne (2 * d) (by linarith)
        (putnam_2022_b3_prop_eq_of_false hR2not hR3not')
    have hR4not : ¬ R (4 * d) := by
      intro hR4
      have hR4' : R (3 * d + d) := by
        convert hR4 using 1
        ring
      exact hstep_ne (3 * d) (by linarith)
        (putnam_2022_b3_prop_eq_of_true hR3 hR4')
    have hR4not' : ¬ R (2 * (2 * d)) := by
      intro hR4
      apply hR4not
      convert hR4 using 1
      ring
    have hR2 : R (2 * d) :=
      putnam_2022_b3_half_red recolor hrecolor isred (a := 2 * d) (by linarith) hR4not'
    exact hR2not hR2
  · have hRd_not' : ¬ R (2 * (d / 2)) := by
      intro h
      apply hRd
      convert h using 1
      ring
    have hRhalf : R (d / 2) :=
      putnam_2022_b3_half_red recolor hrecolor isred (a := d / 2) (by linarith) hRd_not'
    have hR3halfnot : ¬ R (3 * d / 2) := by
      intro hR3half
      have hR3half' : R (d / 2 + d) := by
        convert hR3half using 1
        ring
      exact hstep_ne (d / 2) (by linarith)
        (putnam_2022_b3_prop_eq_of_true hRhalf hR3half')
    have hR2 : R (2 * d) := by
      by_contra hR2not
      have hR2not' : ¬ R (d + d) := by
        intro hR2'
        apply hR2not
        convert hR2' using 1
        ring
      exact hstep_ne d hd (putnam_2022_b3_prop_eq_of_false hRd hR2not')
    have hR3not : ¬ R (3 * d) := by
      intro hR3
      have hR3' : R (2 * d + d) := by
        convert hR3 using 1
        ring
      exact hstep_ne (2 * d) (by linarith)
        (putnam_2022_b3_prop_eq_of_true hR2 hR3')
    have hR3not' : ¬ R (2 * (3 * d / 2)) := by
      intro hR3
      apply hR3not
      convert hR3 using 1
      ring
    have hR3half : R (3 * d / 2) :=
      putnam_2022_b3_half_red recolor hrecolor isred (a := 3 * d / 2) (by linarith) hR3not'
    exact hR3halfnot hR3half

-- Note: boosts domain of "isred" to all reals instead of just positive reals
abbrev putnam_2022_b3_solution : Prop := True
-- True
/--
Assign to each positive real number a color, either red or blue. Let $D$ be the set of all distances $d>0$ such that there are two points of the same color at distance $d$ apart. Recolor the positive reals so that the numbers in $D$ are red and the numbers not in $D$ are blue. If we iterate this recoloring process, will we always end up with all the numbers red after a finite number of steps?
-/
theorem putnam_2022_b3
  (recolor : (ℝ → Prop) → (ℝ → Prop))
  (hrecolor : ∀ isred d, recolor isred d ↔ ∃ p q : ℝ, p > 0 ∧ q > 0 ∧ p < q ∧ isred p = isred q ∧ q - p = d) :
  (∀ isred, (∃ k, ∀ p > 0, (recolor^[k] isred) p)) ↔ putnam_2022_b3_solution :=
by
  change (∀ isred, (∃ k, ∀ p > 0, (recolor^[k] isred) p)) ↔ True
  constructor
  · intro _
    trivial
  · intro _ isred
    refine ⟨2, ?_⟩
    intro p hp
    change recolor (recolor isred) p
    exact putnam_2022_b3_two_steps recolor hrecolor isred hp
