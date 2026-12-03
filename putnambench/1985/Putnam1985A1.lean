import Mathlib

open Set

private abbrev putnam_1985_a1_points : Set ℤ := Icc (1 : ℤ) 10

private inductive putnam_1985_a1_pattern : Type
  | only1
  | only2
  | only3
  | oneTwo
  | oneThree
  | twoThree
  deriving DecidableEq, Fintype

private def putnam_1985_a1_mem1 : putnam_1985_a1_pattern → Prop
  | .only1 | .oneTwo | .oneThree => True
  | .only2 | .only3 | .twoThree => False

private def putnam_1985_a1_mem2 : putnam_1985_a1_pattern → Prop
  | .only2 | .oneTwo | .twoThree => True
  | .only1 | .only3 | .oneThree => False

private def putnam_1985_a1_mem3 : putnam_1985_a1_pattern → Prop
  | .only3 | .oneThree | .twoThree => True
  | .only1 | .only2 | .oneTwo => False

private noncomputable def putnam_1985_a1_patternOf (A1 A2 A3 : Set ℤ) (x : ℤ) :
    putnam_1985_a1_pattern :=
  by
    classical
    exact
      if x ∈ A1 then
        if x ∈ A2 then .oneTwo else if x ∈ A3 then .oneThree else .only1
      else if x ∈ A2 then
        if x ∈ A3 then .twoThree else .only2
      else .only3

private lemma putnam_1985_a1_patternOf_mem1 {A1 A2 A3 : Set ℤ} {x : ℤ}
    (hUnion : x ∈ A1 ∪ A2 ∪ A3) (hInter : x ∉ A1 ∩ A2 ∩ A3) :
    putnam_1985_a1_mem1 (putnam_1985_a1_patternOf A1 A2 A3 x) ↔ x ∈ A1 := by
  classical
  by_cases h1 : x ∈ A1 <;> by_cases h2 : x ∈ A2 <;> by_cases h3 : x ∈ A3 <;>
    simp [putnam_1985_a1_patternOf, putnam_1985_a1_mem1, h1, h2, h3] at hUnion hInter ⊢

private lemma putnam_1985_a1_patternOf_mem2 {A1 A2 A3 : Set ℤ} {x : ℤ}
    (hUnion : x ∈ A1 ∪ A2 ∪ A3) (hInter : x ∉ A1 ∩ A2 ∩ A3) :
    putnam_1985_a1_mem2 (putnam_1985_a1_patternOf A1 A2 A3 x) ↔ x ∈ A2 := by
  classical
  by_cases h1 : x ∈ A1 <;> by_cases h2 : x ∈ A2 <;> by_cases h3 : x ∈ A3 <;>
    simp [putnam_1985_a1_patternOf, putnam_1985_a1_mem2, h1, h2, h3] at hUnion hInter ⊢

private lemma putnam_1985_a1_patternOf_mem3 {A1 A2 A3 : Set ℤ} {x : ℤ}
    (hUnion : x ∈ A1 ∪ A2 ∪ A3) (hInter : x ∉ A1 ∩ A2 ∩ A3) :
    putnam_1985_a1_mem3 (putnam_1985_a1_patternOf A1 A2 A3 x) ↔ x ∈ A3 := by
  classical
  by_cases h1 : x ∈ A1 <;> by_cases h2 : x ∈ A2 <;> by_cases h3 : x ∈ A3 <;>
    simp [putnam_1985_a1_patternOf, putnam_1985_a1_mem3, h1, h2, h3] at hUnion hInter ⊢

private noncomputable def putnam_1985_a1_fromAssignment
    (f : putnam_1985_a1_points → putnam_1985_a1_pattern) :
    Set ℤ × Set ℤ × Set ℤ :=
  ({x | ∃ hx : x ∈ putnam_1985_a1_points, putnam_1985_a1_mem1 (f ⟨x, hx⟩)},
    {x | ∃ hx : x ∈ putnam_1985_a1_points, putnam_1985_a1_mem2 (f ⟨x, hx⟩)},
    {x | ∃ hx : x ∈ putnam_1985_a1_points, putnam_1985_a1_mem3 (f ⟨x, hx⟩)})

private abbrev putnam_1985_a1_valid : Set (Set ℤ × Set ℤ × Set ℤ) :=
  {(A1, A2, A3) | A1 ∪ A2 ∪ A3 = putnam_1985_a1_points ∧ A1 ∩ A2 ∩ A3 = ∅}

private lemma putnam_1985_a1_fromAssignment_valid
    (f : putnam_1985_a1_points → putnam_1985_a1_pattern) :
    putnam_1985_a1_fromAssignment f ∈ putnam_1985_a1_valid := by
  constructor
  · ext x
    constructor
    · rintro ((h1 | h2) | h3)
      · exact h1.1
      · exact h2.1
      · exact h3.1
    · intro hx
      cases hfx : f ⟨x, hx⟩ <;>
        simp [putnam_1985_a1_mem1, putnam_1985_a1_mem2, putnam_1985_a1_mem3, hfx] <;>
        exact hx
  · ext x
    constructor
    · rintro ⟨⟨⟨hx1, hp1⟩, ⟨hx2, hp2⟩⟩, ⟨hx3, hp3⟩⟩
      have hp2' : putnam_1985_a1_mem2 (f ⟨x, hx1⟩) := by
        have h : (⟨x, hx2⟩ : putnam_1985_a1_points) = ⟨x, hx1⟩ := Subtype.ext rfl
        simpa [h] using hp2
      have hp3' : putnam_1985_a1_mem3 (f ⟨x, hx1⟩) := by
        have h : (⟨x, hx3⟩ : putnam_1985_a1_points) = ⟨x, hx1⟩ := Subtype.ext rfl
        simpa [h] using hp3
      cases hfx : f ⟨x, hx1⟩ <;>
        simp [putnam_1985_a1_mem1, putnam_1985_a1_mem2, putnam_1985_a1_mem3, hfx] at hp1 hp2' hp3'
    · intro hx
      cases hx

private noncomputable def putnam_1985_a1_toAssignment
    (T : putnam_1985_a1_valid) : putnam_1985_a1_points → putnam_1985_a1_pattern :=
  fun x => putnam_1985_a1_patternOf T.1.1 T.1.2.1 T.1.2.2 x.1

private noncomputable def putnam_1985_a1_equiv :
    putnam_1985_a1_valid ≃ (putnam_1985_a1_points → putnam_1985_a1_pattern) where
  toFun := putnam_1985_a1_toAssignment
  invFun := fun f => ⟨putnam_1985_a1_fromAssignment f, putnam_1985_a1_fromAssignment_valid f⟩
  left_inv := by
    rintro ⟨⟨A1, A2, A3⟩, hT⟩
    apply Subtype.ext
    apply Prod.ext
    · ext x
      constructor
      · rintro ⟨hx, hp⟩
        have hUnion : x ∈ A1 ∪ A2 ∪ A3 := by simpa [hT.1] using hx
        have hInter : x ∉ A1 ∩ A2 ∩ A3 := by simp [hT.2]
        exact (putnam_1985_a1_patternOf_mem1 hUnion hInter).mp hp
      · intro hxA1
        have hx : x ∈ putnam_1985_a1_points := by
          simpa [← hT.1] using (Or.inl (Or.inl hxA1) : x ∈ A1 ∪ A2 ∪ A3)
        exact ⟨hx, (putnam_1985_a1_patternOf_mem1 (by simpa [hT.1] using hx) (by simp [hT.2])).mpr hxA1⟩
    · apply Prod.ext
      · ext x
        constructor
        · rintro ⟨hx, hp⟩
          have hUnion : x ∈ A1 ∪ A2 ∪ A3 := by simpa [hT.1] using hx
          have hInter : x ∉ A1 ∩ A2 ∩ A3 := by simp [hT.2]
          exact (putnam_1985_a1_patternOf_mem2 hUnion hInter).mp hp
        · intro hxA2
          have hx : x ∈ putnam_1985_a1_points := by
            simpa [← hT.1] using (Or.inl (Or.inr hxA2) : x ∈ A1 ∪ A2 ∪ A3)
          exact ⟨hx, (putnam_1985_a1_patternOf_mem2 (by simpa [hT.1] using hx) (by simp [hT.2])).mpr hxA2⟩
      · ext x
        constructor
        · rintro ⟨hx, hp⟩
          have hUnion : x ∈ A1 ∪ A2 ∪ A3 := by simpa [hT.1] using hx
          have hInter : x ∉ A1 ∩ A2 ∩ A3 := by simp [hT.2]
          exact (putnam_1985_a1_patternOf_mem3 hUnion hInter).mp hp
        · intro hxA3
          have hx : x ∈ putnam_1985_a1_points := by
            simpa [← hT.1] using (Or.inr hxA3 : x ∈ A1 ∪ A2 ∪ A3)
          exact ⟨hx, (putnam_1985_a1_patternOf_mem3 (by simpa [hT.1] using hx) (by simp [hT.2])).mpr hxA3⟩
  right_inv := by
    intro f
    funext x
    have hsub : ∀ h : x.1 ∈ putnam_1985_a1_points, f ⟨x.1, h⟩ = f x := by
      intro h
      exact congrArg f (Subtype.ext rfl)
    have hmem1 :
        x.1 ∈ (putnam_1985_a1_fromAssignment f).1 ↔
          putnam_1985_a1_mem1 (f x) := by
      constructor
      · rintro ⟨h, hp⟩
        simpa [hsub h] using hp
      · intro hp
        exact ⟨x.2, by simpa using hp⟩
    have hmem2 :
        x.1 ∈ (putnam_1985_a1_fromAssignment f).2.1 ↔
          putnam_1985_a1_mem2 (f x) := by
      constructor
      · rintro ⟨h, hp⟩
        simpa [hsub h] using hp
      · intro hp
        exact ⟨x.2, by simpa using hp⟩
    have hmem3 :
        x.1 ∈ (putnam_1985_a1_fromAssignment f).2.2 ↔
          putnam_1985_a1_mem3 (f x) := by
      constructor
      · rintro ⟨h, hp⟩
        simpa [hsub h] using hp
      · intro hp
        exact ⟨x.2, by simpa using hp⟩
    cases hfx : f x <;>
      simp [putnam_1985_a1_toAssignment, putnam_1985_a1_patternOf,
        putnam_1985_a1_mem1, putnam_1985_a1_mem2, putnam_1985_a1_mem3,
        hmem1, hmem2, hmem3, hfx]

private lemma putnam_1985_a1_pattern_card :
    Nat.card putnam_1985_a1_pattern = 6 := by
  rw [Nat.card_eq_fintype_card]
  native_decide

private lemma putnam_1985_a1_points_card :
    Nat.card putnam_1985_a1_points = 10 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_Icc, Int.card_Icc]
  rfl

private lemma putnam_1985_a1_valid_ncard :
    putnam_1985_a1_valid.ncard = 6 ^ 10 := by
  rw [← Nat.card_coe_set_eq putnam_1985_a1_valid]
  rw [Nat.card_congr putnam_1985_a1_equiv, Nat.card_fun,
    putnam_1985_a1_pattern_card, putnam_1985_a1_points_card]

abbrev putnam_1985_a1_solution : ℕ × ℕ × ℕ × ℕ := (10, 10, 0, 0)
-- (10, 10, 0, 0)
/--
Determine, with proof, the number of ordered triples $(A_1, A_2, A_3)$ of sets which have the property that
\begin{enumerate}
\item[(i)] $A_1 \cup A_2 \cup A_3 = \{1,2,3,4,5,6,7,8,9,10\}$, and
\item[(ii)] $A_1 \cap A_2 \cap A_3 = \emptyset$.
\end{enumerate}
Express your answer in the form $2^a 3^b 5^c 7^d$, where $a,b,c,d$ are nonnegative integers.
-/
theorem putnam_1985_a1 :
  let (a, b, c, d) := putnam_1985_a1_solution;
  {(A1, A2, A3) : Set ℤ × Set ℤ × Set ℤ | A1 ∪ A2 ∪ A3 = Icc 1 10 ∧ A1 ∩ A2 ∩ A3 = ∅}.ncard = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d :=
by
  change putnam_1985_a1_valid.ncard = 2 ^ 10 * 3 ^ 10 * 5 ^ 0 * 7 ^ 0
  rw [putnam_1985_a1_valid_ncard]
  norm_num
