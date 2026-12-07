import Mathlib

open Set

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
  let (a, b, c, d) := ((10, 10, 0, 0) : ℕ × ℕ × ℕ × ℕ );
  {(A1, A2, A3) : Set ℤ × Set ℤ × Set ℤ | A1 ∪ A2 ∪ A3 = Icc 1 10 ∧ A1 ∩ A2 ∩ A3 = ∅}.ncard = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
  classical
  let U : Set ℤ := Icc (1 : ℤ) 10
  let P : Type :=
    {p : Bool × Bool × Bool //
      (p.1 || p.2.1 || p.2.2) = true ∧ (p.1 && p.2.1 && p.2.2) = false}
  let F : Type := {x : ℤ // x ∈ U} → P
  let decode : F → Set ℤ × Set ℤ × Set ℤ := fun f =>
    ({z | ∃ x : {x : ℤ // x ∈ U}, x.1 = z ∧ (f x).1.1 = true},
     {z | ∃ x : {x : ℤ // x ∈ U}, x.1 = z ∧ (f x).1.2.1 = true},
     {z | ∃ x : {x : ℤ // x ∈ U}, x.1 = z ∧ (f x).1.2.2 = true})
  let S : Set (Set ℤ × Set ℤ × Set ℤ) :=
    {(A1, A2, A3) : Set ℤ × Set ℤ × Set ℤ |
      A1 ∪ A2 ∪ A3 = U ∧ A1 ∩ A2 ∩ A3 = ∅}
  change S.ncard = 2 ^ (10 : ℕ) * 3 ^ (10 : ℕ) * 5 ^ (0 : ℕ) * 7 ^ (0 : ℕ)
  have hmem1 : ∀ (f : F) (x : {x : ℤ // x ∈ U}),
      x.1 ∈ (decode f).1 ↔ (f x).1.1 = true := by
    intro f x
    change (∃ y : {x : ℤ // x ∈ U}, y.1 = x.1 ∧ (f y).1.1 = true) ↔
      (f x).1.1 = true
    constructor
    · rintro ⟨y, hy, hbit⟩
      have hyx : y = x := by
        ext
        exact hy
      simpa [hyx] using hbit
    · intro hbit
      exact ⟨x, rfl, hbit⟩
  have hmem2 : ∀ (f : F) (x : {x : ℤ // x ∈ U}),
      x.1 ∈ (decode f).2.1 ↔ (f x).1.2.1 = true := by
    intro f x
    change (∃ y : {x : ℤ // x ∈ U}, y.1 = x.1 ∧ (f y).1.2.1 = true) ↔
      (f x).1.2.1 = true
    constructor
    · rintro ⟨y, hy, hbit⟩
      have hyx : y = x := by
        ext
        exact hy
      simpa [hyx] using hbit
    · intro hbit
      exact ⟨x, rfl, hbit⟩
  have hmem3 : ∀ (f : F) (x : {x : ℤ // x ∈ U}),
      x.1 ∈ (decode f).2.2 ↔ (f x).1.2.2 = true := by
    intro f x
    change (∃ y : {x : ℤ // x ∈ U}, y.1 = x.1 ∧ (f y).1.2.2 = true) ↔
      (f x).1.2.2 = true
    constructor
    · rintro ⟨y, hy, hbit⟩
      have hyx : y = x := by
        ext
        exact hy
      simpa [hyx] using hbit
    · intro hbit
      exact ⟨x, rfl, hbit⟩
  have hdecode_mem : ∀ f : F, decode f ∈ S := by
    intro f
    dsimp [S]
    constructor
    · ext z
      constructor
      · intro hz
        simp only [Set.mem_union] at hz
        rcases hz with hz12 | hz3
        · rcases hz12 with hz1 | hz2
          · rcases hz1 with ⟨x, hxz, _⟩
            rw [← hxz]
            exact x.2
          · rcases hz2 with ⟨x, hxz, _⟩
            rw [← hxz]
            exact x.2
        · rcases hz3 with ⟨x, hxz, _⟩
          rw [← hxz]
          exact x.2
      · intro hzU
        let x : {x : ℤ // x ∈ U} := ⟨z, hzU⟩
        have hvalid : (f x).1.1 = true ∨ (f x).1.2.1 = true ∨ (f x).1.2.2 = true := by
          have h' : ((f x).1.1 = true ∨ (f x).1.2.1 = true) ∨
              (f x).1.2.2 = true := by
            simpa [Bool.or_eq_true] using (f x).2.1
          rcases h' with h12 | h3
          · rcases h12 with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3)
        rcases hvalid with h1 | h2 | h3
        · exact Or.inl (Or.inl ((hmem1 f x).2 h1))
        · exact Or.inl (Or.inr ((hmem2 f x).2 h2))
        · exact Or.inr ((hmem3 f x).2 h3)
    · ext z
      constructor
      · intro hz
        rcases hz with ⟨hz12, hz3⟩
        rcases hz12 with ⟨hz1, hz2⟩
        rcases hz1 with ⟨x, hxz, hbit1⟩
        have hz2' : x.1 ∈ (decode f).2.1 := by simpa [hxz] using hz2
        have hz3' : x.1 ∈ (decode f).2.2 := by simpa [hxz] using hz3
        have hbit2 := (hmem2 f x).1 hz2'
        have hbit3 := (hmem3 f x).1 hz3'
        have hbad := (f x).2.2
        rw [hbit1, hbit2, hbit3] at hbad
        cases hbad
      · intro hz
        cases hz
  have hdecode_injective : Function.Injective decode := by
    intro f g hfg
    funext x
    apply Subtype.ext
    apply Prod.ext
    · apply Bool.eq_iff_iff.mpr
      have hsets : (decode f).1 = (decode g).1 := congrArg Prod.fst hfg
      have hiff : x.1 ∈ (decode f).1 ↔ x.1 ∈ (decode g).1 := by rw [hsets]
      exact (hmem1 f x).symm.trans (hiff.trans (hmem1 g x))
    · apply Prod.ext
      · apply Bool.eq_iff_iff.mpr
        have hsets : (decode f).2.1 = (decode g).2.1 :=
          congrArg (fun T : Set ℤ × Set ℤ × Set ℤ => T.2.1) hfg
        have hiff : x.1 ∈ (decode f).2.1 ↔ x.1 ∈ (decode g).2.1 := by rw [hsets]
        exact (hmem2 f x).symm.trans (hiff.trans (hmem2 g x))
      · apply Bool.eq_iff_iff.mpr
        have hsets : (decode f).2.2 = (decode g).2.2 :=
          congrArg (fun T : Set ℤ × Set ℤ × Set ℤ => T.2.2) hfg
        have hiff : x.1 ∈ (decode f).2.2 ↔ x.1 ∈ (decode g).2.2 := by rw [hsets]
        exact (hmem3 f x).symm.trans (hiff.trans (hmem3 g x))
  have hSrange : S = Set.range decode := by
    ext T
    constructor
    · intro hT
      let encode : F := fun x =>
        ⟨(decide (x.1 ∈ T.1), decide (x.1 ∈ T.2.1), decide (x.1 ∈ T.2.2)), by
          constructor
          · have hxUnion : x.1 ∈ T.1 ∪ T.2.1 ∪ T.2.2 := by
              rw [hT.1]
              exact x.2
            simp only [Set.mem_union] at hxUnion
            rcases hxUnion with hx12 | h3
            · rcases hx12 with h1 | h2
              · simp [h1]
              · simp [h2]
            · simp [h3]
          · by_cases h1 : x.1 ∈ T.1 <;> by_cases h2 : x.1 ∈ T.2.1 <;>
              by_cases h3 : x.1 ∈ T.2.2 <;> simp [h1, h2, h3]
            have hxInter : x.1 ∈ T.1 ∩ T.2.1 ∩ T.2.2 := by
              simp [h1, h2, h3]
            rw [hT.2] at hxInter
            exact hxInter⟩
      refine ⟨encode, ?_⟩
      apply Prod.ext
      · ext z
        constructor
        · intro hz
          rcases hz with ⟨x, hxz, hbit⟩
          have hzT : x.1 ∈ T.1 := of_decide_eq_true hbit
          simpa [hxz] using hzT
        · intro hzT
          have hzU : z ∈ U := by
            have hzUnion : z ∈ T.1 ∪ T.2.1 ∪ T.2.2 := by
              simp [hzT]
            simpa [hT.1] using hzUnion
          exact ⟨⟨z, hzU⟩, rfl, decide_eq_true hzT⟩
      · apply Prod.ext
        · ext z
          constructor
          · intro hz
            rcases hz with ⟨x, hxz, hbit⟩
            have hzT : x.1 ∈ T.2.1 := of_decide_eq_true hbit
            simpa [hxz] using hzT
          · intro hzT
            have hzU : z ∈ U := by
              have hzUnion : z ∈ T.1 ∪ T.2.1 ∪ T.2.2 := by
                simp [hzT]
              simpa [hT.1] using hzUnion
            exact ⟨⟨z, hzU⟩, rfl, decide_eq_true hzT⟩
        · ext z
          constructor
          · intro hz
            rcases hz with ⟨x, hxz, hbit⟩
            have hzT : x.1 ∈ T.2.2 := of_decide_eq_true hbit
            simpa [hxz] using hzT
          · intro hzT
            have hzU : z ∈ U := by
              have hzUnion : z ∈ T.1 ∪ T.2.1 ∪ T.2.2 := by
                simp [hzT]
              simpa [hT.1] using hzUnion
            exact ⟨⟨z, hzU⟩, rfl, decide_eq_true hzT⟩
    · rintro ⟨f, rfl⟩
      exact hdecode_mem f
  have hcardS : S.ncard = Nat.card F := by
    rw [hSrange]
    exact Set.ncard_range_of_injective hdecode_injective
  have hcardF : Nat.card F = 6 ^ 10 := by
    dsimp [F, P, U]
    rw [Nat.card_eq_fintype_card, Fintype.card_fun]
    have hp : Fintype.card {p : Bool × Bool × Bool //
        (p.1 || p.2.1 || p.2.2) = true ∧ (p.1 && p.2.1 && p.2.2) = false} = 6 := by
      decide
    have hu : Fintype.card {x : ℤ // x ∈ Icc (1 : ℤ) 10} = 10 := by
      decide
    rw [hp, hu]
    norm_num
  calc
    S.ncard = Nat.card F := hcardS
    _ = 6 ^ 10 := hcardF
    _ = 2 ^ (10 : ℕ) * 3 ^ (10 : ℕ) * 5 ^ (0 : ℕ) * 7 ^ (0 : ℕ) := by norm_num
