import Mathlib

open Finset Polynomial Topology Filter Metric

abbrev putnam_1968_b5_solution : ℕ → ℕ := fun p => p^2 + p
-- fun p => p^2 + p
/--
Let $p$ be a prime number. Find the number of distinct $2 \times 2$ matrices $$\begin{pmatrix} a & b \\ c & d \end{pmatrix}$$ such that $a, b, c, d \in \{0, 1, ..., p - 1\}$, $a + d \equiv 1 \pmod p$, and $ad - bc \equiv 0 \pmod p$.
-/
theorem putnam_1968_b5
(p : ℕ)
(hp : Prime p)
: {M : Matrix (Fin 2) (Fin 2) (ZMod p) | M 0 0 + M 1 1 = 1 ∧ M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0}.ncard = putnam_1968_b5_solution p :=
by
  classical
  have hpNat : Nat.Prime p := Prime.nat_prime hp
  letI : Fact (Nat.Prime p) := ⟨hpNat⟩
  let Trip := (ZMod p) × (ZMod p) × (ZMod p)
  let A : Trip → ZMod p := fun t => t.1
  let B : Trip → ZMod p := fun t => t.2.1
  let C : Trip → ZMod p := fun t => t.2.2
  let S : Set (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
    {M | M 0 0 + M 1 1 = 1 ∧ M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0}
  let T : Set Trip := {t | B t * C t = A t * (1 - A t)}
  have h_matrix_triples : Fintype.card S = Fintype.card T := by
    refine Fintype.card_congr ?e
    refine
      { toFun := fun M => ⟨(M.1 0 0, M.1 0 1, M.1 1 0), ?_⟩
        invFun := fun t => ⟨!![A t.1, B t.1; C t.1, 1 - A t.1], ?_⟩
        left_inv := ?_
        right_inv := ?_ }
    · rcases M.2 with ⟨htr, hdet⟩
      have hd : M.1 1 1 = 1 - M.1 0 0 := by
        calc
          M.1 1 1 = (M.1 0 0 + M.1 1 1) - M.1 0 0 := by ring
          _ = 1 - M.1 0 0 := by rw [htr]
      dsimp [T, A, B, C]
      calc
        M.1 0 1 * M.1 1 0 = M.1 0 0 * M.1 1 1 := (sub_eq_zero.mp hdet).symm
        _ = M.1 0 0 * (1 - M.1 0 0) := by rw [hd]
    · constructor
      · simp [A]
      · dsimp [T, A, B, C] at t ⊢
        simpa using sub_eq_zero.mpr t.2.symm
    · intro M
      apply Subtype.ext
      rcases M.2 with ⟨htr, hdet⟩
      have hd : M.1 1 1 = 1 - M.1 0 0 := by
        calc
          M.1 1 1 = (M.1 0 0 + M.1 1 1) - M.1 0 0 := by ring
          _ = 1 - M.1 0 0 := by rw [htr]
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [A, B, C, hd]
    · intro t
      apply Subtype.ext
      rcases t with ⟨⟨a, b, c⟩, ht⟩
      rfl
  have h_nonzero_card : Fintype.card {x : ZMod p // x ≠ 0} = p - 1 := by
    have hzero_card : Fintype.card {x : ZMod p // x = 0} = 1 := by
      exact Fintype.card_ofSubsingleton ⟨0, rfl⟩
    rw [Fintype.card_subtype_compl (fun x : ZMod p => x = 0), hzero_card, ZMod.card]
  have h_roots_card : Fintype.card {a : ZMod p // a = 0 ∨ a = 1} = 2 := by
    have h_equiv : {a : ZMod p // a = 0 ∨ a = 1} ≃ Bool := by
      refine
        { toFun := fun a => if a.1 = 0 then false else true
          invFun := fun b => if b then ⟨1, Or.inr rfl⟩ else ⟨0, Or.inl rfl⟩
          left_inv := ?_
          right_inv := ?_ }
      · intro a
        apply Subtype.ext
        rcases a.2 with ha | ha
        · simp [ha]
        · simp [ha, one_ne_zero]
      · intro b
        cases b <;> simp [one_ne_zero]
    calc
      Fintype.card {a : ZMod p // a = 0 ∨ a = 1} = Fintype.card Bool := Fintype.card_congr h_equiv
      _ = 2 := Fintype.card_bool
  have h_zero_branch : Fintype.card {t : T // B t.1 = 0} = 2 * p := by
    have h_equiv : {t : T // B t.1 = 0} ≃ ({a : ZMod p // a = 0 ∨ a = 1} × ZMod p) := by
      refine
        { toFun := fun t => (⟨A t.1.1, ?_⟩, C t.1.1)
          invFun := fun x => ⟨⟨(x.1.1, 0, x.2), ?_⟩, ?_⟩
          left_inv := ?_
          right_inv := ?_ }
      · have hprod : A t.1.1 * (1 - A t.1.1) = 0 := by
          have ht := t.1.2
          have hb := t.2
          dsimp [T, A, B, C] at ht hb ⊢
          simpa [hb] using ht.symm
        rcases mul_eq_zero.mp hprod with ha | ha
        · exact Or.inl ha
        · exact Or.inr (sub_eq_zero.mp ha).symm
      · rcases x.1.2 with ha | ha <;> simp [T, A, B, C, ha]
      · simp [B]
      · intro t
        apply Subtype.ext
        apply Subtype.ext
        rcases t with ⟨⟨⟨a, b, c⟩, ht⟩, hb⟩
        simp [A, B, C] at hb ⊢
        simp [hb]
      · intro x
        apply Prod.ext
        · apply Subtype.ext
          rfl
        · rfl
    calc
      Fintype.card {t : T // B t.1 = 0} = Fintype.card ({a : ZMod p // a = 0 ∨ a = 1} × ZMod p) :=
        Fintype.card_congr h_equiv
      _ = 2 * p := by rw [Fintype.card_prod, h_roots_card, ZMod.card]
  have h_nonzero_branch : Fintype.card {t : T // ¬B t.1 = 0} = p * (p - 1) := by
    have h_equiv : {t : T // ¬B t.1 = 0} ≃ (ZMod p × {b : ZMod p // b ≠ 0}) := by
      refine
        { toFun := fun t => (A t.1.1, ⟨B t.1.1, t.2⟩)
          invFun := fun x => ⟨⟨(x.1, x.2.1, x.1 * (1 - x.1) / x.2.1), ?_⟩, ?_⟩
          left_inv := ?_
          right_inv := ?_ }
      · dsimp [T, A, B, C]
        field_simp [x.2.2]
      · exact x.2.2
      · intro t
        apply Subtype.ext
        apply Subtype.ext
        rcases t with ⟨⟨⟨a, b, c⟩, ht⟩, hb⟩
        simp [T, A, B, C] at ht hb ⊢
        have hc : a * (1 - a) / b = c := by
          field_simp [hb]
          simpa [mul_comm] using ht.symm
        simp [hc]
      · intro x
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          rfl
    calc
      Fintype.card {t : T // ¬B t.1 = 0} = Fintype.card (ZMod p × {b : ZMod p // b ≠ 0}) :=
        Fintype.card_congr h_equiv
      _ = p * (p - 1) := by rw [Fintype.card_prod, ZMod.card, h_nonzero_card]
  have h_split : Fintype.card T = Fintype.card {t : T // B t.1 = 0} + Fintype.card {t : T // ¬B t.1 = 0} := by
    calc
      Fintype.card T = Fintype.card ({t : T // B t.1 = 0} ⊕ {t : T // ¬B t.1 = 0}) :=
        Fintype.card_congr (Equiv.sumCompl (fun t : T => B t.1 = 0)).symm
      _ = Fintype.card {t : T // B t.1 = 0} + Fintype.card {t : T // ¬B t.1 = 0} := by
        rw [Fintype.card_sum]
  rw [Set.ncard_eq_toFinset_card]
  rw [Set.Finite.card_toFinset]
  change Fintype.card S = putnam_1968_b5_solution p
  rw [h_matrix_triples]
  rw [h_split, h_zero_branch, h_nonzero_branch, putnam_1968_b5_solution]
  have hp1 : 1 ≤ p := hpNat.one_lt.le
  nlinarith [Nat.sub_add_cancel hp1]
