import Submission.DesignGroup

namespace Submission.M23.Design

def pointOfNat (n : Nat) : Point := ⟨n % 23, Nat.mod_lt _ (by decide)⟩

def queryN : Nat → List Nat
  | 0 => [3, 2, 1, 0]
  | 1 => [4, 2, 1, 0]
  | 2 => [4, 3, 1, 0]
  | 3 => [4, 3, 2, 0]
  | 4 => [4, 3, 2, 1]
  | 5 => [5, 2, 1, 0]
  | 6 => [5, 3, 1, 0]
  | 7 => [5, 3, 2, 0]
  | 8 => [5, 3, 2, 1]
  | 9 => [5, 4, 1, 0]
  | 10 => [5, 4, 2, 0]
  | 11 => [5, 4, 2, 1]
  | 12 => [5, 4, 3, 0]
  | 13 => [5, 4, 3, 1]
  | 14 => [5, 4, 3, 2]
  | _ => []

def queryBlockN : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 28
  | 3 => 199
  | 4 => 1
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => 4
  | 10 => 178
  | 11 => 70
  | 12 => 243
  | 13 => 245
  | 14 => 5
  | _ => 0

abbrev query (j : Fin 15) : List Point := (queryN j.val).map pointOfNat
abbrev queryBlock (j : Fin 15) : Block :=
  ⟨queryBlockN j.val % 253, Nat.mod_lt _ (by decide)⟩

theorem query_unique (j : Fin 15) (i : Block) :
    (∀ x ∈ query j, Incident i x) ↔ i = queryBlock j := by
  revert j i
  set_option maxHeartbeats 0 in
    set_option maxRecDepth 100000 in
      decide

theorem query_lt_six (j : Fin 15) (x : Point) (hx : x ∈ query j) : x.val < 6 := by
  revert j x
  decide

abbrev SameSignature (x y : Point) : Prop :=
  ∀ j : Fin 15, Incident (queryBlock j) x ↔ Incident (queryBlock j) y

theorem signature_classification (x y : Point) (h : SameSignature x y) :
    x = y ∨ (x = 14 ∧ y = 17) ∨ (x = 17 ∧ y = 14) := by
  revert x y
  set_option maxHeartbeats 0 in
    set_option maxRecDepth 100000 in
      decide

abbrev separatingQuery : List Point := [0, 1, 4, 6]
abbrev separatingBlock : Block := 31

theorem separating_unique (i : Block) :
    (∀ x ∈ separatingQuery, Incident i x) ↔ i = separatingBlock := by
  revert i
  set_option maxHeartbeats 0 in
    set_option maxRecDepth 100000 in
      decide

theorem maskAt_lt_two_pow (i : Block) : maskAt i < 2 ^ 23 := by
  revert i
  set_option maxRecDepth 100000 in
    decide

theorem block_ext {i j : Block} (h : ∀ x, Incident i x ↔ Incident j x) : i = j := by
  apply maskAt_injective
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 23
  · have hbit := h ⟨k, hk⟩
    simp only [Incident] at hbit
    rw [Bool.eq_iff_iff]
    exact hbit
  · have hpow : 2 ^ 23 ≤ 2 ^ k :=
      Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_not_gt hk)
    have himask : maskAt i < 2 ^ 23 := maskAt_lt_two_pow i
    have hjmask : maskAt j < 2 ^ 23 := maskAt_lt_two_pow j
    rw [Nat.testBit_lt_two_pow (himask.trans_le hpow),
      Nat.testBit_lt_two_pow (hjmask.trans_le hpow)]

theorem fixes_query_blocks (g : GroupType)
    (hfix : ∀ n : Fin 6, g.1.1 (pointOfNat n.val) = pointOfNat n.val) (j : Fin 15) :
    g.1.2 (queryBlock j) = queryBlock j := by
  apply (query_unique j _).mp
  intro x hx
  have hxlt : x.val < 6 := query_lt_six j x hx
  have hpx : g.1.1 x = x := by
    have heq : pointOfNat x.val = x := by
      apply Fin.ext
      simp [pointOfNat, Nat.mod_eq_of_lt x.isLt]
    simpa [heq] using hfix ⟨x.val, hxlt⟩
  have hmem : Incident (queryBlock j) x :=
    (query_unique j (queryBlock j)).mpr rfl x hx
  simpa [hpx] using (compatible g (queryBlock j) x).mpr hmem

theorem fixes_six (g : GroupType)
    (hfix : ∀ n : Fin 6, g.1.1 (pointOfNat n.val) = pointOfNat n.val) : g = 1 := by
  have hq (j : Fin 15) : g.1.2 (queryBlock j) = queryBlock j :=
    fixes_query_blocks g hfix j
  have hsig (x : Point) : SameSignature (g.1.1 x) x := by
    intro j
    have hc := compatible g (queryBlock j) x
    rw [hq j] at hc
    exact hc
  have hfixed (x : Point) (hx14 : x ≠ 14) (hx17 : x ≠ 17) : g.1.1 x = x := by
    rcases signature_classification _ _ (hsig x) with h | h | h
    · exact h
    · exact (hx17 h.2).elim
    · exact (hx14 h.2).elim
  have hsepPoint (x : Point) (hx : x ∈ separatingQuery) : g.1.1 x = x := by
    apply hfixed x <;> revert x
    · decide
    · decide
  have hsepBlock : g.1.2 separatingBlock = separatingBlock := by
    apply (separating_unique _).mp
    intro x hx
    have hmem : Incident separatingBlock x :=
      (separating_unique separatingBlock).mpr rfl x hx
    simpa [hsepPoint x hx] using (compatible g separatingBlock x).mpr hmem
  have hp17 : g.1.1 (17 : Point) = 17 := by
    rcases signature_classification _ _ (hsig 17) with h | h | h
    · exact h
    · have hi : Incident separatingBlock (g.1.1 17) ↔
          Incident separatingBlock (17 : Point) := by
        have hc := compatible g separatingBlock 17
        rw [hsepBlock] at hc
        exact hc
      have hm : Incident separatingBlock (g.1.1 17) := hi.mpr (by
        set_option maxRecDepth 100000 in
          decide)
      exfalso
      rw [h.1] at hm
      exact (show ¬ Incident separatingBlock (14 : Point) by
        set_option maxRecDepth 100000 in
          decide) hm
    · have hne : (17 : Point) ≠ 14 := by decide
      exact (hne h.2).elim
  have hp (x : Point) : g.1.1 x = x := by
    rcases signature_classification _ _ (hsig x) with h | h | h
    · exact h
    · rcases h with ⟨h, rfl⟩
      exact hp17
    · have hx17 : x = 17 := Equiv.injective g.1.1 (h.1.trans hp17.symm)
      have hbad : (14 : Point) = 17 := h.2.symm.trans hx17
      exact ((by decide : (14 : Point) ≠ 17) hbad).elim
  have hpEq : g.1.1 = 1 := Equiv.ext hp
  have hqEq : g.1.2 = 1 := by
    apply Equiv.ext
    intro i
    apply block_ext
    intro x
    have hc := compatible g i x
    rw [hpEq] at hc
    change Incident (g.1.2 i) x ↔ Incident i x at hc
    exact hc
  apply Subtype.ext
  exact Prod.ext hpEq hqEq

end Submission.M23.Design
