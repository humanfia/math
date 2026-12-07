import Mathlib
import ChallengeDeps
import Submission.Obl.lower_bound
set_option linter.unusedVariables false

/-!
# `Submission.edge_count`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.edge_count`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/edge_count/`
belong to this obligation.
-/

open Imo2022P6

namespace Submission.Obl.edge_count

variable {n : ℕ}

/-! ### Elementary facts about `Nat.dist` -/

/-- Natural numbers at distance one differ by one. -/
lemma nat_dist_eq_one {a b : ℕ} (h : Nat.dist a b = 1) : a + 1 = b ∨ b + 1 = a := by
  rcases le_total a b with hab | hab
  · left
    rw [Nat.dist_eq_sub_of_le hab] at h
    omega
  · right
    rw [Nat.dist_eq_sub_of_le_right hab] at h
    omega

/-! ### Orienting an edge from the smaller value to the larger one -/

/-- Orienting an adjacent pair towards the larger value keeps it adjacent. -/
lemma vor_adjacent (ns : NordicSquare n) {p : Cell n × Cell n} (h : Adjacent p.1 p.2) :
    Adjacent (lower_bound.vor ns p).1 (lower_bound.vor ns p).2 := by
  unfold lower_bound.vor
  by_cases hc : (ns p.1 : ℕ) < (ns p.2 : ℕ)
  · simp only [hc, ite_true]
    exact h
  · simp only [hc, ite_false]
    exact lower_bound.adjacent_symm h

/-- Orienting an adjacent pair towards the larger value gives an increasing pair. -/
lemma vor_lt (ns : NordicSquare n) {p : Cell n × Cell n} (hne : p.1 ≠ p.2) :
    (ns (lower_bound.vor ns p).1 : ℕ) < (ns (lower_bound.vor ns p).2 : ℕ) := by
  unfold lower_bound.vor
  by_cases hc : (ns p.1 : ℕ) < (ns p.2 : ℕ)
  · simp only [hc, ite_true]
  · simp only [hc, ite_false]
    have h2 : (ns p.2 : ℕ) ≤ (ns p.1 : ℕ) := not_lt.1 hc
    have h3 : (ns p.2 : ℕ) ≠ (ns p.1 : ℕ) := by
      intro he
      exact hne (ns.injective (Subtype.ext he.symm))
    omega

/-- The value-oriented version of a pair that is already increasing is itself. -/
lemma vor_of_lt (ns : NordicSquare n) {a b : Cell n}
    (h : (ns a : ℕ) < (ns b : ℕ)) : lower_bound.vor ns (a, b) = (a, b) := by
  simp [lower_bound.vor, h]

/-- The value-oriented version of a reversed increasing pair is the increasing pair. -/
lemma vor_of_gt (ns : NordicSquare n) {a b : Cell n}
    (h : (ns a : ℕ) < (ns b : ℕ)) : lower_bound.vor ns (b, a) = (a, b) := by
  have h' : ¬ ((ns b : ℕ) < (ns a : ℕ)) := by omega
  simp [lower_bound.vor, h']

/-! ### Every adjacent pair is a grid edge, possibly reversed -/

/-- Every adjacent ordered pair of cells is one of the grid edges
`lower_bound.edgePair`, in one of its two orientations. -/
lemma exists_edgePair {m : ℕ} (hm : 1 ≤ m) (p : Cell m × Cell m) (h : Adjacent p.1 p.2) :
    ∃ x : (Fin m × Fin (m - 1)) ⊕ (Fin (m - 1) × Fin m),
      lower_bound.edgePair hm x = p ∨ lower_bound.edgePair hm x = (p.2, p.1) := by
  obtain ⟨a, b⟩ := p
  have hsum : Nat.dist (a.1 : ℕ) (b.1 : ℕ) + Nat.dist (a.2 : ℕ) (b.2 : ℕ) = 1 := h
  rcases Nat.eq_zero_or_pos (Nat.dist (a.2 : ℕ) (b.2 : ℕ)) with h2 | h2
  · -- the two cells share their second coordinate: a vertical edge
    have hb2 : a.2 = b.2 := Fin.ext (Nat.eq_of_dist_eq_zero h2)
    have h1 : Nat.dist (a.1 : ℕ) (b.1 : ℕ) = 1 := by omega
    rcases nat_dist_eq_one h1 with hlt | hlt
    · refine ⟨Sum.inr (⟨a.1.val, by omega⟩, a.2), Or.inl ?_⟩
      show (((⟨a.1.val, _⟩ : Fin m), a.2), ((⟨a.1.val + 1, _⟩ : Fin m), a.2))
        = ((a.1, a.2), (b.1, b.2))
      exact Prod.ext (Prod.ext (Fin.ext rfl) rfl) (Prod.ext (Fin.ext hlt) hb2)
    · refine ⟨Sum.inr (⟨b.1.val, by omega⟩, a.2), Or.inr ?_⟩
      show (((⟨b.1.val, _⟩ : Fin m), a.2), ((⟨b.1.val + 1, _⟩ : Fin m), a.2))
        = ((b.1, b.2), (a.1, a.2))
      exact Prod.ext (Prod.ext (Fin.ext rfl) hb2) (Prod.ext (Fin.ext hlt) rfl)
  · -- the two cells share their first coordinate: a horizontal edge
    have h2' : Nat.dist (a.2 : ℕ) (b.2 : ℕ) = 1 := by omega
    have h1 : Nat.dist (a.1 : ℕ) (b.1 : ℕ) = 0 := by omega
    have ha1 : a.1 = b.1 := Fin.ext (Nat.eq_of_dist_eq_zero h1)
    rcases nat_dist_eq_one h2' with hlt | hlt
    · refine ⟨Sum.inl (a.1, ⟨a.2.val, by omega⟩), Or.inl ?_⟩
      show ((a.1, (⟨a.2.val, _⟩ : Fin m)), (a.1, (⟨a.2.val + 1, _⟩ : Fin m)))
        = ((a.1, a.2), (b.1, b.2))
      exact Prod.ext (Prod.ext rfl (Fin.ext rfl)) (Prod.ext ha1 (Fin.ext hlt))
    · refine ⟨Sum.inl (a.1, ⟨b.2.val, by omega⟩), Or.inr ?_⟩
      show ((a.1, (⟨b.2.val, _⟩ : Fin m)), (a.1, (⟨b.2.val + 1, _⟩ : Fin m)))
        = ((b.1, b.2), (a.1, a.2))
      exact Prod.ext (Prod.ext ha1 (Fin.ext rfl)) (Prod.ext rfl (Fin.ext hlt))

/-! ### The increasing adjacent pairs are the grid edges -/

/-- The type of increasing adjacent ordered pairs. -/
abbrev IncrPair {n : ℕ} (ns : NordicSquare n) : Type :=
  {p : Cell n × Cell n // Adjacent p.1 p.2 ∧ (ns p.1 : ℕ) < (ns p.2 : ℕ)}

/-- An edge index, seen as an increasing adjacent pair. -/
noncomputable def toIncr {m : ℕ} (hm : 1 ≤ m) (ns : NordicSquare m)
    (x : (Fin m × Fin (m - 1)) ⊕ (Fin (m - 1) × Fin m)) : IncrPair ns :=
  ⟨lower_bound.pairOf hm ns x, vor_adjacent ns (lower_bound.edgePair_adjacent hm x),
    vor_lt ns (lower_bound.edgePair_ne hm x)⟩

/-- Every increasing adjacent pair is the value-oriented version of a grid edge. -/
lemma exists_pairOf {m : ℕ} (hm : 1 ≤ m) (ns : NordicSquare m) (p : IncrPair ns) :
    ∃ x : (Fin m × Fin (m - 1)) ⊕ (Fin (m - 1) × Fin m),
      lower_bound.pairOf hm ns x = p.1 := by
  obtain ⟨⟨a, b⟩, hqadj, hqlt⟩ := p
  obtain ⟨x, hx | hx⟩ := exists_edgePair hm (a, b) hqadj
  · refine ⟨x, ?_⟩
    simp only [lower_bound.pairOf]
    rw [hx, vor_of_lt ns hqlt]
  · refine ⟨x, ?_⟩
    simp only [lower_bound.pairOf]
    rw [hx, vor_of_gt ns hqlt]

/-- The index type of the grid edges is equivalent to the increasing adjacent pairs. -/
noncomputable def incrEquiv {m : ℕ} (hm : 1 ≤ m) (ns : NordicSquare m) :
    ((Fin m × Fin (m - 1)) ⊕ (Fin (m - 1) × Fin m)) ≃ IncrPair ns where
  toFun := toIncr hm ns
  invFun p := Classical.choose (exists_pairOf hm ns p)
  left_inv x := by
    have hspec := Classical.choose_spec (exists_pairOf hm ns (toIncr hm ns x))
    exact lower_bound.pairOf_injective hm ns (by rw [hspec]; rfl)
  right_inv p := by
    have hspec := Classical.choose_spec (exists_pairOf hm ns p)
    exact Subtype.ext hspec

/-- The number of increasing adjacent pairs is `2 n (n-1)`. -/
lemma card_incrPair {m : ℕ} (hm : 1 ≤ m) (ns : NordicSquare m) :
    Nat.card (IncrPair ns) = 2 * m * (m - 1) := by
  rw [← Nat.card_congr (incrEquiv hm ns)]
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

end Submission.Obl.edge_count

theorem Submission.edge_count :
    ∀ (n : ℕ+) (ns : Imo2022P6.NordicSquare ↑n),
      Nat.card {p : Imo2022P6.Cell ↑n × Imo2022P6.Cell ↑n //
        Imo2022P6.Adjacent p.1 p.2 ∧ (ns p.1 : ℕ) < (ns p.2 : ℕ)} + 1 = Imo2022P6.answer n := by
  intro n ns
  have hn : 1 ≤ (↑n : ℕ) := n.2
  have h := Submission.Obl.edge_count.card_incrPair hn ns
  show Nat.card (Submission.Obl.edge_count.IncrPair ns) + 1 =
    2 * (↑n : ℕ) ^ 2 - 2 * (↑n : ℕ) + 1
  rw [h]
  have harith : 2 * (↑n : ℕ) * ((↑n : ℕ) - 1) = 2 * (↑n : ℕ) ^ 2 - 2 * (↑n : ℕ) := by
    rw [Nat.mul_sub_left_distrib, mul_one]
    ring_nf
  rw [harith]
