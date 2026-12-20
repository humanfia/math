import Mathlib

/-!
# The finite classification for `rigid_base_shape`

At `n = 8`, once the board is the disjoint union of a 4-cell increasing chain `I`
and a 4-cell decreasing chain `J`, the essentiality condition says that no cell of
`I` can be swapped for a cell of `J` keeping `I` increasing, and dually.  Writing
`m j` for the number of `I`-rows below the `j`-th `J`-row and `p j` for the number
of `I`-columns below the `j`-th `J`-column, this becomes the two finite conditions

  * `p j ∉ {m j - 1, m j, m j + 1}` for all `j`;
  * `q k ∉ {n k - 1, n k, n k + 1}` for all `k`, where `n k = #{j | m j ≤ k}` and
    `q k = #{j | k < p j}`.

The pair `(m, p)` is monotone in opposite directions with values in `{0,…,4}`, so
there are only `70 × 70` candidates.  This file checks them all and proves that the
only survivors are `m = (2,2,2,2), p = (4,4,0,0)` and `m = (0,0,4,4), p = (2,2,2,2)`.
-/

namespace Submission.Obl.FoolingSlackOne__rigid_base_shape

/-- The nondecreasing quadruples in `{0,…,4}` (all `70` of them). -/
def incL : List (Fin 4 → Fin 5) :=
  [![0,0,0,0],
   ![0,0,0,1],
   ![0,0,0,2],
   ![0,0,0,3],
   ![0,0,0,4],
   ![0,0,1,1],
   ![0,0,1,2],
   ![0,0,1,3],
   ![0,0,1,4],
   ![0,0,2,2],
   ![0,0,2,3],
   ![0,0,2,4],
   ![0,0,3,3],
   ![0,0,3,4],
   ![0,0,4,4],
   ![0,1,1,1],
   ![0,1,1,2],
   ![0,1,1,3],
   ![0,1,1,4],
   ![0,1,2,2],
   ![0,1,2,3],
   ![0,1,2,4],
   ![0,1,3,3],
   ![0,1,3,4],
   ![0,1,4,4],
   ![0,2,2,2],
   ![0,2,2,3],
   ![0,2,2,4],
   ![0,2,3,3],
   ![0,2,3,4],
   ![0,2,4,4],
   ![0,3,3,3],
   ![0,3,3,4],
   ![0,3,4,4],
   ![0,4,4,4],
   ![1,1,1,1],
   ![1,1,1,2],
   ![1,1,1,3],
   ![1,1,1,4],
   ![1,1,2,2],
   ![1,1,2,3],
   ![1,1,2,4],
   ![1,1,3,3],
   ![1,1,3,4],
   ![1,1,4,4],
   ![1,2,2,2],
   ![1,2,2,3],
   ![1,2,2,4],
   ![1,2,3,3],
   ![1,2,3,4],
   ![1,2,4,4],
   ![1,3,3,3],
   ![1,3,3,4],
   ![1,3,4,4],
   ![1,4,4,4],
   ![2,2,2,2],
   ![2,2,2,3],
   ![2,2,2,4],
   ![2,2,3,3],
   ![2,2,3,4],
   ![2,2,4,4],
   ![2,3,3,3],
   ![2,3,3,4],
   ![2,3,4,4],
   ![2,4,4,4],
   ![3,3,3,3],
   ![3,3,3,4],
   ![3,3,4,4],
   ![3,4,4,4],
   ![4,4,4,4]]

/-- The nonincreasing quadruples in `{0,…,4}` (all `70` of them). -/
def decL : List (Fin 4 → Fin 5) :=
  [![0,0,0,0],
   ![1,0,0,0],
   ![2,0,0,0],
   ![3,0,0,0],
   ![4,0,0,0],
   ![1,1,0,0],
   ![2,1,0,0],
   ![3,1,0,0],
   ![4,1,0,0],
   ![2,2,0,0],
   ![3,2,0,0],
   ![4,2,0,0],
   ![3,3,0,0],
   ![4,3,0,0],
   ![4,4,0,0],
   ![1,1,1,0],
   ![2,1,1,0],
   ![3,1,1,0],
   ![4,1,1,0],
   ![2,2,1,0],
   ![3,2,1,0],
   ![4,2,1,0],
   ![3,3,1,0],
   ![4,3,1,0],
   ![4,4,1,0],
   ![2,2,2,0],
   ![3,2,2,0],
   ![4,2,2,0],
   ![3,3,2,0],
   ![4,3,2,0],
   ![4,4,2,0],
   ![3,3,3,0],
   ![4,3,3,0],
   ![4,4,3,0],
   ![4,4,4,0],
   ![1,1,1,1],
   ![2,1,1,1],
   ![3,1,1,1],
   ![4,1,1,1],
   ![2,2,1,1],
   ![3,2,1,1],
   ![4,2,1,1],
   ![3,3,1,1],
   ![4,3,1,1],
   ![4,4,1,1],
   ![2,2,2,1],
   ![3,2,2,1],
   ![4,2,2,1],
   ![3,3,2,1],
   ![4,3,2,1],
   ![4,4,2,1],
   ![3,3,3,1],
   ![4,3,3,1],
   ![4,4,3,1],
   ![4,4,4,1],
   ![2,2,2,2],
   ![3,2,2,2],
   ![4,2,2,2],
   ![3,3,2,2],
   ![4,3,2,2],
   ![4,4,2,2],
   ![3,3,3,2],
   ![4,3,3,2],
   ![4,4,3,2],
   ![4,4,4,2],
   ![3,3,3,3],
   ![4,3,3,3],
   ![4,4,3,3],
   ![4,4,4,3],
   ![4,4,4,4]]

/-- `b2n true = 1`, `b2n false = 0`. -/
def b2n : Bool → Nat
  | true => 1
  | false => 0

/-- Number of entries of `p` that are `> k`. -/
def cntLt (p : Fin 4 → Fin 5) (k : Nat) : Nat :=
  b2n (k < (p 0).val) + b2n (k < (p 1).val) + b2n (k < (p 2).val) + b2n (k < (p 3).val)

/-- Number of entries of `m` that are `≤ k`. -/
def cntLe (m : Fin 4 → Fin 5) (k : Nat) : Nat :=
  b2n ((m 0).val ≤ k) + b2n ((m 1).val ≤ k) + b2n ((m 2).val ≤ k) + b2n ((m 3).val ≤ k)


lemma b2n_decide (P : Prop) [Decidable P] : b2n (decide P) = if P then 1 else 0 := by
  by_cases h : P <;> simp [b2n, h]

/-- `cntLe` counts the entries `≤ k`, as a `Finset` cardinality. -/
lemma cntLe_eq_card (m : Fin 4 → Fin 5) (k : Nat) :
    cntLe m k = (Finset.univ.filter (fun j : Fin 4 => (m j).val ≤ k)).card := by
  rw [Finset.card_filter, Fin.sum_univ_four]
  simp only [cntLe, b2n_decide]

/-- `cntLt` counts the entries `> k`, as a `Finset` cardinality. -/
lemma cntLt_eq_card (p : Fin 4 → Fin 5) (k : Nat) :
    cntLt p k = (Finset.univ.filter (fun j : Fin 4 => k < (p j).val)).card := by
  rw [Finset.card_filter, Fin.sum_univ_four]
  simp only [cntLt, b2n_decide]

/-- The first finite condition, as a Boolean. -/
def condA (m p : Fin 4 → Fin 5) : Bool :=
  (decide ((p 0).val ≠ (m 0).val - 1 ∧ (p 0).val ≠ (m 0).val ∧ (p 0).val ≠ (m 0).val + 1)) &&
  (decide ((p 1).val ≠ (m 1).val - 1 ∧ (p 1).val ≠ (m 1).val ∧ (p 1).val ≠ (m 1).val + 1)) &&
  (decide ((p 2).val ≠ (m 2).val - 1 ∧ (p 2).val ≠ (m 2).val ∧ (p 2).val ≠ (m 2).val + 1)) &&
  (decide ((p 3).val ≠ (m 3).val - 1 ∧ (p 3).val ≠ (m 3).val ∧ (p 3).val ≠ (m 3).val + 1))

/-- The second finite condition, as a Boolean. -/
def condB (m p : Fin 4 → Fin 5) : Bool :=
  (decide (cntLt p 0 ≠ cntLe m 0 - 1 ∧ cntLt p 0 ≠ cntLe m 0 ∧ cntLt p 0 ≠ cntLe m 0 + 1)) &&
  (decide (cntLt p 1 ≠ cntLe m 1 - 1 ∧ cntLt p 1 ≠ cntLe m 1 ∧ cntLt p 1 ≠ cntLe m 1 + 1)) &&
  (decide (cntLt p 2 ≠ cntLe m 2 - 1 ∧ cntLt p 2 ≠ cntLe m 2 ∧ cntLt p 2 ≠ cntLe m 2 + 1)) &&
  (decide (cntLt p 3 ≠ cntLe m 3 - 1 ∧ cntLt p 3 ≠ cntLe m 3 ∧ cntLt p 3 ≠ cntLe m 3 + 1))

/-- The conclusion of the finite classification, as a Boolean. -/
def conclB (m p : Fin 4 → Fin 5) : Bool :=
  ((m == ![2,2,2,2]) && (p == ![4,4,0,0])) || ((m == ![0,0,4,4]) && (p == ![2,2,2,2]))

/-- The Boolean check over all `70 × 70` candidate pairs. -/
def ok (m p : Fin 4 → Fin 5) : Bool := !condA m p || !condB m p || conclB m p

/-- The check over all candidate pairs. -/
def check : Bool := List.all incL (fun m => List.all decL (fun p => ok m p))

set_option maxRecDepth 100000 in
/-- All `70 × 70` candidates were checked. -/
lemma check_true : check = true := by decide

set_option maxRecDepth 100000 in
/-- Every nondecreasing quadruple appears in `incL`. -/
lemma mem_incL (m : Fin 4 → Fin 5) (h1 : m 0 ≤ m 1) (h2 : m 1 ≤ m 2) (h3 : m 2 ≤ m 3) :
    m ∈ incL := by
  revert m
  decide

set_option maxRecDepth 100000 in
/-- Every nonincreasing quadruple appears in `decL`. -/
lemma mem_decL (p : Fin 4 → Fin 5) (h1 : p 1 ≤ p 0) (h2 : p 2 ≤ p 1) (h3 : p 3 ≤ p 2) :
    p ∈ decL := by
  revert p
  decide

/-- `condA` says exactly what it should. -/
lemma condA_spec (m p : Fin 4 → Fin 5) :
    condA m p = true ↔
      ((p 0).val ≠ (m 0).val - 1 ∧ (p 0).val ≠ (m 0).val ∧ (p 0).val ≠ (m 0).val + 1) ∧
      ((p 1).val ≠ (m 1).val - 1 ∧ (p 1).val ≠ (m 1).val ∧ (p 1).val ≠ (m 1).val + 1) ∧
      ((p 2).val ≠ (m 2).val - 1 ∧ (p 2).val ≠ (m 2).val ∧ (p 2).val ≠ (m 2).val + 1) ∧
      ((p 3).val ≠ (m 3).val - 1 ∧ (p 3).val ≠ (m 3).val ∧ (p 3).val ≠ (m 3).val + 1) := by
  simp [condA, decide_eq_true_eq, and_assoc]

/-- `condB` says exactly what it should. -/
lemma condB_spec (m p : Fin 4 → Fin 5) :
    condB m p = true ↔
      (cntLt p 0 ≠ cntLe m 0 - 1 ∧ cntLt p 0 ≠ cntLe m 0 ∧ cntLt p 0 ≠ cntLe m 0 + 1) ∧
      (cntLt p 1 ≠ cntLe m 1 - 1 ∧ cntLt p 1 ≠ cntLe m 1 ∧ cntLt p 1 ≠ cntLe m 1 + 1) ∧
      (cntLt p 2 ≠ cntLe m 2 - 1 ∧ cntLt p 2 ≠ cntLe m 2 ∧ cntLt p 2 ≠ cntLe m 2 + 1) ∧
      (cntLt p 3 ≠ cntLe m 3 - 1 ∧ cntLt p 3 ≠ cntLe m 3 ∧ cntLt p 3 ≠ cntLe m 3 + 1) := by
  simp [condB, decide_eq_true_eq, and_assoc]

/-- `conclB` says exactly what it should. -/
lemma conclB_spec (m p : Fin 4 → Fin 5) :
    conclB m p = true ↔
      ((m = ![2,2,2,2] ∧ p = ![4,4,0,0]) ∨ (m = ![0,0,4,4] ∧ p = ![2,2,2,2])) := by
  simp [conclB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]

/-- **The finite classification.**  A nondecreasing quadruple `m` and a nonincreasing
quadruple `p` in `{0,…,4}` satisfying both insertion conditions are the two solutions. -/
lemma classify_finite (m p : Fin 4 → Fin 5)
    (hm1 : m 0 ≤ m 1) (hm2 : m 1 ≤ m 2) (hm3 : m 2 ≤ m 3)
    (hp1 : p 1 ≤ p 0) (hp2 : p 2 ≤ p 1) (hp3 : p 3 ≤ p 2)
    (hA : condA m p = true) (hB : condB m p = true) :
    (m = ![2,2,2,2] ∧ p = ![4,4,0,0]) ∨ (m = ![0,0,4,4] ∧ p = ![2,2,2,2]) := by
  have hmL : m ∈ incL := mem_incL m hm1 hm2 hm3
  have hpL : p ∈ decL := mem_decL p hp1 hp2 hp3
  have h1 : List.all decL (fun p => ok m p) = true := (List.all_eq_true.mp check_true) m hmL
  have h2 : ok m p = true := (List.all_eq_true.mp h1) p hpL
  have h3 : conclB m p = true := by
    simp only [ok, hA, hB, Bool.not_true, Bool.false_or] at h2
    exact h2
  exact (conclB_spec m p).mp h3

end Submission.Obl.FoolingSlackOne__rigid_base_shape
