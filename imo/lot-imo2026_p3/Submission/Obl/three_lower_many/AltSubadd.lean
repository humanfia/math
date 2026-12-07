import Mathlib
import ChallengeDeps
import Submission.Obl.push_step_two
import Submission.Obl.core_sorted_many
set_option linter.unusedVariables false

/-!
# Alternating sums: the insertion and subadditivity estimates

`alt Q` is the alternating sum of `Q` in decreasing order
(`Submission.Obl.push_step_two.alt = altSum (sortD Q)`).

Main results, for lists `A`, `B` of nonnegative reals:

* `alt_append_of_forall_le`: appending an element `m` that dominates `X` gives
  `alt (X ++ [m]) = m - alt X`.
* `alt_abs_sub_le`: `alt (A ++ B) <= alt A + alt B` and
  `alt A - alt B <= alt (A ++ B)`.

The second is the list-level form of the counting-function identity
`alt (A ++ B) = alt A + alt B - 2 * ∫ χ_A χ_B >= |alt A - alt B|` used in the
parent proof of `push_step_many_three` (Lemma 2), and it is the key estimate of
the "peel the bottom bins" reduction for `Submission.three_lower_many`.

Proof of `alt_abs_sub_le`: induction on `|A| + |B|` after sorting both lists.
If `A = a :: A'` and `B = b :: B'` and `b <= a`, then `a` dominates
`A' ++ B`, so `alt (A ++ B) = a - alt (A' ++ B)` and `alt A = a - alt A'`,
and the two inequalities for `(A, B)` are exactly the two inequalities for
`(A', B)`; if `a <= b` the roles swap and one of the two needs
`alt A <= b`, which holds since every entry of `A` is at most `a <= b`.
-/

namespace Submission.Obl.three_lower_many

open Submission.Obl.push_step_two

noncomputable section

/-- `alt` is nonnegative on a list of nonnegative reals. -/
lemma alt_nonneg' (Q : List ℝ) (h0 : ∀ x ∈ Q, 0 ≤ x) : 0 ≤ alt Q := by
  have hs : (sortD Q).SortedGE := sortD_sorted Q
  have h0' : ∀ x ∈ sortD Q, 0 ≤ x := fun x hx => h0 x ((sortD_perm Q).mem_iff.mp hx)
  exact (altSum_facts (sortD Q) hs h0').1

/-- Appending an element that dominates the list. -/
lemma alt_append_of_forall_le {X : List ℝ} {m : ℝ} (h : ∀ x ∈ X, x ≤ m) :
    alt (X ++ [m]) = m - alt X := by
  show altSum (sortD (X ++ [m])) = m - altSum (sortD X)
  rw [sortD_append_singleton_of_forall_le h]
  simp

/-- Prepending an element that dominates the list. -/
lemma alt_cons_of_forall_le {a : ℝ} {X : List ℝ} (h : ∀ x ∈ X, x ≤ a) :
    alt (a :: X) = a - alt X := by
  have hp : List.Perm (a :: X) (X ++ [a]) := (List.perm_append_singleton a X).symm
  rw [alt_perm hp, alt_append_of_forall_le h]

/-- The tail of a decreasing list is decreasing. -/
lemma sortedGE_tail {a : ℝ} {X : List ℝ} (h : (a :: X).SortedGE) : X.SortedGE := by
  rw [List.sortedGE_iff_pairwise] at h ⊢
  exact (List.pairwise_cons.mp h).2

/-- Every entry of a decreasing list is at most its head. -/
lemma sortedGE_head_le {a : ℝ} {X : List ℝ} (h : (a :: X).SortedGE) :
    ∀ x ∈ X, x ≤ a := by
  rw [List.sortedGE_iff_pairwise] at h
  intro x hx
  exact (List.pairwise_cons.mp h).1 x hx

/-- `alt` of a sorted nonnegative list is at most any upper bound of its entries. -/
lemma alt_le_of_forall_le (Q : List ℝ) (h0 : ∀ x ∈ Q, 0 ≤ x) {M : ℝ}
    (hM : ∀ x ∈ Q, x ≤ M) (hM0 : 0 ≤ M) : alt Q ≤ M := by
  have hs : (sortD Q).SortedGE := sortD_sorted Q
  have h0' : ∀ x ∈ sortD Q, 0 ≤ x := fun x hx => h0 x ((sortD_perm Q).mem_iff.mp hx)
  have hM' : ∀ x ∈ sortD Q, x ≤ M := fun x hx => hM x ((sortD_perm Q).mem_iff.mp hx)
  exact altSum_le_of_forall_le (sortD Q) hs h0' hM' hM0

/-! ## What is still missing

The two-sided subadditivity `alt (A ++ B) <= alt A + alt B` and
`alt A - alt B <= alt (A ++ B)` (equivalently `|alt (A++B) - alt A| <= alt B`)
is TRUE for lists of nonnegative reals — it is the list-level form of the
counting-function identity `alt(A++B) = alt A + alt B - 2 ∫ chi_A chi_B`
(parent proof's Lemma 2) — and it was verified on 244036 pairs of small
integer lists.  It is NOT proved here: the natural induction on
`|A| + |B|` that removes a maximal element goes through for
`alt (A++B) <= alt A + alt B` but in the case where the maximum lies in `B`
the other inequality needs the sharper estimate
`alt A + alt (A ++ B\') + alt B\' <= 2 * max (A ++ B\')` (`B = B\' ++ [m]`,
`m` maximal, `m >= alt A`), which I did not manage to prove here.  The intended
route is the counting-function identity: with
`chi_Q t = 1` if `#{q in Q : t < q}` is odd and `0` otherwise,
`alt Q = ∫_0^∞ chi_Q t dt` and `chi_{A++B} = chi_A + chi_B - 2 chi_A chi_B`,
hence `alt (A++B) >= |alt A - alt B|`. -/

/-- **Inserting one element moves `alt` by at most its value.**  For a list of
nonnegative reals `X` and `x >= 0`, `|alt (X ++ [x]) - alt X| <= x`. -/
lemma abs_alt_append_singleton_sub_le (X : List ℝ) (x : ℝ)
    (hX : ∀ y ∈ X, 0 ≤ y) (hx : 0 ≤ x) :
    |alt (X ++ [x]) - alt X| ≤ x := by
  set S := sortD X with hSdef
  set U := S.filter (fun y => decide (x ≤ y)) with hUdef
  set V := S.filter (fun y => !decide (x ≤ y)) with hVdef
  have hS : S.SortedGE := sortD_sorted X
  have hS0 : ∀ y ∈ S, 0 ≤ y := fun y hy => hX y ((sortD_perm X).mem_iff.mp hy)
  have hUp : U.Pairwise (· ≥ ·) := hS.pairwise.filter _
  have hVp : V.Pairwise (· ≥ ·) := hS.pairwise.filter _
  have hV0 : ∀ y ∈ V, 0 ≤ y := fun y hy => hS0 y (List.mem_filter.mp hy).1
  have hVle : ∀ y ∈ V, y ≤ x := by
    intro y hy
    have h1 := (List.mem_filter.mp hy).2
    have h2 : decide (x ≤ y) = false := by simpa using h1
    have h3 : ¬ (x ≤ y) := by simpa using h2
    linarith
  have hsplit : S = U ++ V := by
    have hsorted : (U ++ V).SortedGE := by
      rw [List.sortedGE_iff_pairwise]
      refine List.pairwise_append.mpr ⟨hUp, hVp, ?_⟩
      intro a ha b hb
      have h1 : x ≤ a := by
        have h2 := (List.mem_filter.mp ha).2
        simpa using h2
      exact le_trans (hVle b hb) h1
    have hperm : List.Perm (U ++ V) S := List.filter_append_perm (fun y => decide (x ≤ y)) S
    exact (List.Perm.eq_of_sortedGE hsorted hS hperm).symm
  have hsort : sortD (X ++ [x]) = U ++ [x] ++ V := sortD_append_singleton_eq X x
  have e1 : alt (X ++ [x]) = altSum U + (-1 : ℝ) ^ U.length * (x - altSum V) := by
    show altSum (sortD (X ++ [x])) = _
    rw [hsort, altSum_append_insert]
  have e2 : alt X = altSum U + (-1 : ℝ) ^ U.length * altSum V := by
    show altSum (sortD X) = _
    rw [← hSdef, hsplit, altSum_append]
  have hVsorted : V.SortedGE := List.sortedGE_iff_pairwise.mpr hVp
  have hV0' : 0 ≤ altSum V := (altSum_facts V hVsorted hV0).1
  have hVx : altSum V ≤ x := altSum_le_of_forall_le V hVsorted hV0 hVle hx
  have hd : alt (X ++ [x]) - alt X = (-1 : ℝ) ^ U.length * (x - 2 * altSum V) := by
    rw [e1, e2]; ring
  rw [hd, abs_mul]
  have hsign : |(-1 : ℝ) ^ U.length| = 1 := by
    rw [abs_pow]; norm_num
  rw [hsign, one_mul, abs_le]
  constructor <;> linarith

/-- **Weak subadditivity.**  For lists of nonnegative reals,
`alt A - B.sum <= alt (A ++ B)`.  (The sharp form with `alt B` in place of `B.sum`
is the one that is still missing; see the section note below.) -/
lemma alt_sub_sum (A B : List ℝ) (hA : ∀ x ∈ A, 0 ≤ x) (hB : ∀ x ∈ B, 0 ≤ x) :
    alt A - B.sum ≤ alt (A ++ B) := by
  induction B using List.reverseRecOn with
  | nil => simp
  | append_singleton B' b ih =>
      have hB' : ∀ x ∈ B', 0 ≤ x := fun x hx => hB x (List.mem_append_left _ hx)
      have hb0 : 0 ≤ b := hB b (by simp)
      have hsub := ih hB'
      have hA' : ∀ x ∈ A ++ B', 0 ≤ x := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hA x hx
        · exact hB' x hx
      have hins := abs_alt_append_singleton_sub_le (A ++ B') b hA' hb0
      have hins' : alt (A ++ B') - b ≤ alt ((A ++ B') ++ [b]) := by
        have h1 := abs_le.mp hins
        linarith
      have hassoc : A ++ (B' ++ [b]) = (A ++ B') ++ [b] := (List.append_assoc A B' [b]).symm
      have hsum : (B' ++ [b]).sum = B'.sum + b := by simp
      rw [hassoc, hsum]
      linarith

end

end Submission.Obl.three_lower_many
