import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.dp_path`

For every Japanese triangle we build the suffix DP `F` (as `2 ^ f` where `f` is the
maximal number of red hits from a given row and position), together with the greedy
ninja path that attains the maximum, and prove `F 1 0 = 2 ^ (#red dots on the path)`.

Helper declarations live in `namespace Submission.Obl.dp_path`.
-/

namespace Submission.Obl.dp_path

open Imo2023P5

/-- `dpf N r k j` is the maximum number of red hits in rows `N-k, ..., N` by a path
which starts at position `j` in row `N-k`.  (Only the values `k < N` are meaningful.) -/
def dpf (N : ℕ) (r : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, j => if j = r N then 1 else 0
  | k + 1, j => (if j = r (N - (k + 1)) then 1 else 0) +
      max (dpf N r k j) (dpf N r k (j + 1))

/-- The one-step recurrence for `dpf`, indexed by the row `i` rather than by `N - i`. -/
lemma dpf_row {N : ℕ} {r : ℕ → ℕ} {i : ℕ} (hi : i < N) (j : ℕ) :
    dpf N r (N - i) j =
      (if j = r i then 1 else 0) +
        max (dpf N r (N - (i+1)) j) (dpf N r (N - (i+1)) (j+1)) := by
  have h1 : N - i = (N - (i+1)) + 1 := by omega
  have h2 : N - ((N - (i+1)) + 1) = i := by omega
  rw [h1]
  rw [show dpf N r ((N - (i+1)) + 1) j =
      (if j = r (N - ((N - (i+1)) + 1)) then 1 else 0) +
        max (dpf N r (N - (i+1)) j) (dpf N r (N - (i+1)) (j+1)) from rfl]
  rw [h2]

lemma two_pow_max (a b : ℕ) : 2 ^ max a b = max (2 ^ a) (2 ^ b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (Nat.pow_le_pow_right (by norm_num) h)]
  · rw [max_eq_left h, max_eq_left (Nat.pow_le_pow_right (by norm_num) h)]

lemma two_pow_ind (p : Prop) [Decidable p] :
    (2 : ℕ) ^ (if p then 1 else 0) = (if p then 2 else 1) := by
  split <;> norm_num

/-- The weight function `F = 2 ^ f`. -/
def Fval (N : ℕ) (r : ℕ → ℕ) (i j : ℕ) : ℕ := 2 ^ dpf N r (N - i) j

/-- The recurrence for `F` in the interior rows. -/
lemma Fval_row {N : ℕ} {r : ℕ → ℕ} {i : ℕ} (hi : i < N) (j : ℕ) :
    Fval N r i j =
      (if j = r i then 2 else 1) *
        max (Fval N r (i+1) j) (Fval N r (i+1) (j+1)) := by
  unfold Fval
  rw [dpf_row hi]
  rw [pow_add, two_pow_max, two_pow_ind]

/-- The recurrence for `F` in the bottom row. -/
lemma Fval_bot {N : ℕ} {r : ℕ → ℕ} {j : ℕ} (hj : j < N) :
    Fval N r N j = (if j = r N then 2 else 1) := by
  unfold Fval
  rw [show N - N = 0 from by omega]
  rw [show dpf N r 0 j = (if j = r N then 1 else 0) from rfl]
  exact two_pow_ind (j = r N)

/-- Position of the greedy ninja path in row `k+1` (after `k` steps), chosen by
maximising the DP value of the following row. -/
def ypos (N : ℕ) (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      if dpf N r (N - (k + 2)) (ypos N r k) ≥
          dpf N r (N - (k + 2)) (ypos N r k + 1)
      then ypos N r k
      else ypos N r k + 1

/-- The greedy position in row `k+1` is a valid position. -/
lemma ypos_lt (N : ℕ) (r : ℕ → ℕ) : ∀ k, ypos N r k < k + 1
  | 0 => by simp [ypos]
  | k + 1 => by
      rw [show ypos N r (k+1) =
          if dpf N r (N - (k + 2)) (ypos N r k) ≥
              dpf N r (N - (k + 2)) (ypos N r k + 1)
          then ypos N r k else ypos N r k + 1 from rfl]
      have ih := ypos_lt N r k
      split_ifs <;> omega

/-- The greedy choice attains the maximum of the DP recurrence. -/
lemma ypos_max (N : ℕ) (r : ℕ → ℕ) (k : ℕ) :
    dpf N r (N - (k + 2)) (ypos N r (k + 1)) =
      max (dpf N r (N - (k + 2)) (ypos N r k))
        (dpf N r (N - (k + 2)) (ypos N r k + 1)) := by
  rw [show ypos N r (k+1) =
      if dpf N r (N - (k + 2)) (ypos N r k) ≥
          dpf N r (N - (k + 2)) (ypos N r k + 1)
      then ypos N r k else ypos N r k + 1 from rfl]
  split_ifs with h
  · exact (max_eq_left h).symm
  · exact (max_eq_right (le_of_lt (Nat.lt_of_not_le h))).symm

/-- At every step the greedy path moves to the same position or one to the right. -/
lemma ypos_succ_choice (N : ℕ) (r : ℕ → ℕ) (k : ℕ) :
    ypos N r k = ypos N r (k + 1) ∨ ypos N r k + 1 = ypos N r (k + 1) := by
  rw [show ypos N r (k+1) =
      if dpf N r (N - (k + 2)) (ypos N r k) ≥
          dpf N r (N - (k + 2)) (ypos N r k + 1)
      then ypos N r k else ypos N r k + 1 from rfl]
  split_ifs
  · left; rfl
  · right; rfl

/-- Number of rows `k` with `i ≤ k ≤ N` at which the greedy path meets the red dot,
expressed through `r`. -/
def hitsFrom (N : ℕ) (r : ℕ → ℕ) (i : ℕ) : ℕ :=
  ((Finset.Icc i N).filter (fun k => r k = ypos N r (k - 1))).card

/-- Splitting off the row `i` from `hitsFrom`. -/
lemma hitsFrom_succ {N : ℕ} {r : ℕ → ℕ} {i : ℕ} (hi : i ≤ N) :
    hitsFrom N r i = (if r i = ypos N r (i - 1) then 1 else 0) + hitsFrom N r (i + 1) := by
  unfold hitsFrom
  have hsplit : Finset.Icc i N = insert i (Finset.Icc (i + 1) N) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.filter_insert]
  by_cases hp : r i = ypos N r (i - 1)
  · have hif : (if r i = ypos N r (i - 1) then (1:ℕ) else 0) = 1 := if_pos hp
    rw [if_pos hp, Finset.card_insert_of_notMem (by simp [Finset.mem_Icc]), hif]
    omega
  · have hif : (if r i = ypos N r (i - 1) then (1:ℕ) else 0) = 0 := if_neg hp
    rw [if_neg hp, hif]
    omega

/-- The bottom row of `hitsFrom`. -/
lemma hitsFrom_self (N : ℕ) (r : ℕ → ℕ) :
    hitsFrom N r N = (if r N = ypos N r (N - 1) then 1 else 0) := by
  unfold hitsFrom
  rw [Finset.Icc_self, Finset.filter_singleton]
  by_cases hp : r N = ypos N r (N - 1)
  · rw [if_pos hp, if_pos hp]; simp
  · rw [if_neg hp, if_neg hp]; simp

/-- Downward induction: the DP value at the greedy position of row `i` is exactly the
number of red dots met by the greedy path in rows `i, ..., N`. -/
lemma dpf_ypos_eq_hits (N : ℕ) (r : ℕ → ℕ) (hN : 1 ≤ N) :
    ∀ k i, N - i = k → 1 ≤ i → i ≤ N →
      dpf N r k (ypos N r (i - 1)) = hitsFrom N r i := by
  intro k
  induction k with
  | zero =>
    intro i hk hi1 hiN
    have hi : i = N := by omega
    rw [hi]
    rw [hitsFrom_self]
    rw [show dpf N r 0 (ypos N r (N - 1)) =
        (if ypos N r (N - 1) = r N then 1 else 0) from rfl]
    by_cases hp : r N = ypos N r (N - 1)
    · rw [if_pos hp, if_pos hp.symm]
    · rw [if_neg hp, if_neg (fun h => hp h.symm)]
  | succ k ih =>
    intro i hk hi1 hiN
    have hi_lt : i < N := by omega
    have hk' : N - (i + 1) = k := by omega
    have hNi : N - (k + 1) = i := by omega
    rw [show dpf N r (k + 1) (ypos N r (i - 1)) =
        (if ypos N r (i - 1) = r (N - (k + 1)) then 1 else 0) +
          max (dpf N r k (ypos N r (i - 1)))
            (dpf N r k (ypos N r (i - 1) + 1)) from rfl]
    rw [hNi]
    have hy := ypos_max N r (i - 1)
    have e1 : (i - 1) + 2 = i + 1 := by omega
    have e2 : (i - 1) + 1 = i := by omega
    rw [e1, e2] at hy
    rw [hk'] at hy
    rw [← hy]
    have hIH := ih (i + 1) hk' (by omega) (by omega)
    have e3 : (i + 1) - 1 = i := by omega
    rw [e3] at hIH
    rw [hIH, hitsFrom_succ hiN]
    by_cases hp : r i = ypos N r (i - 1)
    · rw [if_pos hp, if_pos hp.symm]
    · rw [if_neg hp, if_neg (fun h => hp h.symm)]

/-- The top-row value of the DP: `f(1,0)` is the number of red dots on the greedy path. -/
lemma dpf_ypos_zero_eq_hits (N : ℕ) (r : ℕ → ℕ) (hN : 1 ≤ N) :
    dpf N r (N - 1) 0 = hitsFrom N r 1 := by
  have h := dpf_ypos_eq_hits N r hN (N - 1) 1 (by rfl) (by omega) hN
  simpa [ypos] using h

/-- The red position function of a Japanese triangle. -/
def redPos (N : ℕ) (j : JapaneseTriangle N) (i : ℕ) : ℕ :=
  if h : i ∈ Finset.Icc 1 N then (j.red ⟨i, h⟩).val else 0

lemma redPos_eq {N : ℕ} {j : JapaneseTriangle N} {i : ℕ} (h : i ∈ Finset.Icc 1 N) :
    redPos N j i = (j.red ⟨i, h⟩).val := dif_pos h

/-- The step function of the greedy ninja path. -/
def pathSteps (N : ℕ) (j : JapaneseTriangle N) (i : ↥(Finset.Icc 1 N)) : Fin i.val :=
  ⟨ypos N (redPos N j) (i.val - 1), by
    have h1 : 1 ≤ i.val := (Finset.mem_Icc.mp i.2).1
    have h2 := ypos_lt N (redPos N j) (i.val - 1)
    omega⟩

lemma pathSteps_val (N : ℕ) (j : JapaneseTriangle N) (i : ↥(Finset.Icc 1 N)) :
    (pathSteps N j i).val = ypos N (redPos N j) (i.val - 1) := rfl

/-- The greedy ninja path: in row `i` it sits at the position found by `ypos`. -/
def greedyPath (N : ℕ) (j : JapaneseTriangle N) : NinjaPath N where
  steps := pathSteps N j
  steps_valid := by
    intro i h
    change (pathSteps N j i).val = (pathSteps N j (next_row i h)).val ∨
      (pathSteps N j i).val + 1 = (pathSteps N j (next_row i h)).val
    rw [pathSteps_val, pathSteps_val]
    have hi1 : 1 ≤ i.val := (Finset.mem_Icc.mp i.2).1
    have hn : (next_row i h).val = i.val + 1 := rfl
    rw [hn]
    have he : i.val + 1 - 1 = (i.val - 1) + 1 := by omega
    rw [he]
    exact ypos_succ_choice N (redPos N j) (i.val - 1)

/-- The function `F` attached to a Japanese triangle. -/
def Fof (N : ℕ) (j : JapaneseTriangle N) (i jj : ℕ) : ℕ :=
  Fval N (redPos N j) i jj

/-- Cardinality of a subtype of a finset, as the card of a filtered finset. -/
lemma card_subtype_val_filter {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    Fintype.card {x : ↥s // P x.val} = (s.filter P).card := by
  rw [Fintype.card_subtype, Finset.univ_eq_attach, Finset.filter_attach]
  rw [Finset.card_map, Finset.card_attach]

/-- Counting lemma: `hitsFrom` counts the same set as the `Fintype.card` of the red
rows, transported along the equality of `r` with the triangle's red positions. -/
lemma hitsFrom_eq_fintype_card (N : ℕ) (j : JapaneseTriangle N) (hN : 1 ≤ N) :
    hitsFrom N (redPos N j) 1 =
      Fintype.card {i : ↥(Finset.Icc 1 N) // j.red i = (greedyPath N j).steps i} := by
  have key : ∀ x : ↥(Finset.Icc 1 N),
      (j.red x = (greedyPath N j).steps x) ↔
        redPos N j x.val = ypos N (redPos N j) (x.val - 1) := by
    intro x
    have hred : (j.red x).val = redPos N j x.val := by
      rw [redPos_eq x.2]
    have hstep : ((greedyPath N j).steps x).val =
        ypos N (redPos N j) (x.val - 1) := rfl
    constructor
    · intro h
      have hv : (j.red x).val = ((greedyPath N j).steps x).val := congrArg Fin.val h
      rw [hred, hstep] at hv
      exact hv
    · intro h
      apply Fin.ext
      rw [hred, hstep]
      exact h
  have e :
      {x : ↥(Finset.Icc 1 N) // redPos N j x.val = ypos N (redPos N j) (x.val - 1)} ≃
        {x : ↥(Finset.Icc 1 N) // j.red x = (greedyPath N j).steps x} :=
    { toFun := fun x => ⟨x.val, (key x.val).mpr x.2⟩
      invFun := fun x => ⟨x.val, (key x.val).mp x.2⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl }
  unfold hitsFrom
  rw [← Fintype.card_congr e]
  exact (card_subtype_val_filter (Finset.Icc 1 N)
    (fun k => redPos N j k = ypos N (redPos N j) (k - 1))).symm

end Submission.Obl.dp_path

theorem Submission.dp_path : ∀ (n : ℕ) (j : Imo2023P5.JapaneseTriangle n), ∃ (r : ℕ → ℕ) (F : ℕ → ℕ → ℕ) (p : Imo2023P5.NinjaPath n), (∀ (i : ℕ), 1 ≤ i → i ≤ n → r i < i) ∧ (∀ (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ n), r i = (j.red ⟨i, Finset.mem_Icc.mpr ⟨h1, h2⟩⟩).val) ∧ (∀ (jj : ℕ), jj < n → F n jj = if jj = r n then 2 else 1) ∧ (∀ (i : ℕ), 1 ≤ i → i < n → ∀ (jj : ℕ), jj < i → F i jj = (if jj = r i then 2 else 1) * Nat.max (F (i + 1) jj) (F (i + 1) (jj + 1))) ∧ F 1 0 = 2 ^ (Fintype.card {i // j.red i = p.steps i}) := by
  intro n j
  rcases n with _ | m
  · -- degenerate case: no rows
    have p0 : Imo2023P5.NinjaPath 0 :=
      { steps := fun i => ⟨0, by
          have h := i.2
          simp only [Finset.mem_Icc] at h
          omega⟩
        steps_valid := fun i h => by
          have hh := i.2
          simp only [Finset.mem_Icc] at hh
          omega }
    refine ⟨fun _ => 0, fun _ _ => 1, p0, ?_, ?_, ?_, ?_, ?_⟩
    · intro i h1 h2
      omega
    · intro i h1 h2
      exact absurd h2 (by omega : ¬ i ≤ 0)
    · intro jj hj
      omega
    · intro i h1 h2
      omega
    · have hempty : IsEmpty ↥(Finset.Icc 1 0) :=
        ⟨fun i => by
          have h := i.2
          simp only [Finset.mem_Icc] at h
          omega⟩
      have hempty2 : IsEmpty {i : ↥(Finset.Icc 1 0) // j.red i = p0.steps i} :=
        ⟨fun x => hempty.false x.1⟩
      rw [Fintype.card_eq_zero_iff.mpr hempty2]
      norm_num
  · -- main case: at least one row
    refine ⟨Submission.Obl.dp_path.redPos (m + 1) j,
      Submission.Obl.dp_path.Fof (m + 1) j,
      Submission.Obl.dp_path.greedyPath (m + 1) j, ?_, ?_, ?_, ?_, ?_⟩
    · intro i h1 h2
      rw [Submission.Obl.dp_path.redPos_eq (Finset.mem_Icc.mpr ⟨h1, h2⟩)]
      exact (j.red ⟨i, Finset.mem_Icc.mpr ⟨h1, h2⟩⟩).isLt
    · intro i h1 h2
      exact Submission.Obl.dp_path.redPos_eq (Finset.mem_Icc.mpr ⟨h1, h2⟩)
    · intro jj hj
      exact Submission.Obl.dp_path.Fval_bot (N := m + 1)
        (r := Submission.Obl.dp_path.redPos (m + 1) j) (j := jj) hj
    · intro i h1 hi jj hj
      exact Submission.Obl.dp_path.Fval_row (N := m + 1)
        (r := Submission.Obl.dp_path.redPos (m + 1) j) (i := i) hi jj
    · show 2 ^ Submission.Obl.dp_path.dpf (m + 1)
          (Submission.Obl.dp_path.redPos (m + 1) j) ((m + 1) - 1) 0 = 2 ^ _
      rw [Submission.Obl.dp_path.dpf_ypos_zero_eq_hits (m + 1)
        (Submission.Obl.dp_path.redPos (m + 1) j) (by omega)]
      rw [Submission.Obl.dp_path.hitsFrom_eq_fintype_card (m + 1) j (by omega)]
