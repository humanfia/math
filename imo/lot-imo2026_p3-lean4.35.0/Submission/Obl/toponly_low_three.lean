import Mathlib
import ChallengeDeps
import Submission.Obl.push_step_two
import Submission.Obl.extremal_staircase
import Submission.Obl.push_extremal
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-!
# `Submission.toponly_low_three`

Reduction (see `.lot/notes/x0116.md`): with `m = n+1`, `c = 1/(2^(n+1)-1)`, every
lower bin is the singleton `[2^j c]` and the top bin is `[p,q,r]` with
`p+q+r = 2^n c`, one of them `< c`.  Writing `x ≥ y ≥ z` for the sorted top
pieces, the conclusion is `F(n-1) c ≤ alt M` where `F k = (2^k - (-1)^k)/3`
and `M = flatten G`.  The core estimate `alt (dyad c n ++ [x,y,z]) ≥ F(n-1) c`
is proved by two cases.
-/

namespace Submission.Obl.toponly_low_three

noncomputable section

open LiuBangXiangYu
open Submission.Obl.push_step_two

/-- `dyad c n` is the descending staircase `[2^(n-1) c, ..., 2c, c]`. -/
local notation "dyad" => Submission.Obl.extremal_staircase.geomList

/-- Characterisation of lists of length one. -/
lemma list_len_one {α : Type*} {l : List α} : l.length = 1 ↔ ∃ a, l = [a] := by
  cases l with
  | nil => simp
  | cons a t => cases t with
    | nil => simp
    | cons b t => simp

/-! ## Elementary list lemmas -/

/-- `(L ++ [a,b]).Perm (a :: b :: L)`. -/
lemma perm_append_two (L : List ℝ) (a b : ℝ) : (L ++ [a, b]).Perm (a :: b :: L) := by
  have h := List.perm_append_comm (l₁ := L) (l₂ := [a, b])
  simpa using h

/-- `(L ++ [a,b,d]).Perm (a :: b :: (L ++ [d]))`. -/
lemma perm_append_three (L : List ℝ) (a b d : ℝ) :
    (L ++ [a, b, d]).Perm (a :: b :: (L ++ [d])) := by
  have h1 : L ++ [a, b, d] = (L ++ [a, b]) ++ [d] := by simp
  rw [h1]
  have h2 : ((L ++ [a, b]) ++ [d]).Perm ((a :: b :: L) ++ [d]) :=
    List.Perm.append_right [d] (perm_append_two L a b)
  simpa using h2

/-- `alt (a :: L) = a - alt L` when `a` dominates `L`. -/
lemma alt_cons_le {a : ℝ} {L : List ℝ} (h : ∀ b ∈ L, b ≤ a) :
    alt (a :: L) = a - alt L := by
  have hp : (a :: L).Perm (L ++ [a]) := List.perm_append_comm (l₁ := [a]) (l₂ := L)
  rw [alt_perm hp]
  exact alt_append_singleton_of_forall_le h

/-- `alt` of a list with a new global minimum appended. -/
lemma sortD_append_min {L : List ℝ} {z : ℝ} (h : ∀ a ∈ L, z ≤ a) :
    sortD (L ++ [z]) = sortD L ++ [z] := by
  have hS : (sortD L).SortedGE := sortD_sorted L
  have hL : ∀ a ∈ sortD L, z ≤ a := fun a ha => h a ((sortD_perm L).mem_iff.mp ha)
  have hs : (sortD L ++ [z]).SortedGE := by
    rw [List.sortedGE_iff_pairwise] at hS ⊢
    exact List.pairwise_append.mpr ⟨hS, by simp, fun a ha b hb => by
      rw [List.mem_singleton] at hb
      subst hb
      exact hL a ha⟩
  have hp : List.Perm (sortD L ++ [z]) (sortD (L ++ [z])) :=
    (List.Perm.append_right [z] (sortD_perm L)).trans (sortD_perm (L ++ [z])).symm
  exact (List.Perm.eq_of_sortedGE hs (sortD_sorted (L ++ [z])) hp).symm

lemma alt_append_min {L : List ℝ} {z : ℝ} (h : ∀ a ∈ L, z ≤ a) :
    alt (L ++ [z]) = alt L + (-1 : ℝ) ^ L.length * z := by
  show altSum (sortD (L ++ [z])) = altSum (sortD L) + (-1 : ℝ) ^ L.length * z
  rw [sortD_append_min h, altSum_append]
  have hlen : (sortD L).length = L.length := (sortD_perm L).length_eq
  rw [hlen]
  simp

/-- Splitting a top piece: replacing `x, z` by `x + z` changes `alt`. -/
lemma alt_append_split {L : List ℝ} {x z : ℝ} (hx : ∀ b ∈ L, b ≤ x)
    (hz : ∀ b ∈ L, z ≤ b) (hzx : z ≤ x) (hz0 : 0 ≤ z) :
    alt (L ++ [x, z]) = alt (L ++ [x + z]) - (1 + (-1 : ℝ) ^ L.length) * z := by
  have h1 : alt (L ++ [x, z]) = x - (alt L + (-1 : ℝ) ^ L.length * z) := by
    have hp : (L ++ [x, z]).Perm (x :: (L ++ [z])) := by
      simpa using List.Perm.append_right (l₂ := [z])
        (List.perm_append_comm (l₁ := L) (l₂ := [x]))
    rw [alt_perm hp, alt_cons_le (fun b hb => by
      rw [List.mem_append] at hb
      rcases hb with hb | hb
      · exact hx b hb
      · rw [List.mem_singleton] at hb
        subst hb
        exact hzx), alt_append_min hz]
  have h2 : alt (L ++ [x + z]) = (x + z) - alt L := by
    have hp : (L ++ [x + z]).Perm ((x + z) :: L) := List.perm_append_comm (l₁ := L) (l₂ := [x + z])
    rw [alt_perm hp, alt_cons_le (fun b hb => by linarith [hx b hb])]
  rw [h1, h2]
  ring

/-- `flatten` of a family of singletons. -/
lemma flatten_ofFn_singleton {n : ℕ} (f : Fin n → ℝ) :
    (List.ofFn (fun i => [f i])).flatten = List.ofFn f := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ_last (f := fun i : Fin (k + 1) => [f i])]
    rw [List.flatten_append, List.flatten_singleton, ih]
    rw [List.ofFn_succ_last (f := f)]

/-! ## The descending geometric list -/

lemma dyad_sorted (c : ℝ) (hc : 0 ≤ c) : ∀ n : ℕ, (dyad c n).SortedGE
  | 0 => by simp [Submission.Obl.extremal_staircase.geomList, List.sortedGE_iff_pairwise]
  | n + 1 => by
    rw [Submission.Obl.extremal_staircase.geomList_succ]
    exact sortedGE_cons (dyad_sorted c hc n) (Submission.Obl.extremal_staircase.geomList_le_head c hc n)

lemma altSum_dyad (c : ℝ) : ∀ n : ℕ, 1 ≤ n →
    altSum (dyad c n) = ((2 : ℝ) ^ n + (-1 : ℝ) ^ (n - 1)) / 3 * c := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · subst hk0
      have h1 : dyad c 1 = (2 : ℝ) ^ 0 * c :: dyad c 0 :=
        Submission.Obl.extremal_staircase.geomList_succ c 0
      have h0 : dyad c 0 = [] := by simp [Submission.Obl.extremal_staircase.geomList]
      rw [h1, h0]
      norm_num
    · rw [show dyad c (k + 1) = (2 : ℝ) ^ k * c :: dyad c k from
        Submission.Obl.extremal_staircase.geomList_succ c k]
      rw [altSum_cons, ih hkpos]
      have hk1 : k + 1 - 1 = k := by omega
      have h2 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
      have h3 : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [Nat.add_sub_cancel, pow_succ]
        ring
      rw [hk1, h2, h3]
      ring

/-- `alt` of a staircase that is already decreasing. -/
lemma alt_dyad (c : ℝ) (hc : 0 ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    alt (dyad c n) = ((2 : ℝ) ^ n + (-1 : ℝ) ^ (n - 1)) / 3 * c := by
  have hs : (dyad c n).SortedGE := dyad_sorted c hc n
  have h2 : sortD (dyad c n) = dyad c n :=
    List.Perm.eq_of_sortedGE (sortD_sorted _) hs (sortD_perm _)
  show altSum (sortD (dyad c n)) = ((2 : ℝ) ^ n + (-1 : ℝ) ^ (n - 1)) / 3 * c
  rw [h2]
  exact altSum_dyad c n hn

/-- `dyad c n = 2^(n-1) c :: dyad c (n-1)` for `n ≥ 1`. -/
lemma dyad_head (c : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    dyad c n = (2 : ℝ) ^ (n - 1) * c :: dyad c (n - 1) := by
  have h := Submission.Obl.extremal_staircase.geomList_succ c (n - 1)
  rwa [Nat.sub_add_cancel hn] at h

/-- Every entry of `dyad c n` is at least `c` (for `c ≥ 0`). -/
lemma dyad_ge_c (c : ℝ) (hc : 0 ≤ c) :
    ∀ n : ℕ, ∀ b ∈ dyad c n, c ≤ b
  | 0, b, hb => by simp [Submission.Obl.extremal_staircase.geomList] at hb
  | n + 1, b, hb => by
    rw [Submission.Obl.extremal_staircase.geomList_succ, List.mem_cons] at hb
    rcases hb with rfl | hb
    · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      nlinarith
    · exact dyad_ge_c c hc n b hb

/-- Sharp bound: every entry of `dyad c n` is at most `2^(n-1) c`. -/
lemma dyad_le (c : ℝ) (hc : 0 ≤ c) : ∀ n : ℕ, ∀ b ∈ dyad c n, b ≤ (2 : ℝ) ^ (n - 1) * c
  | 0, b, hb => by simp [Submission.Obl.extremal_staircase.geomList] at hb
  | n + 1, b, hb => by
    rw [show dyad c (n + 1) = (2 : ℝ) ^ n * c :: dyad c n from
      Submission.Obl.extremal_staircase.geomList_succ c n, List.mem_cons] at hb
    rcases hb with rfl | hb
    · have h : n + 1 - 1 = n := by omega
      rw [h]
    · have h1 := dyad_le c hc n b hb
      have h2 : (2 : ℝ) ^ (n - 1) ≤ (2 : ℝ) ^ n :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h4 : n + 1 - 1 = n := by omega
      rw [h4]
      have h5 : (0 : ℝ) ≤ (2 : ℝ) ^ (n - 1) * c := by positivity
      nlinarith

/-! ## The core estimate -/

/-- Core: three positive pieces `x ≥ y ≥ z`, `x+y+z = 2^n c`, `z < c`, added to the
staircase `dyad c n`, keep the alternating sum at least `F(n-1) c`. -/
lemma core {n : ℕ} (hn : 2 ≤ n) {c x y z : ℝ} (hc : 0 < c) (hz0 : 0 < z) (hzc : z < c)
    (hxy : y ≤ x) (hzy : z ≤ y) (hsum : x + y + z = (2 : ℝ) ^ n * c) :
    ((2 : ℝ) ^ (n - 1) - (-1 : ℝ) ^ (n - 1)) / 3 * c ≤
      alt (dyad c n ++ [x, y, z]) := by
  have hc0 : 0 ≤ c := le_of_lt hc
  have hDmem : ∀ b ∈ dyad c n, b ≤ (2 : ℝ) ^ (n - 1) * c := dyad_le c hc0 n
  have hDge : ∀ b ∈ dyad c n, c ≤ b := dyad_ge_c c hc0 n
  have hDnonneg : ∀ b ∈ dyad c n, 0 ≤ b := fun b hb => le_trans hc0 (hDge b hb)
  by_cases hA : (2 : ℝ) ^ (n - 1) * c ≤ x
  · -- Case A: `x` is the global maximum; merge `z` into `x`.
    have hDalt : alt (dyad c n) = ((2 : ℝ) ^ n + (-1 : ℝ) ^ (n - 1)) / 3 * c :=
      alt_dyad c hc0 (by omega)
    -- the merge identity
    have hsplit : alt (dyad c n ++ [x, y, z])
        = alt (dyad c n ++ [y, x + z]) - (1 + (-1 : ℝ) ^ (n + 1)) * z := by
      have hp : (dyad c n ++ [x, y, z]).Perm ((dyad c n ++ [y]) ++ [x, z]) := by
        have h1 : (dyad c n ++ [y, x, z]).Perm (dyad c n ++ [x, y, z]) :=
          List.Perm.append_left (dyad c n) (List.Perm.swap x y [z])
        have h2 : (dyad c n ++ [y, x, z]).Perm ((dyad c n ++ [y]) ++ [x, z]) := by
          rw [List.append_assoc]
          exact List.Perm.refl _
        exact h1.symm.trans h2
      rw [alt_perm hp]
      have hx' : ∀ b ∈ dyad c n ++ [y], b ≤ x := by
        intro b hb
        rw [List.mem_append] at hb
        rcases hb with hb | hb
        · exact le_trans (hDmem b hb) hA
        · rw [List.mem_singleton] at hb
          subst hb
          exact hxy
      have hz' : ∀ b ∈ dyad c n ++ [y], z ≤ b := by
        intro b hb
        rw [List.mem_append] at hb
        rcases hb with hb | hb
        · exact le_trans (le_of_lt hzc) (hDge b hb)
        · rw [List.mem_singleton] at hb
          subst hb
          exact hzy
      rw [alt_append_split hx' hz' (le_trans hzy hxy) (le_of_lt hz0)]
      have hlen : (dyad c n).length = n := by
        simp [Submission.Obl.extremal_staircase.geomList]
      simp [hlen]
    -- the two-piece estimate
    have htwo : alt (dyad c n) ≤ alt (dyad c n ++ [y, x + z]) := by
      have h := alt_le_alt_append_two (L := dyad c n) (A := (2 : ℝ) ^ n * c) (t := y)
        hDnonneg (fun b hb => by
          have h1 := hDmem b hb
          have h2 : (2 : ℝ) ^ (n - 1) * c ≤ (2 : ℝ) ^ n * c / 2 := by
            have h3 : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
              conv_lhs => rw [show n = (n - 1) + 1 by omega]
              rw [pow_succ]; ring
            rw [h3]; linarith
          linarith) (by linarith : (0 : ℝ) < y) (by linarith)
      rwa [show (2 : ℝ) ^ n * c - y = x + z by linarith] at h
    -- arithmetic
    have hkey : ((2 : ℝ) ^ (n - 1) - (-1 : ℝ) ^ (n - 1)) / 3 * c
        ≤ alt (dyad c n) - (1 + (-1 : ℝ) ^ (n + 1)) * z := by
      have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega]
        rw [pow_succ]; ring
      have hsame : (-1 : ℝ) ^ (n - 1) = (-1 : ℝ) ^ (n + 1) := by
        have h : n + 1 = (n - 1) + 2 := by omega
        rw [h, pow_add]
        ring
      rcases Nat.even_or_odd n with hev | hod
      · have h1 : (-1 : ℝ) ^ (n + 1) = -1 := Odd.neg_one_pow (hev.add_one)
        have h3 : (2 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
          calc (2 : ℝ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (n - 1) := by apply pow_le_pow_right₀ (by norm_num) (by omega)
        rw [hsame, h1, hDalt]
        nlinarith
      · have h1 : (-1 : ℝ) ^ (n + 1) = 1 := Even.neg_one_pow (hod.add_one)
        have h3 : (4 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
          have h4 : 3 ≤ n := by rcases hod with ⟨k, hk⟩; omega
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (n - 1) := by apply pow_le_pow_right₀ (by norm_num) (by omega)
        rw [hsame, h1, hDalt]
        nlinarith
    linarith
  · -- Case B: `x < 2^(n-1) c`, so the sorted list is
    -- `2^(n-1)c, x, y, dyad c (n-1), z`.
    push_neg at hA
    have htail_le : ∀ b ∈ dyad c (n - 1), b ≤ (2 : ℝ) ^ (n - 2) * c := dyad_le c hc0 (n - 1)
    have hy : (2 : ℝ) ^ (n - 2) * c < y := by
      have h1 : (2 : ℝ) ^ n * c = (2 : ℝ) ^ (n - 1) * c + (2 : ℝ) ^ (n - 1) * c := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega]
        rw [pow_succ]; ring
      have h2 : (0 : ℝ) < (2 : ℝ) ^ (n - 1) * c := by positivity
      have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (n - 2) := one_le_pow₀ (by norm_num)
      have hB : (2 : ℝ) ^ (n - 1) = 2 * (2 : ℝ) ^ (n - 2) := by
        conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega]
        rw [pow_succ]; ring
      have hAc : (2 : ℝ) ^ (n - 2) * c ≤ ((2 : ℝ) ^ (n - 1) - 1) * c := by
        nlinarith
      nlinarith
    have hperm : List.Perm (dyad c n ++ [x, y, z])
        (((2 : ℝ) ^ (n - 1) * c) :: x :: y :: (dyad c (n - 1) ++ [z])) := by
      have hd : dyad c n = (2 : ℝ) ^ (n - 1) * c :: dyad c (n - 1) := dyad_head c (by omega)
      rw [hd]
      exact List.Perm.cons _ (perm_append_three (dyad c (n - 1)) x y z)
    have halt : alt (dyad c n ++ [x, y, z])
        = (2 : ℝ) ^ (n - 1) * c - x + y
          - (alt (dyad c (n - 1)) + (-1 : ℝ) ^ (n - 1) * z) := by
      rw [alt_perm hperm]
      have hpow2 : (2 : ℝ) ^ (n - 2) ≤ (2 : ℝ) ^ (n - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n - 2) := one_le_pow₀ (by norm_num)
      have hmem1 : ∀ b ∈ x :: y :: (dyad c (n - 1) ++ [z]), b ≤ (2 : ℝ) ^ (n - 1) * c := by
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact le_of_lt hA
        rcases List.mem_cons.mp hb with rfl | hb
        · linarith
        rcases List.mem_append.mp hb with hb | hb
        · have h2 := htail_le b hb
          nlinarith
        · rw [List.mem_singleton] at hb
          subst hb
          nlinarith
      rw [alt_cons_le hmem1]
      have hmem2 : ∀ b ∈ y :: (dyad c (n - 1) ++ [z]), b ≤ x := by
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hxy
        rcases List.mem_append.mp hb with hb | hb
        · have h2 := htail_le b hb
          linarith
        · rw [List.mem_singleton] at hb
          subst hb
          nlinarith
      rw [alt_cons_le hmem2]
      have hmem3 : ∀ b ∈ dyad c (n - 1) ++ [z], b ≤ y := by
        intro b hb
        simp only [List.mem_append, List.mem_singleton] at hb
        rcases hb with hb | rfl
        · have h2 := htail_le b hb
          linarith
        · nlinarith
      rw [alt_cons_le hmem3]
      rw [alt_append_min (fun b hb => le_of_lt (lt_of_lt_of_le hzc (dyad_ge_c c hc0 (n - 1) b hb)))]
      have hlenD : (dyad c (n - 1)).length = n - 1 := by
        simp [Submission.Obl.extremal_staircase.geomList]
      rw [hlenD]
      ring
    rw [halt, alt_dyad c hc0 (show 1 ≤ n - 1 by omega)]
    rw [show n - 1 - 1 = n - 2 by omega]
    have hsign : (-1 : ℝ) ^ (n - 2) = -(-1 : ℝ) ^ (n - 1) := by
      have h : n - 1 = (n - 2) + 1 := by omega
      rw [h, pow_succ]
      ring
    have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega]
      rw [pow_succ]; ring
    have hsame : (-1 : ℝ) ^ (n - 1) = (-1 : ℝ) ^ (n + 1) := by
      have h : n + 1 = (n - 1) + 2 := by omega
      rw [h, pow_add]
      ring
    rcases Nat.even_or_odd n with hev | hod
    · have h1 : (-1 : ℝ) ^ (n + 1) = -1 := Odd.neg_one_pow (hev.add_one)
      have h3 : (2 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (n - 1) := by apply pow_le_pow_right₀ (by norm_num) (by omega)
      rw [hsame, h1] at hsign ⊢
      nlinarith
    · have h1 : (-1 : ℝ) ^ (n + 1) = 1 := Even.neg_one_pow (hod.add_one)
      have h3 : (4 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
        have h4 : 3 ≤ n := by rcases hod with ⟨k, hk⟩; omega
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (n - 1) := by apply pow_le_pow_right₀ (by norm_num) (by omega)
      rw [hsame, h1] at hsign ⊢
      nlinarith

end

end Submission.Obl.toponly_low_three

open LiuBangXiangYu Submission.Obl.push_step_two

open Submission.Obl.toponly_low_three in
theorem Submission.toponly_low_three : ∀ (m : ℕ), 0 < m → ∀ (G : Fin m → List ℝ), (∀ (j : Fin m), (G j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m - 1)) → (∀ (j : Fin m) (x : ℝ), x ∈ G j → 0 < x) → (List.ofFn G).flatten.length ≤ 2 * m - 1 → (∀ (j : Fin m), (j : ℕ) = m - 1 → 3 ≤ (G j).length) → (∀ (j : Fin m), (j : ℕ) < m - 1 → (G j).length = 1) → (∃ (j : Fin m) (x : ℝ), x ∈ G j ∧ x < 1 / ((2 : ℝ) ^ m - 1)) → (∀ (j : Fin m), (j : ℕ) = m - 1 → (G j).length = 3) → (∀ (m' : ℕ), 0 < m' → m' < m → ∀ (G' : Fin m' → List ℝ), (∀ (j : Fin m'), (G' j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m' - 1)) → (∀ (j : Fin m') (x : ℝ), x ∈ G' j → 0 < x) → (List.ofFn G').flatten.length ≤ 2 * m' - 1 → (1 + ((2 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length) + (-1 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length - 1)) / (3 * ((2 : ℝ) ^ m' - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G').flatten) → (1 + ((2 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length) + (-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length - 1)) / (3 * ((2 : ℝ) ^ m - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
  intro m hm G hsum hpos hlen htop hlow hsmall hthree IH
  cases m with
  | zero => omega
  | succ n =>
    set c : ℝ := 1 / ((2 : ℝ) ^ (n + 1) - 1) with hcdef
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) - 1 := by
      have h1 : (1 : ℝ) < (2 : ℝ) ^ (n + 1) := by
        calc (1 : ℝ) = 2 ^ 0 := by norm_num
          _ < 2 ^ (n + 1) := by apply pow_lt_pow_right₀ (by norm_num) (by omega)
      linarith
    have hcpos : (0 : ℝ) < c := by rw [hcdef]; exact one_div_pos.mpr h2pos
    -- the lower bins are singletons `[2^j c]`
    have hlowval : ∀ j : Fin n, G (Fin.castSucc j) = [(2 : ℝ) ^ (j : ℕ) * c] := by
      intro j
      have hj : ((Fin.castSucc j : Fin (n + 1)) : ℕ) < (n + 1) - 1 := by simp
      have hlen1 : (G (Fin.castSucc j)).length = 1 := hlow _ hj
      obtain ⟨a, ha⟩ := list_len_one.mp hlen1
      have hval : a = (2 : ℝ) ^ (j : ℕ) * c := by
        have h1 : (G (Fin.castSucc j)).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ (n + 1) - 1) := by
          simpa using hsum (Fin.castSucc j)
        rw [ha] at h1
        simp only [List.sum_singleton] at h1
        rw [h1, hcdef]
        field_simp
      rw [ha, hval]
    -- the top bin is `[p,q,r]`
    have htoplen : (G (Fin.last n)).length = 3 := hthree (Fin.last n) (by simp)
    obtain ⟨p, q, r, hT⟩ := List.length_eq_three.mp htoplen
    have hTsum : p + q + r = (2 : ℝ) ^ n * c := by
      have h1 : (G (Fin.last n)).sum = (2 : ℝ) ^ n / ((2 : ℝ) ^ (n + 1) - 1) := by
        simpa using hsum (Fin.last n)
      rw [hT] at h1
      simp only [List.sum_cons, List.sum_singleton, List.sum_nil] at h1
      have h1' : p + q + r = (2 : ℝ) ^ n / ((2 : ℝ) ^ (n + 1) - 1) := by
        linarith
      rw [h1', hcdef]
      field_simp
    -- the flattened list
    set Lf : List (List ℝ) := List.ofFn (fun i : Fin n => G (Fin.castSucc i)) with hLf
    have hdec : List.ofFn G = Lf ++ [G (Fin.last n)] := by
      rw [hLf]
      exact List.ofFn_succ_last
    have hLflat : Lf.flatten = List.ofFn (fun i : Fin n => (2 : ℝ) ^ (i : ℕ) * c) := by
      rw [hLf]
      have hfun : (fun i : Fin n => G (Fin.castSucc i))
          = (fun i : Fin n => [(2 : ℝ) ^ (i : ℕ) * c]) := by
        funext i
        exact hlowval i
      rw [hfun]
      exact flatten_ofFn_singleton _
    have hM : (List.ofFn G).flatten
        = List.ofFn (fun i : Fin n => (2 : ℝ) ^ (i : ℕ) * c) ++ [p, q, r] := by
      rw [hdec, hT, List.flatten_append, List.flatten_singleton, hLflat]
    have hofn_range : List.ofFn (fun i : Fin n => (2 : ℝ) ^ (i : ℕ) * c)
        = (List.range n).map (fun k => (2 : ℝ) ^ k * c) :=
      Submission.Obl.push_extremal.ofFn_val_eq_map_range n (fun k => (2 : ℝ) ^ k * c)
    have hgeom : (List.range n).map (fun k => (2 : ℝ) ^ k * c)
        = (Submission.Obl.extremal_staircase.geomList c n).reverse := by
      unfold Submission.Obl.extremal_staircase.geomList
      rw [List.map_reverse, List.reverse_reverse]
    have hMperm : List.Perm ((List.ofFn G).flatten)
        (Submission.Obl.extremal_staircase.geomList c n ++ [p, q, r]) := by
      rw [hM, hofn_range, hgeom]
      exact List.Perm.append_right [p, q, r] (List.reverse_perm _)
    -- sort the three top pieces
    set T : List ℝ := sortD [p, q, r] with hTdef
    have hTlen : T.length = 3 := by
      rw [hTdef]
      have h := (sortD_perm [p, q, r]).length_eq
      simpa using h
    obtain ⟨x, y, z, hT3⟩ := List.length_eq_three.mp hTlen
    have hTperm : List.Perm T [p, q, r] := sortD_perm _
    have hTsorted : T.SortedGE := sortD_sorted _
    rw [hT3] at hTsorted hTperm
    have hTs : List.Pairwise (· ≥ ·) [x, y, z] := by
      rwa [List.sortedGE_iff_pairwise] at hTsorted
    have hxy : y ≤ x := by
      have h1 := (List.pairwise_cons.mp hTs).1
      exact h1 y (by simp)
    have hyz : z ≤ y := by
      have h1 := (List.pairwise_cons.mp hTs).2
      have h2 := (List.pairwise_cons.mp h1).1
      exact h2 z (by simp)
    have hTsum3 : x + y + z = p + q + r := by
      have h := hTperm.sum_eq
      simp only [List.sum_cons, List.sum_singleton, List.sum_nil] at h
      linarith
    have hposT : ∀ b ∈ [x, y, z], 0 < b := by
      intro b hb
      exact hpos (Fin.last n) b (by rw [hT]; exact hTperm.mem_iff.mp hb)
    have hz0 : 0 < z := hposT z (by simp)
    -- the small piece is one of the top three, so `z < c`
    have hz_lt : z < c := by
      obtain ⟨j, w, hw, hwc⟩ := hsmall
      have hwc' : w < c := by rw [hcdef]; exact hwc
      have hwmem : w ∈ [p, q, r] := by
        by_cases hj : (j : ℕ) = n
        · have hje : j = Fin.last n := Fin.ext (by simpa using hj)
          rw [hje, hT] at hw
          exact hw
        · have hlt : (j : ℕ) < n := by
            have := j.isLt
            omega
          have hje : j = Fin.castSucc ⟨(j : ℕ), hlt⟩ := Fin.ext rfl
          rw [hje, hlowval ⟨(j : ℕ), hlt⟩] at hw
          simp only [List.mem_singleton] at hw
          exfalso
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j : ℕ) := one_le_pow₀ (by norm_num)
          have h2 : c ≤ w := by rw [hw]; nlinarith
          linarith
      have hw3 : w ∈ [x, y, z] := hTperm.mem_iff.mpr hwmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw3
      rcases hw3 with rfl | rfl | rfl
      · exact lt_of_le_of_lt (le_trans hyz hxy) hwc'
      · exact lt_of_le_of_lt hyz hwc'
      · exact hwc'
    have hn2 : 2 ≤ n := by
      have h := hlen
      rw [hM] at h
      simp at h
      omega
    -- the core estimate
    have hcore := core hn2 hcpos hz0 hz_lt hxy hyz (by rw [hTsum3]; exact hTsum)
    have haltM : alt (List.ofFn G).flatten
        = alt (Submission.Obl.extremal_staircase.geomList c n ++ [x, y, z]) := by
      refine alt_perm ?_
      exact hMperm.trans (List.Perm.append_left _ hTperm.symm)
    have halt_ge : ((2 : ℝ) ^ (n - 1) - (-1 : ℝ) ^ (n - 1)) / 3 * c
        ≤ alt (List.ofFn G).flatten := by
      rw [haltM]
      exact hcore
    -- the total sum is one
    have hMsum : (List.ofFn G).flatten.sum = 1 := by
      have h := hMperm.sum_eq
      rw [h, List.sum_append, Submission.Obl.extremal_staircase.geomList_sum]
      have h3 : ([p, q, r] : List ℝ).sum = (2 : ℝ) ^ n * c := by
        have h4 : ([p, q, r] : List ℝ).sum = p + q + r := by
          simp only [List.sum_cons, List.sum_singleton, List.sum_nil, add_zero]
          ring
        rw [h4]
        exact hTsum
      rw [h3, hcdef]
      have h2 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ]; ring
      field_simp
      rw [h2]
      ring
    have hfps : 2 * LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten
        = 1 + alt (List.ofFn G).flatten := by
      rw [two_mul_firstPlayerShare, hMsum]
    -- final arithmetic
    have hN : (List.ofFn G).flatten.length = n + 3 := by
      rw [hM]
      simp
    rw [hN]
    have e1 : 2 * (n + 1) - (n + 3) = n - 1 := by omega
    rw [e1]
    rw [show n - 1 - 1 = n - 2 by omega]
    have hsign : (-1 : ℝ) ^ (n - 2) = -(-1 : ℝ) ^ (n - 1) := by
      have h : n - 1 = (n - 2) + 1 := by omega
      rw [h, pow_succ]
      ring
    have hAeq : ((2 : ℝ) ^ (n - 1) + (-1 : ℝ) ^ (n - 2)) / (3 * ((2 : ℝ) ^ (n + 1) - 1))
        = ((2 : ℝ) ^ (n - 1) - (-1 : ℝ) ^ (n - 1)) / 3 * c := by
      rw [hcdef, hsign]
      field_simp
      ring
    have hgoal : ((2 : ℝ) ^ (n - 1) + (-1 : ℝ) ^ (n - 2)) / (3 * ((2 : ℝ) ^ (n + 1) - 1))
        ≤ alt (List.ofFn G).flatten := by
      rw [hAeq]
      exact halt_ge
    linarith
