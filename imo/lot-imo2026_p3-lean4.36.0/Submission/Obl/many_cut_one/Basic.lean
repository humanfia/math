import Mathlib
import ChallengeDeps
import Submission.Obl.push_step_two
import Submission.Obl.toponly_all_ge

set_option linter.unusedVariables false

/-!
# Helper material for `Submission.many_cut_one`

The generalised lower bound of x0075 (`Submission.Obl.many_cut_one.Gen.many_cut_gen`):
for bins `bs` of positive reals with `(bs[i]).sum ≤ 2^i c`, at most `2 * bs.length` pieces and
slack `delta = (2^m - 1) c - Σ_i (bs[i]).sum`, the alternating sum of the flattened multiset is at
least `F (2m - N) c - delta`, where `F t = (2^t + (-1)^(t+1))/3`.

This file collects the `F` arithmetic and the alternating-sum estimates.
-/

namespace Submission.Obl.many_cut_one

open Submission.Obl.push_step_two

noncomputable section

/-! ## The sequence `F t = (2^t + (-1)^(t+1))/3` -/

/-- `F 0 = 0`, `F (t+1) = 2^t - F t`. -/
def F : ℕ → ℝ
  | 0 => 0
  | (t + 1) => (2 : ℝ) ^ t - F t

@[simp] lemma F_zero : F 0 = 0 := rfl

lemma F_succ (t : ℕ) : F (t + 1) = (2 : ℝ) ^ t - F t := rfl

lemma F_closed (t : ℕ) : 3 * F t = (2 : ℝ) ^ t + (-1 : ℝ) ^ (t + 1) := by
  induction t with
  | zero => simp [F]
  | succ t ih =>
    have h1 : (2 : ℝ) ^ (t + 1) = 2 * (2 : ℝ) ^ t := by rw [pow_succ]; ring
    have h2 : (-1 : ℝ) ^ (t + 1 + 1) = -(-1 : ℝ) ^ (t + 1) := by
      rw [show t + 1 + 1 = (t + 1) + 1 by ring, pow_succ]; ring
    rw [F_succ, h1, h2]
    linarith

lemma F_one : F 1 = 1 := by norm_num [F]

lemma neg_one_pow_eq_or {t : ℕ} : (-1 : ℝ) ^ t = 1 ∨ (-1 : ℝ) ^ t = -1 := by
  induction t with
  | zero => left; simp
  | succ n ih =>
    rcases ih with h | h
    · right; rw [pow_succ, h]; ring
    · left; rw [pow_succ, h]; ring

lemma neg_one_pow_opp {a b : ℕ} (h : Odd (a + b)) : (-1 : ℝ) ^ a = -(-1 : ℝ) ^ b := by
  have hb : (-1 : ℝ) ^ b = 1 ∨ (-1 : ℝ) ^ b = -1 := neg_one_pow_eq_or
  have hab : (-1 : ℝ) ^ a * (-1 : ℝ) ^ b = -1 := by
    rw [← pow_add]
    exact h.neg_one_pow
  rcases hb with h' | h'
  · rw [h'] at hab ⊢
    rw [mul_one] at hab
    exact hab
  · rw [h'] at hab ⊢
    linarith

lemma F_mono_succ (t : ℕ) : F t ≤ F (t + 1) := by
  rcases Nat.eq_zero_or_pos t with h | h
  · subst h; norm_num [F]
  · have h1 : 3 * F t = (2 : ℝ) ^ t + (-1 : ℝ) ^ (t + 1) := F_closed t
    have h2 : 3 * F (t + 1) = (2 : ℝ) ^ (t + 1) + (-1 : ℝ) ^ (t + 1 + 1) := F_closed (t + 1)
    have h3 : (2 : ℝ) ^ (t + 1) = 2 * (2 : ℝ) ^ t := by rw [pow_succ]; ring
    have h4 : (-1 : ℝ) ^ (t + 1 + 1) = (-1 : ℝ) ^ t := by
      rw [show t + 1 + 1 = t + 2 by ring, pow_add]; norm_num
    have h5 : (-1 : ℝ) ^ (t + 1) = -(-1 : ℝ) ^ t := by rw [pow_succ]; ring
    have h6 : (2 : ℝ) ^ t ≥ 2 := by
      calc (2 : ℝ) ^ t ≥ (2 : ℝ) ^ 1 := by
            apply pow_le_pow_right₀ (by norm_num) h
        _ = 2 := by norm_num
    have key : 3 * (F (t + 1) - F t) = (2 : ℝ) ^ t + 2 * (-1 : ℝ) ^ t := by
      nlinarith [h1, h2, h3, h4, h5]
    rcases neg_one_pow_eq_or (t := t) with hp | hp
    · rw [hp] at key; linarith
    · rw [hp] at key; linarith

lemma F_mono {t t' : ℕ} (h : t ≤ t') : F t ≤ F t' := by
  induction t' with
  | zero => rw [Nat.le_zero.mp h]
  | succ n ihn =>
    rcases Nat.lt_or_ge t (n + 1) with hlt | hge
    · exact le_trans (ihn (by omega)) (F_mono_succ n)
    · have he : t = n + 1 := by omega
      rw [he]

lemma F_ge_one {t : ℕ} (h : 1 ≤ t) : 1 ≤ F t := by
  have h1 : F 1 = 1 := F_one
  rw [← h1]
  exact F_mono h

/-- The one-step recurrence `2 F (t-1) = F t + (-1)^t`. -/
lemma F_rec {t : ℕ} (ht : 1 ≤ t) : 2 * F (t - 1) - F t = (-1 : ℝ) ^ t := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 : 3 * F s = (2 : ℝ) ^ s + (-1 : ℝ) ^ (s + 1) := F_closed s
  have h2 : 3 * F (s + 1) = (2 : ℝ) ^ (s + 1) + (-1 : ℝ) ^ (s + 1 + 1) := F_closed (s + 1)
  have h3 : (2 : ℝ) ^ (s + 1) = 2 * (2 : ℝ) ^ s := by rw [pow_succ]; ring
  have h4 : (-1 : ℝ) ^ (s + 1 + 1) = (-1 : ℝ) ^ s := by
    rw [show s + 1 + 1 = s + 2 by ring, pow_add]; norm_num
  have h5 : (-1 : ℝ) ^ (s + 1) = -(-1 : ℝ) ^ s := by rw [pow_succ]; ring
  have key : 3 * (2 * F s - F (s + 1)) = 3 * (-1 : ℝ) ^ (s + 1) := by
    nlinarith [h1, h2, h3, h4, h5]
  linarith [key]

/-- For even `t ≥ 2` the difference `F (t+1) - F t` is at least two. -/
lemma F_diff_ge_two {t : ℕ} (ht : 2 ≤ t) (he : Even t) : 2 ≤ F (t + 1) - F t := by
  have h1 : 3 * F t = (2 : ℝ) ^ t + (-1 : ℝ) ^ (t + 1) := F_closed t
  have h2 : 3 * F (t + 1) = (2 : ℝ) ^ (t + 1) + (-1 : ℝ) ^ (t + 1 + 1) := F_closed (t + 1)
  have h3 : (2 : ℝ) ^ (t + 1) = 2 * (2 : ℝ) ^ t := by rw [pow_succ]; ring
  have h4 : (-1 : ℝ) ^ (t + 1 + 1) = (-1 : ℝ) ^ t := by
    rw [show t + 1 + 1 = t + 2 by ring, pow_add]; norm_num
  have h5 : (-1 : ℝ) ^ (t + 1) = -1 := by rw [pow_succ, he.neg_one_pow]; ring
  have h7 : (-1 : ℝ) ^ t = 1 := he.neg_one_pow
  have h6 : (2 : ℝ) ^ t ≥ 4 := by
    calc (2 : ℝ) ^ t ≥ (2 : ℝ) ^ 2 := by apply pow_le_pow_right₀ (by norm_num) ht
      _ = 4 := by norm_num
  have key : 3 * (F (t + 1) - F t) = (2 : ℝ) ^ t + 2 := by nlinarith [h1, h2, h3, h4, h5, h7]
  linarith [key]

/-- `F t + 1 ≤ 2 F (t + k - 2)` for `t ≥ 1`, `k ≥ 2`. -/
lemma F_pair_le {t k : ℕ} (ht : 1 ≤ t) (hk : 2 ≤ k) : F t + 1 ≤ 2 * F (t + k - 2) := by
  have h1 : F t ≤ F (t + k - 2) := F_mono (by omega)
  have h2 : 1 ≤ F t := F_ge_one ht
  linarith

/-! ## Alternating sums -/

/-- The alternating sum of a list of nonnegative reals is nonnegative. -/
lemma alt_nonneg_of_nonneg (L : List ℝ) (h : ∀ x ∈ L, 0 ≤ x) : 0 ≤ alt L := by
  unfold alt
  exact (altSum_facts (sortD L) (sortD_sorted L)
    (fun x hx => h x ((sortD_perm L).mem_iff.mp hx))).1

/-- Appending one nonnegative piece lowers the alternating sum by at most that piece. -/
lemma alt_append_singleton_ge {L : List ℝ} {b : ℝ} (h0 : ∀ x ∈ L, 0 ≤ x) (hb : 0 ≤ b) :
    alt L - b ≤ alt (L ++ [b]) := by
  set S := sortD L with hS
  have hSperm : List.Perm S L := sortD_perm L
  have hSs : S.SortedGE := sortD_sorted L
  have h0S : ∀ x ∈ S, 0 ≤ x := fun x hx => h0 x (hSperm.mem_iff.mp hx)
  set U := S.filter (fun x => decide (b ≤ x)) with hU
  set V := S.filter (fun x => !decide (b ≤ x)) with hV
  have hSp : S.Pairwise (· ≥ ·) := List.sortedGE_iff_pairwise.mp hSs
  have hUp : U.SortedGE := List.sortedGE_iff_pairwise.mpr (hSp.filter (fun x => decide (b ≤ x)))
  have hVp : V.SortedGE :=
    List.sortedGE_iff_pairwise.mpr (hSp.filter (fun x => !decide (b ≤ x)))
  have hUne : ∀ x ∈ U, 0 ≤ x := fun x hx => h0S x (List.mem_filter.mp hx).1
  have hVne : ∀ x ∈ V, 0 ≤ x := fun x hx => h0S x (List.mem_filter.mp hx).1
  have hUge : ∀ x ∈ U, b ≤ x := by
    intro x hx
    have h1 := (List.mem_filter.mp hx).2
    simpa using h1
  have hVlt : ∀ x ∈ V, x < b := by
    intro x hx
    have h1 := (List.mem_filter.mp hx).2
    have h2 : decide (b ≤ x) = false := by simpa using h1
    have h3 : ¬ (b ≤ x) := by simpa using h2
    linarith
  have hVb : ∀ x ∈ V, x ≤ b := fun x hx => le_of_lt (hVlt x hx)
  have hsplit : S = U ++ V := by
    have hsorted : (U ++ V).SortedGE := by
      rw [List.sortedGE_iff_pairwise]
      exact List.pairwise_append.mpr
        ⟨List.sortedGE_iff_pairwise.mp hUp, List.sortedGE_iff_pairwise.mp hVp, fun a ha c hc =>
          le_of_lt (lt_of_lt_of_le (hVlt c hc) (hUge a ha))⟩
    have hpermUV : List.Perm (U ++ V) S := List.filter_append_perm (fun x => decide (b ≤ x)) S
    exact (List.Perm.eq_of_sortedGE hsorted hSs hpermUV).symm
  have haltL : alt L = altSum U + (-1 : ℝ) ^ U.length * altSum V := by
    show altSum (sortD L) = _
    rw [← hS, hsplit, altSum_append]
  have haltLb : alt (L ++ [b]) = altSum U + (-1 : ℝ) ^ U.length * (b - altSum V) := by
    unfold alt
    rw [sortD_append_singleton_eq, altSum_append_insert]
  have hVble : altSum V ≤ b := altSum_le_of_forall_le V hVp hVne hVb hb
  have hV0 : 0 ≤ altSum V := (altSum_facts V hVp hVne).1
  rw [haltL, haltLb]
  by_cases hE : Even U.length
  · have hs : (-1 : ℝ) ^ U.length = 1 := hE.neg_one_pow
    rw [hs]; linarith
  · have hs : (-1 : ℝ) ^ U.length = -1 := by
      rw [neg_one_pow_eq_ite]; simp [hE]
    rw [hs]; linarith

/-- Appending a list of nonnegative pieces lowers the alternating sum by at most its total. -/
lemma alt_append_ge {L B : List ℝ} (hL : ∀ x ∈ L, 0 ≤ x) (hB : ∀ x ∈ B, 0 ≤ x) :
    alt L - B.sum ≤ alt (L ++ B) := by
  induction B generalizing L with
  | nil => simp
  | cons b B ih =>
    have hb : 0 ≤ b := hB b (by simp)
    have hB' : ∀ x ∈ B, 0 ≤ x := fun x hx => hB x (by simp [hx])
    have hL' : ∀ x ∈ L ++ [b], 0 ≤ x := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact hL x h
      · simp only [List.mem_singleton] at h
        subst h
        exact hb
    have h1 : alt (L ++ [b]) - B.sum ≤ alt ((L ++ [b]) ++ B) := ih hL' hB'
    have h2 : alt L - b ≤ alt (L ++ [b]) := alt_append_singleton_ge hL hb
    have h3 : (L ++ [b]) ++ B = L ++ (b :: B) := by simp
    rw [h3] at h1
    rw [List.sum_cons]
    linarith

/-! ## Caps and slack -/

/-- Positional caps: the `i`-th bin has total at most `2^i c`. -/
def CapsOK (c : ℝ) (bs : List (List ℝ)) : Prop :=
  ∀ (i : ℕ) (b : List ℝ), bs[i]? = some b → b.sum ≤ (2 : ℝ) ^ i * c

/-- The slack `(2^m - 1) c - Σ_i (bs[i]).sum`. -/
def delta (c : ℝ) (bs : List (List ℝ)) : ℝ :=
  ((2 : ℝ) ^ bs.length - 1) * c - (bs.map List.sum).sum

lemma CapsOK.head {c : ℝ} {b : List ℝ} {rest : List (List ℝ)} (h : CapsOK c (b :: rest)) :
    b.sum ≤ c := by
  have h1 := h 0 b (by simp)
  simpa using h1

lemma CapsOK.tail {c : ℝ} {b : List ℝ} {rest : List (List ℝ)} (h : CapsOK c (b :: rest)) :
    CapsOK (2 * c) rest := by
  intro i x hx
  have h1 : (b :: rest)[i + 1]? = some x := by
    rw [List.getElem?_cons_succ]; exact hx
  have h2 := h (i + 1) x h1
  have h3 : (2 : ℝ) ^ (i + 1) * c = (2 : ℝ) ^ i * (2 * c) := by rw [pow_succ]; ring
  linarith [h3]

lemma CapsOK.sum_le {c : ℝ} {bs : List (List ℝ)} (h : CapsOK c bs) (hc : 0 ≤ c)
    (hpos : ∀ b ∈ bs, ∀ x ∈ b, 0 ≤ x) :
    (bs.map List.sum).sum ≤ ((2 : ℝ) ^ bs.length - 1) * c := by
  induction bs generalizing c with
  | nil => simp
  | cons b rest ih =>
    have hb : 0 ≤ b.sum := sum_nonneg_of_forall (hpos b (by simp))
    have hc' : 0 ≤ 2 * c := by linarith
    have hpos' : ∀ b' ∈ rest, ∀ x ∈ b', 0 ≤ x := fun b' hb' => hpos b' (by simp [hb'])
    have h1 : b.sum ≤ c := CapsOK.head h
    have h2 : (rest.map List.sum).sum ≤ ((2 : ℝ) ^ rest.length - 1) * (2 * c) :=
      ih (CapsOK.tail h) hc' hpos'
    have e : (2 : ℝ) ^ (rest.length + 1) = (2 : ℝ) ^ rest.length * 2 := by rw [pow_succ]
    rw [List.map_cons, List.sum_cons, List.length_cons, e]
    nlinarith

lemma delta_nonneg {c : ℝ} {bs : List (List ℝ)} (hc : 0 < c) (h : CapsOK c bs)
    (hpos : ∀ b ∈ bs, ∀ x ∈ b, 0 ≤ x) : 0 ≤ delta c bs := by
  unfold delta
  have h1 := CapsOK.sum_le h (le_of_lt hc) hpos
  linarith

lemma delta_cons (c : ℝ) (b : List ℝ) (rest : List (List ℝ)) :
    delta c (b :: rest) = delta (2 * c) rest + (c - b.sum) := by
  unfold delta
  simp only [List.length_cons, List.map_cons, List.sum_cons]
  rw [pow_succ]
  ring

end

end Submission.Obl.many_cut_one
