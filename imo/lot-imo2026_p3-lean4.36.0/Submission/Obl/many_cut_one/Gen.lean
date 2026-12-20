
import Mathlib
import ChallengeDeps
import Submission.Obl.push_step_two
import Submission.Obl.toponly_all_ge
import Submission.Obl.many_cut_one.Basic

set_option linter.unusedVariables false

/-!
# The generalised lower bound

For a list of bins `bs` of positive reals whose `i`-th bin sums to at most `2^i c`, with at most
`2 * bs.length` pieces in total and slack `delta = (2^m - 1) c - Σ_i (bs[i]).sum`, the alternating
sum of the flattened multiset is at least `F (2m - N) c - delta`.

The proof is the double induction of x0075: strong induction on the number of bins, and inside it
strong induction on the number of pieces.  The outer step peels a minimum piece that sits alone in
its bin (dropping that bin and rescaling the rest by `1/2`); the inner step removes a minimum piece
from a bin with at least two pieces, which creates slack.
-/

namespace Submission.Obl.many_cut_one

open Submission.Obl.push_step_two

noncomputable section

/-! ## List surgery -/

lemma eraseIdx_eq_take_append_drop : ∀ (l : List (List ℝ)) (i : ℕ),
    l.eraseIdx i = l.take i ++ l.drop (i + 1) := by
  intro l
  induction l with
  | nil => intro i; simp
  | cons a as ih =>
    intro i
    cases i with
    | zero => simp
    | succ i =>
      rw [List.eraseIdx_cons_succ, ih i, List.take_succ_cons, List.drop_succ_cons]
      simp

lemma eq_take_cons_drop {l : List (List ℝ)} {i : ℕ} {b : List ℝ} (h : l[i]? = some b) :
    l = l.take i ++ b :: l.drop (i + 1) := by
  obtain ⟨hi, hbi⟩ := List.getElem?_eq_some_iff.mp h
  conv_lhs => rw [← List.take_append_drop i l]
  rw [List.drop_eq_getElem_cons hi, hbi]

lemma perm_cons_eraseIdx : ∀ (l : List (List ℝ)) (i : ℕ) (hi : i < l.length),
    List.Perm l (l[i]'hi :: l.eraseIdx i)
  | [], i, hi => by simp at hi
  | a :: as, 0, hi => by simp
  | a :: as, (i + 1), hi => by
      have hi' : i < as.length := by simpa using hi
      rw [List.eraseIdx_cons_succ]
      have h1 : List.Perm (a :: as) (a :: (as[i]'hi' :: as.eraseIdx i)) :=
        List.Perm.cons a (perm_cons_eraseIdx as i hi')
      have h2 : List.Perm (a :: as[i]'hi' :: as.eraseIdx i) (as[i]'hi' :: a :: as.eraseIdx i) :=
        (List.Perm.swap a (as[i]'hi') (as.eraseIdx i)).symm
      have h3 := h1.trans h2
      simpa using h3

lemma flatten_eraseIdx_perm {bs : List (List ℝ)} {i : ℕ} {b : List ℝ} (hi : bs[i]? = some b) :
    List.Perm (b ++ (bs.eraseIdx i).flatten) bs.flatten := by
  have hlen : i < bs.length := (List.getElem?_eq_some_iff.mp hi).1
  have hbi : bs[i] = b := (List.getElem?_eq_some_iff.mp hi).2
  have hp : List.Perm bs (bs[i] :: bs.eraseIdx i) := perm_cons_eraseIdx bs i hlen
  rw [hbi] at hp
  have h := hp.flatten
  simpa [List.flatten_cons] using h.symm

lemma mem_of_mem_eraseIdx {l : List (List ℝ)} {i : ℕ} {a : List ℝ}
    (h : a ∈ l.eraseIdx i) : a ∈ l := by
  rw [List.mem_iff_getElem?] at h ⊢
  obtain ⟨j, hj⟩ := h
  rw [List.getElem?_eraseIdx] at hj
  by_cases hji : j < i
  · rw [if_pos hji] at hj; exact ⟨j, hj⟩
  · rw [if_neg hji] at hj; exact ⟨j + 1, hj⟩

lemma capsOK_eraseIdx {c : ℝ} {bs : List (List ℝ)} {i : ℕ} {b : List ℝ}
    (h : CapsOK c bs) (hi : bs[i]? = some b) (hc : 0 < c) : CapsOK (2 * c) (bs.eraseIdx i) := by
  intro j x hx
  rw [List.getElem?_eraseIdx] at hx
  by_cases hj : j < i
  · rw [if_pos hj] at hx
    have h1 := h j x hx
    have hp : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos (by norm_num) j
    have h2 : (2 : ℝ) ^ j * c ≤ (2 : ℝ) ^ j * (2 * c) := by nlinarith
    linarith
  · rw [if_neg hj] at hx
    have h1 := h (j + 1) x hx
    have h2 : (2 : ℝ) ^ (j + 1) * c = (2 : ℝ) ^ j * (2 * c) := by rw [pow_succ]; ring
    linarith [h2]

lemma capsOK_set_erase {c : ℝ} {bs : List (List ℝ)} {i : ℕ} {b : List ℝ} {q : ℝ}
    (h : CapsOK c bs) (hi : bs[i]? = some b) (hq : q ∈ b) (hq0 : 0 ≤ q) :
    CapsOK c (bs.set i (b.erase q)) := by
  intro j x hx
  rw [List.getElem?_set] at hx
  by_cases hji : i = j
  · subst hji
    rw [if_pos rfl] at hx
    by_cases hlt : i < bs.length
    · rw [if_pos hlt] at hx
      have hx' : x = b.erase q := (Option.some_inj.mp hx).symm
      subst hx'
      have hbi : bs[i] = b := (List.getElem?_eq_some_iff.mp hi).2
      have h1 : b.sum ≤ (2 : ℝ) ^ i * c := by
        exact h i b (by rw [List.getElem?_eq_getElem hlt, hbi])
      have h2 : q + (b.erase q).sum = b.sum := List.sum_erase hq
      linarith
    · rw [if_neg hlt] at hx
      exact absurd hx (by simp)
  · rw [if_neg hji] at hx
    exact h j x hx

lemma delta_eraseIdx {c : ℝ} {bs : List (List ℝ)} {i : ℕ} {b : List ℝ}
    (hi : bs[i]? = some b) (hm : 2 ≤ bs.length) :
    delta c bs = delta (2 * c) (bs.eraseIdx i) + (c - b.sum) := by
  have hlen : i < bs.length := (List.getElem?_eq_some_iff.mp hi).1
  have hbi : bs[i] = b := (List.getElem?_eq_some_iff.mp hi).2
  have hp : List.Perm bs (b :: bs.eraseIdx i) := by
    have h := perm_cons_eraseIdx bs i hlen
    rwa [hbi] at h
  have hlen' : (bs.eraseIdx i).length = bs.length - 1 := by
    have h := hp.length_eq
    simp only [List.length_cons] at h
    omega
  have hsum' : (bs.map List.sum).sum = b.sum + ((bs.eraseIdx i).map List.sum).sum := by
    have h := (hp.map List.sum).sum_eq
    simpa [List.map_cons, List.sum_cons] using h
  unfold delta
  rw [hlen', hsum']
  have e : bs.length = (bs.length - 1) + 1 := by omega
  conv_lhs => rw [e, pow_succ]
  ring

lemma flatten_set_eq {bs : List (List ℝ)} {i : ℕ} (hi : i < bs.length) (b' : List ℝ) :
    (bs.set i b').flatten = (bs.take i).flatten ++ b' ++ (bs.drop (i + 1)).flatten := by
  rw [List.set_eq_take_append_cons_drop, if_pos hi]
  simp [List.flatten_append, List.flatten_cons]

lemma delta_set_erase {c : ℝ} {bs : List (List ℝ)} {i : ℕ} {b : List ℝ} {q : ℝ}
    (hi : bs[i]? = some b) (hq : q ∈ b) :
    delta c (bs.set i (b.erase q)) = delta c bs + q := by
  have hlen : i < bs.length := (List.getElem?_eq_some_iff.mp hi).1
  have hsum_erase : q + (b.erase q).sum = b.sum := List.sum_erase hq
  have hflat : (bs.set i (b.erase q)).flatten.sum
      = (bs.take i).flatten.sum + (b.erase q).sum + (bs.drop (i + 1)).flatten.sum := by
    rw [flatten_set_eq hlen]
    simp only [List.sum_append]
  have hflat2 : bs.flatten.sum
      = (bs.take i).flatten.sum + b.sum + (bs.drop (i + 1)).flatten.sum := by
    conv_lhs => rw [eq_take_cons_drop hi]
    simp only [List.flatten_append, List.flatten_cons, List.sum_append, List.append_assoc]
    ring
  have hlenset : (bs.set i (b.erase q)).length = bs.length := List.length_set
  unfold delta
  rw [← List.sum_flatten, ← List.sum_flatten]
  rw [hflat, hflat2, hlenset]
  linarith

/-! ## Alternating sums after the two operations -/

lemma alt_eraseIdx {bs : List (List ℝ)} {i : ℕ} {b : List ℝ} {q : ℝ}
    (hi : bs[i]? = some b) (hb : b = [q]) (hqle : ∀ x ∈ bs.flatten, q ≤ x) :
    alt bs.flatten = alt (bs.eraseIdx i).flatten + (-1 : ℝ) ^ (bs.eraseIdx i).flatten.length * q := by
  have hperm2 : List.Perm (q :: (bs.eraseIdx i).flatten) bs.flatten := by
    have hperm : List.Perm (b ++ (bs.eraseIdx i).flatten) bs.flatten := flatten_eraseIdx_perm hi
    rw [hb] at hperm
    simpa using hperm
  have hqleD : ∀ x ∈ (bs.eraseIdx i).flatten, q ≤ x := by
    intro x hx
    exact hqle x (hperm2.mem_iff.mp (List.mem_cons_of_mem q hx))
  have h1 : alt bs.flatten = alt (q :: (bs.eraseIdx i).flatten) := (alt_perm hperm2).symm
  have h2 : alt (q :: (bs.eraseIdx i).flatten)
      = alt ((bs.eraseIdx i).flatten ++ [q]) := alt_perm (List.perm_append_singleton q _).symm
  have h3 : alt ((bs.eraseIdx i).flatten ++ [q])
      = alt (bs.eraseIdx i).flatten + (-1 : ℝ) ^ (bs.eraseIdx i).flatten.length * q :=
    Submission.Obl.toponly_all_ge.alt_append_singleton_of_forall_ge hqleD
  rw [h1, h2, h3]

lemma perm_flatten_set_erase {bs : List (List ℝ)} {i : ℕ} {b : List ℝ} {q : ℝ}
    (hi : bs[i]? = some b) (hq : q ∈ b) :
    List.Perm (q :: (bs.set i (b.erase q)).flatten) bs.flatten := by
  have hlen : i < bs.length := (List.getElem?_eq_some_iff.mp hi).1
  have hbq : bs = bs.take i ++ b :: bs.drop (i + 1) := eq_take_cons_drop hi
  rw [flatten_set_eq hlen]
  conv_rhs => rw [hbq]
  simp only [List.flatten_append, List.flatten_cons]
  have hp : List.Perm (q :: b.erase q) b := (List.perm_cons_erase hq).symm
  have step1 : List.Perm (q :: ((bs.take i).flatten ++ b.erase q ++ (bs.drop (i + 1)).flatten))
      ((bs.take i).flatten ++ q :: (b.erase q ++ (bs.drop (i + 1)).flatten)) := by
    have h := List.perm_cons_append_cons q
      (l := (bs.take i).flatten ++ b.erase q ++ (bs.drop (i + 1)).flatten)
      (l₁ := (bs.take i).flatten) (l₂ := b.erase q ++ (bs.drop (i + 1)).flatten)
      (by rw [List.append_assoc])
    simpa [List.append_assoc] using h
  have step2 : List.Perm ((bs.take i).flatten ++ q :: (b.erase q ++ (bs.drop (i + 1)).flatten))
      ((bs.take i).flatten ++ b ++ (bs.drop (i + 1)).flatten) := by
    have h := List.Perm.append (List.Perm.refl ((bs.take i).flatten))
      (List.Perm.append hp (List.Perm.refl ((bs.drop (i + 1)).flatten)))
    simpa [List.append_assoc] using h
  have hfin := step1.trans step2
  simpa [List.append_assoc] using hfin

/-! ## The three steps of the induction -/

lemma step_peel {m N : ℕ} {c : ℝ} {bs : List (List ℝ)} {i : ℕ} {b : List ℝ} {q : ℝ}
    (hm2 : 2 ≤ m) (hlen : bs.length = m) (hcaps : CapsOK c bs) (hc : 0 < c)
    (hne : ∀ b ∈ bs, b ≠ []) (hpos : ∀ b ∈ bs, ∀ x ∈ b, 0 < x)
    (hNlen : (bs.map List.length).sum = N) (hNle : N ≤ 2 * m - 1)
    (hi : bs[i]? = some b) (hb : b = [q]) (hqle : ∀ x ∈ bs.flatten, q ≤ x) (hqc : q ≤ c)
    (hOuter : ∀ (N' : ℕ), N' ≤ 2 * (m - 1) → ∀ (c' : ℝ), 0 < c' → ∀ (bs' : List (List ℝ)),
        bs'.length = m - 1 → CapsOK c' bs' → (∀ b ∈ bs', b ≠ []) →
        (∀ b ∈ bs', ∀ x ∈ b, 0 < x) → (bs'.map List.length).sum = N' →
        F (2 * (m - 1) - N') * c' - delta c' bs' ≤ alt bs'.flatten) :
    F (2 * m - N) * c - delta c bs ≤ alt bs.flatten := by
  have hmlen : 2 ≤ bs.length := by omega
  have hlenlt : i < bs.length := (List.getElem?_eq_some_iff.mp hi).1
  have hperm : List.Perm (q :: (bs.eraseIdx i).flatten) bs.flatten := by
    have h1 : List.Perm (b ++ (bs.eraseIdx i).flatten) bs.flatten := flatten_eraseIdx_perm hi
    rw [hb] at h1
    simpa using h1
  have hflatlen : (bs.eraseIdx i).flatten.length = N - 1 := by
    have h := hperm.length_eq
    simp only [List.length_cons] at h
    have h3 : bs.flatten.length = N := by rw [List.length_flatten]; exact hNlen
    omega
  have hsumlen : ((bs.eraseIdx i).map List.length).sum = (bs.eraseIdx i).flatten.length := by
    rw [List.length_flatten]
  have hlen' : (bs.eraseIdx i).length = m - 1 := by
    rw [List.length_eraseIdx, if_pos hlenlt]
    omega
  have hNR : ((bs.eraseIdx i).map List.length).sum ≤ 2 * (m - 1) := by
    rw [hsumlen, hflatlen]; omega
  have hIH : F (2 * (m - 1) - ((bs.eraseIdx i).map List.length).sum) * (2 * c)
      - delta (2 * c) (bs.eraseIdx i) ≤ alt (bs.eraseIdx i).flatten :=
    hOuter ((bs.eraseIdx i).map List.length).sum hNR (2 * c) (by linarith)
      (bs.eraseIdx i) hlen' (capsOK_eraseIdx hcaps hi hc)
      (fun b hb' => hne b (mem_of_mem_eraseIdx hb'))
      (fun b hb' x hx => hpos b (mem_of_mem_eraseIdx hb') x hx) rfl
  have halt := alt_eraseIdx hi hb hqle
  have hde : delta c bs = delta (2 * c) (bs.eraseIdx i) + (c - q) := by
    have h := delta_eraseIdx (c := c) hi hmlen
    rw [hb] at h
    simpa using h
  have hN1 : N = ((bs.eraseIdx i).map List.length).sum + 1 := by
    rw [hsumlen]
    have h := hperm.length_eq
    simp only [List.length_cons] at h
    have h3 : bs.flatten.length = N := by rw [List.length_flatten]; exact hNlen
    omega
  have hr : 2 * (m - 1) - ((bs.eraseIdx i).map List.length).sum = 2 * m - N - 1 := by omega
  have hodd : Odd (((bs.eraseIdx i).map List.length).sum + (2 * m - N)) := ⟨m - 1, by omega⟩
  have hpar : ((-1 : ℝ) ^ (((bs.eraseIdx i).map List.length).sum))
      = -(-1 : ℝ) ^ (2 * m - N) := neg_one_pow_opp hodd
  have h1 : F (2 * m - N) * c - delta c bs
      ≤ F (2 * (m - 1) - ((bs.eraseIdx i).map List.length).sum) * (2 * c)
        - delta (2 * c) (bs.eraseIdx i)
        + (-1 : ℝ) ^ (((bs.eraseIdx i).map List.length).sum) * q := by
    rw [hde, hr, hpar]
    have hrec := F_rec (t := 2 * m - N) (by omega)
    have hparity := neg_one_pow_eq_or (t := 2 * m - N)
    rcases hparity with hp | hp
    · rw [hp] at hrec ⊢; nlinarith [hrec, hc, hqc]
    · rw [hp] at hrec ⊢; nlinarith [hrec, hc, hqc]
  have halt' : alt bs.flatten
      = alt (bs.eraseIdx i).flatten
        + (-1 : ℝ) ^ (((bs.eraseIdx i).map List.length).sum) * q := by
    rw [halt, hsumlen]
  linarith [h1, hIH, halt']

lemma step_remove {m N : ℕ} {c : ℝ} {bs : List (List ℝ)} {i : ℕ} {b : List ℝ} {q : ℝ}
    (hm2 : 2 ≤ m) (hlen : bs.length = m) (hcaps : CapsOK c bs) (hc : 0 < c)
    (hne : ∀ b ∈ bs, b ≠ []) (hpos : ∀ b ∈ bs, ∀ x ∈ b, 0 < x)
    (hNlen : (bs.map List.length).sum = N) (hNle : N ≤ 2 * m - 1)
    (hi : bs[i]? = some b) (hb2 : 2 ≤ b.length) (hq : q ∈ b) (hq0 : 0 ≤ q)
    (hqle : ∀ x ∈ bs.flatten, q ≤ x) (hqc : q ≤ c)
    (hInner : ∀ (N' : ℕ), N' < N → ∀ (bs' : List (List ℝ)), bs'.length = m → CapsOK c bs' →
        (∀ b ∈ bs', b ≠ []) → (∀ b ∈ bs', ∀ x ∈ b, 0 < x) → (bs'.map List.length).sum = N' →
        F (2 * m - N') * c - delta c bs' ≤ alt bs'.flatten) :
    F (2 * m - N) * c - delta c bs ≤ alt bs.flatten := by
  set b' := b.erase q with hb'def
  have hblt : i < bs.length := (List.getElem?_eq_some_iff.mp hi).1
  have hbne : b ≠ [] := by rintro rfl; simp at hb2
  have hb'ne : b' ≠ [] := by
    have h1 : (b.erase q).length = b.length - 1 := List.length_erase_of_mem hq
    rw [hb'def]
    intro h
    rw [h] at h1
    simp at h1
    omega
  have hperm : List.Perm (q :: (bs.set i b').flatten) bs.flatten := by
    rw [hb'def]; exact perm_flatten_set_erase hi hq
  have hflatlen : (bs.set i b').flatten.length = N - 1 := by
    have h := hperm.length_eq
    simp only [List.length_cons] at h
    have h3 : bs.flatten.length = N := by rw [List.length_flatten]; exact hNlen
    omega
  have hNsum : ((bs.set i b').map List.length).sum = N - 1 := by
    rw [← List.length_flatten]; exact hflatlen
  have hbimem : b ∈ bs := by rw [List.mem_iff_getElem?]; exact ⟨i, hi⟩
  have hNpos : 1 ≤ N := by
    have h := hperm.length_eq
    simp only [List.length_cons] at h
    have h3 : bs.flatten.length = N := by rw [List.length_flatten]; exact hNlen
    omega
  have hcaps' : CapsOK c (bs.set i b') := by
    rw [hb'def]; exact capsOK_set_erase hcaps hi hq hq0
  have hne' : ∀ b0 ∈ bs.set i b', b0 ≠ [] := by
    intro b0 hb0
    rw [List.mem_iff_getElem?] at hb0
    obtain ⟨j, hj⟩ := hb0
    rw [List.getElem?_set] at hj
    by_cases hji : i = j
    · subst hji
      rw [if_pos rfl] at hj
      by_cases hlt : i < bs.length
      · rw [if_pos hlt] at hj
        rw [show b0 = b' from (Option.some_inj.mp hj).symm]
        exact hb'ne
      · rw [if_neg hlt] at hj
        exact absurd hj (by simp)
    · rw [if_neg hji] at hj
      exact hne b0 (by rw [List.mem_iff_getElem?]; exact ⟨j, hj⟩)
  have hpos' : ∀ b0 ∈ bs.set i b', ∀ x ∈ b0, 0 < x := by
    intro b0 hb0 x hx
    rw [List.mem_iff_getElem?] at hb0
    obtain ⟨j, hj⟩ := hb0
    rw [List.getElem?_set] at hj
    by_cases hji : i = j
    · subst hji
      rw [if_pos rfl] at hj
      by_cases hlt : i < bs.length
      · rw [if_pos hlt] at hj
        have hb0eq : b0 = b' := (Option.some_inj.mp hj).symm
        rw [hb0eq, hb'def] at hx
        exact hpos b hbimem x (List.mem_of_mem_erase hx)
      · rw [if_neg hlt] at hj
        exact absurd hj (by simp)
    · rw [if_neg hji] at hj
      exact hpos b0 (by rw [List.mem_iff_getElem?]; exact ⟨j, hj⟩) x hx
  have hlen' : (bs.set i b').length = m := by rw [List.length_set, hlen]
  have hNlt : N - 1 < N := by omega
  have hIH := hInner (N - 1) hNlt (bs.set i b') hlen' hcaps' hne' hpos' hNsum
  have halt : alt bs.flatten
      = alt (bs.set i b').flatten + (-1 : ℝ) ^ (bs.set i b').flatten.length * q := by
    have hqleD : ∀ x ∈ (bs.set i b').flatten, q ≤ x := by
      intro x hx
      exact hqle x (hperm.mem_iff.mp (List.mem_cons_of_mem q hx))
    have h1 : alt bs.flatten = alt (q :: (bs.set i b').flatten) := (alt_perm hperm).symm
    have h2 : alt (q :: (bs.set i b').flatten)
        = alt ((bs.set i b').flatten ++ [q]) :=
      alt_perm (List.perm_append_singleton q _).symm
    have h3 : alt ((bs.set i b').flatten ++ [q])
        = alt (bs.set i b').flatten
          + (-1 : ℝ) ^ (bs.set i b').flatten.length * q :=
      Submission.Obl.toponly_all_ge.alt_append_singleton_of_forall_ge hqleD
    rw [h1, h2, h3]
  have hde : delta c (bs.set i b') = delta c bs + q := by
    rw [hb'def]; exact delta_set_erase (c := c) hi hq
  have h1 : F (2 * m - N) * c - delta c bs
      ≤ F (2 * m - (N - 1)) * c - delta c (bs.set i b')
        + (-1 : ℝ) ^ ((bs.set i b').flatten.length) * q := by
    rw [hde, hflatlen]
    by_cases hpar : Even N
    · obtain ⟨k, hk⟩ := hpar
      have hodd : Odd (N - 1) := ⟨k - 1, by omega⟩
      have hsgn : (-1 : ℝ) ^ (N - 1) = -1 := hodd.neg_one_pow
      rw [hsgn]
      have hNle2 : N ≤ 2 * m - 2 := by omega
      have ht2 : 2 ≤ 2 * m - N := by omega
      have heven : Even (2 * m - N) := ⟨m - k, by omega⟩
      have hdiff := F_diff_ge_two ht2 heven
      have hNm : 2 * m - (N - 1) = 2 * m - N + 1 := by omega
      rw [hNm]
      nlinarith [hdiff, hc, hqc]
    · have hevenN : Even (N - 1) := by
        rcases Nat.even_or_odd N with h | h
        · exact absurd h hpar
        · obtain ⟨k, hk⟩ := h; exact ⟨k, by omega⟩
      have hsgn : (-1 : ℝ) ^ (N - 1) = 1 := by
        rw [neg_one_pow_eq_ite]; simp [hevenN]
      rw [hsgn]
      have hNm : 2 * m - (N - 1) = 2 * m - N + 1 := by omega
      rw [hNm]
      have hmono := F_mono (show 2 * m - N ≤ 2 * m - N + 1 by omega)
      nlinarith [hmono, hc, hqc]
  linarith [h1, hIH, halt]


lemma alt_singleton (x : ℝ) : alt [x] = x := by
  have hs : ([x] : List ℝ).SortedGE := List.sortedGE_iff_pairwise.mpr (by simp)
  have heq : sortD [x] = [x] := List.Perm.eq_of_sortedGE (sortD_sorted [x]) hs (sortD_perm [x])
  show altSum (sortD [x]) = x
  rw [heq]
  simp [altSum]

/-- The generalised lower bound of x0075. -/
theorem gen : ∀ (m : ℕ), 1 ≤ m → ∀ (N : ℕ), N ≤ 2 * m → ∀ (c : ℝ), 0 < c →
    ∀ (bs : List (List ℝ)), bs.length = m → CapsOK c bs →
    (∀ b ∈ bs, b ≠ []) → (∀ b ∈ bs, ∀ x ∈ b, 0 < x) →
    (bs.map List.length).sum = N →
    F (2 * m - N) * c - delta c bs ≤ alt bs.flatten := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm N
    induction N using Nat.strong_induction_on with
    | ind N ihN =>
      intro hN c hc bs hlen hcaps hne hpos hNlen
      rcases Nat.lt_or_ge m 2 with hm1 | hm2
      · -- ##### m = 1
        have hm1' : m = 1 := by omega
        subst hm1'
        obtain ⟨b0, hbs⟩ : ∃ b0, bs = [b0] := by
          rcases bs with _ | ⟨b0, rest⟩
          · simp at hlen
          · have h : rest = [] := by simpa using hlen
            exact ⟨b0, by rw [h]⟩
        subst hbs
        rw [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Nat.add_zero] at hNlen
        have hb0ne : b0 ≠ [] := hne b0 (by simp)
        have hcap0 : b0.sum ≤ c := CapsOK.head hcaps
        have hposb : ∀ x ∈ b0, 0 < x := fun x hx => hpos b0 (by simp) x hx
        have hNle : b0.length ≤ 2 := by omega
        have hlenpos : 1 ≤ b0.length := by
          have h := List.length_pos_iff.mpr hb0ne
          omega
        rcases Nat.lt_or_ge b0.length 2 with h1 | h2
        · -- b0 = [x]
          obtain ⟨x, rfl⟩ : ∃ x, b0 = [x] := List.length_eq_one_iff.mp (by omega)
          simp only [List.length_cons, List.length_nil] at hNlen
          have hN1 : N = 1 := hNlen.symm
          subst hN1
          have hF : F (2 * 1 - 1) = 1 := by norm_num [F]
          have hd : delta c [([x] : List ℝ)] = c - x := by norm_num [delta]
          have ha : alt ([([x] : List ℝ)]).flatten = x := by
            have hp : List.Perm ([([x] : List ℝ)]).flatten [x] := by simp
            rw [alt_perm hp, alt_singleton]
          rw [hF, hd, ha]
          linarith
        · -- b0 = [x, y]
          obtain ⟨x, y, rfl⟩ : ∃ x y, b0 = [x, y] := by
            obtain ⟨x, t, ht⟩ := List.exists_cons_of_ne_nil hb0ne
            subst ht
            have ht1 : t.length = 1 := by
              have h := hNle
              have h2' := h2
              simp only [List.length_cons] at h h2'
              omega
            obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp ht1
            exact ⟨x, y, rfl⟩
          simp only [List.length_cons, List.length_nil] at hNlen
          have hN2 : N = 2 := hNlen.symm
          subst hN2
          have hF : F (2 * 1 - 2) = 0 := by norm_num [F]
          have hd : delta c [([x, y] : List ℝ)] = c - (x + y) := by norm_num [delta]
          have hc1 : x + y ≤ c := by simpa using hcap0
          have ha : 0 ≤ alt ([([x, y] : List ℝ)]).flatten := by
            apply alt_nonneg_of_nonneg
            intro z hz
            exact le_of_lt (hpos [x, y] (by simp) z (by simpa using hz))
          rw [hF, hd]
          nlinarith [ha]
      · -- ##### m ≥ 2
        rcases bs with _ | ⟨b0, rest⟩
        · simp only [List.length_nil] at hlen
          omega
        · rw [List.length_cons] at hlen
          have hb0ne : b0 ≠ [] := hne b0 (by simp)
          have hk1 : 1 ≤ b0.length := by
            have := List.length_pos_iff.mpr hb0ne; omega
          have hcap0 : b0.sum ≤ c := CapsOK.head hcaps
          have hcapR : CapsOK (2 * c) rest := CapsOK.tail hcaps
          have hneR : ∀ b ∈ rest, b ≠ [] := fun b hb => hne b (by simp [hb])
          have hposR : ∀ b ∈ rest, ∀ x ∈ b, 0 < x := fun b hb x hx => hpos b (by simp [hb]) x hx
          have hNsplit : b0.length + (rest.map List.length).sum = N := by
            have h := hNlen
            rw [List.map_cons, List.sum_cons] at h
            exact h
          have hposFlatR : ∀ x ∈ rest.flatten, 0 ≤ x := by
            intro x hx
            rw [List.mem_flatten] at hx
            obtain ⟨b, hb, hxb⟩ := hx
            exact le_of_lt (hpos b (by simp [hb]) x hxb)
          have hposFlatb0 : ∀ x ∈ b0, 0 ≤ x := fun x hx => le_of_lt (hpos b0 (by simp) x hx)
          by_cases htop : N = 2 * m
          · -- N = 2m: trivial
            have hF0 : F (2 * m - N) = 0 := by rw [htop, Nat.sub_self]; rfl
            rw [hF0, zero_mul]
            have hd : 0 ≤ delta c (b0 :: rest) :=
              delta_nonneg hc hcaps (fun b hb x hx => le_of_lt (hpos b hb x hx))
            have ha : 0 ≤ alt (b0 :: rest).flatten := by
              apply alt_nonneg_of_nonneg
              intro x hx
              rw [List.mem_flatten] at hx
              obtain ⟨b, hb, hxb⟩ := hx
              exact le_of_lt (hpos b hb x hxb)
            linarith
          · have hNle' : N ≤ 2 * m - 1 := by omega
            have hOuter : ∀ (N' : ℕ), N' ≤ 2 * (m - 1) → ∀ (c' : ℝ), 0 < c' →
                ∀ (bs' : List (List ℝ)), bs'.length = m - 1 → CapsOK c' bs' →
                (∀ b ∈ bs', b ≠ []) → (∀ b ∈ bs', ∀ x ∈ b, 0 < x) →
                (bs'.map List.length).sum = N' →
                F (2 * (m - 1) - N') * c' - delta c' bs' ≤ alt bs'.flatten :=
              fun N' hN' c' hc' bs' hl' hc'' hne' hpos' hNl' =>
                ih (m - 1) (by omega) (by omega) N' hN' c' hc' bs' hl' hc'' hne' hpos' hNl'
            have hInner : ∀ (N' : ℕ), N' < N → ∀ (bs' : List (List ℝ)), bs'.length = m →
                CapsOK c bs' → (∀ b ∈ bs', b ≠ []) → (∀ b ∈ bs', ∀ x ∈ b, 0 < x) →
                (bs'.map List.length).sum = N' →
                F (2 * m - N') * c - delta c bs' ≤ alt bs'.flatten :=
              fun N' hN' bs' hl' hc' hne' hpos' hNl' =>
                ihN N' hN' (by omega) c hc bs' hl' hc' hne' hpos' hNl'
            by_cases hk2 : 2 ≤ b0.length
            · -- #### the first bin has at least two pieces
              have hNR : (rest.map List.length).sum ≤ 2 * (m - 1) := by omega
              have hIH : F (2 * (m - 1) - (rest.map List.length).sum) * (2 * c)
                  - delta (2 * c) rest ≤ alt rest.flatten :=
                hOuter (rest.map List.length).sum hNR (2 * c) (by linarith) rest (by omega)
                  hcapR hneR hposR rfl
              have hlip : alt rest.flatten - b0.sum ≤ alt (b0 :: rest).flatten := by
                have h := alt_append_ge hposFlatR hposFlatb0
                rw [List.flatten_cons]
                rw [← alt_perm (List.perm_append_comm (l₁ := rest.flatten) (l₂ := b0))]
                exact h
              have hde : delta c (b0 :: rest) = delta (2 * c) rest + (c - b0.sum) :=
                delta_cons c b0 rest
              have hFpair : F (2 * m - N) + 1
                  ≤ 2 * F (2 * (m - 1) - (rest.map List.length).sum) := by
                have h := F_pair_le (t := 2 * m - N) (k := b0.length) (by omega) hk2
                have h2 : (2 * m - N) + b0.length - 2
                    = 2 * (m - 1) - (rest.map List.length).sum := by omega
                rwa [h2] at h
              have hdd : 0 ≤ delta (2 * c) rest :=
                delta_nonneg (by linarith) hcapR
                  (fun b hb x hx => le_of_lt (hpos b (by simp [hb]) x hx))
              have h1 : F (2 * m - N) * c - delta c (b0 :: rest)
                  ≤ F (2 * (m - 1) - (rest.map List.length).sum) * (2 * c)
                    - delta (2 * c) rest - b0.sum := by
                rw [hde]
                nlinarith [hFpair, hcap0, hdd, hc]
              linarith [h1, hIH, hlip]
            · -- #### the first bin is a singleton
              have hk1' : b0.length = 1 := by
                rcases Nat.lt_or_ge b0.length 2 with h2 | h2
                · omega
                · exact absurd h2 hk2
              obtain ⟨s, hs⟩ : ∃ s, b0 = [s] := List.length_eq_one_iff.mp hk1'
              rw [hs] at hcap0 hNsplit
              have hs_c : s ≤ c := by simpa using hcap0
              simp only [List.length_cons, List.length_nil] at hNsplit
              by_cases hmin : ∀ x ∈ rest.flatten, s ≤ x
              · -- ##### `s` is a global minimum: peel the first bin
                have hqle : ∀ x ∈ (b0 :: rest).flatten, s ≤ x := by
                  intro x hx
                  rw [hs] at hx
                  simp only [List.flatten_cons, List.cons_append, List.nil_append,
                    List.mem_cons] at hx
                  rcases hx with rfl | hx
                  · exact le_rfl
                  · exact hmin x hx
                exact step_peel hm2 hlen hcaps hc hne hpos hNlen hNle'
                  (i := 0) (b := [s]) (q := s) (by simp [hs]) rfl hqle hs_c hOuter
              · -- ##### some piece is smaller than `s`
                push_neg at hmin
                obtain ⟨q0, hq0mem, hq0lt⟩ := hmin
                have hneFlat : rest.flatten.toFinset.Nonempty := ⟨q0, by simpa using hq0mem⟩
                set q := rest.flatten.toFinset.min' hneFlat with hqdef
                have hqmem : q ∈ rest.flatten := by
                  have h := Finset.min'_mem rest.flatten.toFinset hneFlat
                  simpa using h
                have hqles : ∀ x ∈ rest.flatten, q ≤ x := by
                  intro x hx
                  exact Finset.min'_le _ x (by simpa using hx)
                have hqlt : q < s := by
                  have h := Finset.min'_le (rest.flatten.toFinset) q0 (by simpa using hq0mem)
                  linarith
                have hqc : q ≤ c := by linarith
                have hq0 : 0 ≤ q := by
                  rw [List.mem_flatten] at hqmem
                  obtain ⟨b, hb, hxb⟩ := hqmem
                  exact le_of_lt (hpos b (by simp [hb]) q hxb)
                rw [List.mem_flatten] at hqmem
                obtain ⟨bq, hbqmem, hqbq⟩ := hqmem
                obtain ⟨i, hi, hbi⟩ := List.mem_iff_getElem.mp hbqmem
                have hbi' : (b0 :: rest)[i + 1]? = some bq := by
                  rw [List.getElem?_cons_succ]
                  rw [show rest[i]? = some bq from by rw [← hbi]; exact List.getElem?_eq_getElem hi]
                have hbqle : ∀ x ∈ (b0 :: rest).flatten, q ≤ x := by
                  have he : (b0 :: rest).flatten = ([s] :: rest).flatten := by rw [hs]
                  rw [he]
                  intro x hx
                  simp only [List.flatten_cons, List.cons_append, List.nil_append,
                    List.mem_cons] at hx
                  rcases hx with rfl | hx
                  · linarith
                  · exact hqles x hx
                by_cases hbqlen : bq.length = 1
                · -- ##### `q` sits alone in its bin: peel that bin
                  obtain ⟨q', hq'⟩ : ∃ q', bq = [q'] := List.length_eq_one_iff.mp hbqlen
                  have hq'q : q' = q := by
                    rw [hq'] at hqbq
                    simp only [List.mem_singleton] at hqbq
                    exact hqbq.symm
                  exact step_peel hm2 hlen hcaps hc hne hpos hNlen hNle' hbi'
                    (by rw [hq', hq'q]) hbqle hqc hOuter
                · -- ##### `q` shares its bin with another piece: remove it
                  have hbq2 : 2 ≤ bq.length := by
                    have h1 := List.length_pos_iff.mpr (hneR bq hbqmem)
                    omega
                  exact step_remove hm2 hlen hcaps hc hne hpos hNlen hNle' hbi'
                    hbq2 hqbq hq0 hbqle hqc hInner
