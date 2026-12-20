import Mathlib
import ChallengeDeps
import Submission.Obl.fps_alt
import Submission.Obl.toponly_all_ge
set_option linter.unusedVariables false

/-!
# `Submission.many_cut_three_spread`

Strategy: we prove the general lower bound of the `(LB)` family directly, by strong
induction on `m` with an inner strong induction on the number of pieces `N`:

For `c > 0`, nonempty bins `G j` of positive reals with `(G j).sum ≤ 2^j * c` and at
most `2m` pieces one has `alt (flatten G) ≥ F (2m - N) * c - delta`, where
`F 0 = 0`, `F (t+1) = (2^(t+1) + (-1)^t)/3` and
`delta = (2^m - 1) * c - (flatten G).sum`.

The target is the special case `c = 1/(2^m-1)`, exact bin sums, `N ≤ 2m-1`, combined
with the dictionary `2 * firstPlayerShare = sum + alt` (lib, o034).

Helper declarations live in the namespace `Submission.Obl.many_cut_three_spread`.
-/

namespace Submission.Obl.many_cut_three_spread

open LiuBangXiangYu
open Submission.Obl.push_step_two

noncomputable section

/-! ## The extremal arithmetic function `F` -/

/-- `F 0 = 0` and `F (t+1) = (2^(t+1) + (-1)^t)/3`; `F t = (2^t + (-1)^(t-1))/3` for `t ≥ 1`. -/
def F : ℕ → ℝ
  | 0 => 0
  | (n + 1) => ((2 : ℝ) ^ (n + 1) + (-1 : ℝ) ^ n) / 3

@[simp] lemma F_zero : F 0 = 0 := rfl

lemma F_succ (n : ℕ) : F (n + 1) = ((2 : ℝ) ^ (n + 1) + (-1 : ℝ) ^ n) / 3 := rfl

@[simp] lemma F_one : F 1 = 1 := by norm_num [F_succ]

@[simp] lemma F_two : F 2 = 1 := by norm_num [F_succ]

@[simp] lemma F_three : F 3 = 3 := by norm_num [F_succ]

/-- The recursion `F (t+1) = 2 * F t + (-1)^t`. -/
lemma F_add_one (t : ℕ) : F (t + 1) = 2 * F t + (-1 : ℝ) ^ t := by
  cases t with
  | zero => norm_num [F_succ]
  | succ n =>
      rw [F_succ (n + 1), F_succ n]
      have h : (-1 : ℝ) ^ (n + 1) = -(-1 : ℝ) ^ n := by rw [pow_succ]; ring
      rw [h]
      ring

/-- `1 ≤ F t` for `t ≥ 1`. -/
lemma F_ge_one : ∀ {t : ℕ}, 1 ≤ t → 1 ≤ F t
  | 0, h => by omega
  | 1, _ => by norm_num
  | (n + 2), _ => by
      rw [F_succ (n + 1)]
      have h1 : (4 : ℝ) ≤ (2 : ℝ) ^ (n + 1 + 1) := by
        have e : n + 1 + 1 = (n + 2 : ℕ) := by omega
        rw [e]
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : (-1 : ℝ) ^ (n + 1) = 1 ∨ (-1 : ℝ) ^ (n + 1) = -1 :=
        neg_one_pow_eq_or (R := ℝ) (n + 1)
      rcases h2 with h2 | h2 <;> rw [h2] <;> linarith

/-- `F` is nondecreasing from `1` on. -/
lemma F_mono_succ : ∀ {t : ℕ}, 1 ≤ t → F t ≤ F (t + 1)
  | 0, h => by omega
  | (n + 1), _ => by
      have key : F (n + 2) = 2 * F (n + 1) + (-1 : ℝ) ^ (n + 1) := F_add_one (n + 1)
      have hge : (1 : ℝ) ≤ F (n + 1) := F_ge_one (by omega)
      have hsign : (-1 : ℝ) ^ (n + 1) = 1 ∨ (-1 : ℝ) ^ (n + 1) = -1 :=
        neg_one_pow_eq_or (R := ℝ) (n + 1)
      rcases hsign with h | h <;> rw [key, h] <;> linarith

/-- `F` is nondecreasing on `{1, 2, 3, …}`. -/
lemma F_mono : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → F a ≤ F b
  | a, 0, h1, h2 => by omega
  | a, (b + 1), h1, h2 => by
      rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
      · exact le_rfl
      · have hb : 1 ≤ b := by omega
        have hab : a ≤ b := by omega
        exact le_trans (F_mono (a := a) (b := b) h1 hab) (F_mono_succ hb)

/-- The recurrence `2 * F (t-1) - F t = (-1)^t` for `t ≥ 1`. -/
lemma F_pred (t : ℕ) (h : 1 ≤ t) : 2 * F (t - 1) - F t = (-1 : ℝ) ^ t := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  have hrec : F (n + 1) = 2 * F n + (-1 : ℝ) ^ n := F_add_one n
  have hsign : (-1 : ℝ) ^ (n + 1) = -(-1 : ℝ) ^ n := by rw [pow_succ]; ring
  rw [Nat.add_sub_cancel, hrec, hsign]
  ring


/-! ## Elementary bounds for the alternating sum -/

/-- The alternating sum of a list of nonnegative reals is nonnegative. -/
lemma alt_nonneg' (X : List ℝ) (hX : ∀ x ∈ X, 0 ≤ x) : 0 ≤ alt X := by
  have hS : (sortD X).SortedGE := sortD_sorted X
  have h0 : ∀ x ∈ sortD X, 0 ≤ x := fun x hx => hX x ((sortD_perm X).mem_iff.mp hx)
  exact (altSum_facts (sortD X) hS h0).1

/-- Inserting one nonnegative element into a list of nonnegative reals changes the
alternating sum of the descending sort by at most that element. -/
lemma abs_alt_append_singleton_le (X : List ℝ) (b : ℝ) (hX : ∀ x ∈ X, 0 ≤ x) (hb : 0 ≤ b) :
    |alt (X ++ [b]) - alt X| ≤ b := by
  set S := sortD X with hSdef
  have hS : S.SortedGE := sortD_sorted X
  have h0S : ∀ x ∈ S, 0 ≤ x := fun x hx => hX x ((sortD_perm X).mem_iff.mp hx)
  set U := S.filter (fun x => decide (b ≤ x)) with hUdef
  set V := S.filter (fun x => !decide (b ≤ x)) with hVdef
  have hdec : sortD (X ++ [b]) = U ++ [b] ++ V := sortD_append_singleton_eq X b
  have hsplit : S = U ++ V := by
    have hUp : U.Pairwise (· ≥ ·) := hS.pairwise.filter _
    have hVp : V.Pairwise (· ≥ ·) := hS.pairwise.filter _
    have hsorted : (U ++ V).SortedGE := by
      rw [List.sortedGE_iff_pairwise]
      refine List.pairwise_append.mpr ⟨hUp, hVp, ?_⟩
      intro a ha c hc
      have h1 : b ≤ a := by simpa using (List.mem_filter.mp ha).2
      have h2 : ¬ (b ≤ c) := by simpa using (List.mem_filter.mp hc).2
      linarith
    have hperm : List.Perm (U ++ V) S := List.filter_append_perm (fun x => decide (b ≤ x)) S
    exact (List.Perm.eq_of_sortedGE hsorted hS hperm).symm
  have halt1 : alt (X ++ [b]) = altSum U + (-1 : ℝ) ^ U.length * (b - altSum V) := by
    show altSum (sortD (X ++ [b])) = _
    rw [hdec, altSum_append_insert]
  have halt2 : alt X = altSum U + (-1 : ℝ) ^ U.length * altSum V := by
    show altSum S = _
    rw [hsplit, altSum_append]
  have hV0 : ∀ x ∈ V, 0 ≤ x := fun x hx => h0S x (List.mem_filter.mp hx).1
  have hVp : V.Pairwise (· ≥ ·) := hS.pairwise.filter _
  have hW0 : 0 ≤ altSum V := (altSum_facts V hVp.sortedGE hV0).1
  have hWb : altSum V ≤ b := by
    rcases hVcase : V with _ | ⟨v, vs⟩
    · simp only [hVcase, altSum_nil]; exact hb
    · have hvV : v ∈ V := by rw [hVcase]; simp
      have hv : ¬ (b ≤ v) := by simpa using (List.mem_filter.mp hvV).2
      have h2 := (altSum_facts V hVp.sortedGE hV0).2.1
      rw [hVcase] at h2
      have hhead : (v :: vs).head?.getD 0 = v := by simp
      rw [hhead] at h2
      linarith
  have hdiff : alt (X ++ [b]) - alt X = (-1 : ℝ) ^ U.length * (b - 2 * altSum V) := by
    rw [halt1, halt2]; ring
  rw [hdiff, abs_mul, abs_neg_one_pow, one_mul, abs_le]
  constructor <;> linarith

/-- Adding a list of nonnegative reals to a list of nonnegative reals decreases the
alternating sum of the descending sort by at most the total added mass. -/
lemma alt_append_ge_sub_sum (X B : List ℝ) (hX : ∀ x ∈ X, 0 ≤ x) (hB : ∀ x ∈ B, 0 ≤ x) :
    alt X - B.sum ≤ alt (X ++ B) := by
  induction B generalizing X with
  | nil => simp
  | cons b B ih =>
      have hb : 0 ≤ b := hB b (by simp)
      have hX' : ∀ x ∈ X ++ [b], 0 ≤ x := by
        intro x hx
        rw [List.mem_append] at hx
        rcases hx with h | h
        · exact hX x h
        · rw [List.mem_singleton] at h; subst h; exact hb
      have hB' : ∀ x ∈ B, 0 ≤ x := fun x hx => hB x (List.mem_cons_of_mem _ hx)
      have hstep : alt X - b ≤ alt (X ++ [b]) := by
        have := abs_alt_append_singleton_le X b hX hb
        rw [abs_le] at this
        linarith [this.1]
      have ih' := ih (X ++ [b]) hX' hB'
      have he : X ++ (b :: B) = (X ++ [b]) ++ B := by simp
      rw [he, List.sum_cons]
      linarith

/-- Mapping `x ↦ x * r` scales the alternating sum. -/
lemma altSum_map_mul (L : List ℝ) (r : ℝ) :
    altSum (L.map (fun x => x * r)) = altSum L * r := by
  induction L with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, altSum_cons, ih]; ring

/-- Mapping `x ↦ x * r` (for `r ≥ 0`) scales the alternating sum of the descending sort. -/
lemma alt_map_mul (L : List ℝ) (r : ℝ) (hr : 0 ≤ r) :
    alt (L.map (fun x => x * r)) = alt L * r := by
  show altSum (sortD (L.map (fun x => x * r))) = altSum (sortD L) * r
  have hsorted : ((sortD L).map (fun x => x * r)).SortedGE := by
    rw [List.sortedGE_iff_pairwise]
    exact List.Pairwise.map _ (fun a b hab => by nlinarith)
      (List.sortedGE_iff_pairwise.mp (sortD_sorted L))
  have hperm1 : List.Perm (sortD (L.map (fun x => x * r))) ((sortD L).map (fun x => x * r)) := by
    have hp : List.Perm (sortD (L.map (fun x => x * r))) (L.map (fun x => x * r)) := sortD_perm _
    have hm : List.Perm ((sortD L).map (fun x => x * r)) (L.map (fun x => x * r)) :=
      List.Perm.map _ (sortD_perm L)
    exact hp.trans hm.symm
  have heq : sortD (L.map (fun x => x * r)) = (sortD L).map (fun x => x * r) :=
    List.Perm.eq_of_sortedGE (sortD_sorted _) hsorted hperm1
  rw [heq, altSum_map_mul]

/-- Halving every entry halves the alternating sum. -/
lemma alt_map_div_two (L : List ℝ) : alt (L.map (fun x => x / 2)) = alt L / 2 := by
  have h : L.map (fun x => x / 2) = L.map (fun x => x * (1 / 2 : ℝ)) := by
    congr 1
    ext x
    ring
  rw [h, alt_map_mul L (1 / 2) (by norm_num)]
  ring

/-- Halving every entry halves the sum. -/
lemma sum_map_div_two (L : List ℝ) : (L.map (fun x => x / 2)).sum = L.sum / 2 := by
  have h : L.map (fun x => x / 2) = L.map (fun x => x * (1 / 2 : ℝ)) := by
    congr 1
    ext x
    ring
  rw [h, sum_map_mul]
  ring


/-! ## Splitting and reassembling `List.ofFn` flattenings -/

/-- The flattening of a `List.ofFn` of lists, split at the first block. -/
lemma flatten_ofFn_succ_eq {n : ℕ} (G : Fin (n + 1) → List ℝ) :
    (List.ofFn G).flatten = G 0 ++ (List.ofFn (fun i : Fin n => G i.succ)).flatten := by
  rw [List.ofFn_succ, List.flatten_cons]

/-- Flattening is invariant under a pointwise permutation of the blocks. -/
lemma perm_flatten_ofFn_pointwise : ∀ {n : ℕ} {f g : Fin n → List ℝ},
    (∀ a, List.Perm (f a) (g a)) →
      List.Perm (List.ofFn f).flatten (List.ofFn g).flatten
  | 0, f, g, _ => by simp
  | n + 1, f, g, h => by
      rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons]
      exact (h 0).append (perm_flatten_ofFn_pointwise (fun i => h i.succ))

/-- Moving a list past the first factor of an appended pair. -/
lemma perm_append_middle (a X Y : List ℝ) : List.Perm (a ++ (X ++ Y)) (X ++ (a ++ Y)) := by
  have h : List.Perm ((a ++ X) ++ Y) ((X ++ a) ++ Y) :=
    (List.perm_append_comm (l₁ := a) (l₂ := X)).append_right Y
  rwa [List.append_assoc a X Y, List.append_assoc X a Y] at h

/-- Flattening a `List.ofFn` of pointwise concatenations. -/
lemma flatten_ofFn_append_perm : ∀ {n : ℕ} (f g : Fin n → List ℝ),
    List.Perm (List.ofFn (fun a => f a ++ g a)).flatten
      ((List.ofFn f).flatten ++ (List.ofFn g).flatten)
  | 0, f, g => by simp
  | n + 1, f, g => by
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.flatten_cons,
        List.flatten_cons, List.flatten_cons]
      have ih := flatten_ofFn_append_perm (fun i : Fin n => f i.succ) (fun i : Fin n => g i.succ)
      refine (List.Perm.append_left (f 0 ++ g 0) ih).trans ?_
      rw [List.append_assoc (f 0) (g 0) _, List.append_assoc (f 0) _ (g 0 ++ _)]
      exact List.Perm.append_left (f 0)
        (perm_append_middle (g 0) (List.ofFn (fun i : Fin n => f i.succ)).flatten
          (List.ofFn (fun i : Fin n => g i.succ)).flatten)

/-- The flattening of a `List.ofFn` that is a singleton at one index and empty elsewhere. -/
lemma flatten_ofFn_ite_singleton : ∀ {n : ℕ} (j : Fin n) (q : ℝ),
    (List.ofFn (fun a : Fin n => if a = j then [q] else [])).flatten = [q]
  | 0, j, q => absurd j.isLt (by omega)
  | n + 1, j, q => by
      rw [List.ofFn_succ, List.flatten_cons]
      rcases Fin.eq_zero_or_eq_succ j with h | ⟨j', h⟩
      · subst h
        have hz : (fun i : Fin n => if (Fin.succ i : Fin (n + 1)) = (0 : Fin (n + 1)) then [q] else [])
            = (fun _ => ([] : List ℝ)) := by
          funext i
          rw [if_neg (Fin.succ_ne_zero i)]
        rw [hz]
        simp
      · subst h
        have h0 : (if (0 : Fin (n + 1)) = Fin.succ j' then [q] else []) = ([] : List ℝ) := by
          rw [if_neg]
          exact fun hh => Fin.succ_ne_zero j' hh.symm
        rw [h0, List.nil_append]
        have hfun : (fun i : Fin n => if (Fin.succ i : Fin (n + 1)) = Fin.succ j' then [q] else [])
            = (fun i : Fin n => if i = j' then [q] else []) := by
          funext i
          by_cases h : i = j'
          · subst h; simp
          · rw [if_neg h, if_neg (fun hh => h (Fin.succ_inj.mp hh))]
        rw [hfun]
        exact flatten_ofFn_ite_singleton j' q

/-- Removing the `i`-th entry of block `j` from the flattening: the result is a
permutation of the flattening with that block shortened and the entry moved to the end. -/
lemma perm_flatten_eraseIdx {n : ℕ} (G : Fin n → List ℝ) (j : Fin n) (i : ℕ)
    (hi : i < (G j).length) :
    List.Perm ((List.ofFn G).flatten)
      ((List.ofFn (fun a : Fin n => if a = j then (G j).eraseIdx i else G a)).flatten ++ [(G j)[i]]) := by
  have hpt : ∀ a : Fin n,
      List.Perm (G a) ((if a = j then (G j).eraseIdx i else G a) ++ (if a = j then [(G j)[i]] else [])) := by
    intro a
    by_cases ha : a = j
    · subst ha
      rw [if_pos rfl, if_pos rfl]
      have h1 : List.Perm ((G a)[i] :: (G a).eraseIdx i) (G a) := List.getElem_cons_eraseIdx_perm hi
      have h2 : List.Perm ((G a).eraseIdx i ++ [(G a)[i]]) ((G a)[i] :: (G a).eraseIdx i) :=
        List.perm_append_singleton _ _
      exact (h2.trans h1).symm
    · rw [if_neg ha, if_neg ha, List.append_nil]
  have h1 : List.Perm ((List.ofFn G).flatten)
      ((List.ofFn (fun a => (if a = j then (G j).eraseIdx i else G a) ++
        (if a = j then [(G j)[i]] else []))).flatten) :=
    perm_flatten_ofFn_pointwise hpt
  have h2 : List.Perm
      ((List.ofFn (fun a => (if a = j then (G j).eraseIdx i else G a) ++
        (if a = j then [(G j)[i]] else []))).flatten)
      ((List.ofFn (fun a : Fin n => if a = j then (G j).eraseIdx i else G a)).flatten ++
        (List.ofFn (fun a : Fin n => if a = j then [(G j)[i]] else [])).flatten) :=
    flatten_ofFn_append_perm _ _
  have h3 : (List.ofFn (fun a : Fin n => if a = j then [(G j)[i]] else [])).flatten = [(G j)[i]] :=
    flatten_ofFn_ite_singleton j _
  rw [h3] at h2
  exact h1.trans h2

/-- Swapping the contents of two bins only permutes the flattening. -/
lemma perm_flatten_swap {n : ℕ} (G : Fin (n + 1) → List ℝ) (j : Fin (n + 1)) :
    List.Perm ((List.ofFn (fun i => G (Equiv.swap (0 : Fin (n + 1)) j i))).flatten) ((List.ofFn G).flatten) := by
  have h := Equiv.Perm.ofFn_comp_perm (Equiv.swap (0 : Fin (n + 1)) j) G
  exact h.flatten


/-! ## The statement of the general bound, and the halving of the tail bins -/

/-- The hypotheses on a configuration: nonempty bins of positive reals, each capped by its
geometric value. -/
def Hyp (m : ℕ) (c : ℝ) (G : Fin m → List ℝ) : Prop :=
  (∀ j, G j ≠ []) ∧ (∀ j (x : ℝ), x ∈ G j → 0 < x) ∧
    (∀ j, (G j).sum ≤ (2 : ℝ) ^ (j : ℕ) * c)

/-- The lower-bound conclusion at `m` bins and `N` pieces. -/
def Goal (m : ℕ) (c : ℝ) (N : ℕ) (G : Fin m → List ℝ) : Prop :=
  F (2 * m - N) * c - ((2 : ℝ) ^ m - 1) * c + (List.ofFn G).flatten.sum ≤
    alt (List.ofFn G).flatten

/-- The outer induction hypothesis available at `m` bins: the bound for every smaller
number of bins. -/
def IH (m : ℕ) : Prop :=
  ∀ m' < m, ∀ (c : ℝ), 0 < c → ∀ (G : Fin m' → List ℝ), Hyp m' c G →
    (List.ofFn G).flatten.length ≤ 2 * m' → Goal m' c (List.ofFn G).flatten.length G

/-- The `n` bins above the first one, with every entry halved. -/
def halveTail {n : ℕ} (G : Fin (n + 1) → List ℝ) : Fin n → List ℝ :=
  fun i => (G i.succ).map (fun x => x / 2)

lemma halveTail_ne {n : ℕ} {G : Fin (n + 1) → List ℝ} (hne : ∀ j, G j ≠ []) (i : Fin n) :
    halveTail G i ≠ [] := by
  simp only [halveTail]
  intro h
  exact hne i.succ (List.map_eq_nil_iff.mp h)

lemma halveTail_pos {n : ℕ} {G : Fin (n + 1) → List ℝ} (hpos : ∀ j (x : ℝ), x ∈ G j → 0 < x)
    (i : Fin n) : ∀ x ∈ halveTail G i, 0 < x := by
  intro x hx
  simp only [halveTail] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact half_pos (hpos i.succ y hy)

lemma halveTail_cap {n : ℕ} {c : ℝ} {G : Fin (n + 1) → List ℝ}
    (hcap : ∀ j, (G j).sum ≤ (2 : ℝ) ^ (j : ℕ) * c) (i : Fin n) :
    (halveTail G i).sum ≤ (2 : ℝ) ^ (i : ℕ) * c := by
  simp only [halveTail]
  rw [sum_map_div_two]
  have h := hcap i.succ
  have hval : ((i.succ : Fin (n + 1)) : ℕ) = (i : ℕ) + 1 := rfl
  rw [hval] at h
  have h2 : ((2 : ℝ) ^ ((i : ℕ) + 1) * c) / 2 = (2 : ℝ) ^ (i : ℕ) * c := by
    rw [pow_succ]
    ring
  linarith [h]

lemma halveTail_hyp {n : ℕ} {c : ℝ} {G : Fin (n + 1) → List ℝ} (hG : Hyp (n + 1) c G) :
    Hyp n c (halveTail G) :=
  ⟨halveTail_ne hG.1, fun i => halveTail_pos hG.2.1 i, fun i => halveTail_cap hG.2.2 i⟩

lemma halveTail_flat {n : ℕ} (G : Fin (n + 1) → List ℝ) :
    (List.ofFn (fun i : Fin n => G i.succ)).flatten
      = (List.ofFn (halveTail G)).flatten.map (fun x => x * 2) := by
  have h1 : (List.ofFn (halveTail G)).flatten
      = (List.ofFn (fun i : Fin n => G i.succ)).flatten.map (fun x => x / 2) :=
    flatten_ofFn_map (fun i : Fin n => G i.succ) (fun x => x / 2)
  rw [h1, List.map_map]
  have hcomp : ((fun x => x * 2) ∘ fun x : ℝ => x / 2) = (id : ℝ → ℝ) := by
    funext x
    show x / 2 * 2 = x
    ring
  rw [hcomp, List.map_id]

lemma halveTail_alt {n : ℕ} (G : Fin (n + 1) → List ℝ) :
    alt (List.ofFn (fun i : Fin n => G i.succ)).flatten
      = 2 * alt (List.ofFn (halveTail G)).flatten := by
  rw [halveTail_flat, alt_map_mul _ 2 (by norm_num)]
  ring

lemma halveTail_sum {n : ℕ} (G : Fin (n + 1) → List ℝ) :
    (List.ofFn (fun i : Fin n => G i.succ)).flatten.sum
      = 2 * (List.ofFn (halveTail G)).flatten.sum := by
  rw [halveTail_flat, sum_map_mul]
  ring

lemma halveTail_len {n : ℕ} (G : Fin (n + 1) → List ℝ) :
    (List.ofFn (halveTail G)).flatten.length
      = (List.ofFn (fun i : Fin n => G i.succ)).flatten.length := by
  rw [halveTail_flat, List.length_map]


/-! ## The induction steps -/

/-- The induction step when the first bin has at least two pieces: halve the tail bins,
apply the induction hypothesis there, and control the first bin by the Lipschitz bound. -/
lemma step_two_pieces {n : ℕ} {c : ℝ} (hc : 0 < c) {G : Fin (n + 1) → List ℝ}
    (hG : Hyp (n + 1) c G) (hk : 2 ≤ (G 0).length)
    (hLt : (List.ofFn G).flatten.length < 2 * (n + 1)) (ih : IH (n + 1)) :
    Goal (n + 1) c (List.ofFn G).flatten.length G := by
  obtain ⟨hne, hpos, hcap⟩ := hG
  have hsplit : (List.ofFn G).flatten = G 0 ++ (List.ofFn (fun i : Fin n => G i.succ)).flatten :=
    flatten_ofFn_succ_eq G
  have hsc : (G 0).sum ≤ c := by
    have h := hcap 0
    simpa using h
  -- positivity of all pieces
  have hBpos : ∀ x ∈ G 0, 0 ≤ x := fun x hx => le_of_lt (hpos 0 x hx)
  have hTpos : ∀ x ∈ (List.ofFn (fun i : Fin n => G i.succ)).flatten, 0 ≤ x := by
    intro x hx
    rw [List.mem_flatten] at hx
    obtain ⟨bs, hbs, hxb⟩ := hx
    rw [List.mem_ofFn] at hbs
    obtain ⟨i, rfl⟩ := hbs
    exact le_of_lt (hpos i.succ x hxb)
  -- the induction hypothesis on the halved tail
  have hH : Hyp n c (halveTail G) := halveTail_hyp ⟨hne, hpos, hcap⟩
  have hlen : (List.ofFn G).flatten.length
      = (G 0).length + (List.ofFn (fun i : Fin n => G i.succ)).flatten.length := by
    rw [hsplit]
    simp
  have hNle : (List.ofFn (halveTail G)).flatten.length ≤ 2 * n := by
    rw [halveTail_len]
    omega
  have hih := ih n (by omega) c hc (halveTail G) hH hNle
  rw [Goal] at hih ⊢
  -- notation
  set H := (List.ofFn (halveTail G)).flatten with hHdef
  set TT := (List.ofFn (fun i : Fin n => G i.succ)).flatten with hTTdef
  have hN' : (List.ofFn (halveTail G)).flatten.length = TT.length := halveTail_len G
  -- the Lipschitz bound
  have hlip0 := alt_append_ge_sub_sum (X := TT) (B := G 0) hTpos hBpos
  have hperm : List.Perm ((List.ofFn G).flatten) (TT ++ G 0) := by
    rw [hsplit]; exact List.perm_append_comm
  have hlip : alt (List.ofFn G).flatten ≥ alt TT - (G 0).sum := by
    rw [alt_perm hperm]
    exact hlip0
  have hsumG : (List.ofFn G).flatten.sum = (G 0).sum + TT.sum := by
    rw [hsplit]
    simp [List.sum_append]
  -- arithmetic on the arguments of `F`
  have ht1 : 1 ≤ 2 * n - TT.length := by omega
  have ht2 : (2 * n - TT.length) + 2 - (G 0).length ≤ 2 * n - TT.length := by omega
  have ht3 : 1 ≤ (2 * n - TT.length) + 2 - (G 0).length := by omega
  have harith : 2 * (n + 1) - (List.ofFn G).flatten.length
      = (2 * n - TT.length) + 2 - (G 0).length := by omega
  have hF1 : F ((2 * n - TT.length) + 2 - (G 0).length) ≤ F (2 * n - TT.length) :=
    F_mono ht3 ht2
  have hF2 : 1 ≤ F (2 * n - TT.length) := F_ge_one ht1
  have hkey : 2 * (G 0).sum ≤
      (2 * F (2 * n - TT.length) - F ((2 * n - TT.length) + 2 - (G 0).length) + 1) * c := by
    have h4 : (2 : ℝ) ≤ 2 * F (2 * n - TT.length) -
        F ((2 * n - TT.length) + 2 - (G 0).length) + 1 := by linarith
    have h5 : 2 * (G 0).sum ≤ 2 * c := by linarith
    nlinarith [h4, hc, h5]
  rw [harith, hsumG]
  have halt : alt TT = 2 * alt H := halveTail_alt G
  have hsum : TT.sum = 2 * H.sum := halveTail_sum G
  have hih' : F (2 * n - TT.length) * c - ((2 : ℝ) ^ n - 1) * c + H.sum ≤ alt H := by
    rw [← hN']
    exact hih
  have hpow : ((2 : ℝ) ^ (n + 1) - 1) * c = 2 * ((2 : ℝ) ^ n - 1) * c + c := by
    rw [pow_succ]
    ring
  have hkey2 : 2 * (G 0).sum ≤ 2 * F (2 * n - TT.length) * c -
      F ((2 * n - TT.length) + 2 - (G 0).length) * c + c := by
    nlinarith [hkey]
  linarith [hih', halt, hsum, hlip, hkey2, hpow]


/-- The induction step when the first bin is a single piece `q` that is a global minimum:
the tail is halved and the induction hypothesis applied, and `q` is appended with the exact
minimum rule. -/
lemma step_min {n : ℕ} {c : ℝ} (hc : 0 < c) {G : Fin (n + 1) → List ℝ}
    (hG : Hyp (n + 1) c G) {q : ℝ} (hG0 : G 0 = [q])
    (hmin : ∀ x ∈ (List.ofFn G).flatten, q ≤ x)
    (hLt : (List.ofFn G).flatten.length < 2 * (n + 1)) (ih : IH (n + 1)) :
    Goal (n + 1) c (List.ofFn G).flatten.length G := by
  obtain ⟨hne, hpos, hcap⟩ := hG
  have hsplit : (List.ofFn G).flatten = G 0 ++ (List.ofFn (fun i : Fin n => G i.succ)).flatten :=
    flatten_ofFn_succ_eq G
  have hqpos : 0 ≤ q := by
    have h1 : q ∈ G 0 := by rw [hG0]; simp
    exact le_of_lt (hpos 0 q h1)
  have hqc : q ≤ c := by
    have h := hcap 0
    rw [hG0] at h
    simpa using h
  have hTpos : ∀ x ∈ (List.ofFn (fun i : Fin n => G i.succ)).flatten, 0 ≤ x := by
    intro x hx
    rw [List.mem_flatten] at hx
    obtain ⟨bs, hbs, hxb⟩ := hx
    rw [List.mem_ofFn] at hbs
    obtain ⟨i, rfl⟩ := hbs
    exact le_of_lt (hpos i.succ x hxb)
  have hH : Hyp n c (halveTail G) := halveTail_hyp ⟨hne, hpos, hcap⟩
  have hNle : (List.ofFn (halveTail G)).flatten.length ≤ 2 * n := by
    rw [halveTail_len]
    have h1 : (List.ofFn G).flatten.length
        = (G 0).length + (List.ofFn (fun i : Fin n => G i.succ)).flatten.length := by
      rw [hsplit]; simp
    rw [hG0] at h1
    simp only [List.length_singleton] at h1
    omega
  have hih := ih n (by omega) c hc (halveTail G) hH hNle
  rw [Goal] at hih ⊢
  set H := (List.ofFn (halveTail G)).flatten with hHdef
  set TT := (List.ofFn (fun i : Fin n => G i.succ)).flatten with hTTdef
  have hN' : (List.ofFn (halveTail G)).flatten.length = TT.length := halveTail_len G
  -- `q` is below every entry of the tail
  have hminTT : ∀ x ∈ TT, q ≤ x := by
    intro x hx
    exact hmin x (by rw [hsplit]; exact List.mem_append_right _ hx)
  -- the exact minimum rule
  have hperm : List.Perm ((List.ofFn G).flatten) (TT ++ [q]) := by
    rw [hsplit, hG0]
    exact List.perm_append_comm
  have halt_app : alt (TT ++ [q]) = alt TT + (-1 : ℝ) ^ TT.length * q :=
    Submission.Obl.toponly_all_ge.alt_append_singleton_of_forall_ge hminTT
  have haltG : alt (List.ofFn G).flatten = alt TT + (-1 : ℝ) ^ TT.length * q := by
    rw [alt_perm hperm, halt_app]
  have hsumG : (List.ofFn G).flatten.sum = q + TT.sum := by
    rw [hsplit, hG0]; simp [List.sum_append]
  have hlen : (List.ofFn G).flatten.length = TT.length + 1 := by
    rw [hsplit, hG0]; simp
  have hTle : TT.length ≤ 2 * n := by
    have h := hLt
    rw [hlen] at h
    omega
  have harith : 2 * (n + 1) - (List.ofFn G).flatten.length = (2 * n - TT.length) + 1 := by
    rw [hlen]
    omega
  have hFrec : F ((2 * n - TT.length) + 1) = 2 * F (2 * n - TT.length) + (-1 : ℝ) ^ (2 * n - TT.length) :=
    F_add_one _
  -- the sign arithmetic
  have hsign1 : (-1 : ℝ) ^ (2 * n - TT.length) = 1 ∨ (-1 : ℝ) ^ (2 * n - TT.length) = -1 :=
    neg_one_pow_eq_or (R := ℝ) _
  have hsign2 : (-1 : ℝ) ^ TT.length = 1 ∨ (-1 : ℝ) ^ TT.length = -1 :=
    neg_one_pow_eq_or (R := ℝ) _
  have hpar : (-1 : ℝ) ^ (2 * n - TT.length) * (-1 : ℝ) ^ TT.length = 1 := by
    rw [← pow_add]
    have h : 2 * n - TT.length + TT.length = 2 * n := by omega
    rw [h]
    exact Even.neg_one_pow ⟨n, by ring⟩
  rw [harith, hsumG, haltG, hFrec]
  have halt : alt TT = 2 * alt H := halveTail_alt G
  have hsum : TT.sum = 2 * H.sum := halveTail_sum G
  have hih' : F (2 * n - TT.length) * c - ((2 : ℝ) ^ n - 1) * c + H.sum ≤ alt H := by
    rw [← hN']
    exact hih
  have hpow : ((2 : ℝ) ^ (n + 1) - 1) * c = 2 * ((2 : ℝ) ^ n - 1) * c + c := by
    rw [pow_succ]; ring
  rcases hsign1 with hs1 | hs1 <;> rcases hsign2 with hs2 | hs2
  · rw [hs1, hs2] at hpar ⊢
    nlinarith [hih', halt, hsum, hpow, hqpos, hc]
  · rw [hs1, hs2] at hpar
    norm_num at hpar
  · rw [hs1, hs2] at hpar
    norm_num at hpar
  · rw [hs1, hs2] at hpar ⊢
    nlinarith [hih', halt, hsum, hpow, hqpos, hqc, hc]


/-- The induction step when the first bin is a single piece and the total number of pieces is
even: the first bin is controlled by the Lipschitz bound and the tail by the induction
hypothesis (the extra `c` of the geometric step pays for `2 * s - c`). -/
lemma step_one_even {n : ℕ} {c : ℝ} (hc : 0 < c) {G : Fin (n + 1) → List ℝ}
    (hG : Hyp (n + 1) c G) (hk1 : (G 0).length = 1)
    (hLt : (List.ofFn G).flatten.length < 2 * (n + 1))
    (hEven : Even (List.ofFn G).flatten.length) (ih : IH (n + 1)) :
    Goal (n + 1) c (List.ofFn G).flatten.length G := by
  obtain ⟨hne, hpos, hcap⟩ := hG
  have hsplit : (List.ofFn G).flatten = G 0 ++ (List.ofFn (fun i : Fin n => G i.succ)).flatten :=
    flatten_ofFn_succ_eq G
  have hsc : (G 0).sum ≤ c := by
    have h := hcap 0
    simpa using h
  have hBpos : ∀ x ∈ G 0, 0 ≤ x := fun x hx => le_of_lt (hpos 0 x hx)
  have hTpos : ∀ x ∈ (List.ofFn (fun i : Fin n => G i.succ)).flatten, 0 ≤ x := by
    intro x hx
    rw [List.mem_flatten] at hx
    obtain ⟨bs, hbs, hxb⟩ := hx
    rw [List.mem_ofFn] at hbs
    obtain ⟨i, rfl⟩ := hbs
    exact le_of_lt (hpos i.succ x hxb)
  have hH : Hyp n c (halveTail G) := halveTail_hyp ⟨hne, hpos, hcap⟩
  have hNle : (List.ofFn (halveTail G)).flatten.length ≤ 2 * n := by
    rw [halveTail_len]
    have h1 : (List.ofFn G).flatten.length
        = (G 0).length + (List.ofFn (fun i : Fin n => G i.succ)).flatten.length := by
      rw [hsplit]; simp
    rw [hk1] at h1
    omega
  have hih := ih n (by omega) c hc (halveTail G) hH hNle
  rw [Goal] at hih ⊢
  set H := (List.ofFn (halveTail G)).flatten with hHdef
  set TT := (List.ofFn (fun i : Fin n => G i.succ)).flatten with hTTdef
  have hN' : (List.ofFn (halveTail G)).flatten.length = TT.length := halveTail_len G
  have hlip0 := alt_append_ge_sub_sum (X := TT) (B := G 0) hTpos hBpos
  have hperm : List.Perm ((List.ofFn G).flatten) (TT ++ G 0) := by
    rw [hsplit]; exact List.perm_append_comm
  have hlip : alt (List.ofFn G).flatten ≥ alt TT - (G 0).sum := by
    rw [alt_perm hperm]
    exact hlip0
  have hsumG : (List.ofFn G).flatten.sum = (G 0).sum + TT.sum := by
    rw [hsplit]
    simp
  have hlen : (List.ofFn G).flatten.length = (G 0).length + TT.length := by
    rw [hsplit]; simp
  have hTle : TT.length ≤ 2 * n := by
    have h := hLt
    rw [hlen, hk1] at h
    omega
  have hTodd : Odd TT.length := by
    have h := hEven
    rw [hlen, hk1] at h
    obtain ⟨r, hr⟩ := h
    exact ⟨r - 1, by omega⟩
  have harith : 2 * (n + 1) - (List.ofFn G).flatten.length = (2 * n - TT.length) + 1 := by
    rw [hlen, hk1]
    omega
  have hFrec : F ((2 * n - TT.length) + 1) = 2 * F (2 * n - TT.length) + (-1 : ℝ) ^ (2 * n - TT.length) :=
    F_add_one _
  have hpar : (-1 : ℝ) ^ (2 * n - TT.length) * (-1 : ℝ) ^ TT.length = 1 := by
    rw [← pow_add]
    have h : 2 * n - TT.length + TT.length = 2 * n := by omega
    rw [h]
    exact Even.neg_one_pow ⟨n, by ring⟩
  have hsign2 : (-1 : ℝ) ^ TT.length = -1 := hTodd.neg_one_pow
  have hsign1 : (-1 : ℝ) ^ (2 * n - TT.length) = -1 := by
    rw [hsign2] at hpar
    linarith
  rw [harith, hsumG, hFrec, hsign1]
  have halt : alt TT = 2 * alt H := halveTail_alt G
  have hsum : TT.sum = 2 * H.sum := halveTail_sum G
  have hih' : F (2 * n - TT.length) * c - ((2 : ℝ) ^ n - 1) * c + H.sum ≤ alt H := by
    rw [← hN']
    exact hih
  have hpow : ((2 : ℝ) ^ (n + 1) - 1) * c = 2 * ((2 : ℝ) ^ n - 1) * c + c := by
    rw [pow_succ]; ring
  have hs0 : 0 ≤ (G 0).sum := sum_nonneg_of_forall hBpos
  nlinarith [hih', halt, hsum, hlip, hpow, hs0, hsc, hc]


/-- The induction step when a smallest piece sits in a bin with at least two pieces: remove it,
observe that the flattening of the new configuration plus the removed piece is the old one, and
apply the inner induction hypothesis (one fewer piece, same bins). -/
lemma step_remove {m : ℕ} {c : ℝ} (hc : 0 < c) {G : Fin m → List ℝ} (hG : Hyp m c G)
    {j : Fin m} {i : ℕ} (hi : i < (G j).length) (hj2 : 2 ≤ (G j).length)
    (hqmin : ∀ x ∈ (List.ofFn G).flatten, (G j)[i] ≤ x)
    (hLt : (List.ofFn G).flatten.length < 2 * m)
    (hOdd : Odd (List.ofFn G).flatten.length)
    (ihInner : ∀ N' < (List.ofFn G).flatten.length, N' ≤ 2 * m → ∀ (G' : Fin m → List ℝ),
      (List.ofFn G').flatten.length = N' → Hyp m c G' → Goal m c N' G') :
    Goal m c (List.ofFn G).flatten.length G := by
  obtain ⟨hne, hpos, hcap⟩ := hG
  set q : ℝ := (G j)[i] with hqdef
  set G' : Fin m → List ℝ := fun a => if a = j then (G j).eraseIdx i else G a with hG'def
  have hG'apply : ∀ a, G' a = if a = j then (G j).eraseIdx i else G a := fun a => rfl
  have hqmem : q ∈ G j := List.getElem_mem hi
  have hqpos : 0 < q := hpos j q hqmem
  have hperm : List.Perm ((List.ofFn G).flatten) ((List.ofFn G').flatten ++ [q]) := by
    have h := perm_flatten_eraseIdx G j i hi
    simpa only [q, G'] using h
  -- hypotheses for the new configuration
  have hlenj : ((G j).eraseIdx i).length = (G j).length - 1 := List.length_eraseIdx_of_lt hi
  have hsumj : ((G j).eraseIdx i).sum = (G j).sum - q := by
    have hp := List.getElem_cons_eraseIdx_perm hi
    have hs := hp.sum_eq
    simp only [List.sum_cons] at hs
    rw [hqdef]
    linarith
  have hG'hyp : Hyp m c G' := by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      by_cases ha : a = j
      · rw [ha] at ⊢
        rw [hG'apply j, if_pos rfl]
        intro hnil
        rw [hnil] at hlenj
        simp at hlenj
        omega
      · rw [hG'apply a, if_neg ha]
        exact hne a
    · intro a x hx
      by_cases ha : a = j
      · rw [ha] at hx
        rw [hG'apply j, if_pos rfl] at hx
        exact hpos j x (List.mem_of_mem_eraseIdx hx)
      · rw [hG'apply a, if_neg ha] at hx
        exact hpos a x hx
    · intro a
      by_cases ha : a = j
      · rw [ha] at ⊢
        rw [hG'apply j, if_pos rfl, hsumj]
        have hqle : q ≤ (G j).sum := le_sum_of_mem (fun y hy => le_of_lt (hpos j y hy)) hqmem
        linarith [hcap j]
      · rw [hG'apply a, if_neg ha]
        exact hcap a
  -- lengths, sums, minimum
  have hlen2 : (List.ofFn G).flatten.length = (List.ofFn G').flatten.length + 1 := by
    have h := hperm.length_eq
    simpa using h
  have hlen' : (List.ofFn G').flatten.length = (List.ofFn G).flatten.length - 1 := by omega
  have hsum' : (List.ofFn G').flatten.sum = (List.ofFn G).flatten.sum - q := by
    have h := hperm.sum_eq
    simp only [List.sum_append, List.sum_singleton] at h
    linarith
  have hqmin' : ∀ x ∈ (List.ofFn G').flatten, q ≤ x := by
    intro x hx
    exact hqmin x (hperm.mem_iff.mpr (List.mem_append_left _ hx))
  have halt : alt (List.ofFn G).flatten
      = alt (List.ofFn G').flatten + (-1 : ℝ) ^ ((List.ofFn G').flatten.length) * q := by
    rw [alt_perm hperm, Submission.Obl.toponly_all_ge.alt_append_singleton_of_forall_ge hqmin']
  -- the inner induction hypothesis
  have hNlt : (List.ofFn G').flatten.length < (List.ofFn G).flatten.length := by omega
  have hgoal := ihInner ((List.ofFn G').flatten.length) hNlt (by omega) G' rfl hG'hyp
  rw [Goal] at hgoal ⊢
  have harith : 2 * m - (List.ofFn G').flatten.length
      = (2 * m - (List.ofFn G).flatten.length) + 1 := by omega
  rw [harith] at hgoal
  have hsign : (-1 : ℝ) ^ ((List.ofFn G').flatten.length) = 1 := by
    obtain ⟨k, hk⟩ := hOdd
    have h2 : (List.ofFn G').flatten.length = 2 * k := by omega
    rw [h2]
    exact Even.neg_one_pow ⟨k, by ring⟩
  have ht : 1 ≤ 2 * m - (List.ofFn G).flatten.length := by omega
  have hmono := F_mono_succ ht
  have hmonoc : F (2 * m - (List.ofFn G).flatten.length) * c
      ≤ F (2 * m - (List.ofFn G).flatten.length + 1) * c :=
    mul_le_mul_of_nonneg_right hmono (le_of_lt hc)
  rw [halt, hsign]
  linarith [hgoal, hsum', hmonoc]


/-- The induction step when a smallest piece `q` is alone in its bin: swap the contents of
bins `0` and `j`, which only permutes the flattening and keeps the caps valid, and apply the
global-minimum step. -/
lemma step_swap {n : ℕ} {c : ℝ} (hc : 0 < c) {G : Fin (n + 1) → List ℝ}
    (hG : Hyp (n + 1) c G) {j : Fin (n + 1)} (hj : j ≠ 0) {q : ℝ} (hGj : G j = [q])
    (hqmin : ∀ x ∈ (List.ofFn G).flatten, q ≤ x)
    (hLt : (List.ofFn G).flatten.length < 2 * (n + 1)) (ih : IH (n + 1)) :
    Goal (n + 1) c (List.ofFn G).flatten.length G := by
  obtain ⟨hne, hpos, hcap⟩ := hG
  set Gs : Fin (n + 1) → List ℝ := fun i => G (Equiv.swap (0 : Fin (n + 1)) j i) with hGsdef
  have hperm : List.Perm ((List.ofFn Gs).flatten) ((List.ofFn G).flatten) :=
    perm_flatten_swap G j
  have hqpos : 0 < q := by
    have hmem : q ∈ G j := by rw [hGj]; simp
    exact hpos j q hmem
  -- `q` is at most every entry of bin `0`, hence at most `c`
  have hqc : q ≤ c := by
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil (G 0) (hne 0)
    have hqy : q ≤ y :=
      hqmin y (by rw [flatten_ofFn_succ_eq G]; exact List.mem_append_left _ hy)
    have hy0 : 0 ≤ y := le_of_lt (hpos 0 y hy)
    have hyle : y ≤ (G 0).sum := le_sum_of_mem (fun z hz => le_of_lt (hpos 0 z hz)) hy
    have hcap0 : (G 0).sum ≤ c := by simpa using hcap 0
    linarith
  -- the swapped configuration satisfies the hypotheses
  have hGs_hyp : Hyp (n + 1) c Gs := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact hne _
    · intro i x hx
      exact hpos _ x hx
    · intro i
      show (G (Equiv.swap (0 : Fin (n + 1)) j i)).sum ≤ (2 : ℝ) ^ (i : ℕ) * c
      by_cases hi0 : i = 0
      · subst hi0
        rw [Equiv.swap_apply_left, hGj]
        simpa using hqc
      · by_cases hij : i = j
        · rw [hij] at ⊢
          rw [Equiv.swap_apply_right]
          have hj1 : 1 ≤ (j : ℕ) := by
            have hne0 : (j : ℕ) ≠ 0 := by
              intro h
              exact hj (Fin.ext (by simpa using h))
            omega
          have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (j : ℕ) := by
            calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
              _ ≤ (2 : ℝ) ^ (j : ℕ) := pow_le_pow_right₀ (by norm_num) hj1
          have hsc : (G 0).sum ≤ c := by simpa using hcap 0
          nlinarith [h2, hsc, hc]
        · rw [Equiv.swap_apply_of_ne_of_ne hi0 hij]
          exact hcap i
  have hGs0 : Gs 0 = [q] := by
    show G (Equiv.swap (0 : Fin (n + 1)) j 0) = [q]
    rw [Equiv.swap_apply_left, hGj]
  have hqminGs : ∀ x ∈ (List.ofFn Gs).flatten, q ≤ x := by
    intro x hx
    exact hqmin x (hperm.mem_iff.mp hx)
  have hLtGs : (List.ofFn Gs).flatten.length < 2 * (n + 1) := by
    rw [hperm.length_eq]
    exact hLt
  have hgoal := step_min hc hGs_hyp hGs0 hqminGs hLtGs ih
  rw [Goal] at hgoal ⊢
  have hlen : (List.ofFn Gs).flatten.length = (List.ofFn G).flatten.length := hperm.length_eq
  have hsum : (List.ofFn Gs).flatten.sum = (List.ofFn G).flatten.sum := hperm.sum_eq
  have halt : alt (List.ofFn Gs).flatten = alt (List.ofFn G).flatten := alt_perm hperm
  rw [hlen, hsum, halt] at hgoal
  exact hgoal


/-! ## The main induction -/

/-- A nonempty list of reals has a least element. -/
lemma exists_min_of_ne_nil : ∀ {l : List ℝ}, l ≠ [] → ∃ q ∈ l, ∀ x ∈ l, q ≤ x
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, fun x hx => by
      rw [show x = a from by simpa using hx]⟩
  | a :: b :: t, _ => by
      obtain ⟨q, hq, hqmin⟩ := exists_min_of_ne_nil (l := b :: t) (by simp)
      rcases le_or_gt q a with h | h
      · exact ⟨q, by simp [hq], fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact h
          · exact hqmin x hx⟩
      · exact ⟨a, by simp, fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact le_rfl
          · exact le_trans (le_of_lt h) (hqmin x hx)⟩

/-- The lower bound with the outer induction hypothesis available. -/
theorem general_bound (m : ℕ) (ih : IH m) :
    ∀ (c : ℝ), 0 < c → ∀ (G : Fin m → List ℝ), Hyp m c G →
      (List.ofFn G).flatten.length ≤ 2 * m → Goal m c (List.ofFn G).flatten.length G := by
  intro c hc G hG hNle
  have key : ∀ N : ℕ, N ≤ 2 * m → ∀ (G : Fin m → List ℝ), (List.ofFn G).flatten.length = N →
      Hyp m c G → Goal m c N G := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ihN =>
      intro hN2m G hGN hG
      rw [Goal, ← hGN]
      rcases eq_or_lt_of_le hN2m with hEq | hLt
      · -- the maximal number of pieces: the bound is the trivial `alt ≥ 0`
        rw [hGN, hEq, Nat.sub_self, F_zero]
        have hsumle : (List.ofFn G).flatten.sum ≤ ((2 : ℝ) ^ m - 1) * c := by
          rw [Submission.Obl.toponly_all_ge.sum_flatten_ofFn]
          have h2 : Finset.univ.sum (fun j : Fin m => (G j).sum) ≤
              Finset.univ.sum (fun j : Fin m => (2 : ℝ) ^ (j : ℕ) * c) :=
            Finset.sum_le_sum (fun j _ => hG.2.2 j)
          calc Finset.univ.sum (fun j : Fin m => (G j).sum)
              ≤ Finset.univ.sum (fun j : Fin m => (2 : ℝ) ^ (j : ℕ) * c) := h2
            _ = ((2 : ℝ) ^ m - 1) * c := by
                rw [← Finset.sum_mul, Submission.Obl.toponly_all_ge.geom_sum_two_fin]
        have haltnn : 0 ≤ alt (List.ofFn G).flatten := by
          apply alt_nonneg'
          intro x hx
          rw [List.mem_flatten] at hx
          obtain ⟨l, hl, hxl⟩ := hx
          rw [List.mem_ofFn] at hl
          obtain ⟨j, rfl⟩ := hl
          exact le_of_lt (hG.2.1 j x hxl)
        linarith
      · -- fewer than the maximal number of pieces
        have hLt' : (List.ofFn G).flatten.length < 2 * m := by rw [hGN]; exact hLt
        rcases m with _ | n
        · omega
        · by_cases hk2 : 2 ≤ (G 0).length
          · exact step_two_pieces hc hG hk2 hLt' ih
          · have hk1 : (G 0).length = 1 := by
              have hpos0 : 0 < (G 0).length := List.length_pos_iff.mpr (hG.1 0)
              omega
            obtain ⟨s, hs⟩ := List.length_eq_one_iff.mp hk1
            by_cases hmin : ∀ x ∈ (List.ofFn G).flatten, s ≤ x
            · exact step_min hc hG hs hmin hLt' ih
            · -- the first bin's piece is not the global minimum
              push_neg at hmin
              obtain ⟨x0, hx0mem, hx0lt⟩ := hmin
              have hflne : (List.ofFn G).flatten ≠ [] := by
                intro h
                rw [h] at hx0mem
                simp at hx0mem
              obtain ⟨q, hqmem, hqmin⟩ := exists_min_of_ne_nil hflne
              have hqs : q < s := lt_of_le_of_lt (hqmin x0 hx0mem) hx0lt
              obtain ⟨l, hl, hql⟩ := List.mem_flatten.mp hqmem
              obtain ⟨j, hjl⟩ := List.mem_ofFn.mp hl
              rw [← hjl] at hql
              have hj : j ≠ 0 := by
                rintro rfl
                rw [hs] at hql
                simp only [List.mem_singleton] at hql
                linarith
              rcases Nat.even_or_odd N with hEven | hOdd
              · have hEven' : Even (List.ofFn G).flatten.length := by rw [hGN]; exact hEven
                exact step_one_even hc hG hk1 hLt' hEven' ih
              · by_cases hj1 : (G j).length = 1
                · obtain ⟨q', hq'⟩ := List.length_eq_one_iff.mp hj1
                  have hGj : G j = [q] := by
                    rw [hq'] at hql ⊢
                    simp only [List.mem_singleton] at hql
                    rw [hql]
                  exact step_swap hc hG hj hGj hqmin hLt' ih
                · have hj2 : 2 ≤ (G j).length := by
                    have hposj : 0 < (G j).length := List.length_pos_iff.mpr (hG.1 j)
                    omega
                  obtain ⟨i, hi, hqi⟩ := List.mem_iff_getElem.mp hql
                  have hqmin' : ∀ x ∈ (List.ofFn G).flatten, (G j)[i] ≤ x := by
                    rw [hqi]
                    exact hqmin
                  have hOddN : Odd (List.ofFn G).flatten.length := by rw [hGN]; exact hOdd
                  refine step_remove hc hG hi hj2 hqmin' hLt' hOddN ?_
                  intro N' hN' hN'2m G' hG'N' hG'hyp
                  exact ihN N' (by rw [← hGN]; exact hN') hN'2m G' hG'N' hG'hyp
  exact key _ (by omega) G rfl hG

/-- The general lower bound for every number of bins. -/
theorem core : ∀ (m : ℕ) (c : ℝ), 0 < c → ∀ (G : Fin m → List ℝ), Hyp m c G →
    (List.ofFn G).flatten.length ≤ 2 * m → Goal m c (List.ofFn G).flatten.length G := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
      intro c hc G hG hN
      exact general_bound m ih c hc G hG hN


/-- The closed form `F t = (2^t + (-1)^(t-1))/3` for `t ≥ 1`. -/
lemma F_eq_formula (t : ℕ) (h : 1 ≤ t) : F t = ((2 : ℝ) ^ t + (-1 : ℝ) ^ (t - 1)) / 3 := by
  obtain ⟨k, hk⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  rw [hk, F_succ, Nat.add_sub_cancel]

end

end Submission.Obl.many_cut_three_spread

open Submission.Obl.many_cut_three_spread

/-! ## The frozen target -/

theorem Submission.many_cut_three_spread : ∀ (m : ℕ), 0 < m → ∀ (G : Fin m → List ℝ), (∀ (j : Fin m), (G j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m - 1)) → (∀ (j : Fin m) (x : ℝ), x ∈ G j → 0 < x) → (List.ofFn G).flatten.length ≤ 2 * m - 1 → (∀ (j : Fin m), (j : ℕ) = m - 1 → 3 ≤ (G j).length) → (∃ (j : Fin m), (j : ℕ) < m - 1 ∧ 2 ≤ (G j).length) → ¬ (((List.ofFn (fun j : Fin m => (G j).length)).take (m - 1)).sum = m) ∧ ¬ (((List.ofFn (fun j : Fin m => (G j).length)).take (m - 1)).sum = m + 1) → (∀ (j : Fin m), (j : ℕ) = m - 1 → 4 ≤ (G j).length) → (∃ (j : Fin m), (j : ℕ) < m - 2 ∧ 2 ≤ (G j).length) → (∀ (m' : ℕ), 0 < m' → m' < m → ∀ (G' : Fin m' → List ℝ), (∀ (j : Fin m'), (G' j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m' - 1)) → (∀ (j : Fin m') (x : ℝ), x ∈ G' j → 0 < x) → (List.ofFn G').flatten.length ≤ 2 * m' - 1 → (1 + ((2 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length) + (-1 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length - 1)) / (3 * ((2 : ℝ) ^ m' - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G').flatten) → (1 + ((2 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length) + (-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length - 1)) / (3 * ((2 : ℝ) ^ m - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
  intro m hm G hsum hpos hN h3 hcut hne3 h4 hspread hIH
  set c : ℝ := 1 / ((2 : ℝ) ^ m - 1) with hcdef
  have hDpos : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by
    have h2 : (1 : ℝ) < (2 : ℝ) ^ m := one_lt_pow₀ (by norm_num) (by omega)
    linarith
  have hcpos : 0 < c := by rw [hcdef]; positivity
  have hHyp : Hyp m c G := by
    refine ⟨?_, hpos, ?_⟩
    · intro j hnil
      have h := hsum j
      rw [hnil] at h
      simp at h
      have hpos' : (0 : ℝ) < (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m - 1) :=
        div_pos (by positivity) hDpos
      linarith
    · intro j
      have heq : (G j).sum = (2 : ℝ) ^ (j : ℕ) * c := by
        rw [hsum j, hcdef, div_eq_mul_inv, one_div]
      rw [heq]
  have hNle : (List.ofFn G).flatten.length ≤ 2 * m := le_trans hN (Nat.sub_le _ _)
  have hgoal := core m c hcpos G hHyp hNle
  rw [Goal] at hgoal
  have hsumG : (List.ofFn G).flatten.sum = 1 := by
    rw [Submission.Obl.toponly_all_ge.sum_flatten_ofFn]
    calc Finset.univ.sum (fun j : Fin m => (G j).sum)
        = Finset.univ.sum (fun j : Fin m => (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m - 1)) :=
          Finset.sum_congr rfl (fun j _ => hsum j)
      _ = (Finset.univ.sum (fun j : Fin m => (2 : ℝ) ^ (j : ℕ))) / ((2 : ℝ) ^ m - 1) := by
          rw [Finset.sum_div]
      _ = 1 := by
          rw [Submission.Obl.toponly_all_ge.geom_sum_two_fin]
          exact div_self (ne_of_gt hDpos)
  have hdc : ((2 : ℝ) ^ m - 1) * c = 1 := by
    rw [hcdef]
    field_simp
  rw [hsumG, hdc] at hgoal
  have hfps := Submission.Obl.push_step_two.two_mul_firstPlayerShare (List.ofFn G).flatten
  rw [hsumG] at hfps
  have ht : 1 ≤ 2 * m - (List.ofFn G).flatten.length := by omega
  have hFval : F (2 * m - (List.ofFn G).flatten.length) * c
      = ((2 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length) +
          (-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length - 1)) / (3 * ((2 : ℝ) ^ m - 1)) := by
    rw [F_eq_formula _ ht, hcdef]
    field_simp
  rw [hFval] at hgoal
  linarith [hgoal, hfps]
