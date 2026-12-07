import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.push_extremal`

Extremal configuration: for every `m` and every budget `C ≤ m - 1` of cuts there
is a partition of the `m` geometric bins (bin `j` has total `2^j / (2^m - 1)`)
into exactly `m + C` pieces, in which every bin except the largest is a
singleton and whose first-player share is
`(1 + (2^(m-C) + (-1)^(m-C-1))/(3 (2^m - 1)))/2`.

The construction leaves bins `0, …, m-2` uncut and cuts the largest bin (bin
`m-1`, total `2^(m-1) c`) into the pieces
`2^(m-2)c, 2^(m-3)c, …, 2^(m-C-1)c, 2^(m-C-1)c`.

The value is computed by writing the sorted piece list as a multiset: it
consists of pairs at the levels `2^(m-2), …, 2^(m-C)`, a triple at
`2^(m-C-1)` and the descending staircase below.  The pairs cancel in the
alternating sum, the triple and the staircase contribute
`(2^(m-C) + (-1)^(m-C-1))/(3 (2^m - 1))`.
-/

namespace Submission.Obl.push_extremal

noncomputable section

open LiuBangXiangYu

/-! ## The geometric weights -/

/-- `pw m k` is the `k`-th geometric piece length `2^k / (2^m - 1)`. -/
def pw (m k : ℕ) : ℝ := (2 : ℝ) ^ k / ((2 : ℝ) ^ m - 1)

lemma two_pow_sub_one_pos (m : ℕ) (hm : 0 < m) : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by
  have h : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
    have h1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ m :=
      pow_le_pow_right₀ (a := (2 : ℝ)) (m := 1) (n := m) (by norm_num) (by omega)
    simpa using h1
  linarith

lemma pw_pos (m k : ℕ) (hm : 0 < m) : 0 < pw m k :=
  div_pos (pow_pos (by norm_num) k) (two_pow_sub_one_pos m hm)

lemma pw_mono (m : ℕ) (hm : 0 < m) {a b : ℕ} (hab : a ≤ b) : pw m a ≤ pw m b := by
  unfold pw
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hab)
    (le_of_lt (two_pow_sub_one_pos m hm))

lemma sum_map_div (l : List ℕ) (f : ℕ → ℝ) (D : ℝ) :
    (l.map (fun k => f k / D)).sum = (l.map f).sum / D := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, add_div]

lemma two_pow_succ_add (k : ℕ) : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k + (2 : ℝ) ^ k := by
  rw [pow_succ]; ring

lemma sum_map_pw (m : ℕ) (l : List ℕ) :
    (l.map (pw m)).sum = (l.map (fun k => (2 : ℝ) ^ k)).sum / ((2 : ℝ) ^ m - 1) := by
  show (l.map (fun k => (2 : ℝ) ^ k / ((2 : ℝ) ^ m - 1))).sum = _
  rw [sum_map_div]

lemma sum_range_pow (n : ℕ) :
    ((List.range n).map (fun k => (2 : ℝ) ^ k)).sum = (2 : ℝ) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih,
      List.map_singleton, List.sum_singleton, pow_succ]
    ring

/-! ## The alternating sum and the even-position sum

`firstPlayerShare L` is the sum of the entries of `L.mergeSort (· ≥ ·)` in even
positions.  For any list `l`, that sum `es l` satisfies
`2 * es l = l.sum + altSum l`, where `altSum` is the alternating sum with signs
starting with `+`. -/

/-- The alternating sum of a list: `a₀ - a₁ + a₂ - …`. -/
def altSum : List ℝ → ℝ
  | [] => 0
  | a :: l => a - altSum l

/-- Sum of the entries of `l` at the (0-indexed) even positions. -/
def es (l : List ℝ) : ℝ :=
  ((l.zipIdx.filter (fun p : ℝ × ℕ => decide (p.2 % 2 = 0))).map (fun p => p.1)).sum

lemma altSum_cons (a : ℝ) (l : List ℝ) : altSum (a :: l) = a - altSum l := rfl

lemma altSum_pair (a : ℝ) (l : List ℝ) : altSum (a :: a :: l) = altSum l := by
  rw [altSum_cons, altSum_cons]; ring

lemma altSum_map_mul_left (c : ℝ) (l : List ℝ) :
    altSum (l.map (fun x => c * x)) = c * altSum l := by
  induction l with
  | nil => simp [altSum]
  | cons a l ih => rw [List.map_cons, altSum_cons, altSum_cons, ih]; ring

lemma es_cons_cons (a b : ℝ) (l : List ℝ) : es (a :: b :: l) = a + es l := by
  have h2 : List.zipIdx l 2
      = (List.zipIdx l 0).map (Prod.map id (fun x : ℕ => x + 2)) :=
    (List.map_snd_add_zipIdx_eq_zipIdx (l := l) (n := 2) (k := 0)).symm
  have h1 : List.zipIdx (b :: l) 1
      = (b, 1) :: (List.zipIdx l 0).map (Prod.map id (fun x : ℕ => x + 2)) := by
    rw [List.zipIdx_cons, show (1 : ℕ) + 1 = 2 from rfl, h2]
  simp only [es]
  rw [List.zipIdx_cons, h1]
  rw [List.filter_cons_of_pos (by simp), List.filter_cons_of_neg (by simp), List.filter_map]
  have hfilter : List.filter
        ((fun p : ℝ × ℕ => decide (p.2 % 2 = 0)) ∘ Prod.map id (fun x : ℕ => x + 2))
        (List.zipIdx l 0)
      = List.filter (fun p : ℝ × ℕ => decide (p.2 % 2 = 0)) (List.zipIdx l 0) := by
    apply List.filter_congr
    rintro ⟨x, k⟩ _
    show decide (((Prod.map id (fun x : ℕ => x + 2)) (x, k)).2 % 2 = 0) = decide (k % 2 = 0)
    rw [show (Prod.map id (fun x : ℕ => x + 2)) (x, k) = (x, k + 2) from rfl]
    rw [show (k + 2) % 2 = k % 2 by omega]
  rw [hfilter]
  simp only [List.map_cons, List.sum_cons]
  have hfst : ((fun p : ℝ × ℕ => p.1) ∘ Prod.map id (fun x : ℕ => x + 2)) = (fun p : ℝ × ℕ => p.1) := by
    funext p
    rcases p with ⟨x, k⟩
    rfl
  rw [List.map_map, hfst]

lemma es_eq_alt : ∀ l : List ℝ, 2 * es l = l.sum + altSum l
  | [] => by simp [es, altSum]
  | [a] => by simp only [es, altSum, List.zipIdx_cons, List.zipIdx_nil, List.filter_cons_of_pos,
      List.filter_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.singleton_append, decide_true, if_true]; ring
  | a :: b :: l => by
    have ih : 2 * es l = l.sum + altSum l := es_eq_alt l
    have hrec : es (a :: b :: l) = a + es l := es_cons_cons a b l
    rw [hrec, List.sum_cons, List.sum_cons, altSum_cons, altSum_cons]
    linarith

lemma firstPlayerShare_eq_es (L : List ℝ) :
    firstPlayerShare L = es (L.mergeSort (fun a b : ℝ => decide (a ≥ b))) := rfl

lemma two_mul_firstPlayerShare (L : List ℝ) :
    2 * firstPlayerShare L
      = L.sum + altSum (L.mergeSort (fun a b : ℝ => decide (a ≥ b))) := by
  rw [firstPlayerShare_eq_es, es_eq_alt]
  rw [(List.mergeSort_perm L (fun a b : ℝ => decide (a ≥ b))).sum_eq]

/-- The descending list `2^(n-1), 2^(n-2), …, 2, 1` (n terms). -/
def stairR (n : ℕ) : List ℝ := (List.range n).reverse.map (fun k => (2 : ℝ) ^ k)

lemma stairR_succ (n : ℕ) : stairR (n + 1) = (2 : ℝ) ^ n :: stairR n := by
  simp [stairR, List.range_succ, List.map_append]

lemma altSum_stairR (n : ℕ) (hn : 1 ≤ n) :
    3 * altSum (stairR n) = (2 : ℝ) ^ n + (-1 : ℝ) ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with hn0 | hpos
    · subst hn0
      norm_num [stairR, altSum]
    · have ihk : 3 * altSum (stairR n) = (2 : ℝ) ^ n + (-1 : ℝ) ^ (n - 1) := ih hpos
      have h1 : n + 1 - 1 = n := by omega
      have e4 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ']
      have e5 : (-1 : ℝ) ^ n = -((-1 : ℝ) ^ (n - 1)) := by
        conv_lhs => rw [show n = (n - 1) + 1 from by omega]
        rw [pow_succ]
        ring
      rw [stairR_succ, altSum_cons, h1, e4, e5]
      linarith [ihk]

/-! ## The upper part of the largest bin

`topExps m C` is the list of exponents of the pieces the largest bin is cut
into: `[m-1]` for `C = 0`, and each further cut splits the smallest current
piece `2^(m-C-1)` into two pieces `2^(m-C-2)`. -/

def topExps (m : ℕ) : ℕ → List ℕ
  | 0 => [m - 1]
  | (C + 1) => (m - 2) :: topExps (m - 1) C

lemma length_topExps (m C : ℕ) (hC : C ≤ m - 1) : (topExps m C).length = C + 1 := by
  induction C generalizing m with
  | zero => simp [topExps]
  | succ C ih =>
    have hm : 2 ≤ m := by omega
    simp only [topExps, List.length_cons]
    rw [ih (m - 1) (by omega)]

lemma sum_topExps (m C : ℕ) (hC : C ≤ m - 1) :
    ((topExps m C).map (fun k => (2 : ℝ) ^ k)).sum = (2 : ℝ) ^ (m - 1) := by
  induction C generalizing m with
  | zero => simp [topExps]
  | succ C ih =>
    have hm : 2 ≤ m := by omega
    simp only [topExps, List.map_cons, List.sum_cons]
    rw [ih (m - 1) (by omega)]
    rw [show m - 1 - 1 = m - 2 from by omega]
    have h2 : (2 : ℝ) ^ (m - 1) = (2 : ℝ) ^ (m - 2) + (2 : ℝ) ^ (m - 2) := by
      conv_lhs => rw [show m - 1 = (m - 2) + 1 from by omega]
      exact two_pow_succ_add (m - 2)
    linarith

/-! ## The flat list of exponents

`E m C` is the list of exponents of all the pieces, in the order in which they
appear in `(List.ofFn G').flatten`: the singletons of bins `0, …, m-2` followed
by the pieces of the largest bin. -/

def E (m C : ℕ) : List ℕ := List.range (m - 1) ++ topExps m C

/-! ## The sorted list of exponents

`Sexp m C` is the exponent list of the same multiset, sorted decreasingly.  It
is defined recursively: for `C = 0` it is the staircase `m-1, …, 0`, and each
cut adds a new top pair `(m-2, m-2)` while reducing `m` by one. -/

def Sexp (m : ℕ) : ℕ → List ℕ
  | 0 => (List.range m).reverse
  | (C + 1) => (m - 2) :: (m - 2) :: Sexp (m - 1) C

lemma Sexp_max (C N : ℕ) (hC : C ≤ N - 1) : ∀ b ∈ Sexp N C, b ≤ N - 1 := by
  induction C generalizing N with
  | zero =>
    intro b hb
    simp only [Sexp, List.mem_reverse, List.mem_range] at hb
    omega
  | succ C ih =>
    intro b hb
    have hN : 2 ≤ N := by omega
    simp only [Sexp, List.mem_cons] at hb
    rcases hb with rfl | rfl | hb
    · omega
    · omega
    · have := ih (N - 1) (by omega) b hb
      omega

lemma Sexp_pairwise (C m : ℕ) (hC : C ≤ m - 1) : (Sexp m C).Pairwise (· ≥ ·) := by
  induction C generalizing m with
  | zero =>
    simp only [Sexp]
    rw [List.pairwise_reverse]
    exact List.Pairwise.imp (fun {_ _} h => le_of_lt h) (List.sortedLT_range m).pairwise
  | succ C ih =>
    have hm : 2 ≤ m := by omega
    simp only [Sexp]
    rw [List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, ?_, ih (m - 1) (by omega)⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · omega
      · have := Sexp_max C (m - 1) (by omega) b hb
        omega
    · intro b hb
      have := Sexp_max C (m - 1) (by omega) b hb
      omega

lemma sum_Sexp (m C : ℕ) (hC : C ≤ m - 1) :
    ((Sexp m C).map (fun k => (2 : ℝ) ^ k)).sum = (2 : ℝ) ^ m - 1 := by
  induction C generalizing m with
  | zero =>
    simp only [Sexp]
    rw [List.map_reverse, List.sum_reverse, sum_range_pow]
  | succ C ih =>
    have hm : 2 ≤ m := by omega
    simp only [Sexp, List.map_cons, List.sum_cons]
    rw [ih (m - 1) (by omega)]
    have h2 : (2 : ℝ) ^ (m - 1) = (2 : ℝ) ^ (m - 2) + (2 : ℝ) ^ (m - 2) := by
      conv_lhs => rw [show m - 1 = (m - 2) + 1 from by omega]
      exact two_pow_succ_add (m - 2)
    have h3 : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1) + (2 : ℝ) ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 from by omega]
      exact two_pow_succ_add (m - 1)
    linarith

lemma altSum_Sexp (m N C : ℕ) (hm : 0 < m) (hN : 1 ≤ N) (hC : C ≤ N - 1) :
    altSum ((Sexp N C).map (pw m))
      = ((2 : ℝ) ^ (N - C) + (-1 : ℝ) ^ (N - C - 1)) / (3 * ((2 : ℝ) ^ m - 1)) := by
  have hD : ((2 : ℝ) ^ m - 1) ≠ 0 := (two_pow_sub_one_pos m hm).ne'
  induction C generalizing N with
  | zero =>
    simp only [Sexp]
    have hmap : ((List.range N).reverse.map (pw m))
        = (stairR N).map (fun x => x / ((2 : ℝ) ^ m - 1)) := by
      simp [stairR, pw, List.map_map, Function.comp_def]
    rw [hmap]
    rw [show (fun x : ℝ => x / ((2 : ℝ) ^ m - 1))
        = (fun x => ((2 : ℝ) ^ m - 1)⁻¹ * x) from by
      funext x; rw [div_eq_inv_mul]]
    rw [altSum_map_mul_left]
    have hs : altSum (stairR N) = ((2 : ℝ) ^ N + (-1 : ℝ) ^ (N - 1)) / 3 := by
      have h := altSum_stairR N hN
      linarith
    rw [hs]
    simp only [div_eq_mul_inv, mul_inv_rev]
    rw [show N - 0 = N from by omega]
    ring
  | succ C ih =>
    have hN : 2 ≤ N := by omega
    simp only [Sexp, List.map_cons]
    rw [altSum_pair]
    rw [ih (N - 1) (by omega) (by omega)]
    rw [show N - 1 - C = N - (C + 1) from by omega]

/-- Splitting the largest bin one more time is a permutation with a new top pair. -/
lemma E_peel (n C : ℕ) (hn : 1 ≤ n) :
    (E (n + 1) (C + 1)).Perm ((n - 1) :: (n - 1) :: E n C) := by
  have h1 : n + 1 - 2 = n - 1 := by omega
  have h2 : n + 1 - 1 = n := by omega
  have h3 : List.range n = List.range (n - 1) ++ [n - 1] := by
    conv_lhs => rw [show n = (n - 1) + 1 from by omega]
    rw [List.range_succ]
  have hp : (List.range (n - 1) ++ [n - 1, n - 1]).Perm
      ([n - 1, n - 1] ++ List.range (n - 1)) := List.perm_append_comm
  unfold E
  simp only [h2, topExps, h1]
  rw [h3, List.append_assoc]
  simpa only [List.singleton_append, List.cons_append, List.append_assoc, List.nil_append] using
    hp.append_right (topExps n C)

/-- `Sexp` is a permutation of `E`: the sorted multiset is the flat multiset. -/
lemma E_perm_Sexp (C m : ℕ) (hm : 1 ≤ m) (hC : C ≤ m - 1) : (E m C).Perm (Sexp m C) := by
  induction C generalizing m with
  | zero =>
    have h3 : List.range m = List.range (m - 1) ++ [m - 1] := by
      conv_lhs => rw [show m = (m - 1) + 1 from by omega]
      rw [List.range_succ]
    simp only [E, topExps, Sexp]
    rw [← h3]
    exact (List.reverse_perm (List.range m)).symm
  | succ C ih =>
    have hm : 2 ≤ m := by omega
    have hpeel := E_peel (m - 1) C (by omega)
    rw [show m - 1 + 1 = m from by omega, show m - 1 - 1 = m - 2 from by omega] at hpeel
    exact hpeel.trans (((ih (m - 1) (by omega) (by omega)).cons (m - 2)).cons (m - 2))

/-! ## The merge sort of the flat list -/

lemma Sexp_map_pairwise (m C : ℕ) (hm : 0 < m) (hC : C ≤ m - 1) :
    ((Sexp m C).map (pw m)).Pairwise (· ≥ ·) :=
  (Sexp_pairwise C m hC).map (pw m) (fun a b hab => pw_mono m hm hab)

lemma mergeSort_E (m C : ℕ) (hm : 0 < m) (hC : C ≤ m - 1) :
    ((E m C).map (pw m)).mergeSort (fun a b : ℝ => decide (a ≥ b))
      = (Sexp m C).map (pw m) := by
  have hperm : ((E m C).map (pw m)).Perm ((Sexp m C).map (pw m)) :=
    (E_perm_Sexp C m (by omega) hC).map (pw m)
  have hpair : ((Sexp m C).map (pw m)).Pairwise (· ≥ ·) :=
    Sexp_map_pairwise m C hm hC
  refine List.Perm.eq_of_pairwise' (List.pairwise_mergeSort' (fun a b : ℝ => a ≥ b) _) hpair ?_
  exact (List.mergeSort_perm _ _).trans hperm

/-! ## The construction -/

/-- The extremal configuration: bins `0, …, m-2` are singletons, the largest
bin is cut according to `topExps`. -/
def mkG (m C : ℕ) : Fin m → List ℝ := fun j =>
  if (j : ℕ) < m - 1 then [pw m (j : ℕ)] else (topExps m C).map (pw m)

lemma mkG_of_lt (m C : ℕ) {j : Fin m} (hj : (j : ℕ) < m - 1) :
    mkG m C j = [pw m (j : ℕ)] := by
  simp [mkG, hj]

lemma mkG_of_not_lt (m C : ℕ) {j : Fin m} (hj : ¬ (j : ℕ) < m - 1) :
    mkG m C j = (topExps m C).map (pw m) := by
  simp [mkG, hj]

lemma ofFn_val_eq_map_range {α : Type*} : ∀ (n : ℕ) (f : ℕ → α),
    List.ofFn (fun i : Fin n => f i.val) = (List.range n).map f
  | 0, f => by simp
  | n + 1, f => by
    rw [List.ofFn_succ]
    have h : (fun i : Fin n => f (Fin.succ i).val)
        = (fun i : Fin n => (fun k => f (k + 1)) i.val) := by
      funext i
      simp [Fin.val_succ]
    rw [h, ofFn_val_eq_map_range n (fun k => f (k + 1))]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl

lemma ofFn_mkG_succ (n C : ℕ) :
    (List.ofFn (mkG (n + 1) C)).flatten = (E (n + 1) C).map (pw (n + 1)) := by
  rw [List.ofFn_eq_map, List.finRange_succ_last, List.map_append, List.flatten_append]
  have h1 : ((List.finRange n).map Fin.castSucc).map (mkG (n + 1) C)
      = (List.finRange n).map (fun i : Fin n => [pw (n + 1) (i : ℕ)]) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    simp [mkG, Fin.val_castSucc, i.isLt]
  rw [h1]
  have h2 : ((List.finRange n).map (fun i : Fin n => [pw (n + 1) (i : ℕ)])).flatten
      = (List.range n).map (pw (n + 1)) := by
    have h3 : ((List.finRange n).map (fun i : Fin n => [pw (n + 1) (i : ℕ)])).flatten
        = (List.finRange n).map (fun i : Fin n => pw (n + 1) (i : ℕ)) := by
      show (List.finRange n).flatMap (fun i : Fin n => [pw (n + 1) (i : ℕ)]) = _
      rw [← List.map_eq_flatMap]
    rw [h3]
    change (List.ofFn id).map (fun i : Fin n => pw (n + 1) (i : ℕ)) = _
    rw [← List.ofFn_comp']
    exact ofFn_val_eq_map_range n (fun k => pw (n + 1) k)
  rw [h2]
  rw [List.map_singleton, List.flatten_singleton, mkG_of_not_lt]
  · rw [E, List.map_append, show (n + 1) - 1 = n from by omega]
  · simp

/-! ## The main theorem -/

end

end Submission.Obl.push_extremal

noncomputable section

open Submission.Obl.push_extremal

theorem Submission.push_extremal : ∀ (m C : ℕ), 0 < m → C ≤ m - 1 → ∃ (G' : Fin m → List ℝ), (∀ (j : Fin m), (G' j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m - 1)) ∧ (∀ (j : Fin m) (x : ℝ), x ∈ G' j → 0 < x) ∧ (List.ofFn G').flatten.length = m + C ∧ (∀ (j : Fin m), (j : ℕ) < m - 1 → (G' j).length = 1) ∧ LiuBangXiangYu.firstPlayerShare (List.ofFn G').flatten = (1 + ((2 : ℝ) ^ (m - C) + (-1 : ℝ) ^ (m - C - 1)) / (3 * ((2 : ℝ) ^ m - 1))) / 2 := by
  intro m C hm hC
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  have hCn : C ≤ n := by omega
  have hD : (0 : ℝ) < (2 : ℝ) ^ (n + 1) - 1 := two_pow_sub_one_pos (n + 1) (by omega)
  refine ⟨mkG (n + 1) C, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : (j : ℕ) < (n + 1) - 1
    · rw [mkG_of_lt _ _ hj, List.sum_singleton]
      rfl
    · have hj' : (j : ℕ) = n := by
        have h := j.isLt
        omega
      rw [mkG_of_not_lt _ _ hj]
      show (((topExps (n + 1) C).map (fun k => (2 : ℝ) ^ k / ((2 : ℝ) ^ (n + 1) - 1))).sum)
          = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ (n + 1) - 1)
      rw [sum_map_div, sum_topExps (n + 1) C (by omega), hj']
      rw [show n + 1 - 1 = n from by omega]
  · intro j x hx
    by_cases hj : (j : ℕ) < (n + 1) - 1
    · rw [mkG_of_lt _ _ hj] at hx
      rw [List.mem_singleton] at hx
      rw [hx]
      exact pw_pos (n + 1) _ (by omega)
    · rw [mkG_of_not_lt _ _ hj] at hx
      obtain ⟨k, _, hk⟩ := List.mem_map.mp hx
      rw [← hk]
      exact pw_pos (n + 1) _ (by omega)
  · rw [ofFn_mkG_succ n C, List.length_map, E, List.length_append, List.length_range,
      length_topExps (n + 1) C (by omega)]
    omega
  · intro j hj
    rw [mkG_of_lt _ _ hj]
    simp
  · have hL : (List.ofFn (mkG (n + 1) C)).flatten = (E (n + 1) C).map (pw (n + 1)) :=
      ofFn_mkG_succ n C
    have hperm : ((Sexp (n + 1) C).map (pw (n + 1))).Perm
        ((E (n + 1) C).map (pw (n + 1))) :=
      ((E_perm_Sexp C (n + 1) (by omega) (by omega)).map (pw (n + 1))).symm
    have hsumS : ((Sexp (n + 1) C).map (pw (n + 1))).sum = 1 := by
      rw [sum_map_pw, sum_Sexp (n + 1) C (by omega)]
      exact div_self hD.ne'
    have hsumE : ((E (n + 1) C).map (pw (n + 1))).sum = 1 := by
      rw [← hperm.sum_eq, hsumS]
    have halt : altSum ((Sexp (n + 1) C).map (pw (n + 1)))
        = ((2 : ℝ) ^ (n + 1 - C) + (-1 : ℝ) ^ (n + 1 - C - 1)) /
            (3 * ((2 : ℝ) ^ (n + 1) - 1)) :=
      altSum_Sexp (n + 1) (n + 1) C (by omega) (by omega) (by omega)
    have hmerge := mergeSort_E (n + 1) C (by omega) (by omega)
    have hfun := two_mul_firstPlayerShare ((List.ofFn (mkG (n + 1) C)).flatten)
    rw [hL, hmerge, hsumE, halt] at hfun
    rw [hL]
    linarith


end
