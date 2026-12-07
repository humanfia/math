import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

/-!
# `Submission.push_step_uncut`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.push_step_uncut`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/push_step_uncut/`
belong to this obligation.
-/

namespace Submission.Obl.push_step_uncut

noncomputable section

open LiuBangXiangYu

/-! ## Generic list lemmas -/

lemma sum_flatten_list : ∀ (l : List (List ℝ)), l.flatten.sum = (l.map List.sum).sum
  | [] => by simp
  | a :: t => by
      rw [List.flatten_cons, List.sum_append, List.map_cons, List.sum_cons,
        sum_flatten_list t]

lemma sum_nonneg_list : ∀ (l : List ℝ), (∀ x ∈ l, 0 ≤ x) → 0 ≤ l.sum
  | [], _ => by simp
  | a :: t, h => by
      rw [List.sum_cons]
      have h1 : 0 ≤ a := h a (by simp)
      have h2 : 0 ≤ t.sum := sum_nonneg_list t (fun x hx => h x (by simp [hx]))
      linarith

lemma le_sum_of_mem : ∀ (l : List ℝ), (∀ x ∈ l, 0 ≤ x) → ∀ y ∈ l, y ≤ l.sum
  | [], _, y, hy => by simp at hy
  | a :: t, h, y, hy => by
      rw [List.sum_cons]
      rcases List.mem_cons.mp hy with rfl | hy
      · have h2 : 0 ≤ t.sum := sum_nonneg_list t (fun x hx => h x (by simp [hx]))
        linarith
      · have ih := le_sum_of_mem t (fun x hx => h x (by simp [hx])) y hy
        have h1 : 0 ≤ a := h a (by simp)
        linarith

lemma sum_perm {l₁ l₂ : List ℝ} (h : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [List.sum_cons, ih]
  | swap x y l => simp [List.sum_cons]; ring
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- The flattening of a list of singletons is the list of their entries. -/
lemma flatten_ofFn_singleton : ∀ (k : ℕ) (f : Fin k → ℝ),
    (List.ofFn (fun j : Fin k => [f j])).flatten = List.ofFn f
  | 0, f => by simp
  | k + 1, f => by
      rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_cons,
        List.flatten_nil, List.append_nil]
      have hcast : (List.ofFn (fun i : Fin k => [f i.castSucc])).flatten
          = List.ofFn (fun i : Fin k => f i.castSucc) := flatten_ofFn_singleton k _
      rw [hcast, List.ofFn_succ', List.concat_eq_append]

/-! ## Sums at even and odd positions -/

/-- Sum of the entries of `L` at even positions (0-indexed). -/
def evSum (L : List ℝ) : ℝ :=
  ((L.zipIdx.filter (fun p => p.2 % 2 = 0)).map (fun p => p.1)).sum

/-- Sum of the entries of `L` at odd positions (0-indexed). -/
def odSum (L : List ℝ) : ℝ :=
  ((L.zipIdx.filter (fun p => p.2 % 2 = 1)).map (fun p => p.1)).sum

lemma firstPlayerShare_eq (L : List ℝ) :
    firstPlayerShare L = evSum (L.mergeSort (· ≥ ·)) := rfl

lemma parity_succ_zero (j : ℕ) : ((j + 1) % 2 = 0) ↔ (j % 2 = 1) := by omega

lemma parity_succ_one (j : ℕ) : ((j + 1) % 2 = 1) ↔ (j % 2 = 0) := by omega

lemma filter_shift_zero (l : List (ℝ × ℕ)) :
    ((l.map (fun p : ℝ × ℕ => (p.1, p.2 + 1))).filter (fun p : ℝ × ℕ => p.2 % 2 = 0)).map
        (fun p => p.1)
      = ((l.filter (fun p : ℝ × ℕ => p.2 % 2 = 1)).map (fun p => p.1)) := by
  rw [List.filter_map]
  have hcongr : l.filter ((fun p : ℝ × ℕ => p.2 % 2 = 0) ∘ (fun p : ℝ × ℕ => (p.1, p.2 + 1)))
      = l.filter (fun p : ℝ × ℕ => p.2 % 2 = 1) := by
    apply List.filter_congr
    intro p _
    obtain ⟨u, v⟩ := p
    exact decide_eq_decide.mpr (parity_succ_zero v)
  rw [hcongr, List.map_map]
  rfl

lemma filter_shift_one (l : List (ℝ × ℕ)) :
    ((l.map (fun p : ℝ × ℕ => (p.1, p.2 + 1))).filter (fun p : ℝ × ℕ => p.2 % 2 = 1)).map
        (fun p => p.1)
      = ((l.filter (fun p : ℝ × ℕ => p.2 % 2 = 0)).map (fun p => p.1)) := by
  rw [List.filter_map]
  have hcongr : l.filter ((fun p : ℝ × ℕ => p.2 % 2 = 1) ∘ (fun p : ℝ × ℕ => (p.1, p.2 + 1)))
      = l.filter (fun p : ℝ × ℕ => p.2 % 2 = 0) := by
    apply List.filter_congr
    intro p _
    obtain ⟨u, v⟩ := p
    exact decide_eq_decide.mpr (parity_succ_one v)
  rw [hcongr, List.map_map]
  rfl

lemma evSum_cons (a : ℝ) (t : List ℝ) : evSum (a :: t) = a + odSum t := by
  have hshift : t.zipIdx (0 + 1)
      = (t.zipIdx 0).map (fun p : ℝ × ℕ => (p.1, p.2 + 1)) := by
    rw [List.zipIdx_succ]
  simp only [evSum, odSum]
  rw [List.zipIdx_cons, hshift]
  rw [List.filter_cons_of_pos (p := fun p : ℝ × ℕ => p.2 % 2 = 0) (by simp)]
  rw [List.map_cons, List.sum_cons]
  simpa using congrArg List.sum (filter_shift_zero (t.zipIdx 0))

lemma odSum_cons (a : ℝ) (t : List ℝ) : odSum (a :: t) = evSum t := by
  have hshift : t.zipIdx (0 + 1)
      = (t.zipIdx 0).map (fun p : ℝ × ℕ => (p.1, p.2 + 1)) := by
    rw [List.zipIdx_succ]
  simp only [evSum, odSum]
  rw [List.zipIdx_cons, hshift]
  rw [List.filter_cons_of_neg (p := fun p : ℝ × ℕ => p.2 % 2 = 1) (by simp)]
  simpa using congrArg List.sum (filter_shift_one (t.zipIdx 0))

lemma evSum_add_odSum : ∀ (L : List ℝ), evSum L + odSum L = L.sum
  | [] => by simp [evSum, odSum]
  | a :: t => by
      rw [evSum_cons, odSum_cons, List.sum_cons]
      have ih := evSum_add_odSum t
      linarith

lemma diff_cons_cons (a b : ℝ) (t : List ℝ) :
    evSum (a :: b :: t) - odSum (a :: b :: t) = a - b + (evSum t - odSum t) := by
  simp only [evSum_cons, odSum_cons]
  ring

/-- For a non-increasing list of nonnegative reals, the difference of the even and odd
position sums is between `0` and the head. -/
lemma diff_bounds : ∀ (t : List ℝ), (∀ x ∈ t, 0 ≤ x) → t.Pairwise (· ≥ ·) →
    0 ≤ evSum t - odSum t ∧ evSum t - odSum t ≤ t.head?.getD 0
  | [], _, _ => by simp [evSum, odSum]
  | [b], hb, _ => by
      have hb0 : 0 ≤ b := hb b (by simp)
      have h1 : evSum [b] = b := by rw [evSum_cons]; simp [odSum]
      have h2 : odSum [b] = 0 := by rw [odSum_cons]; simp [evSum]
      constructor
      · rw [h1, h2]; simpa using hb0
      · rw [h1, h2]; simp
  | b :: c :: u, hb, hp => by
      have hb0 : 0 ≤ b := hb b (by simp)
      have hbc : b ≥ c := (List.pairwise_cons.mp hp).1 c (by simp)
      have hc0 : 0 ≤ c := hb c (by simp)
      have hp' : (c :: u).Pairwise (· ≥ ·) := (List.pairwise_cons.mp hp).2
      have hu0 : ∀ x ∈ u, 0 ≤ x := fun x hx => hb x (by simp [hx])
      have hpu : u.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hp').2
      have ih := diff_bounds u hu0 hpu
      have hhead : u.head?.getD 0 ≤ c := by
        cases u with
        | nil => simpa using hc0
        | cons z t => simpa using (List.pairwise_cons.mp hp').1 z (by simp)
      have hrec := diff_cons_cons b c u
      constructor
      · rw [hrec]; linarith [ih.1, ih.2, hhead]
      · simp only [List.head?_cons, Option.getD_some]
        rw [hrec]; linarith [ih.1, ih.2, hhead]

/-! ## `firstPlayerShare` is invariant under permutation -/

lemma firstPlayerShare_perm {l₁ l₂ : List ℝ} (h : l₁.Perm l₂) :
    firstPlayerShare l₁ = firstPlayerShare l₂ := by
  have hp : (l₁.mergeSort (· ≥ ·)).Perm (l₂.mergeSort (· ≥ ·)) :=
    (List.mergeSort_perm l₁ _).trans (h.trans (List.mergeSort_perm l₂ _).symm)
  have heq : l₁.mergeSort (· ≥ ·) = l₂.mergeSort (· ≥ ·) :=
    List.Perm.eq_of_pairwise' (List.pairwise_mergeSort' (· ≥ ·) l₁)
      (List.pairwise_mergeSort' (· ≥ ·) l₂) hp
  rw [firstPlayerShare_eq, firstPlayerShare_eq, heq]

/-! ## Merging a maximal element -/

lemma mergeSort_cons_of_forall_le {M : List ℝ} {a : ℝ} (h : ∀ y ∈ M, y ≤ a) :
    (a :: M).mergeSort (· ≥ ·) = a :: M.mergeSort (· ≥ ·) := by
  obtain ⟨l₁, l₂, h1, h2, h3⟩ :=
    List.mergeSort_cons (le := (· ≥ ·)) (fun x y z hxy hyz => by
      have h1 : x ≥ y := of_decide_eq_true hxy
      have h2 : y ≥ z := of_decide_eq_true hyz
      exact decide_eq_true (by linarith))
      (fun x y => by
        rcases le_total y x with hxy | hxy
        · rw [Bool.or_eq_true]; exact Or.inl (decide_eq_true hxy)
        · rw [Bool.or_eq_true]; exact Or.inr (decide_eq_true hxy)) a M
  have hnil : l₁ = [] := by
    cases l₁ with
    | nil => rfl
    | cons b bs =>
      exfalso
      have hb : b ∈ M.mergeSort (· ≥ ·) := by
        rw [h2]
        exact List.mem_append_left _ (by simp)
      have hbM : b ∈ M := (List.mergeSort_perm M _).mem_iff.mp hb
      have hba : b ≤ a := h b hbM
      have h3' := h3 b (by simp)
      have h3'' : ¬ (a ≥ b) := by simpa using h3'
      linarith
  have h2' : M.mergeSort (· ≥ ·) = l₂ := by rw [h2, hnil, List.nil_append]
  rw [h1, hnil, List.nil_append, ← h2']

/-- Key lower bound: if `M` consists of nonnegative reals bounded by `D < a`, then the first
player's share of `a :: M` is at least `(sum + a - D)/2`. -/
lemma fPS_ge_of_le {M : List ℝ} {a D : ℝ}
    (hM0 : ∀ y ∈ M, 0 ≤ y) (hMD : ∀ y ∈ M, y ≤ D) (hD0 : 0 ≤ D) (hDa : D < a) :
    ((a :: M).sum + a - D) / 2 ≤ firstPlayerShare (a :: M) := by
  have hsplit : (a :: M).mergeSort (· ≥ ·) = a :: M.mergeSort (· ≥ ·) :=
    mergeSort_cons_of_forall_le (fun y hy => le_of_lt (lt_of_le_of_lt (hMD y hy) hDa))
  have hfps : firstPlayerShare (a :: M) = a + odSum (M.mergeSort (· ≥ ·)) := by
    rw [firstPlayerShare_eq, hsplit, evSum_cons]
  have hqperm : (M.mergeSort (· ≥ ·)).Perm M := List.mergeSort_perm M _
  have hqsorted : (M.mergeSort (· ≥ ·)).Pairwise (· ≥ ·) := List.pairwise_mergeSort' _ M
  have hq0 : ∀ y ∈ M.mergeSort (· ≥ ·), 0 ≤ y := fun y hy => hM0 y (hqperm.mem_iff.mp hy)
  have hqD : ∀ y ∈ M.mergeSort (· ≥ ·), y ≤ D := fun y hy => hMD y (hqperm.mem_iff.mp hy)
  have hsumq : (M.mergeSort (· ≥ ·)).sum = M.sum := sum_perm hqperm
  have hbounds := diff_bounds (M.mergeSort (· ≥ ·)) hq0 hqsorted
  have hhead : (M.mergeSort (· ≥ ·)).head?.getD 0 ≤ D := by
    cases hMq : M.mergeSort (· ≥ ·) with
    | nil => simpa using hD0
    | cons b t =>
        have hb : b ≤ D := hqD b (by rw [hMq]; simp)
        simpa [hMq] using hb
  have hsum' := evSum_add_odSum (M.mergeSort (· ≥ ·))
  rw [hfps, List.sum_cons]
  linarith [hbounds.1, hbounds.2, hsum', hsumq, hhead]

/-! ## The geometric staircase -/

/-- `geoList c k = [2^(k-1)/c, 2^(k-2)/c, ..., 1/c]`. -/
def geoList (c : ℝ) : ℕ → List ℝ
  | 0 => []
  | n + 1 => (2 : ℝ) ^ n / c :: geoList c n

lemma geoList_le (c : ℝ) (hc : 0 ≤ c) : ∀ (k : ℕ) (y : ℝ), y ∈ geoList c k → y ≤ (2 : ℝ) ^ k / c
  | 0, y, hy => by simp [geoList] at hy
  | k + 1, y, hy => by
      rw [geoList] at hy
      have hmono : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := by
        rw [pow_succ]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
      rcases List.mem_cons.mp hy with rfl | hy
      · exact div_le_div_of_nonneg_right hmono hc
      · exact le_trans (geoList_le c hc k y hy) (div_le_div_of_nonneg_right hmono hc)

lemma geoList_pairwise (c : ℝ) (hc : 0 ≤ c) : ∀ k, (geoList c k).Pairwise (· ≥ ·)
  | 0 => by simp [geoList]
  | k + 1 => by
      rw [geoList]
      refine List.pairwise_cons.mpr ⟨?_, geoList_pairwise c hc k⟩
      intro y hy
      exact geoList_le c hc k y hy

lemma geoList_perm (c : ℝ) :
    ∀ k, (geoList c k).Perm (List.ofFn fun j : Fin k => (2 : ℝ) ^ (j : ℕ) / c)
  | 0 => by simp [geoList]
  | k + 1 => by
      rw [geoList, List.ofFn_succ', List.concat_eq_append]
      simp only [Fin.val_castSucc, Fin.val_last]
      exact (List.Perm.cons _ (geoList_perm c k)).trans (List.perm_append_singleton _ _).symm

lemma geo_sum_pair (c : ℝ) (hc : c ≠ 0) : ∀ k : ℕ,
    evSum (geoList c k) + odSum (geoList c k) = ((2 : ℝ) ^ k - 1) / c
  | 0 => by simp [geoList, evSum, odSum]
  | k + 1 => by
      rw [geoList, evSum_cons, odSum_cons]
      have ih := geo_sum_pair c hc k
      have hpow : ((2 : ℝ) ^ k - 1) / c + (2 : ℝ) ^ k / c = ((2 : ℝ) ^ (k + 1) - 1) / c := by
        rw [← add_div, pow_succ]
        ring
      linarith

lemma geo_diff (c : ℝ) (hc : c ≠ 0) : ∀ k : ℕ,
    evSum (geoList c (k + 1)) - odSum (geoList c (k + 1))
      = ((2 : ℝ) ^ (k + 1) + (-1 : ℝ) ^ k) / (3 * c) := by
  intro k
  induction k with
  | zero =>
      have hgeo : geoList c 1 = [(2 : ℝ) ^ 0 / c] := rfl
      rw [hgeo, evSum_cons, odSum_cons]
      simp only [evSum, odSum, List.zipIdx_nil, List.filter_nil, List.map_nil, List.sum_nil,
        pow_zero]
      field_simp
      norm_num
  | succ k ih =>
      have hgeo : geoList c (k + 1 + 1) = (2 : ℝ) ^ (k + 1) / c :: geoList c (k + 1) := rfl
      rw [hgeo, evSum_cons, odSum_cons]
      have h1 : (2 : ℝ) ^ (k + 1) / c + odSum (geoList c (k + 1)) - evSum (geoList c (k + 1))
          = (2 : ℝ) ^ (k + 1) / c
            - ((2 : ℝ) ^ (k + 1) + (-1 : ℝ) ^ k) / (3 * c) := by
        linarith [ih]
      rw [h1]
      have h2 : ((2 : ℝ) ^ (k + 1 + 1) + (-1 : ℝ) ^ (k + 1)) / (3 * c)
          = (2 : ℝ) ^ (k + 1) / c
            - ((2 : ℝ) ^ (k + 1) + (-1 : ℝ) ^ k) / (3 * c) := by
        field_simp
        ring
      rw [h2]

lemma evSum_geoList (c : ℝ) (hc : c ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    evSum (geoList c k)
      = (((2 : ℝ) ^ k - 1) / c + ((2 : ℝ) ^ k + (-1 : ℝ) ^ (k - 1)) / (3 * c)) / 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 := geo_sum_pair c hc (j + 1)
  have h2 := geo_diff c hc j
  have h3 : j + 1 - 1 = j := by omega
  rw [h3]
  linarith

end

end Submission.Obl.push_step_uncut

open LiuBangXiangYu Submission.Obl.push_step_uncut

theorem Submission.push_step_uncut : ∀ (m : ℕ), 0 < m → ∀ (G : Fin m → List ℝ), (∀ (j : Fin m), (G j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m - 1)) → (∀ (j : Fin m) (x : ℝ), x ∈ G j → 0 < x) → (List.ofFn G).flatten.length ≤ 2 * m - 1 → (∀ (j : Fin m), (j : ℕ) = m - 1 → (G j).length = 1) → (∀ (m' : ℕ), 0 < m' → m' < m → ∀ (G' : Fin m' → List ℝ), (∀ (j : Fin m'), (G' j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m' - 1)) → (∀ (j : Fin m') (x : ℝ), x ∈ G' j → 0 < x) → (List.ofFn G').flatten.length ≤ 2 * m' - 1 → (1 + ((2 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length) + (-1 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length - 1)) / (3 * ((2 : ℝ) ^ m' - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G').flatten) → (1 + ((2 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length) + (-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length - 1)) / (3 * ((2 : ℝ) ^ m - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
  intro m hm G hsum hpos hlen0 hlast IH
  obtain ⟨n, hn⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  subst hn
  set c : ℝ := (2 : ℝ) ^ (n + 1) - 1 with hc
  have hcpos : 0 < c := by
    rw [hc, pow_succ]
    have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    nlinarith
  have hcne : c ≠ 0 := ne_of_gt hcpos
  have hpos2 : (2 : ℝ) ^ (n + 1) - 1 ≠ 0 := by rw [← hc]; exact hcne
  set L : List ℝ := (List.ofFn G).flatten with hL
  set N : ℕ := L.length with hN
  -- sum of all pieces
  have hsumL : L.sum = 1 := by
    rw [hL]
    have h1 : (List.ofFn G).flatten.sum
        = (List.ofFn (fun j : Fin (n + 1) => (G j).sum)).sum := by
      rw [sum_flatten_list, List.map_ofFn]
      rfl
    rw [h1, List.sum_ofFn]
    have h2 : ∀ j : Fin (n + 1), (G j).sum = (2 : ℝ) ^ (j : ℕ) / c := by
      intro j
      have h := hsum j
      simpa using h
    rw [Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => h2 j)]
    have hdiv : ∑ j : Fin (n + 1), (2 : ℝ) ^ (j : ℕ) / c
        = (∑ j : Fin (n + 1), (2 : ℝ) ^ (j : ℕ)) / c := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      simp only [div_eq_mul_inv]
    rw [hdiv]
    have hgeo : ∑ j : Fin (n + 1), (2 : ℝ) ^ (j : ℕ) = (2 : ℝ) ^ (n + 1) - 1 := by
      rw [Fin.sum_univ_eq_sum_range]
      have h := geom_sum_eq (x := (2 : ℝ)) (by norm_num) (n + 1)
      rw [h]
      norm_num
    rw [hgeo, hc]
    exact div_self hpos2
  -- the number of pieces is the sum of the bin lengths
  have hN_eq : N = ∑ j : Fin (n + 1), (G j).length := by
    rw [hN, hL, List.length_flatten, List.map_ofFn, List.sum_ofFn]
    rfl
  -- bins are nonempty
  have hbin_ne : ∀ j : Fin (n + 1), G j ≠ [] := by
    intro j hj
    have hz : (G j).sum = 0 := by rw [hj]; simp
    have hp := hsum j
    rw [hp] at hz
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ (n + 1) - 1) :=
      div_pos (by positivity) (by rw [← hc]; exact hcpos)
    linarith
  have hbin_len : ∀ j : Fin (n + 1), 1 ≤ (G j).length := fun j => by
    have h := List.length_pos_iff.mpr (hbin_ne j)
    omega
  have hNge : n + 1 ≤ N := by
    rw [hN_eq]
    calc (n + 1 : ℕ) = ∑ _j : Fin (n + 1), 1 := by simp
      _ ≤ ∑ j : Fin (n + 1), (G j).length := Finset.sum_le_sum (fun j _ => hbin_len j)
  -- the last bin is a single piece `a`
  have hlast_len : (G (Fin.last n)).length = 1 := by
    apply hlast
    simp
  obtain ⟨a, ha⟩ : ∃ a : ℝ, G (Fin.last n) = [a] := List.length_eq_one_iff.mp hlast_len
  have ha_val : a = (2 : ℝ) ^ n / c := by
    have h := hsum (Fin.last n)
    rw [ha] at h
    simpa using h
  -- split off the last bin
  set M : List ℝ := (List.ofFn fun i : Fin n => G i.castSucc).flatten with hM
  have hL_eq : L = M ++ [a] := by
    rw [hL, hM]
    conv_lhs => rw [List.ofFn_succ', ha]
    rw [List.concat_eq_append, List.flatten_append]
    simp
  have hperm : (M ++ [a]).Perm (a :: M) := List.perm_append_singleton a M
  have hfps_eq : firstPlayerShare L = firstPlayerShare (a :: M) := by
    rw [hL_eq]
    exact firstPlayerShare_perm hperm
  have hsum_eq : (a :: M).sum = 1 := by
    have h1 : (a :: M).sum = (M ++ [a]).sum := (sum_perm hperm).symm
    rw [h1, ← hL_eq]
    exact hsumL
  -- bounds on the remaining pieces
  have hM0 : ∀ y ∈ M, 0 ≤ y := by
    intro y hy
    rw [hM, List.mem_flatten] at hy
    obtain ⟨l, hl, hyl⟩ := hy
    rw [List.mem_ofFn] at hl
    obtain ⟨i, rfl⟩ := hl
    exact le_of_lt (hpos i.castSucc y hyl)
  have hMle : ∀ y ∈ M, y ≤ (2 : ℝ) ^ (n - 1) / c := by
    intro y hy
    rw [hM, List.mem_flatten] at hy
    obtain ⟨l, hl, hyl⟩ := hy
    rw [List.mem_ofFn] at hl
    obtain ⟨i, rfl⟩ := hl
    have hysum : y ≤ (G i.castSucc).sum :=
      le_sum_of_mem _ (fun x hx => le_of_lt (hpos i.castSucc x hx)) y hyl
    have hsum_i : (G i.castSucc).sum = (2 : ℝ) ^ ((i.castSucc : Fin (n + 1)) : ℕ) / c := by
      have h := hsum i.castSucc
      simpa using h
    rw [hsum_i] at hysum
    have hile : (((i.castSucc : Fin (n + 1))) : ℕ) ≤ n - 1 := by
      simp only [Fin.val_castSucc]
      have := i.isLt
      omega
    have hpow : (2 : ℝ) ^ ((i.castSucc : Fin (n + 1)) : ℕ) ≤ (2 : ℝ) ^ (n - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hile
    exact le_trans hysum (div_le_div_of_nonneg_right hpow hcpos.le)
  by_cases hNm : N = n + 1
  · -- Case `C = 0`: all bins are singletons; the flattened list is the geometric staircase
    have hbin_one : ∀ j : Fin (n + 1), (G j).length = 1 := by
      intro j
      by_contra hne
      have hj2 : 2 ≤ (G j).length := by have := hbin_len j; omega
      have hlt : (∑ _i : Fin (n + 1), (1 : ℕ)) < ∑ i : Fin (n + 1), (G i).length := by
        apply Finset.sum_lt_sum
        · intro i _
          exact hbin_len i
        · exact ⟨j, Finset.mem_univ j, by omega⟩
      have h1 : (∑ _i : Fin (n + 1), (1 : ℕ)) = n + 1 := by simp
      have h2 : ∑ i : Fin (n + 1), (G i).length = n + 1 := by rw [← hN_eq, hNm]
      omega
    have hGsing : ∀ j : Fin (n + 1), G j = [(2 : ℝ) ^ (j : ℕ) / c] := by
      intro j
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (hbin_one j)
      have hx' : x = (2 : ℝ) ^ (j : ℕ) / c := by
        have h := hsum j
        rw [hx] at h
        simpa using h
      rw [hx, hx']
    have hL_geo : L = List.ofFn (fun j : Fin (n + 1) => (2 : ℝ) ^ (j : ℕ) / c) := by
      rw [hL]
      have hfun : G = fun j : Fin (n + 1) => [(2 : ℝ) ^ (j : ℕ) / c] := funext hGsing
      rw [hfun]
      exact flatten_ofFn_singleton _ _
    have hfps_geo : firstPlayerShare L = evSum (geoList c (n + 1)) := by
      rw [hL_geo, firstPlayerShare_eq]
      have hperm2 : (List.ofFn (fun j : Fin (n + 1) => (2 : ℝ) ^ (j : ℕ) / c)).Perm
          (geoList c (n + 1)) := (geoList_perm c (n + 1)).symm
      have heq : (List.ofFn (fun j : Fin (n + 1) => (2 : ℝ) ^ (j : ℕ) / c)).mergeSort (· ≥ ·)
          = geoList c (n + 1) :=
        List.Perm.eq_of_pairwise' (List.pairwise_mergeSort' _ _)
          (geoList_pairwise c hcpos.le (n + 1))
          ((List.mergeSort_perm _ _).trans hperm2)
      rw [heq]
    rw [hfps_geo, evSum_geoList c hcne (n + 1) (by omega)]
    have hk : 2 * (n + 1) - N = n + 1 := by omega
    rw [hk, show n + 1 - 1 = n by omega]
    have h1c : ((2 : ℝ) ^ (n + 1) - 1) / c = 1 := by
      rw [hc]
      exact div_self hpos2
    rw [h1c]
  · -- Case `C ≥ 1`
    have hNge2 : n + 2 ≤ N := by omega
    have hn1 : 1 ≤ n := by
      have := hlen0
      omega
    have hD0 : 0 ≤ (2 : ℝ) ^ (n - 1) / c := by positivity
    have hDa : (2 : ℝ) ^ (n - 1) / c < a := by
      rw [ha_val]
      apply div_lt_div_of_pos_right _ hcpos
      have h2n : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) * 2 := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega]
        rw [pow_succ]
      rw [h2n]
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (n - 1)]
    have hbound := fPS_ge_of_le (M := M) (a := a) (D := (2 : ℝ) ^ (n - 1) / c) hM0 hMle hD0 hDa
    rw [hsum_eq] at hbound
    rw [hfps_eq]
    have hstep : ((2 : ℝ) ^ (2 * (n + 1) - N) + (-1 : ℝ) ^ (2 * (n + 1) - N - 1)) / (3 * c)
        ≤ (2 : ℝ) ^ n / c - (2 : ℝ) ^ (n - 1) / c := by
      have h3c : (0 : ℝ) < 3 * c := by positivity
      have hk : 2 * (n + 1) - N ≤ n := by omega
      have h2k : (2 : ℝ) ^ (2 * (n + 1) - N) ≤ (2 : ℝ) ^ n :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
      have hsign : (-1 : ℝ) ^ (2 * (n + 1) - N - 1) ≤ 1 := by
        calc (-1 : ℝ) ^ (2 * (n + 1) - N - 1) ≤ |(-1 : ℝ) ^ (2 * (n + 1) - N - 1)| :=
              le_abs_self _
          _ = 1 := abs_neg_one_pow _
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := one_le_pow₀ (by norm_num)
      have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega]
        rw [pow_succ]
        ring
      have key : (2 : ℝ) ^ (2 * (n + 1) - N) + (-1 : ℝ) ^ (2 * (n + 1) - N - 1)
          ≤ 3 * (2 : ℝ) ^ (n - 1) := by
        nlinarith [h2k, hsign, h1, h2n]
      have hR : (2 : ℝ) ^ n / c - (2 : ℝ) ^ (n - 1) / c = (2 : ℝ) ^ (n - 1) / c := by
        rw [← sub_div, h2n]
        ring_nf
      rw [hR]
      have hmul := div_le_div_of_nonneg_right key h3c.le
      have h3 : (3 * (2 : ℝ) ^ (n - 1)) / (3 * c) = (2 : ℝ) ^ (n - 1) / c := by
        field_simp
      linarith [hmul, h3]
    have hlow : (1 + ((2 : ℝ) ^ (2 * (n + 1) - N) + (-1 : ℝ) ^ (2 * (n + 1) - N - 1))
        / (3 * c)) / 2 ≤ (1 + a - (2 : ℝ) ^ (n - 1) / c) / 2 := by
      rw [ha_val]
      linarith [hstep]
    linarith [hbound, hlow]
