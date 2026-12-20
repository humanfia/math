import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Submission.Obl.extend_col

def Adj {a b : ℕ} (x y : Fin a × Fin b) : Prop :=
  Nat.dist x.1 y.1 + Nat.dist x.2 y.2 = 1

lemma adj_comm {a b : ℕ} {x y : Fin a × Fin b} : Adj x y ↔ Adj y x := by
  unfold Adj
  rw [Nat.dist_comm x.1 y.1, Nat.dist_comm x.2 y.2]

lemma adj_iff {a b : ℕ} (x y : Fin a × Fin b) :
    Adj x y ↔ Nat.dist x.1 y.1 + Nat.dist x.2 y.2 = 1 := Iff.rfl

lemma nat_dist_eq_one_iff {x y : ℕ} (h : Nat.dist x y = 1) : x + 1 = y ∨ y + 1 = x := by
  by_cases hxy : x ≤ y
  · left
    rw [Nat.dist_eq_sub_of_le hxy] at h
    omega
  · right
    rw [Nat.dist_eq_sub_of_le_right (by omega)] at h
    omega

lemma c4_of_index {α : Type*} (Adj : α → α → Prop) [DecidableRel Adj] (l : List α)
    (h : ∀ k : Fin l.length, 0 < (k : ℕ) →
      ∃! x, x ∈ l.take (k : ℕ) ∧ Adj (l.get k) x) :
    ∀ (pre post : List α) (c : α), l = pre ++ c :: post → pre = [] ∨ ∃! x, x ∈ pre ∧ Adj c x := by
  intro pre post c heq
  subst heq
  by_cases hp : pre = []
  · exact Or.inl hp
  · right
    have hlt : pre.length < (pre ++ c :: post).length := by simp
    have hpos : 0 < pre.length := by
      cases pre with
      | nil => exact absurd rfl hp
      | cons _ _ => simp
    have hget : (pre ++ c :: post).get ⟨pre.length, hlt⟩ = c := by
      rw [List.get_eq_getElem, List.getElem_append_right (Nat.le_refl _)]
      simp
    have hspec := h ⟨pre.length, hlt⟩ hpos
    rw [List.take_left, hget] at hspec
    exact hspec

lemma index_of_c4 {α : Type*} (Adj : α → α → Prop) (l : List α)
    (h : ∀ (pre post : List α) (c : α), l = pre ++ c :: post → pre = [] ∨ ∃! x, x ∈ pre ∧ Adj c x) :
    ∀ k : Fin l.length, 0 < (k : ℕ) → ∃! x, x ∈ l.take (k : ℕ) ∧ Adj (l.get k) x := by
  intro k hk
  have hklt : (k : ℕ) < l.length := k.isLt
  have hdecomp : l = l.take (k : ℕ) ++ l.get k :: l.drop ((k : ℕ) + 1) := by
    conv_lhs => rw [← List.take_append_drop (k : ℕ) l]
    congr 1
    rw [List.get_eq_getElem, List.drop_eq_getElem_cons hklt]
  have hspec := h (l.take (k : ℕ)) (l.drop ((k : ℕ) + 1)) (l.get k) hdecomp
  rcases hspec with hnil | huniq
  · exfalso
    have hlen0 : (l.take (k : ℕ)).length = 0 := by rw [hnil]; simp
    rw [List.length_take] at hlen0
    omega
  · exact huniq

/-! ## Zero runs of a Boolean word -/

section Runs
variable {a : ℕ}

def qe (q : Fin a → Bool) (n : ℕ) : Bool := if h : n < a then q ⟨n, h⟩ else true

lemma qe_of_lt {q : Fin a → Bool} {n : ℕ} (h : n < a) : qe q n = q ⟨n, h⟩ := dif_pos h
lemma qe_of_ge {q : Fin a → Bool} {n : ℕ} (h : a ≤ n) : qe q n = true := dif_neg (by omega)
lemma qe_a (q : Fin a → Bool) : qe q a = true := qe_of_ge (le_refl a)

def IsStart (q : Fin a → Bool) (n : ℕ) : Prop :=
  qe q n = false ∧ (n = 0 ∨ qe q (n - 1) = true)

lemma isStart_lt {q : Fin a → Bool} {n : ℕ} (h : IsStart q n) : n < a := by
  by_contra hc
  have htrue : qe q n = true := qe_of_ge (by omega)
  rw [h.1] at htrue
  exact Bool.noConfusion htrue

lemma qe_true_exists (q : Fin a → Bool) (s : ℕ) : ∃ k, qe q (s + k) = true :=
  ⟨a, qe_of_ge (by omega)⟩

noncomputable def nextTrue (q : Fin a → Bool) (s : ℕ) : ℕ :=
  s + Nat.find (qe_true_exists q s)

lemma le_nextTrue (q : Fin a → Bool) (s : ℕ) : s ≤ nextTrue q s := Nat.le_add_right s _

lemma nextTrue_spec (q : Fin a → Bool) (s : ℕ) : qe q (nextTrue q s) = true := by
  have h := Nat.find_spec (qe_true_exists q s)
  simpa [nextTrue] using h

lemma nextTrue_min {q : Fin a → Bool} {s t : ℕ} (h1 : s ≤ t) (h2 : t < nextTrue q s) :
    qe q t = false := by
  obtain ⟨d, rfl⟩ : ∃ d, t = s + d := ⟨t - s, by omega⟩
  have hd : d < Nat.find (qe_true_exists q s) := by simpa [nextTrue] using h2
  have hmin := Nat.find_min (qe_true_exists q s) hd
  cases hq : qe q (s + d) with
  | false => rfl
  | true => exact absurd hq hmin

lemma lt_nextTrue {q : Fin a → Bool} {s : ℕ} (h : qe q s = false) : s < nextTrue q s := by
  rcases lt_or_ge s (nextTrue q s) with hlt | hge
  · exact hlt
  · have hle : s ≤ nextTrue q s := le_nextTrue q s
    have heq : nextTrue q s = s := by omega
    have hspec := nextTrue_spec q s
    rw [heq, h] at hspec
    exact Bool.noConfusion hspec

lemma nextTrue_le_a (q : Fin a → Bool) {s : ℕ} (hs : s ≤ a) : nextTrue q s ≤ a := by
  have hfind : Nat.find (qe_true_exists q s) ≤ a - s := by
    apply Nat.find_min'
    have h : s + (a - s) = a := by omega
    rw [h]
    exact qe_a q
  have hnext : nextTrue q s = s + Nat.find (qe_true_exists q s) := rfl
  omega

lemma run_start_exists (q : Fin a → Bool) :
    ∀ n : ℕ, qe q n = false → ∃ s : ℕ, IsStart q s ∧ s ≤ n ∧ n < nextTrue q s := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact ⟨0, ⟨hn, Or.inl rfl⟩, Nat.zero_le _, lt_nextTrue hn⟩
    · rcases Bool.eq_false_or_eq_true (qe q (n - 1)) with hprev_true | hprev_false
      · have hpred : n - 1 + 1 = n := by omega
        refine ⟨n, ⟨hn, Or.inr (by simpa [hpred] using hprev_true)⟩, le_refl n, lt_nextTrue hn⟩
      · obtain ⟨s, hstart, hsle, hslt⟩ := ih (n - 1) (by omega) hprev_false
        refine ⟨s, hstart, by omega, ?_⟩
        have hnt := nextTrue_spec q s
        have hne : nextTrue q s ≠ n := by
          intro heq
          rw [heq, hn] at hnt
          exact Bool.noConfusion hnt
        omega

lemma run_start_unique (q : Fin a → Bool) {n s t : ℕ}
    (hs : IsStart q s ∧ s ≤ n ∧ n < nextTrue q s)
    (ht : IsStart q t ∧ t ≤ n ∧ n < nextTrue q t) : s = t := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have htpos : 0 < t := by omega
    have hpred : t - 1 + 1 = t := by omega
    have htprev : qe q (t - 1) = true := by
      rcases ht.1.2 with h | h
      · omega
      · simpa [hpred] using h
    have hle1 : s ≤ t - 1 := by omega
    have hlt1 : t - 1 < nextTrue q s := by omega
    have hmin := nextTrue_min hle1 hlt1
    rw [htprev] at hmin
    exact Bool.noConfusion hmin
  · have hspos : 0 < s := by omega
    have hpred : s - 1 + 1 = s := by omega
    have hsprev : qe q (s - 1) = true := by
      rcases hs.1.2 with h | h
      · omega
      · simpa [hpred] using h
    have hle1 : t ≤ s - 1 := by omega
    have hlt1 : s - 1 < nextTrue q t := by omega
    have hmin := nextTrue_min hle1 hlt1
    rw [hsprev] at hmin
    exact Bool.noConfusion hmin

lemma exists_unique_run (q : Fin a → Bool) {n : ℕ} (hn : qe q n = false) :
    ∃! s : ℕ, IsStart q s ∧ s ≤ n ∧ n < nextTrue q s := by
  obtain ⟨s, hs⟩ := run_start_exists q n hn
  exact ⟨s, hs, fun t ht => run_start_unique q ht hs⟩

end Runs

/-! ## The unique `p`-zero of a zero run -/

section Path
variable {a : ℕ} {p q : Fin a → Bool}

abbrev E3 (p q : Fin a → Bool) : Prop :=
  ∀ s : Fin a, q s = false →
    ((s : ℕ) = 0 ∨ ∃ s' : Fin a, (s' : ℕ) + 1 = (s : ℕ) ∧ q s' = true) →
    ∃! j : Fin a, p j = false ∧ (s : ℕ) ≤ (j : ℕ) ∧
      ∀ k : Fin a, (s : ℕ) ≤ (k : ℕ) → (k : ℕ) ≤ (j : ℕ) → q k = false

lemma isStart_fin_cond (hE3 : E3 p q) {s : ℕ} (hs : IsStart q s) :
    ((⟨s, isStart_lt hs⟩ : Fin a) : ℕ) = 0 ∨
      ∃ s' : Fin a, (s' : ℕ) + 1 = ((⟨s, isStart_lt hs⟩ : Fin a) : ℕ) ∧ q s' = true := by
  change s = 0 ∨ ∃ s' : Fin a, (s' : ℕ) + 1 = s ∧ q s' = true
  rcases hs.2 with h | h
  · exact Or.inl h
  · right
    have hslt := isStart_lt hs
    have hpos : 0 < s := by
      by_contra hc
      push_neg at hc
      have hs0 : s = 0 := by omega
      rw [hs0] at h
      have hq0 : qe q 0 = false := by simpa [hs0] using hs.1
      rw [show (0:ℕ) - 1 = 0 from rfl, hq0] at h
      exact Bool.noConfusion h
    refine ⟨⟨s - 1, by omega⟩, ?_, ?_⟩
    · show s - 1 + 1 = s
      omega
    have hlt : s - 1 < a := by omega
    have hq := qe_of_lt (q := q) (n := s - 1) hlt
    rw [hq] at h
    exact h

lemma isStart_q_false {q : Fin a → Bool} {s : ℕ} (hs : IsStart q s) :
    q (⟨s, isStart_lt hs⟩ : Fin a) = false := by
  simpa [qe_of_lt (isStart_lt hs)] using hs.1

lemma runJ_exists_unique (hE3 : E3 p q) {s : ℕ} (hs : IsStart q s) :
    ∃! j : Fin a, p j = false ∧ s ≤ (j : ℕ) ∧
      ∀ k : Fin a, s ≤ (k : ℕ) → (k : ℕ) ≤ (j : ℕ) → q k = false := by
  have h := hE3 ⟨s, isStart_lt hs⟩ (isStart_q_false hs) (isStart_fin_cond hE3 hs)
  simpa using h

noncomputable def runJ (hE3 : E3 p q) {s : ℕ} (hs : IsStart q s) : Fin a :=
  (runJ_exists_unique hE3 hs).choose

lemma runJ_spec (hE3 : E3 p q) {s : ℕ} (hs : IsStart q s) :
    p (runJ hE3 hs) = false ∧ s ≤ (runJ hE3 hs).val ∧
      ∀ k : Fin a, s ≤ (k : ℕ) → (k : ℕ) ≤ (runJ hE3 hs).val → q k = false := by
  unfold runJ
  exact (runJ_exists_unique hE3 hs).choose_spec.1

lemma runJ_unique (hE3 : E3 p q) {s : ℕ} (hs : IsStart q s) {k : Fin a}
    (hp : p k = false) (hsk : s ≤ (k : ℕ))
    (hq : ∀ t : Fin a, s ≤ (t : ℕ) → (t : ℕ) ≤ (k : ℕ) → q t = false) :
    k = runJ hE3 hs := by
  have hspec := runJ_spec hE3 hs
  unfold runJ
  exact (runJ_exists_unique hE3 hs).unique ⟨hp, hsk, hq⟩ hspec

lemma runJ_lt_nextTrue (hE3 : E3 p q) {s : ℕ} (hs : IsStart q s) :
    (runJ hE3 hs).val < nextTrue q s := by
  by_contra hc
  push_neg at hc
  have hsj : s ≤ (runJ hE3 hs).val := (runJ_spec hE3 hs).2.1
  have hea : nextTrue q s < a := lt_of_le_of_lt hc (runJ hE3 hs).isLt
  have hfalse : qe q (nextTrue q s) = false := by
    rw [qe_of_lt hea]
    exact (runJ_spec hE3 hs).2.2 ⟨nextTrue q s, hea⟩ (by simpa using le_nextTrue q s) (by simpa using hc)
  have htrue := nextTrue_spec q s
  rw [hfalse] at htrue
  exact Bool.noConfusion htrue

noncomputable def runPath (hE3 : E3 p q) {s : ℕ} (hs : IsStart q s) : List ℕ :=
  (List.range ((runJ hE3 hs).val + 1 - s)).map (fun d => (runJ hE3 hs).val - d) ++
  (List.range (nextTrue q s - ((runJ hE3 hs).val + 1))).map
    (fun d => (runJ hE3 hs).val + 1 + d)

lemma mem_runPath (hE3 : E3 p q) {s : ℕ} (hs : IsStart q s) {n : ℕ} :
    n ∈ runPath hE3 hs ↔ s ≤ n ∧ n < nextTrue q s := by
  set j := (runJ hE3 hs).val with hj
  set e := nextTrue q s with he
  have hsj : s ≤ j := (runJ_spec hE3 hs).2.1
  have hje : j < e := runJ_lt_nextTrue hE3 hs
  unfold runPath
  rw [List.mem_append, List.mem_map, List.mem_map]
  constructor
  · rintro (⟨d, hd, hdn⟩ | ⟨d, hd, hdn⟩)
    · rw [List.mem_range] at hd
      omega
    · rw [List.mem_range] at hd
      omega
  · rintro ⟨hsn, hne⟩
    by_cases hnj : n ≤ j
    · left
      refine ⟨j - n, ?_, by omega⟩
      rw [List.mem_range]
      omega
    · right
      push_neg at hnj
      refine ⟨n - (j + 1), ?_, by omega⟩
      rw [List.mem_range]
      omega

end Path

/-! ## Ordering a single zero run -/

section Seg

/-- The descending half of a zero-run order: `j, j-1, …, s`. -/
def descList (j s : ℕ) : List ℕ := (List.range (j + 1 - s)).map (fun d => j - d)

/-- The ascending half of a zero-run order: `j+1, j+2, …, e-1`. -/
def ascList (j e : ℕ) : List ℕ := (List.range (e - (j + 1))).map (fun d => j + 1 + d)

/-- A list of column indices is correctly ordered with respect to a "root" predicate
`R` when it is duplicate-free, every non-root entry has exactly one adjacent entry
before it, and a root has none. -/
def SegGood (m : List ℕ) (R : ℕ → Prop) : Prop :=
  m.Nodup ∧
    (∀ t : Fin m.length, ¬ R (m.get t) →
      ∃! x, x ∈ m.take (t : ℕ) ∧ Nat.dist x (m.get t) = 1) ∧
    (∀ t : Fin m.length, R (m.get t) →
      ∀ x, x ∈ m.take (t : ℕ) → Nat.dist x (m.get t) ≠ 1)

@[local simp] lemma length_descList (j s : ℕ) : (descList j s).length = j + 1 - s := by
  simp [descList]

@[local simp] lemma length_ascList (j e : ℕ) : (ascList j e).length = e - (j + 1) := by
  simp [ascList]

lemma mem_descList {j s x : ℕ} : x ∈ descList j s ↔ s ≤ x ∧ x ≤ j := by
  rw [descList, List.mem_map]
  constructor
  · rintro ⟨d, hd, rfl⟩
    rw [List.mem_range] at hd
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨j - x, by rw [List.mem_range]; omega, by omega⟩

lemma mem_ascList {j e x : ℕ} : x ∈ ascList j e ↔ j + 1 ≤ x ∧ x < e := by
  rw [ascList, List.mem_map]
  constructor
  · rintro ⟨d, hd, rfl⟩
    rw [List.mem_range] at hd
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨x - (j + 1), by rw [List.mem_range]; omega, by omega⟩

lemma get_descList (j s n : ℕ) (h : n < (descList j s).length) :
    (descList j s)[n] = j - n := by
  simp [descList]

lemma get_ascList (j e n : ℕ) (h : n < (ascList j e).length) :
    (ascList j e)[n] = j + 1 + n := by
  simp [ascList]

lemma take_range_of_le {n k : ℕ} (h : k ≤ n) : (List.range n).take k = List.range k := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    rw [List.getElem_take, List.getElem_range, List.getElem_range]

lemma take_descList (j s n : ℕ) (h : n ≤ (descList j s).length) :
    (descList j s).take n = (List.range n).map (fun d => j - d) := by
  rw [descList, ← List.map_take, take_range_of_le (by simpa using h)]

lemma take_ascList (j e u : ℕ) (h : u ≤ (ascList j e).length) :
    (ascList j e).take u = ascList j (j + 1 + u) := by
  rw [ascList, ← List.map_take, take_range_of_le (by simpa using h), ascList]
  rw [Nat.add_sub_cancel_left]

lemma nodup_descList {j s : ℕ} (h : s ≤ j + 1) : (descList j s).Nodup := by
  rw [descList]
  apply List.Nodup.map_on
  · intro x hx y hy hxy
    rw [List.mem_range] at hx hy
    omega
  · exact List.nodup_range

lemma nodup_ascList (j e : ℕ) : (ascList j e).Nodup := by
  rw [ascList]
  apply List.Nodup.map_on
  · intro x hx y hy hxy
    rw [List.mem_range] at hx hy
    omega
  · exact List.nodup_range

lemma existsUnique_desc {j t : ℕ} (ht : t ≤ j) :
    (∃! x, x ∈ (List.range t).map (fun d => j - d) ∧ Nat.dist x (j - t) = 1) ↔ 0 < t := by
  constructor
  · rintro ⟨x, ⟨hxmem, hxdist⟩, -⟩
    rw [List.mem_map] at hxmem
    obtain ⟨d, hd, rfl⟩ := hxmem
    rw [List.mem_range] at hd
    omega
  · intro hpos
    refine ⟨j - (t - 1), ⟨?_, ?_⟩, ?_⟩
    · rw [List.mem_map]
      exact ⟨t - 1, by rw [List.mem_range]; omega, by omega⟩
    · have h1 : j - t ≤ j - (t - 1) := by omega
      rw [Nat.dist_eq_sub_of_le_right h1]
      omega
    · rintro y ⟨hymem, hydist⟩
      rw [List.mem_map] at hymem
      obtain ⟨d, hd, rfl⟩ := hymem
      rw [List.mem_range] at hd
      have h1 : j - t ≤ j - d := by omega
      rw [Nat.dist_eq_sub_of_le_right h1] at hydist
      omega

/-- The order on one zero run: from its `p`-zero down to the start of the run, then
up from the successor of the `p`-zero to the end of the run. -/
lemma segGood_run {s j e : ℕ} (hsj : s ≤ j) (hje : j < e) :
    SegGood (descList j s ++ ascList j e) (fun x => x = j) := by
  have hnodup : (descList j s ++ ascList j e).Nodup := by
    rw [List.nodup_append]
    refine ⟨nodup_descList (by omega), nodup_ascList j e, ?_⟩
    intro x hx y hy hxy
    rw [mem_descList] at hx
    rw [mem_ascList] at hy
    omega
  have hhead : (descList j s ++ ascList j e).get
      ⟨0, by simp [descList]; omega⟩ = j := by
    rw [List.get_eq_getElem, List.getElem_append_left (by simp [descList]; omega)]
    rw [get_descList]
    simp
  have hiff : ∀ t : Fin (descList j s ++ ascList j e).length,
      (∃! x, x ∈ (descList j s ++ ascList j e).take (t : ℕ) ∧
        Nat.dist x ((descList j s ++ ascList j e).get t) = 1) ↔
      ¬ ((fun x => x = j) ((descList j s ++ ascList j e).get t)) := by
    intro t
    by_cases ht : (t : ℕ) < (descList j s).length
    · -- position in the descending part
      have hget : (descList j s ++ ascList j e).get t = j - (t : ℕ) := by
        rw [List.get_eq_getElem, List.getElem_append_left ht]
        exact get_descList j s (t : ℕ) ht
      have htake : (descList j s ++ ascList j e).take (t : ℕ) =
          (List.range (t : ℕ)).map (fun d => j - d) := by
        rw [List.take_append_of_le_length (le_of_lt ht)]
        exact take_descList j s (t : ℕ) (le_of_lt ht)
      rw [hget, htake]
      have htle : (t : ℕ) ≤ j := by
        have hlen : (t : ℕ) < j + 1 - s := by simpa using ht
        omega
      have hkey : ¬ ((fun x => x = j) (j - (t : ℕ))) ↔ 0 < (t : ℕ) := by
        show j - (t : ℕ) ≠ j ↔ 0 < (t : ℕ)
        constructor
        · intro h
          by_contra h0
          push_neg at h0
          have ht0 : (t : ℕ) = 0 := by omega
          rw [ht0] at h
          simp at h
        · intro h hc
          omega
      rw [hkey]
      exact existsUnique_desc htle
    · -- position in the ascending part
      push_neg at ht
      have ht_eq : (t : ℕ) = (descList j s).length + ((t : ℕ) - (descList j s).length) := by
        omega
      have hu_lt : (t : ℕ) - (descList j s).length < (ascList j e).length := by
        have hlen : (t : ℕ) < (descList j s).length + (ascList j e).length := by
          simpa [List.length_append] using t.isLt
        omega
      have hget : (descList j s ++ ascList j e).get t =
          j + 1 + ((t : ℕ) - (descList j s).length) := by
        rw [List.get_eq_getElem, List.getElem_append_right ht]
        exact get_ascList j e ((t : ℕ) - (descList j s).length) hu_lt
      have htake : (descList j s ++ ascList j e).take (t : ℕ) =
          descList j s ++ ascList j (j + 1 + ((t : ℕ) - (descList j s).length)) := by
        rw [ht_eq, List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
          take_ascList j e ((t : ℕ) - (descList j s).length) (le_of_lt hu_lt)]
      rw [hget, htake]
      set u := (t : ℕ) - (descList j s).length with hu_def
      have hne : ¬ ((fun x => x = j) (j + 1 + u)) := by
        show j + 1 + u ≠ j
        omega
      have hex : ∃! x, x ∈ descList j s ++ ascList j (j + 1 + u) ∧
          Nat.dist x (j + 1 + u) = 1 := by
        rcases Nat.eq_zero_or_pos u with hu0 | hupos
        · rw [hu0]
          have hempty : ascList j (j + 1 + 0) = [] := by simp [ascList]
          rw [hempty, List.append_nil]
          refine ⟨j, ⟨mem_descList.mpr ⟨hsj, le_refl j⟩, ?_⟩, ?_⟩
          · show Nat.dist j (j + 1) = 1
            rw [Nat.dist_eq_sub_of_le (by omega)]
            omega
          · rintro y ⟨hymem, hydist⟩
            rw [mem_descList] at hymem
            rw [Nat.dist_eq_sub_of_le (by omega)] at hydist
            omega
        · refine ⟨j + u, ⟨?_, ?_⟩, ?_⟩
          · apply List.mem_append_right
            rw [mem_ascList]
            omega
          · have h1 : j + u ≤ j + 1 + u := by omega
            rw [Nat.dist_eq_sub_of_le h1]
            omega
          · rintro y ⟨hymem, hydist⟩
            rw [List.mem_append] at hymem
            rcases hymem with hymem | hymem
            · rw [mem_descList] at hymem
              rw [Nat.dist_eq_sub_of_le (by omega)] at hydist
              omega
            · rw [mem_ascList] at hymem
              rw [Nat.dist_eq_sub_of_le (by omega)] at hydist
              omega
      exact ⟨fun _ => hne, fun _ => hex⟩
  refine ⟨hnodup, ?_, ?_⟩
  · intro t ht
    exact (hiff t).mpr ht
  · intro t ht x hx
    have hgetj : (descList j s ++ ascList j e).get t = j := ht
    rw [List.get_eq_getElem] at hgetj
    have h0t : (descList j s ++ ascList j e)[0]'(by simp [descList]; omega) =
        (descList j s ++ ascList j e)[(t : ℕ)] := by
      rw [show (descList j s ++ ascList j e)[(t : ℕ)] = j from hgetj]
      rw [List.get_eq_getElem] at hhead
      exact hhead
    have hzt : 0 = (t : ℕ) := hnodup.getElem_inj.mp h0t
    rw [show (t : ℕ) = 0 from by omega, List.take_zero] at hx
    exact absurd hx (List.not_mem_nil)

end Seg

/-! ## Gluing the zero-run blocks -/

section Build

variable {a : ℕ} {p q : Fin a → Bool}

/-- The order block contributed by the zero run starting at `s` (empty when `s` is
not a run start). -/
noncomputable def seg (hE3 : E3 p q) (s : ℕ) : List ℕ := by
  classical
  exact if hs : IsStart q s then runPath hE3 hs else []

lemma seg_eq_runPath (hE3 : E3 p q) {s : ℕ} (hs : IsStart q s) :
    seg hE3 s = runPath hE3 hs := by
  unfold seg
  rw [dif_pos hs]

lemma seg_eq_nil (hE3 : E3 p q) {s : ℕ} (hs : ¬ IsStart q s) : seg hE3 s = [] := by
  unfold seg
  rw [dif_neg hs]

lemma mem_seg (hE3 : E3 p q) {s x : ℕ} :
    x ∈ seg hE3 s ↔ ∃ hs : IsStart q s, x ∈ runPath hE3 hs := by
  unfold seg
  by_cases h : IsStart q s <;> simp [h]

/-- The predicate "`n` is a zero of `p`". -/
def PZero (p : Fin a → Bool) (n : ℕ) : Prop := ∃ h : n < a, p ⟨n, h⟩ = false

lemma pzero_iff (p : Fin a → Bool) {n : ℕ} (h : n < a) :
    PZero p n ↔ p ⟨n, h⟩ = false := by
  constructor
  · rintro ⟨h', hp⟩
    have he : (⟨n, h'⟩ : Fin a) = ⟨n, h⟩ := Fin.ext rfl
    rwa [he] at hp
  · intro hp
    exact ⟨h, hp⟩

lemma mem_seg_le_of_start (hE3 : E3 p q) {n x : ℕ} (hn : IsStart q n)
    (hx : x ∈ seg hE3 n) : n ≤ x := by
  rw [seg_eq_runPath hE3 hn] at hx
  exact ((mem_runPath hE3 hn).mp hx).1

lemma nextTrue_le_of_true {s t : ℕ} (hst : s ≤ t) (ht : qe q t = true) :
    nextTrue q s ≤ t := by
  have hfind : Nat.find (qe_true_exists q s) ≤ t - s := by
    apply Nat.find_min'
    have h : s + (t - s) = t := by omega
    rw [h]; exact ht
  have hnext : nextTrue q s = s + Nat.find (qe_true_exists q s) := rfl
  omega

lemma mem_flatMap_range_lt (hE3 : E3 p q) {n x : ℕ} (hn : IsStart q n)
    (hx : x ∈ (List.range n).flatMap (seg hE3)) : x < n := by
  rw [List.mem_flatMap] at hx
  obtain ⟨s, hs, hxs⟩ := hx
  rw [List.mem_range] at hs
  have hstart : IsStart q s := by
    by_contra hc
    rw [seg_eq_nil hE3 hc] at hxs
    exact List.not_mem_nil hxs
  have hmem := (mem_runPath hE3 hstart).mp (by rwa [seg_eq_runPath hE3 hstart] at hxs)
  have hnprev : qe q (n - 1) = true := by
    rcases hn.2 with h | h
    · omega
    · exact h
  have hle : s ≤ n - 1 := by omega
  have hnt : nextTrue q s ≤ n - 1 := nextTrue_le_of_true hle hnprev
  omega

lemma segGood_nil (R : ℕ → Prop) : SegGood [] R := by
  refine ⟨List.nodup_nil, ?_, ?_⟩
  · intro t
    exact absurd t.isLt (by simp)
  · intro t
    exact absurd t.isLt (by simp)

/-- In a zero run, the `p`-zeros are exactly the run root. -/
lemma pzero_iff_root (hE3 : E3 p q) {s : ℕ} (hs : IsStart q s) {n : ℕ}
    (hn : n ∈ runPath hE3 hs) :
    PZero p n ↔ n = (runJ hE3 hs).val := by
  have hlt : n < a := by
    have hmem := (mem_runPath hE3 hs).mp hn
    have := nextTrue_le_a q (le_of_lt (isStart_lt hs))
    omega
  rw [pzero_iff p hlt]
  constructor
  · intro hp
    have hmem := (mem_runPath hE3 hs).mp hn
    have hqf : ∀ t : Fin a, s ≤ (t : ℕ) → (t : ℕ) ≤ n → q t = false := by
      intro t hst htn
      have htlt : (t : ℕ) < nextTrue q s := by omega
      have h1 := nextTrue_min hst htlt
      rwa [qe_of_lt t.isLt] at h1
    have heq : (⟨n, hlt⟩ : Fin a) = runJ hE3 hs := runJ_unique hE3 hs hp (by simpa using hmem.1) hqf
    exact congrArg Fin.val heq
  · intro hn'
    have hjn : (⟨n, hlt⟩ : Fin a) = runJ hE3 hs := Fin.ext (by simpa using hn')
    rw [hjn]
    exact (runJ_spec hE3 hs).1

lemma segGood_runPath (hE3 : E3 p q) {s : ℕ} (hs : IsStart q s) :
    SegGood (runPath hE3 hs) (PZero p) := by
  have hconst : SegGood (runPath hE3 hs) (fun x => x = (runJ hE3 hs).val) := by
    simpa only [runPath, descList, ascList] using
      (segGood_run (s := s) (j := (runJ hE3 hs).val) (e := nextTrue q s)
        (runJ_spec hE3 hs).2.1 (runJ_lt_nextTrue hE3 hs))
  refine ⟨hconst.1, ?_, ?_⟩
  · intro t ht
    apply hconst.2.1 t
    intro heq
    exact ht ((pzero_iff_root hE3 hs (List.get_mem (runPath hE3 hs) t)).mpr heq)
  · intro t ht x hx
    exact hconst.2.2 t ((pzero_iff_root hE3 hs (List.get_mem (runPath hE3 hs) t)).mp ht) x hx

/-- Combining two blocks that are far apart preserves the order condition. -/
lemma segGood_append {m₁ m₂ : List ℕ} {R : ℕ → Prop}
    (h₁ : SegGood m₁ R) (h₂ : SegGood m₂ R)
    (hfar : ∀ x ∈ m₁, ∀ y ∈ m₂, Nat.dist x y ≠ 1)
    (hdisj : ∀ x ∈ m₁, x ∉ m₂) :
    SegGood (m₁ ++ m₂) R := by
  have hnodup : (m₁ ++ m₂).Nodup := by
    rw [List.nodup_append]
    exact ⟨h₁.1, h₂.1, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩
  refine ⟨hnodup, ?_, ?_⟩
  · intro t ht
    by_cases hlt : (t : ℕ) < m₁.length
    · have hget : (m₁ ++ m₂).get t = m₁.get ⟨(t : ℕ), hlt⟩ := by
        rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_append_left hlt]
      have htake : (m₁ ++ m₂).take (t : ℕ) = m₁.take (t : ℕ) :=
        List.take_append_of_le_length (le_of_lt hlt)
      rw [hget] at ht
      rw [hget, htake]
      exact h₁.2.1 ⟨(t : ℕ), hlt⟩ ht
    · push_neg at hlt
      have hu : (t : ℕ) - m₁.length < m₂.length := by
        have hlen : (t : ℕ) < m₁.length + m₂.length := by
          simpa [List.length_append] using t.isLt
        omega
      have ht_eq : (t : ℕ) = m₁.length + ((t : ℕ) - m₁.length) := by omega
      have hget : (m₁ ++ m₂).get t = m₂.get ⟨(t : ℕ) - m₁.length, hu⟩ := by
        rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_append_right hlt]
      have htake : (m₁ ++ m₂).take (t : ℕ) = m₁ ++ m₂.take ((t : ℕ) - m₁.length) := by
        rw [ht_eq, List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
      rw [hget] at ht
      rw [hget, htake]
      have hno : ∀ x ∈ m₁, Nat.dist x (m₂.get ⟨(t : ℕ) - m₁.length, hu⟩) ≠ 1 :=
        fun x hx => hfar x hx _ (List.get_mem _ _)
      have hiff : (∃! x, x ∈ m₁ ++ m₂.take ((t : ℕ) - m₁.length) ∧
            Nat.dist x (m₂.get ⟨(t : ℕ) - m₁.length, hu⟩) = 1) ↔
          (∃! x, x ∈ m₂.take ((t : ℕ) - m₁.length) ∧
            Nat.dist x (m₂.get ⟨(t : ℕ) - m₁.length, hu⟩) = 1) := by
        constructor
        · rintro ⟨x, ⟨hxmem, hxd⟩, huniq⟩
          rw [List.mem_append] at hxmem
          rcases hxmem with hxmem | hxmem
          · exact absurd hxd (hno x hxmem)
          · refine ⟨x, ⟨hxmem, hxd⟩, ?_⟩
            rintro y ⟨hymem, hyd⟩
            exact huniq y ⟨List.mem_append_right _ hymem, hyd⟩
        · rintro ⟨x, ⟨hxmem, hxd⟩, huniq⟩
          refine ⟨x, ⟨List.mem_append_right _ hxmem, hxd⟩, ?_⟩
          rintro y ⟨hymem, hyd⟩
          rw [List.mem_append] at hymem
          rcases hymem with hymem | hymem
          · exact absurd hyd (hno y hymem)
          · exact huniq y ⟨hymem, hyd⟩
      rw [hiff]
      exact h₂.2.1 ⟨(t : ℕ) - m₁.length, hu⟩ ht
  · intro t ht x hx
    by_cases hlt : (t : ℕ) < m₁.length
    · have hget : (m₁ ++ m₂).get t = m₁.get ⟨(t : ℕ), hlt⟩ := by
        rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_append_left hlt]
      have htake : (m₁ ++ m₂).take (t : ℕ) = m₁.take (t : ℕ) :=
        List.take_append_of_le_length (le_of_lt hlt)
      rw [hget] at ht ⊢
      rw [htake] at hx
      exact h₁.2.2 ⟨(t : ℕ), hlt⟩ ht x hx
    · push_neg at hlt
      have hu : (t : ℕ) - m₁.length < m₂.length := by
        have hlen : (t : ℕ) < m₁.length + m₂.length := by
          simpa [List.length_append] using t.isLt
        omega
      have ht_eq : (t : ℕ) = m₁.length + ((t : ℕ) - m₁.length) := by omega
      have hget : (m₁ ++ m₂).get t = m₂.get ⟨(t : ℕ) - m₁.length, hu⟩ := by
        rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_append_right hlt]
      have htake : (m₁ ++ m₂).take (t : ℕ) = m₁ ++ m₂.take ((t : ℕ) - m₁.length) := by
        rw [ht_eq, List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
      rw [hget] at ht ⊢
      rw [htake] at hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact hfar x hx _ (List.get_mem _ _)
      · exact h₂.2.2 ⟨(t : ℕ) - m₁.length, hu⟩ ht x hx

lemma segGood_flatMap_range (hE3 : E3 p q) :
    ∀ n : ℕ, n ≤ a → SegGood ((List.range n).flatMap (seg hE3)) (PZero p) := by
  intro n
  induction n with
  | zero =>
    intro _
    have h : (List.range 0).flatMap (seg hE3) = [] := rfl
    rw [h]
    exact segGood_nil _
  | succ n ih =>
    intro hna
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases hn : IsStart q n
    · have h₁ := ih (by omega)
      have h₂ : SegGood (seg hE3 n) (PZero p) := by
        rw [seg_eq_runPath hE3 hn]
        exact segGood_runPath hE3 hn
      have hfar : ∀ x ∈ (List.range n).flatMap (seg hE3), ∀ y ∈ seg hE3 n,
          Nat.dist x y ≠ 1 := by
        intro x hx y hy hd
        rw [List.mem_flatMap] at hx
        obtain ⟨s, hs, hxs⟩ := hx
        rw [List.mem_range] at hs
        have hstart : IsStart q s := by
          by_contra hc
          rw [seg_eq_nil hE3 hc] at hxs
          exact List.not_mem_nil hxs
        have hmem := (mem_runPath hE3 hstart).mp (by rwa [seg_eq_runPath hE3 hstart] at hxs)
        have hnprev : qe q (n - 1) = true := by
          rcases hn.2 with h | h
          · omega
          · exact h
        have hle : s ≤ n - 1 := by omega
        have hnt : nextTrue q s ≤ n - 1 := nextTrue_le_of_true hle hnprev
        have hxle : x ≤ n - 2 := by omega
        have hyle : n ≤ y := mem_seg_le_of_start hE3 hn hy
        rw [Nat.dist_eq_sub_of_le (by omega)] at hd
        omega
      have hdisj : ∀ x ∈ (List.range n).flatMap (seg hE3), x ∉ seg hE3 n := by
        intro x hx hx2
        have hxlt := mem_flatMap_range_lt hE3 hn hx
        have hyle : n ≤ x := mem_seg_le_of_start hE3 hn hx2
        omega
      exact segGood_append h₁ h₂ hfar hdisj
    · rw [seg_eq_nil hE3 hn, List.append_nil]
      exact ih (by omega)

end Build

section Embed

/-- The embedding of the old board into the board with one more column. -/
def emb {a b : ℕ} (c : Fin a × Fin b) : Fin a × Fin (b + 1) := (c.1, Fin.castSucc c.2)

/-- The cell of the new column at row `i`. -/
def newCell {a b : ℕ} (i : Fin a) : Fin a × Fin (b + 1) := (i, Fin.last b)

lemma emb_injective {a b : ℕ} : Function.Injective (emb (a := a) (b := b)) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  simp only [emb, Prod.mk.injEq] at h
  exact Prod.ext h.1 (Fin.castSucc_injective b h.2)

lemma newCell_injective {a b : ℕ} : Function.Injective (newCell (a := a) (b := b)) := by
  intro i i' h
  simpa [newCell] using congrArg Prod.fst h

lemma emb_ne_newCell {a b : ℕ} (c : Fin a × Fin b) (i : Fin a) :
    emb c ≠ newCell (b := b) i := by
  intro h
  have := congrArg Prod.snd h
  simp [emb, newCell] at this

lemma adj_emb_emb {a b : ℕ} (x y : Fin a × Fin b) :
    Adj (emb x) (emb y) ↔ Adj x y := by
  unfold Adj
  simp [emb]

lemma adj_newCell_newCell {a b : ℕ} (i i' : Fin a) :
    Adj (newCell (b := b) i) (newCell (b := b) i') ↔ Nat.dist (i : ℕ) (i' : ℕ) = 1 := by
  unfold Adj
  simp [newCell]

lemma adj_emb_newCell {a b : ℕ} {j0 : Fin b} (hj0 : ∀ j : Fin b, (j : ℕ) ≤ (j0 : ℕ))
    (x : Fin a × Fin b) (i : Fin a) :
    Adj (emb x) (newCell (b := b) i) ↔ x.1 = i ∧ x.2 = j0 := by
  have hb : 0 < b := by have := j0.isLt; omega
  have hj0val : (j0 : ℕ) = b - 1 := by
    have hlt := j0.isLt
    have hle : b - 1 ≤ (j0 : ℕ) := by
      have := hj0 ⟨b - 1, by omega⟩
      simpa using this
    omega
  constructor
  · intro h
    unfold Adj at h
    simp [emb, newCell] at h
    have hxlt := x.2.isLt
    have hdist : Nat.dist x.2.val b = b - x.2.val := Nat.dist_eq_sub_of_le (by omega)
    rw [hdist] at h
    have h1 : Nat.dist x.1 i = 0 := by omega
    have h2 : x.2.val = b - 1 := by omega
    have hx1 : x.1 = i := by
      have := Nat.eq_of_dist_eq_zero h1
      exact Fin.ext this
    have hx2 : x.2 = j0 := by
      apply Fin.ext
      omega
    exact ⟨hx1, hx2⟩
  · rintro ⟨h1, h2⟩
    have hx : x = (i, j0) := Prod.ext h1 h2
    rw [hx]
    unfold Adj
    simp only [emb, newCell, Fin.val_castSucc, Fin.val_last, Nat.dist_self, Nat.zero_add]
    rw [hj0val]
    have := j0.isLt
    rw [Nat.dist_eq_sub_of_le (by omega)]
    omega

end Embed


/-! ## The new column: from run blocks to cells -/

section Final

variable {a : ℕ} {p q : Fin a → Bool}

/-- The order of all new-column entries `i` with `q i = false`, block by block. -/
noncomputable def Lnat (hE3 : E3 p q) : List ℕ :=
  (List.range a).flatMap (seg hE3)

/-- Every entry of `Lnat` is a valid row index. -/
lemma Lnat_lt_a (hE3 : E3 p q) {n : ℕ} (hn : n ∈ Lnat hE3) : n < a := by
  rw [Lnat, List.mem_flatMap] at hn
  obtain ⟨s, hs, hns⟩ := hn
  rw [List.mem_range] at hs
  by_cases hstart : IsStart q s
  · have hmem := (mem_runPath hE3 hstart).mp (by rwa [seg_eq_runPath hE3 hstart] at hns)
    have hle : nextTrue q s ≤ a := nextTrue_le_a q (le_of_lt (isStart_lt hstart))
    omega
  · rw [seg_eq_nil hE3 hstart] at hns
    exact absurd hns (List.not_mem_nil)

lemma Lnat_nodup (hE3 : E3 p q) : (Lnat hE3).Nodup :=
  (segGood_flatMap_range hE3 a (le_refl a)).1

/-- Membership in `Lnat` is exactly being a zero of `q`. -/
lemma mem_Lnat (hE3 : E3 p q) {n : ℕ} (hn : n < a) :
    n ∈ Lnat hE3 ↔ q ⟨n, hn⟩ = false := by
  constructor
  · intro hm
    have hlt := Lnat_lt_a hE3 hm
    rw [Lnat, List.mem_flatMap] at hm
    obtain ⟨s, hs, hns⟩ := hm
    rw [List.mem_range] at hs
    by_cases hstart : IsStart q s
    · have hmem := (mem_runPath hE3 hstart).mp (by rwa [seg_eq_runPath hE3 hstart] at hns)
      have h1 := nextTrue_min hmem.1 hmem.2
      rwa [qe_of_lt hlt] at h1
    · rw [seg_eq_nil hE3 hstart] at hns
      exact absurd hns (List.not_mem_nil)
  · intro hq
    obtain ⟨s, hspec, -⟩ := exists_unique_run q (by rwa [qe_of_lt hn])
    rw [Lnat, List.mem_flatMap]
    refine ⟨s, ?_, ?_⟩
    · rw [List.mem_range]; exact lt_of_le_of_lt hspec.2.1 hn
    · rw [seg_eq_runPath hE3 hspec.1]
      exact (mem_runPath hE3 hspec.1).mpr ⟨hspec.2.1, hspec.2.2⟩

/-- The order condition for `Lnat`. -/
lemma Lnat_segGood (hE3 : E3 p q) : SegGood (Lnat hE3) (PZero p) :=
  segGood_flatMap_range hE3 a (le_refl a)

/-- Exactly one earlier adjacent entry for a non-root; none for a root. -/
lemma Lnat_take_adj (hE3 : E3 p q) (t : Fin (Lnat hE3).length) :
    (p ⟨(Lnat hE3).get t, Lnat_lt_a hE3 (List.get_mem _ t)⟩ = true →
      ∃! x, x ∈ (Lnat hE3).take (t : ℕ) ∧ Nat.dist x ((Lnat hE3).get t) = 1) ∧
    (p ⟨(Lnat hE3).get t, Lnat_lt_a hE3 (List.get_mem _ t)⟩ = false →
      ∀ x, x ∈ (Lnat hE3).take (t : ℕ) → Nat.dist x ((Lnat hE3).get t) ≠ 1) := by
  have hg := Lnat_segGood hE3
  have hlt := Lnat_lt_a hE3 (List.get_mem _ t)
  constructor
  · intro hp
    apply hg.2.1 t
    rintro ⟨h, hpf⟩
    have he : (⟨(Lnat hE3).get t, hlt⟩ : Fin a) = ⟨(Lnat hE3).get t, h⟩ := Fin.ext rfl
    rw [he] at hp
    rw [hp] at hpf
    exact Bool.noConfusion hpf
  · intro hp
    exact hg.2.2 t ⟨hlt, hp⟩

/-- `Lfin` is `Lnat` with the row indices packaged as `Fin a`. -/
noncomputable def Lfin (hE3 : E3 p q) : List (Fin a) :=
  (Lnat hE3).attach.map (fun x => (⟨x.val, Lnat_lt_a hE3 x.prop⟩ : Fin a))

lemma Lfin_mem (hE3 : E3 p q) {i : Fin a} : i ∈ Lfin hE3 ↔ q i = false := by
  rw [Lfin, List.mem_map]
  constructor
  · rintro ⟨x, hx, hxx⟩
    have hxval : x.val = i.val := by
      have := congrArg Fin.val hxx
      simpa using this
    have hmem : x.val ∈ Lnat hE3 := x.prop
    rw [hxval] at hmem
    exact (mem_Lnat hE3 i.isLt).mp hmem
  · intro hq
    have hmem : i.val ∈ Lnat hE3 := (mem_Lnat hE3 i.isLt).mpr hq
    exact ⟨⟨i.val, hmem⟩, List.mem_attach _ _, Fin.ext rfl⟩

lemma Lfin_map_val (hE3 : E3 p q) : (Lfin hE3).map Fin.val = Lnat hE3 := by
  rw [Lfin]
  rw [List.map_map, Function.comp_def]
  rw [show (fun x : {n // n ∈ Lnat hE3} => (⟨x.val, Lnat_lt_a hE3 x.prop⟩ : Fin a).val) =
      Subtype.val from by funext x; rfl]
  exact List.attach_map_subtype_val _

lemma Lfin_length (hE3 : E3 p q) : (Lfin hE3).length = (Lnat hE3).length := by
  simp [Lfin]

lemma Lfin_getElem (hE3 : E3 p q) (i : ℕ) (hi : i < (Lfin hE3).length) :
    (Lfin hE3)[i] = ⟨(Lnat hE3)[i]'(by rwa [← Lfin_length]),
      Lnat_lt_a hE3 (List.getElem_mem _)⟩ := by
  simp only [Lfin, List.getElem_map, List.getElem_attach, Fin.val_mk, Fin.mk.injEq]

lemma Lfin_take_map (hE3 : E3 p q) (m : ℕ) :
    ((Lfin hE3).take m).map Fin.val = (Lnat hE3).take m := by
  rw [List.map_take, Lfin_map_val]

/-- The new column of `S'`, in the order of `ord'`. -/
noncomputable def newL (hE3 : E3 p q) (b : ℕ) : List (Fin a × Fin (b + 1)) :=
  (Lfin hE3).map (fun i => newCell (b := b) i)

@[local simp] lemma newL_length (hE3 : E3 p q) (b : ℕ) :
    (newL hE3 b).length = (Lnat hE3).length := by
  simp [newL, Lfin_length]

lemma newL_getElem (hE3 : E3 p q) (b i : ℕ) (hi : i < (Lfin hE3).length) :
    (newL hE3 b)[i]'(by rw [newL_length, ← Lfin_length]; exact hi) =
      newCell (b := b) ((Lfin hE3)[i]) := by
  simp [newL]

lemma newL_take_map (hE3 : E3 p q) (b m : ℕ) :
    (newL hE3 b).take m = ((Lfin hE3).take m).map (fun i => newCell (b := b) i) := by
  simp [newL, List.map_take]

lemma newL_mem (hE3 : E3 p q) (b : ℕ) {i : Fin a} :
    newCell (b := b) i ∈ newL hE3 b ↔ i ∈ Lfin hE3 := by
  rw [newL, List.mem_map]
  constructor
  · rintro ⟨i', hi', hii⟩
    have hii' : i' = i := newCell_injective hii
    rwa [hii'] at hi'
  · intro hi
    exact ⟨i, hi, rfl⟩

end Final

/-! ## Embeddings of the old board and the new column -/

/-! ## Generic list lemmas -/

lemma existsUnique_congr {α : Type*} {P Q : α → Prop} (h : ∀ x, P x ↔ Q x) :
    (∃! x, P x) ↔ ∃! x, Q x := by
  constructor
  · rintro ⟨x, hx, huniq⟩
    exact ⟨x, (h x).mp hx, fun y hy => huniq y ((h y).mpr hy)⟩
  · rintro ⟨x, hx, huniq⟩
    exact ⟨x, (h x).mpr hx, fun y hy => huniq y ((h y).mp hy)⟩

lemma existsUnique_mem_congr {α : Type*} {l : List α} {P Q : α → Prop}
    (h : ∀ x, P x ↔ Q x) :
    (∃! x, x ∈ l ∧ P x) ↔ ∃! x, x ∈ l ∧ Q x := by
  apply existsUnique_congr
  intro x
  constructor
  · rintro ⟨hx, hp⟩; exact ⟨hx, (h x).mp hp⟩
  · rintro ⟨hx, hq⟩; exact ⟨hx, (h x).mpr hq⟩

lemma existsUnique_map_iff {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (l : List α) (P : β → Prop) :
    (∃! x, x ∈ l.map f ∧ P x) ↔ ∃! y, y ∈ l ∧ P (f y) := by
  constructor
  · rintro ⟨x, ⟨hx, hP⟩, huniq⟩
    rw [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨y, ⟨hy, hP⟩, ?_⟩
    rintro y' ⟨hy', hP'⟩
    exact hf (huniq (f y') ⟨List.mem_map.mpr ⟨y', hy', rfl⟩, hP'⟩)
  · rintro ⟨y, ⟨hy, hP⟩, huniq⟩
    refine ⟨f y, ⟨List.mem_map.mpr ⟨y, hy, rfl⟩, hP⟩, ?_⟩
    rintro x ⟨hx, hP'⟩
    rw [List.mem_map] at hx
    obtain ⟨y', hy', rfl⟩ := hx
    rw [huniq y' ⟨hy', hP'⟩]

lemma existsUnique_append_of_left {α : Type*} {l₁ l₂ : List α} {P : α → Prop}
    (h₁ : ∀ x ∈ l₁, ¬ P x) (h₂ : ∃! x, x ∈ l₂ ∧ P x) :
    ∃! x, x ∈ l₁ ++ l₂ ∧ P x := by
  obtain ⟨x, hx, huniq⟩ := h₂
  refine ⟨x, ⟨List.mem_append_right _ hx.1, hx.2⟩, ?_⟩
  rintro y ⟨hy, hyp⟩
  rw [List.mem_append] at hy
  rcases hy with hy | hy
  · exact absurd hyp (h₁ y hy)
  · exact huniq y ⟨hy, hyp⟩

lemma existsUnique_append_of_right {α : Type*} {l₁ l₂ : List α} {P : α → Prop}
    (h₁ : ∃! x, x ∈ l₁ ∧ P x) (h₂ : ∀ x ∈ l₂, ¬ P x) :
    ∃! x, x ∈ l₁ ++ l₂ ∧ P x := by
  obtain ⟨x, hx, huniq⟩ := h₁
  refine ⟨x, ⟨List.mem_append_left _ hx.1, hx.2⟩, ?_⟩
  rintro y ⟨hy, hyp⟩
  rw [List.mem_append] at hy
  rcases hy with hy | hy
  · exact huniq y ⟨hy, hyp⟩
  · exact absurd hyp (h₂ y hy)

/-- Membership of the cells of the new column in the new order. -/
lemma newL_mem_newCell {a : ℕ} {p q : Fin a → Bool} (hE3 : E3 p q) (b : ℕ) (i : Fin a) :
    newCell (b := b) i ∈ newL hE3 b ↔ q i = false := by
  rw [newL_mem, Lfin_mem]

lemma newL_nodup {a : ℕ} {p q : Fin a → Bool} (hE3 : E3 p q) (b : ℕ) :
    (newL hE3 b).Nodup := by
  rw [newL]
  apply List.Nodup.map (fun i i' h => newCell_injective h)
  rw [Lfin]
  apply List.Nodup.map_on
  · intro x hx y hy hxy
    exact Subtype.ext (by simpa using congrArg Fin.val hxy)
  · apply List.Nodup.of_map (f := Subtype.val)
    rw [List.attach_map_subtype_val]
    exact Lnat_nodup hE3

end Submission.Obl.extend_col

open Submission.Obl.extend_col

theorem Submission.extend_col : ∀ (a b : ℕ) (S : Finset (Fin a × Fin b)) (ord : List (Fin a × Fin b)) (p q : Fin a → Bool) (j0 : Fin b), (∀ j : Fin b, (j : ℕ) ≤ (j0 : ℕ)) → (∀ i : Fin a, ((i, j0) ∈ S ↔ p i = true)) → ((∀ c, c ∈ S → ∀ c', c' ∈ S → ¬ Nat.dist c.1 c'.1 + Nat.dist c.2 c'.2 = 1) ∧ ord.Nodup ∧ (∀ c, c ∈ ord ↔ c ∉ S) ∧ ord ≠ [] ∧ (∀ (pre post : List (Fin (a) × Fin (b))) (c : Fin (a) × Fin (b)), ord = pre ++ c :: post → pre = [] ∨ ∃! p, p ∈ pre ∧ Nat.dist c.1 p.1 + Nat.dist c.2 p.2 = 1)) → (∀ i j : Fin (a), (i : ℕ) + 1 = (j : ℕ) → ¬ (q i = true ∧ q j = true)) → (∀ i : Fin (a), q i = true → p i = false) → (∀ s : Fin (a), q s = false → ((s : ℕ) = 0 ∨ (∃ s' : Fin (a), (s' : ℕ) + 1 = (s : ℕ) ∧ q s' = true)) → ∃! j : Fin (a), p j = false ∧ (s : ℕ) ≤ (j : ℕ) ∧ ∀ k : Fin (a), (s : ℕ) ≤ (k : ℕ) → (k : ℕ) ≤ (j : ℕ) → q k = false) → ∃ (S' : Finset (Fin a × Fin (b + 1))) (ord' : List (Fin a × Fin (b + 1))), ((∀ c, c ∈ S' → ∀ c', c' ∈ S' → ¬ Nat.dist c.1 c'.1 + Nat.dist c.2 c'.2 = 1) ∧ ord'.Nodup ∧ (∀ c, c ∈ ord' ↔ c ∉ S') ∧ ord' ≠ [] ∧ (∀ (pre post : List (Fin (a) × Fin (b + 1))) (c : Fin (a) × Fin (b + 1)), ord' = pre ++ c :: post → pre = [] ∨ ∃! p, p ∈ pre ∧ Nat.dist c.1 p.1 + Nat.dist c.2 p.2 = 1)) ∧ (∀ (i : Fin a) (j : Fin b), ((i, Fin.castSucc j) ∈ S' ↔ (i, j) ∈ S)) ∧ (∀ i : Fin a, ((i, Fin.last b) ∈ S' ↔ q i = true)) := by
  intro a b S ord p q j0 hj0 hlast hcert hE1 hE2 hE3
  classical
  obtain ⟨hSind, hord_nodup, hord_mem, hord_ne, hord_c4⟩ := hcert
  -- The candidate new board and order
  -- membership of an old cell in the new independent set
  have hS'emb : ∀ (i : Fin a) (j : Fin b),
      emb (i, j) ∈ S.image (emb (b := b)) ∪
        (Finset.univ.filter (fun i => q i = true)).image (newCell (b := b)) ↔ (i, j) ∈ S := by
    intro i j
    rw [Finset.mem_union]
    constructor
    · rintro (h | h)
      · obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp h
        exact emb_injective hce ▸ hc
      · obtain ⟨i', hi', hii⟩ := Finset.mem_image.mp h
        exact absurd hii.symm (emb_ne_newCell (i, j) i')
    · intro h
      exact Or.inl (Finset.mem_image.mpr ⟨(i, j), h, rfl⟩)
  have hS'new : ∀ i : Fin a,
      newCell (b := b) i ∈ S.image (emb (b := b)) ∪
        (Finset.univ.filter (fun i => q i = true)).image (newCell (b := b)) ↔ q i = true := by
    intro i
    rw [Finset.mem_union]
    constructor
    · rintro (h | h)
      · obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp h
        exact (emb_ne_newCell c i hce).elim
      · obtain ⟨i', hi', hii⟩ := Finset.mem_image.mp h
        have hiq : q i' = true := (Finset.mem_filter.mp hi').2
        have hii' : i' = i := newCell_injective hii
        rwa [hii'] at hiq
    · intro hq
      exact Or.inr (Finset.mem_image.mpr ⟨i, by simp [hq], rfl⟩)
  have hcases : ∀ c : Fin a × Fin (b + 1),
      c ∈ S.image (emb (b := b)) ∪
        (Finset.univ.filter (fun i => q i = true)).image (newCell (b := b)) →
      (∃ x ∈ S, emb x = c) ∨ (∃ i : Fin a, q i = true ∧ newCell (b := b) i = c) := by
    intro c hc
    rw [Finset.mem_union] at hc
    rcases hc with hc | hc
    · exact Or.inl (Finset.mem_image.mp hc)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
      exact Or.inr ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩
  refine ⟨S.image (emb (b := b)) ∪ (Finset.univ.filter (fun i => q i = true)).image (newCell (b := b)),
          ord.map (emb (b := b)) ++ newL hE3 b, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · -- the certificate conditions
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- independence
      intro c hc c' hc' hadj
      rcases hcases c hc with ⟨x, hxS, rfl⟩ | ⟨i, hiq, rfl⟩
      · rcases hcases c' hc' with ⟨y, hyS, rfl⟩ | ⟨i', hi'q, rfl⟩
        · exact hSind x hxS y hyS ((adj_emb_emb x y).mp hadj)
        · obtain ⟨h1, h2⟩ := (adj_emb_newCell hj0 x i').mp hadj
          have hx : x = (i', j0) := Prod.ext h1 h2
          have hS : (i', j0) ∈ S := hx ▸ hxS
          have hpv : p i' = true := (hlast i').mp hS
          rw [hE2 i' hi'q] at hpv
          exact Bool.noConfusion hpv
      · rcases hcases c' hc' with ⟨y, hyS, rfl⟩ | ⟨i', hi'q, rfl⟩
        · obtain ⟨h1, h2⟩ := (adj_emb_newCell hj0 y i).mp (adj_comm.mp hadj)
          have hy : y = (i, j0) := Prod.ext h1 h2
          have hS : (i, j0) ∈ S := hy ▸ hyS
          have hpv : p i = true := (hlast i).mp hS
          rw [hE2 i hiq] at hpv
          exact Bool.noConfusion hpv
        · have hd : Nat.dist (i : ℕ) (i' : ℕ) = 1 := (adj_newCell_newCell i i').mp hadj
          rcases nat_dist_eq_one_iff hd with h | h
          · exact hE1 i i' h ⟨hiq, hi'q⟩
          · exact hE1 i' i h ⟨hi'q, hiq⟩
    · -- nodup
      rw [List.nodup_append]
      refine ⟨hord_nodup.map emb_injective, newL_nodup hE3 b, ?_⟩
      intro x hx y hy hxy
      rw [List.mem_map] at hx
      obtain ⟨c, hc, rfl⟩ := hx
      rw [newL, List.mem_map] at hy
      obtain ⟨i, hi, rfl⟩ := hy
      exact emb_ne_newCell c i hxy
    · -- the order lists exactly the complement
      intro c
      obtain ⟨i, j'⟩ := c
      rcases Fin.eq_castSucc_or_eq_last j' with ⟨j, hj⟩ | hj
      · have hc : ((i, j') : Fin a × Fin (b + 1)) = emb (i, j) := by simp [emb, hj]
        rw [hc]
        have hnew : emb (i, j) ∉ newL hE3 b := by
          intro hmem
          rw [newL, List.mem_map] at hmem
          obtain ⟨i', hi', hii⟩ := hmem
          exact emb_ne_newCell (i, j) i' hii.symm
        have hold : emb (i, j) ∈ ord.map (emb (b := b)) ↔ (i, j) ∈ ord := by
          rw [List.mem_map]
          constructor
          · rintro ⟨c, hc, hce⟩
            exact emb_injective hce ▸ hc
          · intro h
            exact ⟨(i, j), h, rfl⟩
        rw [List.mem_append]
        rw [hold, hS'emb i j]
        constructor
        · rintro (h | h) hS
          · exact (hord_mem (i, j)).mp h hS
          · exact absurd h hnew
        · intro hS
          left
          exact (hord_mem (i, j)).mpr hS
      · have hc : ((i, j') : Fin a × Fin (b + 1)) = newCell (b := b) i := by simp [newCell, hj]
        rw [hc]
        have hnew : newCell (b := b) i ∈ newL hE3 b ↔ q i = false := newL_mem_newCell hE3 b i
        have hold : newCell (b := b) i ∉ ord.map (emb (b := b)) := by
          intro hmem
          rw [List.mem_map] at hmem
          obtain ⟨c, hc, hce⟩ := hmem
          exact emb_ne_newCell c i hce
        rw [List.mem_append, hnew, hS'new i]
        constructor
        · rintro (h | h) hq
          · exact absurd h hold
          · rw [h] at hq
            exact Bool.noConfusion hq
        · intro hq
          right
          cases hqi : q i with
          | false => rfl
          | true => exact absurd hqi hq
    · -- nonempty
      intro h
      have h1 : ord.map (emb (b := b)) = [] := (List.append_eq_nil_iff.mp h).1
      exact hord_ne (List.map_eq_nil_iff.mp h1)
    · -- the unique-earlier-neighbour condition
      have hindex : ∀ k : Fin (ord.map (emb (b := b)) ++ newL hE3 b).length, 0 < (k : ℕ) →
          ∃! x, x ∈ (ord.map (emb (b := b)) ++ newL hE3 b).take (k : ℕ) ∧
            Adj ((ord.map (emb (b := b)) ++ newL hE3 b).get k) x := by
        intro k hk
        by_cases hkold : (k : ℕ) < ord.length
        · -- position in the old part
          have hget : (ord.map (emb (b := b)) ++ newL hE3 b).get k =
              emb (ord.get ⟨(k : ℕ), hkold⟩) := by
            rw [List.get_eq_getElem, List.getElem_append_left (by simpa using hkold)]
            simp only [List.getElem_map]
            rfl
          have htake : (ord.map (emb (b := b)) ++ newL hE3 b).take (k : ℕ) =
              (ord.take (k : ℕ)).map emb := by
            rw [List.take_append_of_le_length (by simpa using le_of_lt hkold)]
            rw [← List.map_take]
          rw [hget, htake]
          rw [existsUnique_map_iff emb_injective]
          rw [existsUnique_mem_congr (fun y => adj_emb_emb (ord.get ⟨(k : ℕ), hkold⟩) y)]
          exact index_of_c4 Adj ord hord_c4 ⟨(k : ℕ), hkold⟩ hk
        · -- position in the new part
          push_neg at hkold
          have hlen' : (ord.map (emb (b := b)) ++ newL hE3 b).length =
              ord.length + (Lnat hE3).length := by
            simp [newL_length]
          have hklt : (k : ℕ) < ord.length + (Lnat hE3).length := by
            rw [← hlen']
            exact k.isLt
          have hm : (k : ℕ) - ord.length < (Lnat hE3).length := by omega
          have hk_eq : (k : ℕ) = ord.length + ((k : ℕ) - ord.length) := by omega
          have hget : (ord.map (emb (b := b)) ++ newL hE3 b).get k =
              newCell (b := b) ⟨(Lnat hE3).get ⟨(k : ℕ) - ord.length, hm⟩,
                Lnat_lt_a hE3 (List.get_mem _ _)⟩ := by
            rw [List.get_eq_getElem, List.getElem_append_right (by simpa using hkold)]
            simp only [newL, Lfin, newCell, List.getElem_map, List.getElem_attach, List.length_map,
              List.get_eq_getElem]
          have hmap_len : (ord.map (emb (b := b))).length = ord.length := by simp
          have htake : (ord.map (emb (b := b)) ++ newL hE3 b).take (k : ℕ) =
              ord.map (emb (b := b)) ++ (newL hE3 b).take ((k : ℕ) - ord.length) := by
            rw [hk_eq, List.take_append, List.take_of_length_le (by rw [hmap_len]; omega), hmap_len,
              Nat.add_sub_cancel_left]
          rw [hget, htake]
          set m := (k : ℕ) - ord.length with hm_def
          have hm_lt : m < (Lnat hE3).length := hm
          set t : Fin (Lnat hE3).length := ⟨m, hm_lt⟩ with ht_def
          set c : Fin a := ⟨(Lnat hE3).get t, Lnat_lt_a hE3 (List.get_mem _ t)⟩ with hc_def
          have hold_none : p c = true → ∀ x ∈ ord.map (emb (b := b)), ¬ Adj (newCell (b := b) c) x := by
            intro hp x hx hadj
            rw [List.mem_map] at hx
            obtain ⟨y, hy, rfl⟩ := hx
            obtain ⟨h1, h2⟩ := (adj_emb_newCell hj0 y c).mp (adj_comm.mp hadj)
            have hy' : y = (c, j0) := Prod.ext h1 h2
            have hS : (c, j0) ∈ S := (hlast c).mpr hp
            have hnotS : (c, j0) ∉ S := (hord_mem (c, j0)).mp (hy' ▸ hy)
            exact hnotS hS
          have hold_one : p c = false →
              ∃! x, x ∈ ord.map (emb (b := b)) ∧ Adj (newCell (b := b) c) x := by
            intro hp
            have hS : (c, j0) ∉ S := by
              intro hmem
              have := (hlast c).mp hmem
              rw [hp] at this
              exact Bool.noConfusion this
            have hord : (c, j0) ∈ ord := (hord_mem (c, j0)).mpr hS
            refine ⟨emb (c, j0), ⟨List.mem_map.mpr ⟨(c, j0), hord, rfl⟩, ?_⟩, ?_⟩
            · exact (adj_comm).mpr ((adj_emb_newCell hj0 (c, j0) c).mpr ⟨rfl, rfl⟩)
            · rintro x ⟨hx, hadj⟩
              rw [List.mem_map] at hx
              obtain ⟨y, hy, rfl⟩ := hx
              obtain ⟨h1, h2⟩ := (adj_emb_newCell hj0 y c).mp (adj_comm.mp hadj)
              exact congrArg emb (Prod.ext h1 h2)
          have hstep3 : (∃! x, x ∈ (Lfin hE3).take m ∧ Adj (newCell (b := b) c) (newCell (b := b) x)) ↔
              (∃! x, x ∈ (Lfin hE3).take m ∧ Nat.dist (x : ℕ) ((Lnat hE3).get t) = 1) := by
            apply existsUnique_mem_congr
            intro i
            rw [adj_newCell_newCell]
            constructor
            · intro h; rw [Nat.dist_comm]; exact h
            · intro h; rw [Nat.dist_comm]; exact h
          have hstep4 : (∃! y, y ∈ (Lfin hE3).take m ∧
              Nat.dist (y : ℕ) ((Lnat hE3).get t) = 1) ↔
              (∃! x, x ∈ (Lnat hE3).take m ∧ Nat.dist x ((Lnat hE3).get t) = 1) := by
            rw [← Lfin_take_map]
            exact (existsUnique_map_iff (f := Fin.val) Fin.val_injective
              (l := (Lfin hE3).take m) (P := fun n => Nat.dist n ((Lnat hE3).get t) = 1)).symm
          have hnew_iff : (∃! x, x ∈ (newL hE3 b).take m ∧ Adj (newCell (b := b) c) x) ↔
              (∃! n, n ∈ (Lnat hE3).take m ∧ Nat.dist n ((Lnat hE3).get t) = 1) := by
            rw [newL_take_map]
            rw [existsUnique_map_iff (newCell_injective (a := a) (b := b))]
            exact hstep3.trans hstep4
          have hnew_pos : p c = true →
              ∃! x, x ∈ (newL hE3 b).take m ∧ Adj (newCell (b := b) c) x := by
            intro hp
            exact hnew_iff.mpr ((Lnat_take_adj hE3 t).1 hp)
          have hnew_none : p c = false →
              ∀ x ∈ (newL hE3 b).take m, ¬ Adj (newCell (b := b) c) x := by
            intro hp x hx hadj
            rw [newL_take_map] at hx
            rw [List.mem_map] at hx
            obtain ⟨i, hi, rfl⟩ := hx
            have hdist : Nat.dist (c : ℕ) (i : ℕ) = 1 := (adj_newCell_newCell c i).mp hadj
            have hi' : (i : ℕ) ∈ (Lnat hE3).take m := by
              have h2 : (i : ℕ) ∈ ((Lfin hE3).take m).map Fin.val := List.mem_map.mpr ⟨i, hi, rfl⟩
              rwa [Lfin_take_map] at h2
            have hdist' : Nat.dist (i : ℕ) ((Lnat hE3).get t) = 1 := by
              rw [Nat.dist_comm]
              exact hdist
            exact (Lnat_take_adj hE3 t).2 hp (i : ℕ) hi' hdist' 
          by_cases hp : p c = true
          · exact existsUnique_append_of_left (hold_none hp) (hnew_pos hp)
          · have hpf : p c = false := by
              cases h : p c with
              | false => rfl
              | true => exact absurd h hp
            exact existsUnique_append_of_right (hold_one hpf) (hnew_none hpf)
      exact c4_of_index Adj (ord.map (emb (b := b)) ++ newL hE3 b) hindex
  · -- the old cells are unchanged
    intro i j
    exact hS'emb i j
  · -- the new column is exactly `q`
    intro i
    exact hS'new i

