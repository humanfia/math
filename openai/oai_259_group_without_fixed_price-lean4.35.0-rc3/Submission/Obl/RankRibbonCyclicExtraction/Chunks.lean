import Mathlib

namespace Submission.Obl.RankRibbonCyclicExtraction

variable {X : Type*}

/-- Split a spelling into its initial unmarked prefix and marked letters followed
by their exact unmarked suffixes. -/
def splitMarked (P : X → Bool) : List X → List X × List (X × List X)
  | [] => ([], [])
  | a :: L =>
    let t := splitMarked P L
    if P a then ([], (a, t.1) :: t.2) else (a :: t.1, t.2)

/-- Recovering a linear spelling from its marked blocks is literal equality. -/
theorem splitMarked_reconstruct (P : X → Bool) (L : List X) :
    (splitMarked P L).1 ++
      (splitMarked P L).2.flatMap (fun t => t.1 :: t.2) = L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases ha : P a = true
    · simpa [splitMarked, ha] using congrArg (List.cons a) ih
    · simpa [splitMarked, ha] using congrArg (List.cons a) ih

/-- The block heads are exactly the original marked subsequence. -/
theorem splitMarked_heads (P : X → Bool) (L : List X) :
    (splitMarked P L).2.map Prod.fst = L.filter P := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases ha : P a = true <;> simp [splitMarked, ha, ih]

/-- All letters in the initial prefix are unmarked. -/
theorem splitMarked_prefix (P : X → Bool) (L : List X) :
    ∀ a ∈ (splitMarked P L).1, P a = false := by
  induction L with
  | nil => simp [splitMarked]
  | cons a L ih =>
    by_cases ha : P a = true
    · simp [splitMarked, ha]
    · simp only [splitMarked, ha, Bool.false_eq_true, ↓reduceIte]
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Bool.eq_false_iff.mpr ha
      · exact ih b hb

/-- Every block begins with a marked letter and its entire gap is unmarked. -/
theorem splitMarked_blocks (P : X → Bool) (L : List X) :
    ∀ t ∈ (splitMarked P L).2, P t.1 = true ∧ ∀ a ∈ t.2, P a = false := by
  induction L with
  | nil => simp [splitMarked]
  | cons a L ih =>
    by_cases ha : P a = true
    · simp only [splitMarked, ha, ↓reduceIte, List.mem_cons]
      intro t ht
      rcases ht with rfl | ht
      · exact ⟨ha, splitMarked_prefix P L⟩
      · exact ih t ht
    · simpa [splitMarked, ha] using ih

/-- Move an initial unmarked prefix to the final gap. -/
def closeMarked (pre : List X) : List (X × List X) → List (X × List X)
  | [] => []
  | [t] => [(t.1, t.2 ++ pre)]
  | t :: u :: ts => t :: closeMarked pre (u :: ts)

theorem closeMarked_heads (pre : List X) (ts : List (X × List X)) :
    (closeMarked pre ts).map Prod.fst = ts.map Prod.fst := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases ts with
    | nil => rfl
    | cons u ts => simp only [closeMarked, List.map_cons, ih]

theorem closeMarked_flatMap (pre : List X) (ts : List (X × List X)) (hne : ts ≠ []) :
    (closeMarked pre ts).flatMap (fun t => t.1 :: t.2) =
      ts.flatMap (fun t => t.1 :: t.2) ++ pre := by
  induction ts with
  | nil => contradiction
  | cons t ts ih =>
    cases ts with
    | nil => simp [closeMarked]
    | cons u ts =>
      simp only [closeMarked, List.flatMap_cons, ih (List.cons_ne_nil _ _), List.append_assoc]

theorem closeMarked_blocks (P : X → Bool) (pre : List X) (ts : List (X × List X))
    (hp : ∀ a ∈ pre, P a = false)
    (ht : ∀ t ∈ ts, P t.1 = true ∧ ∀ a ∈ t.2, P a = false) :
    ∀ t ∈ closeMarked pre ts, P t.1 = true ∧ ∀ a ∈ t.2, P a = false := by
  induction ts with
  | nil => simp [closeMarked]
  | cons t ts ih =>
    cases ts with
    | nil =>
      simp only [closeMarked, List.mem_singleton]
      intro u hu
      subst u
      refine ⟨(ht t (by simp)).1, ?_⟩
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact (ht t (by simp)).2 a ha
      · exact hp a ha
    | cons u ts =>
      simp only [closeMarked, List.mem_cons]
      intro z hz
      rcases hz with rfl | hz
      · exact ht z (by simp)
      · exact ih (fun z hz => ht z (List.mem_cons_of_mem t hz)) z hz

/-- Every cyclic spelling with a marked occurrence has an exact marked-block
partition, with the leading unmarked letters in the closing gap. -/
theorem exists_cyclic_chunks (P : X → Bool) (L : List X) (h : L.filter P ≠ []) :
    ∃ k : ℕ, ∃ ts : List (X × List X),
      ts.map Prod.fst = L.filter P ∧
      (∀ t ∈ ts, P t.1 = true ∧ ∀ a ∈ t.2, P a = false) ∧
      ts.flatMap (fun t => t.1 :: t.2) = L.rotate k := by
  let s := splitMarked P L
  have hs : s.2 ≠ [] := by
    intro he
    have hh := splitMarked_heads P L
    change s.2.map Prod.fst = L.filter P at hh
    rw [he] at hh
    exact h hh.symm
  refine ⟨s.1.length, closeMarked s.1 s.2, ?_, ?_, ?_⟩
  · rw [closeMarked_heads]
    exact splitMarked_heads P L
  · exact closeMarked_blocks P s.1 s.2 (splitMarked_prefix P L) (splitMarked_blocks P L)
  · rw [closeMarked_flatMap s.1 s.2 hs]
    have he : L = s.1 ++ s.2.flatMap (fun t => t.1 :: t.2) :=
      (splitMarked_reconstruct P L).symm
    rw [he, List.rotate_append_length_eq]

/-- Nodup marked heads let the exact gaps be indexed by their original darts. -/
theorem exists_cyclic_gaps [DecidableEq X] (P : X → Bool) (L : List X)
    (hn : L.Nodup) (h : L.filter P ≠ []) :
    ∃ k : ℕ, ∃ g : X → List X,
      (∀ a ∈ L.filter P, ∀ b ∈ g a, P b = false) ∧
      (L.filter P).flatMap (fun a => a :: g a) = L.rotate k := by
  classical
  obtain ⟨k, ts, hh, hp, he⟩ := exists_cyclic_chunks P L h
  have hheads : (ts.map Prod.fst).Nodup := hh.symm ▸ hn.filter P
  have hinj := List.inj_on_of_nodup_map hheads
  let g : X → List X := fun a =>
    if ha : ∃ gap : List X, (a, gap) ∈ ts then Classical.choose ha else []
  have hg : ∀ t ∈ ts, g t.1 = t.2 := by
    intro t ht
    have hx : ∃ gap : List X, (t.1, gap) ∈ ts := ⟨t.2, ht⟩
    have hchosen : (t.1, Classical.choose hx) ∈ ts := Classical.choose_spec hx
    have heq : (t.1, Classical.choose hx) = t := hinj hchosen ht rfl
    simpa only [g, dif_pos hx] using congrArg Prod.snd heq
  refine ⟨k, g, ?_, ?_⟩
  · intro a ha b hb
    rw [← hh] at ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    rw [hg t ht] at hb
    exact (hp t ht).2 b hb
  · rw [← hh, List.flatMap_map]
    calc
      ts.flatMap (fun t => t.1 :: g t.1) = ts.flatMap (fun t => t.1 :: t.2) := by
        change (ts.map _).flatten = (ts.map _).flatten
        congr 1
        exact List.map_inj_left.mpr (fun t ht => by rw [hg t ht])
      _ = L.rotate k := he

end Submission.Obl.RankRibbonCyclicExtraction
