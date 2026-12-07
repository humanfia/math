import Submission.Obl.Piccirillo__shearedGridToBraidClosure.IntegerTracks

/-! Consecutive groups of edges often lie in disjoint depth intervals in
both frames. Check these intervals once per pair of groups. Overlapping
boxes fall back to testing the individual edges. -/
namespace Submission.Obl.Piccirillo__shearedGridToBraidClosure.GroupedRows

open IntegerTracks

inductive Axis | x | y | z

def coord : Axis → Vec → ℤ
  | .x => Vec.x
  | .y => Vec.y
  | .z => Vec.z

structure Limits where
  lo : ℤ
  hi : ℤ

def Limits.join (a b : Limits) : Limits := ⟨min a.lo b.lo, max a.hi b.hi⟩

def edgeLimits (v : Sample → ℤ) (e : Span) : Limits :=
  ⟨min (v e.1) (v e.2), max (v e.1) (v e.2)⟩

def limits (v : Sample → ℤ) : List Span → Limits
  | [] => ⟨0,0⟩
  | [e] => edgeLimits v e
  | e :: f :: es => (edgeLimits v e).join (limits v (f::es))

def Limits.Contains (b : Limits) (v : Sample → ℤ) (e : Span) : Prop :=
  b.lo ≤ v e.1 ∧ b.lo ≤ v e.2 ∧ v e.1 ≤ b.hi ∧ v e.2 ≤ b.hi

theorem edge_contains (v : Sample → ℤ) (e : Span) : (edgeLimits v e).Contains v e :=
  ⟨min_le_left ..,min_le_right ..,le_max_left ..,le_max_right ..⟩

theorem join_left {a : Limits} (b : Limits) {v : Sample → ℤ} {e : Span}
    (h : a.Contains v e) : (a.join b).Contains v e :=
  ⟨(min_le_left ..).trans h.1,(min_le_left ..).trans h.2.1,
   h.2.2.1.trans (le_max_left ..),h.2.2.2.trans (le_max_left ..)⟩

theorem join_right (a : Limits) {b : Limits} {v : Sample → ℤ} {e : Span}
    (h : b.Contains v e) : (a.join b).Contains v e :=
  ⟨(min_le_right ..).trans h.1,(min_le_right ..).trans h.2.1,
   h.2.2.1.trans (le_max_right ..),h.2.2.2.trans (le_max_right ..)⟩

theorem mem_limits (v : Sample → ℤ) (es : List Span) (e : Span) (h : e ∈ es) :
    (limits v es).Contains v e := by
  induction es with
  | nil => simp at h
  | cons a es ih =>
    cases es with
    | nil =>
      obtain rfl := List.mem_singleton.mp h
      exact edge_contains v e
    | cons b bs =>
      rcases List.mem_cons.mp h with rfl | he
      · exact join_left _ (edge_contains v e)
      · exact join_right _ (ih he)

def boxesBefore (d : Axis) (g h : List Span) : Prop :=
  (limits (fun s => coord d s.initial) g).hi < (limits (fun s => coord d s.initial) h).lo ∧
  (limits (fun s => coord d s.final) g).hi < (limits (fun s => coord d s.final) h).lo

local instance (d : Axis) (g h : List Span) : Decidable (boxesBefore d g h) := by
  unfold boxesBefore
  infer_instance

def okAlong (v : Sample → ℤ) (e f : Span) :=
  decide (v e.1 < v f.1 ∧ v e.1 ≤ v f.2 ∧ v e.2 ≤ v f.1 ∧ v e.2 ≤ v f.2)

def axisBefore (d : Axis) (e f : Span) :=
  okAlong (fun s => coord d s.initial) e f && okAlong (fun s => coord d s.final) e f

theorem okAlong_of_gap {g h : List Span} {e f : Span} (eg : e ∈ g) (fh : f ∈ h)
    (v : Sample → ℤ) (gap : (limits v g).hi < (limits v h).lo) : okAlong v e f = true := by
  obtain ⟨_,_,a,b⟩ := mem_limits v g e eg
  obtain ⟨c,d,_,_⟩ := mem_limits v h f fh
  exact decide_eq_true ⟨(a.trans_lt gap).trans_le c, (a.trans gap.le).trans d,
    (b.trans gap.le).trans c, (b.trans gap.le).trans d⟩

theorem axisBefore_of_box {g h : List Span} {e f : Span} (eg : e ∈ g) (fh : f ∈ h)
    (d : Axis) (gap : boxesBefore d g h) : axisBefore d e f = true :=
  Bool.and_eq_true_iff.mpr ⟨okAlong_of_gap eg fh _ gap.1,okAlong_of_gap eg fh _ gap.2⟩

theorem separated_of_axis (ds : List Vec) (e f : Span) (d : Axis)
    (gap : axisBefore d e f = true ∨ axisBefore d f e = true) : separated ds e f = true := by
  simp only [separated,Bool.or_eq_true]
  cases d with
  | x => exact Or.inl (Or.inl (Or.inl (Bool.or_eq_true_iff.mpr gap)))
  | y => exact Or.inl (Or.inl (Or.inr (Bool.or_eq_true_iff.mpr gap)))
  | z => exact Or.inl (Or.inr (Bool.or_eq_true_iff.mpr gap))

/-- Strict separation of the boxes at both times suffices for every pair of spans. -/
def groupTest (ds : List Vec) (g h : List Span) : Bool :=
  [Axis.x,Axis.z,Axis.y].any (fun d => decide (boxesBefore d g h ∨ boxesBefore d h g)) ||
    g.all fun e => h.all (separated ds e)

theorem group_sound (ds : List Vec) {g h : List Span} (test : groupTest ds g h = true)
    (e : Span) (eg : e ∈ g) (f : Span) (fh : f ∈ h) : separated ds e f = true := by
  rcases Bool.or_eq_true_iff.mp test with a|b
  · obtain ⟨d,_,v⟩ := List.any_eq_true.mp a
    exact separated_of_axis ds e f d ((of_decide_eq_true v).imp
      (axisBefore_of_box eg fh d) (axisBefore_of_box fh eg d))
  · exact List.all_eq_true.mp (List.all_eq_true.mp b e eg) f fh

def chunks {α : Type} (size : ℕ) : ℕ → List α → List (List α)
  | 0, es => [es]
  | _+1, [] => []
  | n+1, e::es => (e::es).take size :: chunks size n ((e::es).drop size)

theorem flatten_chunks {α : Type} (size n : ℕ) (es : List α) :
    (chunks size n es).flatten = es := by
  induction n generalizing es with
  | zero => simp [chunks]
  | succ n ih => cases es <;> simp [chunks,ih]

theorem checked_rows_iff (ds : List Vec) (es : List Span) {k : ℕ} (hk : es.length ≤ k) :
    rows ds k es = true ↔ es.Pairwise (fun e f => separated ds e f = true) := by
  induction es generalizing k with
  | nil => cases k <;> simp [rows]
  | cons e es ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      simp [rows,ih (by simpa using hk : es.length ≤ k),List.pairwise_cons,List.all_eq_true]

def groupRows (ds : List Vec) : List (List Span) → Bool
  | [] => true
  | g::gs => rows ds g.length g && gs.all (groupTest ds g) && groupRows ds gs

theorem groups_sound (ds : List Vec) (gs : List (List Span)) (test : groupRows ds gs = true) :
    gs.flatten.Pairwise (fun e f => separated ds e f = true) := by
  induction gs with
  | nil => exact .nil
  | cons g gs ih =>
    obtain ⟨both,rest⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨own,others⟩ := Bool.and_eq_true_iff.mp both
    rw [List.flatten_cons,List.pairwise_append]
    refine ⟨(checked_rows_iff ds g le_rfl).mp own,ih rest,?_⟩
    intro e eg f hf
    obtain ⟨h,hg,fh⟩ := List.mem_flatten.mp hf
    exact group_sound ds (List.all_eq_true.mp others h hg) e eg f fh

theorem checked_rows_of_chunks (ds : List Vec) (es : List Span) (k : ℕ) (hk : es.length ≤ k)
    (size n : ℕ) (test : groupRows ds (chunks size n es) = true) : rows ds k es = true := by
  exact (checked_rows_iff ds es hk).mpr (flatten_chunks size n es ▸ groups_sound ds _ test)

end Submission.Obl.Piccirillo__shearedGridToBraidClosure.GroupedRows
