-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSortedRows.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRows
import Mathlib.Data.List.Sort

/- Adapted from this LOT tree, o134/x0435 on x0290-sorted-rows,
595c8668, DiskSortedRows.lean. -/

/-! Combine coefficients at a common source and dot mask while retaining the
order of the incoming row. Crossing extensions produce their terms by source,
so insertion into a sorted suffix often finishes at the first comparison. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.SortedRows

private abbrev Key := ℕ × ℕ
local instance : Ord Key := lexOrd

private def key (x : Term) : Key := (x.src,x.dots)
private def before (a b : Term) := compare (key a) (key b) = .lt

private theorem neq_of_before {a b : Term} (h : before a b) : key a ≠ key b := by
  intro e
  change compare (key a) (key b) = .lt at h
  rw [e,Std.compare_self] at h
  contradiction

local instance : Std.Irrefl before where
  irrefl _a h := neq_of_before h rfl

local instance : Std.Antisymm before where
  antisymm a _b h g := False.elim (neq_of_before (a := a) (b := a) (Std.TransCmp.lt_trans h g) rfl)

def place (x : Term) : List Term → List Term
  | [] => [x]
  | y :: ys =>
    match (compare x.src y.src).then (compare x.dots y.dots) with
    | .lt => x :: y :: ys
    | .eq => if x.coeff + y.coeff = 0 then ys else ⟨x.src,x.dots,x.coeff+y.coeff⟩ :: ys
    | .gt => y :: place x ys

/-- Accumulate equal source and dot pairs, inserting into the sorted suffix. -/
def gather : List Term → List Term
  | [] => []
  | x :: xs => if x.coeff = 0 then gather xs else place x (gather xs)

private def score (k : Key) (xs : List Term) : ℤ :=
  Rows.eval (fun a b => if (a,b) = k then (1 : ℤ) else 0) xs

@[local simp] private theorem score_nil (k : Key) : score k [] = 0 := rfl

@[local simp] private theorem score_cons (k : Key) (a : Term) (xs : List Term) :
    score k (a :: xs) = (if key a = k then a.coeff else 0) + score k xs := by
  by_cases h : key a = k <;> simp [score,Rows.eval,key] at h ⊢ <;> simp [h]

private theorem score_place (k : Key) (a : Term) (ys : List Term) :
    score k (place a ys) = (if key a = k then a.coeff else 0) + score k ys := by
  induction ys with
  | nil => simp [place]
  | cons y ys ih =>
    change score k (match compare (key a) (key y) with
      | .lt => a :: y :: ys
      | .eq => if a.coeff + y.coeff = 0 then ys else ⟨a.src,a.dots,a.coeff+y.coeff⟩ :: ys
      | .gt => y :: place a ys) = _
    cases e : compare (key a) (key y) with
    | lt => simp
    | gt => simp only [score_cons,ih]; ac_rfl
    | eq =>
      have E : key a = key y := Std.compare_eq_iff_eq.mp e
      by_cases z : a.coeff + y.coeff = 0 <;> by_cases h : key y = k <;>
        simp [z,score_cons,show key ⟨a.src,a.dots,a.coeff+y.coeff⟩ = key a from rfl,E,h] <;> omega

private theorem score_gather (k : Key) (xs : List Term) : score k (gather xs) = score k xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a.coeff = 0 <;> simp [gather,h,score_place,ih]

private def Proper (xs : List Term) := xs.Pairwise before ∧ ∀ a ∈ xs, a.coeff ≠ 0

private theorem collect_proper (xs : List Term) : Proper (collect xs) := by
  unfold collect
  let m := xs.foldl (init := (∅ : Std.TreeMap Key ℤ))
    (fun t a => t.insert (a.src,a.dots) (t.getD (a.src,a.dots) 0 + a.coeff))
  let toTerm (p : Key × ℤ) : Option Term :=
    if p.2 == 0 then none else some ⟨p.1.1,p.1.2,p.2⟩
  change Proper (m.toList.filterMap toTerm)
  have orders : m.toList.Pairwise (fun a b => compare a.1 b.1 = .lt) := by
    apply (List.pairwise_map (f := Prod.fst) (R := fun x y : Key => compare x y = .lt) (l := m.toList)).mp
    simpa only [Std.TreeMap.map_fst_toList_eq_keys] using m.ordered_keys
  have part {p : Key × ℤ} {a : Term} (h : toTerm p = some a) :
      key a = p.1 ∧ a.coeff ≠ 0 := by
    rcases p with ⟨⟨i,d⟩,z⟩
    by_cases zero : z = 0
    · simp [toTerm,zero] at h
    · simp [toTerm,zero] at h
      subst a
      exact ⟨rfl,zero⟩
  refine ⟨List.Pairwise.filterMap toTerm ?_ orders,?_⟩
  · intro p q op a hp b hq
    simpa only [before,(part hp).1,(part hq).1] using op
  · intro a ha
    obtain ⟨p,_,hp⟩ := List.mem_filterMap.mp ha
    exact (part hp).2

private theorem score_absent (k : Key) (xs : List Term)
    (h : ∀ a ∈ xs, key a ≠ k) : score k xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have head : key a ≠ k := h a List.mem_cons_self
    rw [score_cons,ite_eq_right head,zero_add]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem score_member {xs : List Term} (h : xs.Pairwise before) {a : Term} (ha : a ∈ xs) :
    score (key a) xs = a.coeff := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨prior,ordered⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with rfl|mem
    · have away := score_absent _ _ (fun w hw => Ne.symm (neq_of_before (prior w hw)))
      simp [away]
    · simpa only [score_cons,ite_eq_right (neq_of_before (prior _ mem)),zero_add] using ih ordered mem

private theorem proper_eq {xs ys : List Term} (hx : Proper xs) (hy : Proper ys)
    (h : ∀ k, score k xs = score k ys) : xs = ys := by
  have sub {u v : List Term} (hu : Proper u) (hv : Proper v)
      (eq : ∀ k, score k u = score k v) (a : Term) (ha : a ∈ u) : a ∈ v := by
    have vscore : score (key a) v = a.coeff := (eq _).symm.trans (score_member hu.1 ha)
    have ex : ∃ b ∈ v, key b = key a := by
      by_contra! away
      exact hu.2 _ ha (vscore.symm.trans (score_absent _ _ away))
    obtain ⟨b,hb,eqk⟩ := ex
    have coeff := score_member hv.1 hb
    rw [eqk,vscore] at coeff
    have same : b = a := by
      cases a; cases b; simp_all [key]
    simpa only [same] using hb
  exact hx.1.eq_of_mem_iff hy.1 (fun a => ⟨sub hx hy h a,sub hy hx (fun k => (h k).symm) a⟩)


private theorem place_after (z a : Term) (ys : List Term) (ha : before z a)
    (tail : ∀ y ∈ ys, before z y) : ∀ t ∈ place a ys, before z t := by
  induction ys with
  | nil => simpa [place] using ha
  | cons y ys ih =>
    have hy := tail y List.mem_cons_self
    have rest (u) (hu : u ∈ ys) := tail u (List.mem_cons_of_mem _ hu)
    intro t ht
    unfold place at ht
    split at ht
    · simp only [List.mem_cons] at ht
      rcases ht with rfl|rfl|mem
      · exact ha
      · exact hy
      · exact rest _ mem
    · split at ht
      · exact rest _ ht
      · rcases List.mem_cons.mp ht with rfl|mem
        · exact ha
        · exact rest _ mem
    · rcases List.mem_cons.mp ht with rfl|mem
      · exact hy
      · exact ih rest _ mem

private theorem place_proper (a : Term) (nz : a.coeff ≠ 0) (ys : List Term) (H : Proper ys) :
    Proper (place a ys) := by
  induction ys with
  | nil => simpa [place,Proper] using nz
  | cons y ys ih =>
    obtain ⟨prior,order⟩ := List.pairwise_cons.mp H.1
    have rest : Proper ys := ⟨order,fun t ht => H.2 _ (List.mem_cons_of_mem _ ht)⟩
    have ny := H.2 y List.mem_cons_self
    change Proper (match compare (key a) (key y) with
      | .lt => a :: y :: ys
      | .eq => if a.coeff + y.coeff = 0 then ys else ⟨a.src,a.dots,a.coeff+y.coeff⟩ :: ys
      | .gt => y :: place a ys)
    cases e : compare (key a) (key y) with
    | lt =>
      refine ⟨List.pairwise_cons.mpr ⟨?_,H.1⟩,?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl|mem
        · exact e
        · exact Std.TransCmp.lt_trans e (prior _ mem)
      · intro t ht
        rcases List.mem_cons.mp ht with rfl|mem
        · exact nz
        · exact H.2 _ mem
    | eq =>
      have eqk : key a = key y := Std.compare_eq_iff_eq.mp e
      change Proper (if a.coeff + y.coeff = 0 then ys else (⟨a.src,a.dots,a.coeff+y.coeff⟩ : Term) :: ys)
      split
      · exact rest
      · rename_i sumNZ
        refine ⟨List.pairwise_cons.mpr ⟨?_,order⟩,?_⟩
        · intro t ht
          change compare (key a) (key t) = .lt
          rw [eqk]; exact prior _ ht
        · intro t ht
          rcases List.mem_cons.mp ht with rfl|mem
          · exact sumNZ
          · exact rest.2 _ mem
    | gt =>
      have rev : before y a := by
        change compare (key y) (key a) = .lt
        rw [Std.OrientedOrd.eq_swap, e]
        rfl
      have q := ih rest
      refine ⟨List.pairwise_cons.mpr ⟨place_after _ _ _ rev prior,q.1⟩,?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl|mem
      · exact ny
      · exact q.2 _ mem

private theorem gather_proper (xs : List Term) : Proper (gather xs) := by
  induction xs with
  | nil => simp [gather,Proper]
  | cons a xs ih =>
    by_cases zero : a.coeff = 0
    · simpa [gather,zero] using ih
    · simpa [gather,zero] using place_proper a zero _ ih

/-- The insertion sum gives exactly the original ordered list of nonzero coefficients. -/
theorem gather_eq_collect (xs : List Term) : gather xs = collect xs := by
  apply proper_eq (gather_proper xs) (collect_proper xs)
  intro k
  rw [score_gather]
  exact (Rows.eval_collect (fun a b => if (a,b) = k then (1 : ℤ) else 0) xs).symm

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.SortedRows
