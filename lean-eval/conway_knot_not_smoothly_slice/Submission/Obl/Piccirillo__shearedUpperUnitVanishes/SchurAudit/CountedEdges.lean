-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/SchurAudit/CountedEdges.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Incidence

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Audit.Counted

abbrev Edge := ℕ × Term

def fromColumn (S : Stage) (f : Bool) (i : ℕ) : List Edge :=
  if i < S.size ∧ S.keepColumn f i = true then
    ((S.columnsAt f i).filter (fun a => S.keepRow f a.dest)).map (Prod.mk i)
  else []

def fromRow (S : Stage) (f : Bool) (inc : ℕ → Row) (z : ℕ) : List Edge :=
  if S.keepRow f z then
    ((inc z).filter (fun b => S.keepColumn f b.dest)).map
      (fun b => (b.dest,⟨z,b.dots,b.coeff⟩))
  else []

private theorem mem_column {S : Stage} {f : Bool} {i : ℕ} {e : Edge} :
    e ∈ fromColumn S f i ↔ e.1 = i ∧ i < S.size ∧ S.keepColumn f i = true ∧
      e.2 ∈ S.columnsAt f i ∧ S.keepRow f e.2.dest = true := by
  unfold fromColumn
  split
  next h =>
    obtain ⟨hi,ci⟩ := h
    rcases e with ⟨j,t⟩
    simp only [List.mem_map,List.mem_filter,Prod.mk.injEq,hi,ci,true_and]
    constructor
    · rintro ⟨a,ha,eq,rfl⟩
      exact ⟨eq.symm,ha⟩
    · rintro ⟨rfl,ht⟩
      exact ⟨t,ht,rfl,rfl⟩
  next h =>
    simp only [List.not_mem_nil,false_iff]
    exact fun p => h ⟨p.2.1,p.2.2.1⟩

private theorem mem_row {S : Stage} {f : Bool} {inc : ℕ → Row} {i z k d : ℕ} {c : ℤ} :
    (i,⟨z,d,c⟩) ∈ fromRow S f inc k ↔ z = k ∧ S.keepRow f k = true ∧
      (⟨i,d,c⟩ : Term) ∈ inc k ∧ S.keepColumn f i = true := by
  unfold fromRow
  split
  next h =>
    simp only [List.mem_map,List.mem_filter,Prod.mk.injEq,Term.mk.injEq,h,true_and]
    constructor
    · rintro ⟨⟨j,e,v⟩,ha,eq₁,eq₂,eq₃,eq₄⟩
      simp only at eq₁ eq₃ eq₄
      subst j; subst e; subst v
      exact ⟨eq₂.symm,ha⟩
    · rintro ⟨rfl,hm,hc⟩
      exact ⟨⟨i,d,c⟩,⟨hm,hc⟩,rfl,rfl,rfl,rfl⟩
  next h => simp [h]

private def collect (xs : ℕ → List Edge) : ℕ → List Edge
  | 0 => []
  | n+1 => collect xs n ++ xs n

private theorem mem_collect {xs : ℕ → List Edge} {e : Edge} (n : ℕ) :
    e ∈ collect xs n ↔ ∃ i < n, e ∈ xs i := by
  induction n with
  | zero => simp [collect]
  | succ n ih =>
    rw [collect,List.mem_append,ih]
    constructor
    · rintro (⟨i,hi,hm⟩ | hm)
      · exact ⟨i,Nat.lt_succ_of_lt hi,hm⟩
      · exact ⟨n,Nat.lt_succ_self _,hm⟩
    · rintro ⟨i,hi,hm⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
      · exact Or.inl ⟨i,h,hm⟩
      · exact Or.inr hm

private theorem columns_nodup {S : Stage} {f : Bool}
    (order : ∀ i < S.size, S.keepColumn f i = true → (S.columnsAt f i).Pairwise Before)
    (n : ℕ) : (collect (fromColumn S f) n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    apply List.nodup_append.mpr
    refine ⟨ih,?_,?_⟩
    · unfold fromColumn
      split
      next h =>
        apply List.Nodup.map (fun _ _ e => (Prod.mk.inj e).2)
        apply List.Nodup.filter
        change (S.columnsAt f n).Pairwise (· ≠ ·)
        apply (order n h.1 h.2).imp
        intro a b hab eq
        subst b
        exact Nat.lt_irrefl (code a) hab
      next => exact List.nodup_nil
    · intro a ha b hb eq
      obtain ⟨j,hj,hm⟩ := (mem_collect _).1 ha
      have aidx := (mem_column.mp hm).1
      have bidx := (mem_column.mp hb).1
      have := congrArg Prod.fst eq
      omega

private theorem reverse_subset {a b : List Edge} (dis : a.Nodup) (sub : a ⊆ b)
    (len : a.length = b.length) : b ⊆ a := by
  intro e he
  by_contra miss
  have nd : (e :: a).Nodup := List.nodup_cons.mpr ⟨miss,dis⟩
  have incl : e :: a ⊆ b := by
    intro x hx
    exact (List.mem_cons.mp hx).elim (fun eq => eq ▸ he) (fun h => sub h)
  have bound := nd.length_le_of_subset incl
  simp only [List.length_cons] at bound
  omega

def outCount (S : Stage) (f : Bool) (i : ℕ) :=
  if i < S.size ∧ S.keepColumn f i = true then
    (S.columnsAt f i).countP (fun t => S.keepRow f t.dest) else 0

def inCount (S : Stage) (f : Bool) (inc : ℕ → Row) (z : ℕ) :=
  if S.keepRow f z then (inc z).countP (fun t => S.keepColumn f t.dest) else 0

/-- Distinct outgoing edges inject into the incoming edges. Equal total
lengths make the injection surjective, including entries in the marked row. -/
theorem of_counts {S : Stage} {f : Bool} {inc : ℕ → Row} {b : Balance}
    (outOrder : ∀ i < S.size, S.keepColumn f i = true → (S.columnsAt f i).Pairwise Before)
    (inOrder : ∀ z ≤ S.size, S.keepRow f z = true → (inc z).Pairwise Before)
    (forward : ∀ i < S.size, S.keepColumn f i = true → ∀ a ∈ S.columnsAt f i,
      S.keepRow f a.dest = true → a.dest ≤ S.size ∧ (⟨i,a.dots,a.coeff⟩ : Term) ∈ inc a.dest)
    (bounds : readBank b.prefixes 0 = readBank b.prefixes (S.size+1))
    (counts : ∀ n ≤ S.size, readBank b.prefixes (n+1) + inCount S f inc n =
      readBank b.prefixes n + outCount S f n) : Coherent S f inc := by
  let out := fromColumn S f
  let input := fromRow S f inc
  have hlen (n : ℕ) (hn : n ≤ S.size+1) :
      readBank b.prefixes 0 + (collect out n).length =
      readBank b.prefixes n + (collect input n).length := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have cnt := counts n (by omega)
      have prev := ih (by omega)
      have co : (out n).length = outCount S f n := by
        unfold out fromColumn outCount
        split <;> simp only [List.length_map,List.countP_eq_length_filter,List.length_nil]
      have ci : (input n).length = inCount S f inc n := by
        unfold input fromRow inCount
        split <;> simp only [List.length_map,List.countP_eq_length_filter,List.length_nil]
      simp only [collect,List.length_append,co,ci]
      omega
  have equal := hlen (S.size+1) (by rfl)
  rw [bounds] at equal
  have inclusion : collect out (S.size+1) ⊆ collect input (S.size+1) := by
    rintro ⟨i,z,d,c⟩ he
    obtain ⟨j,_,hm⟩ := (mem_collect _).1 he
    obtain ⟨e,hj,cj,mem,rz⟩ := mem_column.mp hm
    change i = j at e
    subst j
    obtain ⟨hz,hr⟩ := forward i hj cj ⟨z,d,c⟩ mem rz
    exact (mem_collect _).2 ⟨z,Nat.lt_succ_of_le hz,mem_row.mpr ⟨rfl,rz,hr,cj⟩⟩
  have reversed := reverse_subset (columns_nodup outOrder _) inclusion (Nat.add_left_cancel equal)
  refine ⟨outOrder,inOrder,forward,?_⟩
  intro z hz rz b hm ci
  rcases b with ⟨i,d,c⟩
  have hin : (i,⟨z,d,c⟩) ∈ collect input (S.size+1) :=
    (mem_collect _).2 ⟨z,Nat.lt_succ_of_le hz,mem_row.mpr ⟨rfl,rz,hm,ci⟩⟩
  obtain ⟨j,_,h⟩ := (mem_collect _).1 (reversed hin)
  obtain ⟨e,hj,_,mem,_⟩ := mem_column.mp h
  change i = j at e
  subst j
  exact ⟨hj,mem⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Audit.Counted
