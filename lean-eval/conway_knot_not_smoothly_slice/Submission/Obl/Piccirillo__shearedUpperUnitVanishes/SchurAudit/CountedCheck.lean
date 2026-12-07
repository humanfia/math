-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/SchurAudit/CountedCheck.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.CountedEdges
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.PackedRows

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Audit.Counted

def countHits {rows : ℕ → Row} (dst : Access rows) (keep : ℕ → Bool) (limit i : ℕ) :
    Row → ℕ → Option ℕ
  | [], _ => some 0
  | a :: xs, ptr =>
    if keep a.dest then
      if a.dest < limit && decide (dst.read a.dest (ptr%256) = some ⟨i,a.dots,a.coeff⟩) then
        (countHits dst keep limit i xs (ptr >>> 8)).map Nat.succ
      else none
    else countHits dst keep limit i xs (ptr >>> 8)

private theorem countHits_sound {rows : ℕ → Row} {dst : Access rows} {keep : ℕ → Bool} {limit i : ℕ}
    {r : Row} {ptr c : ℕ} (h : countHits dst keep limit i r ptr = some c) :
    visit dst keep limit i r ptr = true ∧ r.countP (fun a => keep a.dest) = c := by
  induction r generalizing ptr c with
  | nil => exact ⟨rfl,Option.some.inj h⟩
  | cons a xs ih =>
    by_cases ka : keep a.dest = true
    · by_cases ok : (a.dest < limit && decide (dst.read a.dest (ptr%256) = some ⟨i,a.dots,a.coeff⟩)) = true
      · cases t : countHits dst keep limit i xs (ptr >>> 8) with
        | none => simp only [countHits,ka,ite_true,ok,t,Option.map_none,reduceCtorEq] at h
        | some k =>
          have eq : k+1 = c := by simpa only [countHits,ka,ite_true,ok,t,Option.map_some,Option.some.injEq] using h
          obtain ⟨v,ct⟩ := ih t
          exact ⟨by simpa only [visit,ka,ite_true,ok,Bool.true_and] using v,
            by simpa only [List.countP_cons,ka,ite_true,ct] using eq⟩
      · simp only [countHits,ka,ite_true,ite_eq_right ok,reduceCtorEq] at h
    · have kf := Bool.eq_false_iff.mpr ka
      simp only [countHits,kf,Bool.false_eq_true,ite_false] at h
      obtain ⟨v,ct⟩ := ih h
      exact ⟨by simpa only [visit,kf,Bool.false_eq_true,ite_false,Bool.true_and] using v,
        by simpa only [List.countP_cons,kf,Bool.false_eq_true,ite_false,Nat.add_zero] using ct⟩

variable (S : Stage) (f : Bool) (t : RowView) (ro : Access t.incoming) (b : Balance)

def colCount (n : ℕ) : Option ℕ :=
  if n < S.size ∧ S.keepColumn f n = true then
    if sorted (S.columnsAt f n) then countHits ro (S.keepRow f) (S.size+1) n
      (S.columnsAt f n) (readBank b.ordinal n) else none
  else some 0

def atRow (n : ℕ) : Bool :=
  (if n < S.size then decide (t.vertexWord n = S.expectedVertex f n ∧ S.rawVertexWord n ≠ 0) else true) &&
  (if S.keepRow f n then sorted (t.incoming n) else true) &&
  (match colCount S f t ro b n with
    | none => false
    | some c => readBank b.prefixes (n+1) + inCount S f t.incoming n == readBank b.prefixes n + c)

def page (start len : ℕ) :=
  (List.range len).all fun j => if start+j ≤ S.size then atRow S f t ro b (start+j) else true

theorem checked (sz : t.size = S.size) (wd : t.width = S.boundarySize)
    (orientation : t.orientation = S.rawMatching S.size)
    (same : readBank b.prefixes 0 = readBank b.prefixes (S.size+1))
    (width count : ℕ) (positive : 0 < width) (enough : S.size < count*width)
    (pages : ∀ k : Fin count, page S f t ro b (width*k.val) width = true) :
    S.ViewChecked f t := by
  have all (n : ℕ) (hn : n ≤ S.size) : atRow S f t ro b n = true := by
    let k : Fin count := ⟨n/width,(Nat.div_lt_iff_lt_mul positive).2 (lt_of_le_of_lt hn enough)⟩
    have h := List.all_eq_true.mp (pages k) (n%width) (List.mem_range.mpr (Nat.mod_lt _ positive))
    have eq : width*k.val+n%width = n := Nat.div_add_mod _ _
    simpa only [eq,hn,ite_true] using h
  have vertices (n : ℕ) (hn : n < S.size) : t.vertexWord n = S.expectedVertex f n ∧ S.rawVertexWord n ≠ 0 := by
    have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (all n hn.le)).1).1
    simpa only [hn,ite_true,decide_eq_true_eq] using h
  have ordered (n : ℕ) (hn : n ≤ S.size) (kn : S.keepRow f n = true) : (t.incoming n).Pairwise Before := by
    apply order_of_sorted
    have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (all n hn)).1).2
    simpa only [kn,ite_true] using h
  have recorded (n : ℕ) (hn : n ≤ S.size) :
      ∃ c, colCount S f t ro b n = some c ∧
        readBank b.prefixes (n+1) + inCount S f t.incoming n = readBank b.prefixes n + c := by
    have h := (Bool.and_eq_true_iff.mp (all n hn)).2
    cases he : colCount S f t ro b n with
    | none => rw [he] at h; contradiction
    | some c => exact ⟨c,rfl,beq_iff_eq.mp (by simpa only [he] using h)⟩
  have column (n : ℕ) (hn : n < S.size) (ci : S.keepColumn f n = true) :
      sorted (S.columnsAt f n) = true ∧
      visit ro (S.keepRow f) (S.size+1) n (S.columnsAt f n) (readBank b.ordinal n) = true ∧
      readBank b.prefixes (n+1) + inCount S f t.incoming n = readBank b.prefixes n + outCount S f n := by
    obtain ⟨c,ok,cc⟩ := recorded n hn.le
    simp only [colCount,hn,ci,and_self,ite_true] at ok
    split at ok
    next so =>
      obtain ⟨v,len⟩ := countHits_sound ok
      exact ⟨so,v,by simpa only [outCount,hn,ci,and_self,ite_true,len] using cc⟩
    next => contradiction
  have H : Coherent S f t.incoming := by
    apply of_counts (b := b) (fun i hi c => order_of_sorted (column i hi c).1) ordered _ same
    · intro n hn
      by_cases k : n < S.size ∧ S.keepColumn f n = true
      · exact (column n k.1 k.2).2.2
      · obtain ⟨c,he,h⟩ := recorded n hn
        have zero : 0 = c := by simpa only [colCount,ite_eq_right k,Option.some.injEq] using he
        simpa only [outCount,ite_eq_right k,zero] using h
    · intro i hi ci a ha keep
      have v := visit_mem (column i hi ci).2.1 a ha keep
      exact ⟨Nat.le_of_lt_succ v.1,v.2⟩
  exact ⟨sz,wd,orientation,fun i hi => (vertices i hi).1,fun i hi => (vertices i hi).2,H.incidence⟩

def tablePage (S : Stage) (f : Bool) (t : DiskReplay.Table) (b : Balance) (lo len : ℕ) :=
  page S f (view t) (rowAccess t) b lo len

theorem tableChecked (S : Stage) (f : Bool) (t : DiskReplay.Table) (b : Balance)
    (size : t.size = S.size) (width : t.boundary.length = S.boundarySize)
    (orientation : t.oriented = S.rawMatching S.size)
    (same : readBank b.prefixes 0 = readBank b.prefixes (S.size+1))
    (pageSize count : ℕ) (pos : 0 < pageSize) (enough : S.size < count*pageSize)
    (pages : ∀ k : Fin count, tablePage S f t b (pageSize*k.val) pageSize = true) :
    S.ViewChecked f (view t) :=
  checked S f (view t) (rowAccess t) b size width orientation same pageSize count pos enough pages

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Audit.Counted
