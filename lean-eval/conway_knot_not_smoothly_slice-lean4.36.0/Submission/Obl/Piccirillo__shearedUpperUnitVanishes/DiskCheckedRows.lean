-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskCheckedRows.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSortedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCoverage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLiftCode

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCheckedRows.lean. -/

/-! Each sparse row is checked while reading the local arrows that produce it.
A successful read also certifies every physical lookup used by that row. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.CheckedRows

structure Input where
  target : Matching
  low : Bool
  high : Bool
  label : ℕ
  scale : ℤ

def Input.key (v : Input) (t : Table) (a : Term) :=
  Coverage.query t a v.target v.low v.high v.label

def Input.read (v : Input) (b : Book) (t : Table) (ch : IndexChart) (a : Term) : Option (List Term) :=
  let q := v.key t a
  let w := liftCodec.code q
  let j := b.index.guess w
  if Coverage.validTerm t a && q.fitsCode && j < b.size && b.keys.get j == w then
    some ((liftCodec.unpack (b.values.get j)).map fun (x,d,z) =>
      ⟨ch.idOf ⟨a.src,v.low,x⟩, d, v.scale*a.coeff*z⟩)
  else none

def Input.atTerm (v : Input) (op : Ops) (t : Table) (ch : IndexChart) (a : Term) : List Term :=
  op.lift t ch.idOf a v.target v.low v.high v.label v.scale

theorem Input.read_sound (v : Input) (b : Lookups) (c : Crossing) (l : Layout) (t : Table)
    (ch : IndexChart) (a : Term) {ts : List Term} (h : v.read b.liftBook t ch a = some ts) :
    (Coverage.validTerm t a = true ∧ b.liftBook.hit liftCodec (v.key t a) = true) ∧
      ts = v.atTerm (b.ops c l) t ch a := by
  let q := v.key t a
  let j := b.liftBook.index.guess (liftCodec.code q)
  unfold read at h
  dsimp only at h
  split at h
  · rename_i ok
    obtain ⟨⟨⟨valid,fits⟩,bound⟩,word⟩ :
        ((Coverage.validTerm t a = true ∧ q.fitsCode = true) ∧ j < b.liftBook.size) ∧
          b.liftBook.keys.get j = liftCodec.code q := by
      simpa only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using ok
    have decode : liftCodec.key (b.liftBook.keys.get j) = q :=
      (congrArg liftCodec.key word).trans (q.decode_code fits)
    have hit : b.liftBook.hit liftCodec q = true := decide_eq_true ⟨bound,decode⟩
    have row : b.liftBook.read liftCodec (b.localOps c l).incoming q =
        liftCodec.unpack (b.liftBook.values.get j) := by
      simp only [Book.read,show b.liftBook.index.guess (liftCodec.code q) = j from rfl,
        bound,decode,and_self,ite_true]
    refine ⟨⟨valid,hit⟩,?_⟩
    rw [← Option.some.inj h]
    change _ = (b.liftBook.read liftCodec _ q).map _
    rw [row]
  · contradiction

def appendRows (a b : Option (List Term)) : Option (List Term) :=
  match a, b with
  | some x, some y => some (x ++ y)
  | _, _ => none

private theorem append_ok {a b : Option (List Term)} {ts : List Term}
    (h : appendRows a b = some ts) :
    ∃ x y, a = some x ∧ b = some y ∧ ts = x ++ y := by
  cases a <;> cases b <;> simp_all [appendRows]

def Input.row (v : Input) (b : Book) (t : Table) (ch : IndexChart) : List Term → Option (List Term)
  | [] => some []
  | a :: as => appendRows (v.read b t ch a) (v.row b t ch as)

theorem Input.row_sound (v : Input) (b : Lookups) (c : Crossing) (l : Layout)
    (t : Table) (ch : IndexChart) (xs : List Term) {ts : List Term}
    (h : v.row b.liftBook t ch xs = some ts) :
    ((xs.all fun a => Coverage.validTerm t a && b.liftBook.hit liftCodec (v.key t a)) = true) ∧
      ts = xs.flatMap (v.atTerm (b.ops c l) t ch) := by
  induction xs generalizing ts with
  | nil => simpa [row] using Option.some.inj h.symm
  | cons a as ih =>
    obtain ⟨x,y,hx,hy,rfl⟩ := append_ok h
    obtain ⟨ok,rfl⟩ := v.read_sound b c l t ch a hx
    obtain ⟨rest,rfl⟩ := ih hy
    exact ⟨by simp [ok.1,ok.2,rest],rfl⟩

def ordinary (t : Table) (z : Child) : Input := ⟨(t.vertex z.parent).matching,z.bit,z.bit,z.label,1⟩
def edge (t : Table) (z : Child) : Input :=
  ⟨(t.vertex z.parent).matching,false,true,z.label,if (t.vertex z.parent).hom % 2 = 0 then 1 else -1⟩

def readRow (b : Book) (t : Table) (ch : IndexChart) (z : Child) : Option (List Term) :=
  appendRows ((ordinary t z).row b t ch (t.incoming z.parent))
    (if z.bit then (edge t z).read b t ch ⟨z.parent,0,1⟩ else some [])

theorem readRow_sound (b : Lookups) (c : Crossing) (l : Layout) (t : Table) (ch : IndexChart)
    (z : Child) {ts : List Term} (h : readRow b.liftBook t ch z = some ts) :
    Coverage.fromRow b.liftBook t z = true ∧ collect ts = (b.ops c l).atRow t ch.idOf z := by
  obtain ⟨old,k,ho,he,rfl⟩ := append_ok h
  obtain ⟨valid,rfl⟩ := (ordinary t z).row_sound b c l t ch _ ho
  unfold Coverage.fromRow Ops.atRow
  cases hz : z.bit
  · simp only [hz,Bool.false_eq_true,ite_false,Option.some.injEq] at he
    subst k
    exact ⟨by simpa [hz,ordinary,Input.key] using valid, by simp only [ordinary,hz,Bool.false_eq_true,ite_false]; rfl⟩
  · simp only [hz,ite_true] at he
    obtain ⟨ok,rfl⟩ := (edge t z).read_sound b c l t ch ⟨z.parent,0,1⟩ he
    exact ⟨by simpa [hz,ordinary,Input.key,edge,Coverage.query] using And.intro valid ok.2,
      by simp only [ordinary,edge,Input.atTerm,hz,ite_true]; rfl⟩

def check (b : Lookups) (op : Ops) (c : Crossing) (t u : Table) (ch : IndexChart) (i : ℕ) : Bool :=
  let z := ch.fromId i
  op.admissible t z && ch.idOf z == i && u.live i && u.vertex i == op.atVertex c t z &&
    match readRow b.liftBook t ch z with
    | none => false
    | some ts => u.incoming i == SortedRows.gather ts

theorem check_sound (b : Lookups) (c : Crossing) (l : Layout) (t u : Table) (ch : IndexChart) (i : ℕ)
    (h : check b (b.ops c l) c t u ch i = true) :
    checkNew (b.ops c l) c t u ch i = true ∧ Coverage.fromRow b.liftBook t (ch.fromId i) = true := by
  obtain ⟨header,data⟩ := Bool.and_eq_true_iff.mp h
  cases e : readRow b.liftBook t ch (ch.fromId i) with
  | none => simp [e] at data
  | some ts =>
    have eq : u.incoming i = collect ts := by
      simpa only [e,SortedRows.gather_eq_collect,beq_iff_eq] using data
    obtain ⟨cover,rows⟩ := readRow_sound b c l t ch _ e
    exact ⟨Bool.and_eq_true_iff.mpr ⟨header,beq_iff_eq.mpr (eq.trans rows)⟩,cover⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.CheckedRows
