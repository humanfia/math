-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskLookup.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLookupData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskParity

/- Ported from this LOT tree, o134/x0351 at 54fca99, DiskLookup.lean. -/

/-! Each cached value is checked on its own matching and labels. A query that
misses the lookup table evaluates the defining operation directly. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def IndexHint.guess (h : IndexHint) (key : ℕ) : ℕ :=
  let bucket := key % h.prime₁ % h.bucketCount
  let k := (key % h.prime₂ + h.shift.get bucket) % h.slotCount
  h.slot.get k

structure Codec (Q V : Type) where
  code : Q → ℕ
  key : ℕ → Q
  unpack : ℕ → V

def Book.read {Q V : Type} [DecidableEq Q] (b : Book) (c : Codec Q V) (f : Q → V) (q : Q) : V :=
  let i := b.index.guess (c.code q)
  if i < b.size ∧ c.key (b.keys.get i) = q then c.unpack (b.values.get i) else f q

def Book.validAt {Q V : Type} [DecidableEq V] (b : Book) (c : Codec Q V)
    (f : Q → V) (i : ℕ) : Bool :=
  decide (c.unpack (b.values.get i) = f (c.key (b.keys.get i)))

theorem Book.read_eq {Q V : Type} [DecidableEq Q] [DecidableEq V] (b : Book)
    (c : Codec Q V) (f : Q → V) (all : ∀ i < b.size, b.validAt c f i = true) : b.read c f = f := by
  funext q
  unfold read
  dsimp only
  split
  · rename_i h
    exact (of_decide_eq_true (all _ h.1)).trans (congrArg f h.2)
  · rfl

def portCodec : Codec PortKey Ports where
  code q := (q.src <<< 1) + q.bit.toNat
  key n := ⟨n >>> 1, n.testBit 0⟩
  unpack n := ⟨n >>> 24, (List.range 24).filter (n % 2^24).testBit⟩

private def unpackLift : ℕ → ℕ → List (ℕ × ℕ × ℤ)
  | 0, _ => []
  | n+1, v => (v % 8, (v >>> 3) % 128, ((v >>> 10) % 64 : ℕ)) :: unpackLift n (v >>> 16)

def liftCodec : Codec LiftKey (List (ℕ × ℕ × ℤ)) where
  code q := (((((q.src <<< 64) + q.dst) <<< 1) + q.low.toNat) <<< 11) +
    (q.high.toNat <<< 10) + (q.dots <<< 3) + q.label
  key n := ⟨n >>> 76, (n >>> 12) % (2^64), n.testBit 11, n.testBit 10, (n >>> 3) % 128, n % 8⟩
  unpack n := if n = 0 then [] else unpackLift (n.log2/16+1) n

def Crossing.fastLocalOps (c : Crossing) (l : Layout) (ports : PortKey → Ports) : Ops where
  ports := (c.localOps l ports).ports
  incoming k :=
    let a := ports ⟨k.src,k.low⟩
    let b := ports ⟨k.dst,k.high⟩
    let surface := l.glueWith k.src k.dst (c.resolve k.low) (c.resolve k.high) a b
    Parity.incoming surface a.closed.length k.dots k.label

theorem Crossing.fastLocalOps_eq (c : Crossing) (l : Layout) (ports : PortKey → Ports) :
    c.fastLocalOps l ports = c.localOps l ports := by
  unfold fastLocalOps localOps
  congr 1
  funext k
  exact Parity.incoming_eq _ _ _ _

def Lookups.localOps (a : Lookups) (c : Crossing) (l : Layout) : Ops :=
  c.fastLocalOps l (a.portBook.read portCodec (c.matchPorts l))

def Lookups.ops (a : Lookups) (c : Crossing) (l : Layout) : Ops :=
  let base := a.localOps c l
  ⟨base.ports,a.liftBook.read liftCodec base.incoming⟩

theorem Lookups.ops_eq (a : Lookups) (c : Crossing) (t : Table) (l : Layout)
    (he : l = (c.context t).layout)
    (hp : ∀ i < a.portBook.size, a.portBook.validAt portCodec (c.matchPorts l) i = true)
    (hl : ∀ i < a.liftBook.size, a.liftBook.validAt liftCodec (a.localOps c l).incoming i = true) :
    a.ops c l = c.geometry t := by
  unfold ops
  dsimp only
  rw [Book.read_eq _ _ _ hl]
  subst l
  unfold localOps Crossing.geometry
  rw [Book.read_eq _ _ _ hp,Crossing.fastLocalOps_eq]

def IndexChart.fromId (t : IndexChart) (i : ℕ) : Child :=
  let v := t.parents.get i
  ⟨v >>> 4, v.testBit 3, v % 8⟩

def IndexChart.idOf (t : IndexChart) (z : Child) : ℕ :=
  t.offsets.get (2*z.parent+z.bit.toNat) + z.label

def checkOld (ops : Ops) (t u : Table) (chart : IndexChart) (j : ℕ) : Bool :=
  (ops.childrenOf t j).all fun z =>
    chart.idOf z < u.size && chart.fromId (chart.idOf z) == z

def checkNew (ops : Ops) (c : Crossing) (t u : Table) (chart : IndexChart) (i : ℕ) : Bool :=
  let z := chart.fromId i
  ops.admissible t z && chart.idOf z == i && u.live i &&
    u.vertex i == ops.atVertex c t z && u.incoming i == ops.atRow t chart.idOf z

def checkEnds (ops : Ops) (c : Crossing) (t u : Table) (chart : IndexChart) : Bool :=
  u.boundary == (c.context t).boundary &&
    u.oriented == (ops.ports ⟨t.oriented,c.negative⟩).1 &&
    u.mark == ops.atMark c t chart.idOf

theorem extension_of_checks (ops : Ops) (c : Crossing) (t u : Table) (chart : IndexChart)
    (heq : ops = c.geometry t)
    (old : ∀ i < t.size, checkOld ops t u chart i = true)
    (newRow : ∀ i < u.size, checkNew ops c t u chart i = true)
    (ends : checkEnds ops c t u chart = true) :
    Extension c t u chart.fromId chart.idOf := by
  subst ops
  simp only [checkNew,checkEnds,Bool.and_eq_true,beq_iff_eq] at ends newRow
  refine ⟨?_,fun i hi => (newRow i hi).1.1.1.1,fun i hi => (newRow i hi).1.1.1.2,
    ends.1.1, ends.1.2, fun i hi => (newRow i hi).1.1.2,
    fun i hi => (newRow i hi).1.2, fun i hi => (newRow i hi).2, ends.2⟩
  intro i hi z hz
  have h := List.all_eq_true.mp (old i hi) z hz
  simpa only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using h

/-- Independent row ranges partition the work of a kernel check. -/
def audit (f : ℕ → Bool) (lo n : ℕ) : Bool := (List.range' lo n).all f

theorem audit_at {f : ℕ → Bool} {lo n i : ℕ} (h : audit f lo n = true)
    (hl : lo ≤ i) (hr : i < lo+n) : f i = true :=
  List.all_eq_true.mp h _ (List.mem_range'.mpr ⟨i-lo, by omega, by omega⟩)

theorem audit_join {f : ℕ → Bool} {lo n m : ℕ}
    (h : audit f lo n = true) (k : audit f (lo+n) m = true) : audit f lo (n+m) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp hi
  by_cases left : j < n
  · apply audit_at h <;> omega
  · apply audit_at k <;> omega

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
