-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSideCache.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSewingColors
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskVectorLaws
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointLookup
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCoverage

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.SideCache

/-- Each side record gives the resulting matching, the count
of internal circles, and the selector at each old or crossing port. -/
def decode (size v : ℕ) : Joint.Side :=
  ⟨v % (2^64), (v >>> 64) % 256,
    ((List.range size).map (fun j => (v >>> (72+5*j)) % 32)).toArray⟩

def read (tape : WordTape) (size i : ℕ) : Joint.Side := decode size (tape.get i)

def selector (size v i : ℕ) := if i < size then (v >>> (72+5*i)) % 32 else 0

theorem selector_eq (size v i : ℕ) : (decode size v).selector.getD i 0 = selector size v i := by
  by_cases hi : i < size
  · simp [decode,selector,Array.getD,hi]
  · simp [decode,selector,Array.getD,hi]

def portMask {n : ℕ} (w : ℕ) (cols : Vectors.PortBits n) (size v u i : ℕ) : ℕ :=
  let j := selector size v i
  if h : j < n then cols ⟨j,h⟩ else if u.testBit (j-n) then Parity.full w else 0

theorem portMask_eq {n : ℕ} (w : ℕ) (cols : Vectors.PortBits n) (size v u i : ℕ) :
    portMask w cols size v u i = Vectors.portMask w cols (decode size v) u i := by
  simp only [portMask,Vectors.portMask,selector_eq]

/-- Either end of an old or crossing matching edge has the same selector.
This lets a compatible pair of sides share a coloring on both input disks. -/
structure Respects (s : Joint.Side) (l : Layout) (a r : Matching) : Prop where
  old : ∀ i : Fin l.oldSize, s.selector.getD (DiskValue.partner a i).val 0 = s.selector.getD i.val 0
  leaf : ∀ i : Fin (l.size-l.oldSize),
    s.selector.getD (l.oldSize+(DiskValue.partner r i).val) 0 = s.selector.getD (l.oldSize+i.val) 0
  boundary : SewingColors.Boundary s l

def respects (s : Joint.Side) (l : Layout) (a r : Matching) : Bool :=
  (List.finRange l.oldSize).all (fun i =>
    s.selector.getD (DiskValue.partner a i).val 0 == s.selector.getD i.val 0) &&
  (List.finRange (l.size-l.oldSize)).all (fun i =>
    s.selector.getD (l.oldSize+(DiskValue.partner r i).val) 0 == s.selector.getD (l.oldSize+i.val) 0) &&
    SewingColors.check s l

theorem respects_sound {s : Joint.Side} {l : Layout} {a r : Matching} (h : respects s l a r = true) :
    Respects s l a r := by
  simp only [respects,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at h
  exact ⟨fun i => h.1.1 i (List.mem_finRange i),fun i => h.1.2 i (List.mem_finRange i),SewingColors.check_sound h.2⟩

private theorem same_color {s : Joint.Side} {n : ℕ} (φ : DiskValue.Color n) (u : ℕ)
    {i j : ℕ} (same : s.selector.getD i 0 = s.selector.getD j 0) : s.color φ u i = s.color φ u j := by
  simp only [Joint.Side.color,same]

theorem Respects.old_fits {s : Joint.Side} {l : Layout} {a r : Matching} (h : Respects s l a r)
    (φ : DiskValue.Color l.outerPorts.length) (u : ℕ) :
    DiskValue.fits a (fun i : Fin l.oldSize => s.color φ u i.val) = true :=
  decide_eq_true (fun i => same_color φ u (h.old i))

theorem Respects.leaf_fits {s : Joint.Side} {l : Layout} {a r : Matching} (h : Respects s l a r)
    (φ : DiskValue.Color l.outerPorts.length) (u : ℕ) :
    DiskValue.fits r (fun i : Fin (l.size-l.oldSize) => s.color φ u (l.oldSize+i.val)) = true :=
  decide_eq_true (fun i => same_color φ u (h.leaf i))

theorem common_fits {l : Layout} {A B : Joint.Side} {a b r s : ℕ}
    (width : l.oldSize ≤ l.size) (ha : Respects A l a r) (hb : Respects B l b s)
    (φ : DiskValue.Color l.outerPorts.length) (u v : ℕ)
    (common : (List.range l.size).all (fun i => A.color φ u i == B.color φ v i) = true) :
    let old := fun i : Fin l.oldSize => A.color φ u i.val
    let leaf := fun i : Fin (l.size-l.oldSize) => A.color φ u (l.oldSize+i.val)
    DiskValue.fits a old = true ∧ DiskValue.fits b old = true ∧
      DiskValue.fits r leaf = true ∧ DiskValue.fits s leaf = true := by
  have e (i : ℕ) (hi : i < l.size) : A.color φ u i = B.color φ v i :=
    beq_iff_eq.mp (List.all_eq_true.mp common i (List.mem_range.mpr hi))
  have eo : (fun i : Fin l.oldSize => A.color φ u i.val) = fun i => B.color φ v i.val :=
    funext (fun i => e _ (i.isLt.trans_le width))
  have el : (fun i : Fin (l.size-l.oldSize) => A.color φ u (l.oldSize+i.val)) =
      fun i => B.color φ v (l.oldSize+i.val) :=
    funext (fun i => e _ (by have := i.isLt; omega))
  exact ⟨ha.old_fits φ u,eo.symm ▸ hb.old_fits φ v,ha.leaf_fits φ u,el.symm ▸ hb.leaf_fits φ v⟩

def validAt (tape : WordTape) (c : Crossing) (l : Layout) (b : Lookups) (i : ℕ) : Bool :=
  let k := portCodec.key (b.portBook.keys.get i)
  decide (read tape l.size i = Joint.fromKey c l b k) &&
    respects (read tape l.size i) l k.src (c.resolve k.bit)

def get (tape : WordTape) (c : Crossing) (l : Layout) (b : Lookups) (k : PortKey) : Joint.Side :=
  let i := b.portBook.index.guess (portCodec.code k)
  if i < b.portBook.size ∧ portCodec.key (b.portBook.keys.get i) = k then read tape l.size i
  else Joint.fromKey c l b k

theorem get_eq {tape : WordTape} {c : Crossing} {l : Layout} {b : Lookups}
    (ok : ∀ i < b.portBook.size, validAt tape c l b i = true) (k : PortKey) :
    get tape c l b k = Joint.fromKey c l b k := by
  unfold get
  dsimp only
  split
  · rename_i hit
    exact (of_decide_eq_true (Bool.and_eq_true_iff.mp (ok _ hit.1)).1).trans (congrArg (Joint.fromKey c l b) hit.2)
  · rfl

theorem get_respects {tape : WordTape} {c : Crossing} {l : Layout} {b : Lookups}
    (ok : ∀ i < b.portBook.size, validAt tape c l b i = true) {k : PortKey}
    (hit : b.portBook.hit portCodec k = true) : Respects (get tape c l b k) l k.src (c.resolve k.bit) := by
  obtain ⟨hi,hk⟩ := of_decide_eq_true hit
  unfold get
  dsimp only
  rw [ite_eq_left ⟨hi,hk⟩]
  have h := (Bool.and_eq_true_iff.mp (ok _ hi)).2
  simp only [hk] at h
  exact respects_sound h

/-- A lift row only needs the two side selectors at its key. Each selector
has already been compared with the geometric construction on the same disk. -/
def jointEntry (tape : WordTape) (c : Crossing) (l : Layout) (b : Lookups) (i : ℕ) : Bool :=
  let q := liftCodec.key (b.liftBook.keys.get i)
  let A := get tape c l b ⟨q.src,q.low⟩
  let B := get tape c l b ⟨q.dst,q.high⟩
  Vectors.joint l q.src q.dst (c.resolve q.low) (c.resolve q.high) q.dots q.label A B
    (liftCodec.unpack (b.liftBook.values.get i))

theorem sound {tape : WordTape} {c : Crossing} {l : Layout} {b : Lookups}
    (ok : ∀ i < b.portBook.size, validAt tape c l b i = true) {i : ℕ}
    (e : jointEntry tape c l b i = true) : Joint.entryCheck c l b i = true := by
  apply Vectors.jointEntry_sound
  simpa only [jointEntry,get_eq ok,Joint.fromKey,Vectors.jointEntry] using e

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.SideCache
