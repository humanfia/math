-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskCachedPhase.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSpecialRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorShape
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSideCache

/-! The signed Fourier terms need the two input disk profiles only at
colors which agree at all glued ports. The certified matching edges then
force both input colors to fit. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.CachedPhase

open DiskValue Vectors JointPhase

def form {n : ℕ} (w : ℕ) (cols : PortBits n) (p : ColorShape) : DiskForm :=
  ⟨ColorShape.weights cols p.faces,Parity.full w,fun f => ColorShape.negative cols f p.faces⟩

private theorem form_reads {n w d a b : ℕ} {cols : PortBits n} {φ : Color n} {p : ColorShape}
    (hp : p.Correct n a b) (hd : d < 2^w) (hc : At cols d φ) :
    (form w cols p).Reads d (gather φ (ProductPhase.faceList n a b)) where
  supported _ := by simpa only [form,ColorShape.weights_eq hp] using ProductPhase.profile_at hc (ProductPhase.faceList n a b)
  zero h := by simp [form,Parity.full,hd] at h
  dotted _ k := by simpa only [form,ColorShape.negative_eq hp,ProductPhase.sign] using negative_at hc k (ProductPhase.faceList n a b)

def blocks (l : Layout) (old leaf outside : ColorShape) (sideA sideB : ℕ) : Blocks :=
  let w := outside.count
  let cols := @outside.column l.outerPorts.length
  let A := SideCache.portMask w cols l.size sideA
  let B := SideCache.portMask w cols l.size sideB
  { out := form w cols outside
    old := fun u => form w (n := l.oldSize) (fun j => A u j.val) old
    leaf := fun u => form w (n := l.size-l.oldSize) (fun j => A u (l.oldSize+j.val)) leaf
    same := fun u v => meet w (fun j => eqMask w (A u j) (B v j)) (l.seams.map Prod.fst) }

private theorem at_columns {n d : ℕ} (p : ColorShape) (hw : p.count ≤ 8) (hd : d < 2^p.count) :
    At (n := n) p.column d (p.color d) :=
  fun i => Parity.variableMask_at hw hd (p.slot i)

private theorem port_at {n d : ℕ} (p : ColorShape) (hw : p.count ≤ 8) (hd : d < 2^p.count)
    (size side u j : ℕ) :
    (SideCache.portMask p.count (@p.column n) size side u j).testBit d =
      (SideCache.decode size side).color (@p.color d n) u j := by
  rw [SideCache.portMask_eq]
  exact portMask_at hd (at_columns p hw hd) _ _ _

private theorem supported_signature {n a b : ℕ} {φ : Color n} (ha : fits a φ = true) (hb : fits b φ = true) :
    signature φ a b = gather φ (ProductPhase.faceList n a b) := by simp [signature,ha,hb,ProductPhase.faceList]

private theorem reads {l : Layout} {a b r s sideA sideB : ℕ} {old leaf outside : ColorShape}
    (width : l.oldSize ≤ l.size) (small : outside.count ≤ 8)
    (ho : old.Correct l.oldSize a b) (hl : leaf.Correct (l.size-l.oldSize) r s)
    (he : outside.Correct l.outerPorts.length (SideCache.decode l.size sideA).matching
        (SideCache.decode l.size sideB).matching)
    (ha : SideCache.Respects (SideCache.decode l.size sideA) l a r)
    (hb : SideCache.Respects (SideCache.decode l.size sideB) l b s)
    (d : ℕ) (hd : d < 2^outside.count) :
    (blocks l old leaf outside sideA sideB).Reads d l a b r s
      (SideCache.decode l.size sideA) (SideCache.decode l.size sideB) (outside.color d) := by
  let A := SideCache.decode l.size sideA
  let B := SideCache.decode l.size sideB
  let P := blocks l old leaf outside sideA sideB
  let φ := @outside.color d l.outerPorts.length
  have same (u v : ℕ) : (P.same u v).testBit d =
      (List.range l.size).all (fun i => A.color φ u i == B.color φ v i) := by
    simp only [P,blocks,meet_at hd,eqMask_at hd,port_at outside small hd,A,B,φ]
    exact SewingColors.common ha.boundary hb.boundary (ColorShape.fits_left he d) (ColorShape.fits_right he d) u v
  refine ⟨?_,?_,?_,same⟩
  · rw [supported_signature (ColorShape.fits_left he d) (ColorShape.fits_right he d)]
    exact form_reads he hd (at_columns outside small hd)
  · intro u v hv
    have ⟨al,bl,_,_⟩ := SideCache.common_fits width ha hb φ u v ((same u v) ▸ hv)
    rw [supported_signature al bl]
    exact form_reads ho hd (fun i => port_at outside small hd _ sideA u i.val)
  · intro u v hv
    have ⟨_,_,ar,br⟩ := SideCache.common_fits width ha hb φ u v ((same u v) ▸ hv)
    rw [supported_signature ar br]
    exact form_reads hl hd (fun i => port_at outside small hd _ sideA u (l.oldSize+i.val))

theorem row {l : Layout} {a b r s sideA sideB : ℕ} {old leaf outside : ColorShape}
    (width : l.oldSize ≤ l.size) (small : outside.count ≤ 8)
    (ho : old.Correct l.oldSize a b) (hl : leaf.Correct (l.size-l.oldSize) r s)
    (he : outside.Correct l.outerPorts.length (SideCache.decode l.size sideA).matching
        (SideCache.decode l.size sideB).matching)
    (ha : SideCache.Respects (SideCache.decode l.size sideA) l a r)
    (hb : SideCache.Respects (SideCache.decode l.size sideB) l b s)
    (f x y d : ℕ) (hd : d < 2^outside.count) (terms : List (ℕ × ℕ × ℤ))
    (ok : SignedPhase.quick outside.count (blocks l old leaf outside sideA sideB)
      (SideCache.decode l.size sideA).count (SideCache.decode l.size sideB).count f x y terms = true) :
    Joint.colorCheck l a b r s f x y (SideCache.decode l.size sideA) (SideCache.decode l.size sideB)
      terms (outside.color d) = true := by
  exact SignedPhase.quick_sound hd (reads width small ho hl he ha hb d hd) f x y terms ok

def check (l : Layout) (old leaf outside : ColorShape) (sideA sideB f y : ℕ)
    (terms : List (ℕ × ℕ × ℤ)) : Bool :=
  let A := SideCache.decode l.size sideA
  let B := SideCache.decode l.size sideB
  let P := blocks l old leaf outside sideA sideB
  SpecialRows.checkRows outside.count P A.count B.count f y terms

theorem sound {l : Layout} {a b r s sideA sideB : ℕ} {old leaf outside : ColorShape}
    (width : l.oldSize ≤ l.size) (small : outside.count ≤ 8)
    (ho : old.Correct l.oldSize a b) (hl : leaf.Correct (l.size-l.oldSize) r s)
    (he : outside.Correct l.outerPorts.length (SideCache.decode l.size sideA).matching
        (SideCache.decode l.size sideB).matching)
    (ha : SideCache.Respects (SideCache.decode l.size sideA) l a r)
    (hb : SideCache.Respects (SideCache.decode l.size sideB) l b s)
    (f y : ℕ) (terms : List (ℕ × ℕ × ℤ)) (ok : check l old leaf outside sideA sideB f y terms = true) :
    Joint.liftCheck l a b r s f y (SideCache.decode l.size sideA) (SideCache.decode l.size sideB) terms = true := by
  refine Bool.and_eq_true_iff.mpr ⟨he.cover,List.all_eq_true.mpr ?_⟩
  intro x hx
  apply List.all_eq_true.mpr
  intro d hd
  have lt : d < 2^outside.count := he.size.symm ▸ List.mem_range.mp hd
  rw [← ColorShape.color_eq he d]
  exact SpecialRows.checkRows_sound lt (reads width small ho hl he ha hb d lt)
    f x y terms (List.mem_range.mp hx) ok

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.CachedPhase
