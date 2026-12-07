import Submission.Obl.Piccirillo__correctCollarFramingOnReturn.Rim
import Submission.Obl.Piccirillo__correctCollarFramingOnReturn.Window

namespace Submission.Obl.Piccirillo__correctCollarFramingOnReturn

open Set Submission.Lib.KirbyBands Submission.Lib.KirbySplice Submission.Lib.SpliceCollar
open AffineMap

noncomputable section

/-- Replace the closing edge rectangle by the framed strip, retaining the
straight sweep on all the other rectangles of the cylinder. -/
theorem install {r k p q : Loop} (D : Site r k p q) {w : Point} {ts : List Triangle}
    {a b : Point} {l : Loop} {U : Set Point} {e : ℚ} (he : e ∈ Ioc 0 1)
    (F : Frame a b) (width : F.W = e • w)
    (old : locus (closedLoop a b l) = locus p) (hp : Simple (closedLoop a b l))
    (room : Room D w ts a b l U) (S : Strip F U 0 1 R₀ R₀)
    (emb : InjOn (sweep w) (cylinder p)) (fit : D.Fits (sweep w))
    (miss : Misses ts (sweep w '' cylinder p)) :
    ∃ C : Collar p (rimLoop l S), D.Fits C.map ∧ Misses ts (locus (rimLoop l S)) := by
  classical
  let E := segment ℚ a b
  let R := carrier (chain b l a)
  let J := (lineMap (k := ℚ) a b).prodMap (AffineMap.id ℚ ℚ)
  let K := F.station.prodMap (AffineMap.id ℚ ℚ)
  let f (z : Point × ℚ) := if z.1 ∈ E then S.map (K z) else sweep F.W z
  have poles : R ∪ E = locus p := (closed_locus ..).symm.trans old
  have Eeq : E = lineMap a b '' I := segment_eq_image_lineMap ..
  have atE (t : ℚ) (ht : t ∈ I) : lineMap a b t ∈ E :=
    Eeq ▸ ⟨t,ht,rfl⟩
  have onE (t h : ℚ) (ht : t ∈ I) : f (lineMap a b t,h) = S.map (t,h) := by
    change (if lineMap a b t ∈ E then S.map (F.station (lineMap a b t),h) else _) = _
    rw [ite_eq_left (atE _ ht),F.station_base]
  have onR {z : Point × ℚ} (hz : z.1 ∈ R) (hh : z.2 ∈ I) : f z = sweep F.W z := by
    obtain ⟨x,h⟩ := z
    by_cases hx : x ∈ E
    · obtain ⟨t,ht,rfl⟩ := Eeq ▸ hx
      rw [onE _ _ ht]
      rcases ht.1.eq_or_lt with eq|pos
      · subst t
        rw [S.left _ hh,F.pt_ray]; rfl
      · have t₁ : t = 1 := ht.2.eq_or_lt.resolve_right (fun lt => return_clear hp ⟨pos,lt⟩ hz)
        subst t
        rw [S.right _ hh,F.pt_ray]; rfl
    · exact ite_eq_right hx
  have controlled (z : Point × ℚ) (hz : z ∈ cylinder p) : f z ∈ U ∨ f z = sweep F.W z := by
    obtain ⟨x,h⟩ := z
    by_cases hx : x ∈ E
    · obtain ⟨t,ht,rfl⟩ := Eeq ▸ hx
      rw [onE _ _ ht]
      exact (S.controlled (t,h) ⟨ht,hz.2⟩).imp_right (fun eq => eq.trans (F.pt_ray t h))
    · exact Or.inr (ite_eq_right hx)
  have orig (z : Point × ℚ) (hz : z ∈ cylinder p) : sweep F.W z ∈ sweep w '' cylinder p := by
    rw [width]
    exact sweep_scaled_mem ⟨he.1.le,he.2⟩ hz
  have remote {z : Point × ℚ} (hz : z.1 ∈ R) (hh : z.2 ∈ I) : sweep F.W z ∉ U := by
    apply disjoint_right.mp room.remote
    exact ⟨(z.1,z.2*e),⟨hz,mul_nonneg hh.1 he.1.le,
      (mul_le_mul_of_nonneg_left he.2 hh.1).trans (by simpa using hh.2)⟩,by simp [width,sweep,smul_smul]⟩
  have emb' : InjOn (sweep F.W) (cylinder p) := width ▸ sweep_scaled_inj he emb
  have cross {z y : Point × ℚ} (hz : z ∈ cylinder p) (hy : y ∈ cylinder p)
      (hyR : y.1 ∈ R) (eq : f z = f y) : z=y := by
    rw [onR hyR hy.2] at eq
    have straight := (controlled z hz).resolve_left (fun h => remote hyR hy.2 (eq ▸ h))
    exact emb' hz hy (straight.symm.trans eq)
  have injective : InjOn f (cylinder p) := by
    intro x hx y hy eq
    obtain ⟨x,h⟩ := x
    obtain ⟨y,v⟩ := y
    rcases (poles.symm ▸ hx.1 : x ∈ R ∪ E) with hxR|hxE
    · exact (cross hy hx hxR eq.symm).symm
    rcases (poles.symm ▸ hy.1 : y ∈ R ∪ E) with hyR|hyE
    · exact cross hx hy hyR eq
    obtain ⟨t,ht,rfl⟩ := Eeq ▸ hxE
    obtain ⟨s,hs,rfl⟩ := Eeq ▸ hyE
    rw [onE _ _ ht,onE _ _ hs] at eq
    have teq : t=s := (S.station (t,h) ⟨ht,hx.2⟩).symm.trans
      ((congrArg F.station eq).trans (S.station (s,v) ⟨hs,hy.2⟩))
    subst s
    exact Prod.ext rfl (S.fiber _ ht hx.2 hy.2 eq)
  have cyl : cylinder p = (R ×ˢ I) ∪ (E ×ˢ I) := by rw [cylinder,← poles,union_prod]
  have param (T : Set ℚ) : J '' (I ×ˢ T) = E ×ˢ T := by
    ext z
    constructor
    · rintro ⟨⟨t,h⟩,⟨ht,hh⟩,rfl⟩
      exact ⟨atE _ ht,hh⟩
    · rintro ⟨he,ht⟩
      obtain ⟨t,ht',eq⟩ := Eeq ▸ he
      exact ⟨(t,z.2),⟨ht',ht⟩,Prod.ext eq rfl⟩
  have pl : TriOn f (cylinder p) := by
    rw [cyl]
    apply TriOn.union ((sweep_faces F.W _).congr (fun z hz => onR hz.1 hz.2))
    rw [← param]
    apply S.pl.image J K
    · rintro ⟨t,h⟩ _
      exact Prod.ext (F.station_base t) rfl
    · rintro ⟨t,h⟩ hz
      exact onE _ _ hz.1
  have upper : f '' (locus p ×ˢ ({1} : Set ℚ)) = locus (rimLoop l S) := by
    rw [← poles,union_prod,image_union,locus,rim_edges,carrier_append,remainder_locus,← S.rim]
    congr 1
    · ext z
      constructor
      · rintro ⟨⟨x,h⟩,⟨hx,rfl : h=1⟩,rfl⟩
        exact ⟨x,hx,by rw [onR hx ⟨zero_le_one,le_rfl⟩]; simp [sweep]⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨(x,1),⟨hx,rfl⟩,by rw [onR hx ⟨zero_le_one,le_rfl⟩]; simp [sweep]⟩
    · rw [← param,image_image]
      exact image_congr fun ⟨t,h⟩ hz => onE _ _ hz.1
  have simpRim : Simple (rimLoop l S) := by
    apply rim_simple l hp S
    rw [remainder_locus,disjoint_right]
    rintro _ ⟨x,hx,rfl⟩
    simpa [sweep] using remote (z := (x,1)) hx ⟨zero_le_one,le_rfl⟩
  obtain ⟨faces,cov,aff⟩ := pl
  let C : Collar p (rimLoop l S) := {
    map := f
    faces := faces
    cover := by ext z; simpa only [mem_iUnion₂,exists_prop] using (cov z).symm
    affineOn := aff
    injective := injective
    base := by
      intro x hx
      rcases (poles.symm ▸ hx : x ∈ R ∪ E) with hR|hE
      · rw [onR hR ⟨le_rfl,zero_le_one⟩]; simp [sweep]
      · obtain ⟨t,ht,rfl⟩ := Eeq ▸ hE
        rw [onE _ _ ht,S.base _ ht]
    upper := upper
    simple := simpRim }
  have imageSub : f '' cylinder p ⊆ U ∪ (sweep w '' cylinder p) := by
    rintro _ ⟨z,hz,rfl⟩
    rcases controlled z hz with h|h
    · exact Or.inl h
    · rw [h]; exact Or.inr (orig _ hz)
  refine ⟨C,⟨(Set.disjoint_union_left.mpr ⟨room.fixed,fit.1⟩).mono_left imageSub,?_⟩,?_⟩
  · rintro z ⟨hz,hs⟩
    exact fit.2 ⟨(imageSub hz).resolve_left (fun h => disjoint_left.mp room.strip h hs),hs⟩
  · intro t ht
    rw [← upper]
    apply (Set.disjoint_union_right.mpr ⟨room.obstacles t ht,miss t ht⟩).mono_right
    apply Subset.trans _ imageSub
    apply image_mono
    rintro ⟨x,h⟩ ⟨hx,rfl : h=1⟩
    exact ⟨hx,zero_le_one,le_rfl⟩

end
end Submission.Obl.Piccirillo__correctCollarFramingOnReturn
