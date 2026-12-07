import Submission.Obl.Piccirillo__sewCollarToLongitudeStrip.Panel

/-! Reflect the second copy of the rectangular annulus across the common
side, then paste. The common spatial arc has exactly one preimage on each
annulus, with the same clock on both sides. -/
namespace Submission.Obl.Piccirillo__sewCollarToLongitudeStrip
open Set Submission.Lib.KirbyBands Submission.Lib.KirbyPictures Submission.Lib.KirbySplice
noncomputable section

def reflectX (p : Plane) : Plane := (5-p.1,p.2)

private def reflection : Plane →ᵃ[ℚ] Plane :=
  (AffineMap.const ℚ Plane (5:ℚ) - AffineMap.fst).prod AffineMap.snd

private theorem reflect_twice (p : Plane) : reflectX (reflectX p) = p := by simp [reflectX]

private theorem mem_reflected {p : Plane} {S : Set Plane} :
    p ∈ reflectX '' S ↔ reflectX p ∈ S := by
  constructor
  · rintro ⟨z,hz,rfl⟩; rwa [reflect_twice]
  · intro h; exact ⟨_,h,reflect_twice p⟩

private theorem pants_halves : halfPants ∪ reflectX '' halfPants = pants := by
  ext ⟨x,y⟩
  rw [mem_union,mem_reflected]
  simp [reflectX,halfPants,pants,rectangle,inside]
  grind

private theorem rim_halves : outerHalf ∪ reflectX '' outerHalf = rim 0 5 0 3 := by
  ext ⟨x,y⟩
  rw [mem_union,mem_reflected]
  simp [reflectX,outerHalf,rim,rectangle,inside]
  grind

private theorem rim_reflected : reflectX '' rim 1 2 1 2 = rim 3 4 1 2 := by
  ext ⟨x,y⟩
  rw [mem_reflected]
  simp [reflectX,rim,rectangle,inside]
  grind

private theorem inner_subset : rim 1 2 1 2 ⊆ halfPants := by
  rintro ⟨x,y⟩ h
  simp [rim,halfPants,rectangle,inside] at *
  grind

private theorem outer_subset : outerHalf ⊆ halfPants := by
  rintro ⟨x,y⟩ h
  simp [outerHalf,halfPants,rectangle,inside] at *
  grind

private theorem seam_mem (t : ℚ) (ht : t ∈ unitSeg) : (5/2,3*t) ∈ halfPants := by
  rw [← draw_shared ht,← draw_image]
  exact ⟨(t,0),⟨⟨ht.1,by linarith [ht.2]⟩,by norm_num [unitSeg]⟩,rfl⟩

theorem sew_panels {x y : Point} {a b d r s k q : Loop} {V W : Set Point}
    (L : Panel x y a b (locus s) V) (R : Panel x y a d (locus k) W)
    (hcross : V ∩ W ⊆ arc x y a) (hLred : Disjoint V (locus r)) (hRred : Disjoint W (locus r))
    (hq : arc x y b ∪ arc x y d = locus q) : PantsMap r s k q := by
  let f (p : Plane) := if p.1 ≤ 5/2 then L.map p else R.map (reflectX p)
  have left (p : Plane) (hp : p ∈ halfPants) : f p = L.map p := by
    exact ite_eq_left hp.1.1.2
  have right (p : Plane) (hp : p ∈ halfPants) : f (reflectX p) = R.map p := by
    by_cases hr : (reflectX p).1 ≤ 5/2
    · have hx : p.1 = 5/2 := by
        change 5-p.1 ≤ 5/2 at hr
        linarith [show p.1 ≤ 5/2 from hp.1.1.2]
      let t := p.2/3
      have ht : t ∈ unitSeg := ⟨by dsimp [t]; linarith [show 0 ≤ p.2 from hp.1.2.1],
        by dsimp [t]; linarith [show p.2 ≤ 3 from hp.1.2.2]⟩
      have he : p = (5/2,3*t) := Prod.ext hx (by dsimp [t]; ring)
      rw [show f (reflectX p) = L.map (reflectX p) from ite_eq_left hr, he]
      rw [show reflectX (5/2,3*t) = (5/2,3*t) by norm_num [reflectX],L.seam t ht,R.seam t ht]
    · simp [f,hr,reflect_twice]
  have refl_on (p : Plane) (hp : p ∈ reflectX '' halfPants) : f p = R.map (reflectX p) := by
    simpa [reflect_twice] using right (reflectX p) (mem_reflected.mp hp)
  have fpl : PL pants f := by
    rw [← pants_halves]
    apply (L.pl.congr (fun z hz => (left z hz).symm)).union
    have polyR : Poly (reflectX '' halfPants) := L.pl.domain.image reflection
    have hpr := R.pl.comp (PL.affine _ polyR reflection) (fun z hz => mem_reflected.mp hz)
    exact hpr.congr (fun z hz => (refl_on z hz).symm)
  obtain ⟨faces,cov,hfaces⟩ := fpl.faces
  have left_image (S : Set Plane) (hs : S ⊆ halfPants) : f '' S = L.map '' S :=
    image_congr fun z hz => left z (hs hz)
  have right_image (S : Set Plane) (hs : S ⊆ halfPants) :
      f '' (reflectX '' S) = R.map '' S := by
    rw [image_image]
    exact image_congr fun z hz => right z (hs hz)
  have cross (p z : Plane) (hp : p ∈ halfPants) (hz : z ∈ halfPants)
      (he : L.map p = R.map z) : p = reflectX z := by
    have hV : L.map p ∈ V := L.image.subset (mem_image_of_mem L.map hp)
    have hW : L.map p ∈ W := by rw [he]; exact R.image.subset (mem_image_of_mem R.map hz)
    have ha := hcross ⟨hV,hW⟩
    rw [← rimClock_shared x y a b] at ha
    obtain ⟨t,ht,he'⟩ := ha
    rw [rimClock_left _ _ _ _ ht.2] at he'
    let u : Plane := (5/2,3*t)
    have hu := seam_mem t ht
    have hp' : u = p := L.inj hu hp ((L.seam _ ht).trans he')
    have hz' : u = z := R.inj hu hz ((R.seam _ ht).trans (he'.trans he))
    rw [← hp',← hz']; norm_num [u,reflectX]
  refine ⟨f,faces.toList,by simpa using cov,fun t ht => hfaces t (by simpa using ht),?_,?_,?_,?_,?_⟩
  · rw [← pants_halves]
    intro p hp z hz he
    rcases hp with hp | ⟨p,hp,rfl⟩ <;> rcases hz with hz | ⟨z,hz,rfl⟩
    · exact L.inj hp hz ((left _ hp).symm.trans (he.trans (left _ hz)))
    · exact cross p z hp hz ((left _ hp).symm.trans (he.trans (right _ hz)))
    · exact (cross z p hz hp ((left _ hz).symm.trans (he.symm.trans (right _ hp)))).symm
    · exact congrArg reflectX (R.inj hp hz ((right _ hp).symm.trans (he.trans (right _ hz))))
  · rw [← pants_halves,image_union,left_image _ Subset.rfl,right_image _ Subset.rfl,L.image,R.image]
    exact disjoint_union_left.mpr ⟨hLred,hRred⟩
  · rw [left_image _ inner_subset,L.hole]
  · rw [← rim_reflected,right_image _ inner_subset,R.hole]
  · rw [← rim_halves,image_union,left_image _ outer_subset,right_image _ outer_subset,
      L.outer,R.outer,hq]

end
end Submission.Obl.Piccirillo__sewCollarToLongitudeStrip
