import Submission.Obl.Piccirillo__sewCollarToLongitudeStrip.Rectangle
import Submission.Obl.Piccirillo__sewCollarToLongitudeStrip.Faces

/-! Descend the two clocks of a product cylinder to the rectangular annulus.
The only identification in either parameterization is that of times 0 and 4. -/
namespace Submission.Obl.Piccirillo__sewCollarToLongitudeStrip
open Set Function Submission.Lib.KirbyBands Submission.Lib.KirbySplice Submission.Lib.SpliceCollar
noncomputable section

structure Panel (x y : Point) (a b : Loop) (upper surface : Set Point) where
  map : Plane → Point
  pl : PL halfPants map
  inj : InjOn map halfPants
  image : map '' halfPants = surface
  hole : map '' rim 1 2 1 2 = upper
  outer : map '' outerHalf = arc x y b
  seam : ∀ t ∈ unitSeg, map (5/2,3*t) = walk x y a (duration a*t)

private theorem image_clock_prod (B : ℚ → Point) (T U : Set ℚ) :
    (fun p : Plane => (B p.1,p.2)) '' (T ×ˢ U) = (B '' T) ×ˢ U := by
  ext ⟨b,u⟩
  constructor
  · rintro ⟨⟨t,v⟩,⟨ht,hv⟩,h⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨⟨t,ht,rfl⟩,hv⟩
  · rintro ⟨⟨t,ht,rfl⟩,hu⟩
    exact ⟨(t,u),⟨ht,hu⟩,rfl⟩

private theorem image_at (f : Plane → Plane) (T : Set ℚ) (u : ℚ) :
    f '' (T ×ˢ {u}) = (fun t => f (t,u)) '' T := by
  ext p
  constructor
  · rintro ⟨⟨t,v⟩,⟨ht,hv⟩,rfl⟩
    change v = u at hv
    exact ⟨t,ht,hv ▸ rfl⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨(t,u),⟨ht,rfl⟩,rfl⟩

theorem panel_of_cylinder {x y : Point} {a b : Loop} {B : Set Point} {A : Point × ℚ → Point}
    (hs : Simple (circuit x y a b)) (hB : locus (circuit x y a b) = B)
    (hpl : PL (B ×ˢ unitSeg) A) (hA : InjOn A (B ×ˢ unitSeg))
    (h₀ : ∀ x ∈ B, A (x,0) = x) :
    Nonempty (Panel x y a b (A '' (B ×ˢ {1})) (A '' (B ×ˢ unitSeg))) := by
  let c := rimClock x y a b
  have hc : c '' clockSeg = B := (rimClock_image ..).trans hB
  let lift (p : Plane) := (c p.1,p.2)
  let Y (p : Plane) := A (lift p)
  have hi : lift '' stripDom = B ×ˢ unitSeg := (image_clock_prod ..).trans (by rw [hc])
  have hm : MapsTo lift stripDom (B ×ˢ unitSeg) := mapsTo_iff_image_subset.mpr hi.subset
  have hY : PL stripDom Y := hpl.comp
    ((rimClock_pl strip_poly x y a b AffineMap.fst).pair (PL.affine _ strip_poly AffineMap.snd)) hm
  have same (p q : Plane) (hp : p ∈ stripDom) (hq : q ∈ stripDom) :
      draw p = draw q ↔ Y p = Y q := by
    rcases p with ⟨t,u⟩
    rcases q with ⟨s,v⟩
    constructor
    · intro he
      obtain ⟨rfl,hw⟩ := draw_eq_wrap hp.1 hq.1 hp.2 hq.2 he
      apply congrArg A
      change (c t,u) = (c s,u)
      refine Prod.ext ?_ rfl
      exact (rimClock_wrap x y a b t).symm.trans
        ((congrArg c hw).trans (rimClock_wrap x y a b s))
    · intro he
      obtain ⟨hclock,rfl⟩ := Prod.mk.inj (hA (hm hp) (hm hq) he)
      have hw := rimClock_eq_wrap hs hp.1 hq.1 hclock
      exact (draw_wrap t u hp.2).symm.trans
        ((congrArg (fun v => draw (v,u)) hw).trans (draw_wrap s u hp.2))
  let f (p : Plane) := Y (invFunOn draw stripDom p)
  have hf (p : Plane) (hp : p ∈ stripDom) : f (draw p) = Y p := by
    have hi : draw p ∈ draw '' stripDom := mem_image_of_mem draw hp
    exact (same _ _ (invFunOn_mem hi) hp).mp (invFunOn_eq hi)
  have fpl : PL halfPants f := by
    have hG := (draw_pl.pair hY).image
    unfold PL
    convert hG using 1
    rw [graphOn_eq, ← draw_image, image_image]
    exact image_congr (fun z hz => Prod.ext rfl (hf z hz))
  have himg (T U : Set ℚ) (ht : T ⊆ clockSeg) (hu : U ⊆ unitSeg) :
      f '' (draw '' (T ×ˢ U)) = A '' ((c '' T) ×ˢ U) := by
    rw [← image_clock_prod, image_image,image_image]
    exact image_congr (fun p hp => hf p ⟨ht hp.1,hu hp.2⟩)
  have zero : (0:ℚ) ∈ unitSeg := by norm_num [unitSeg]
  have one : (1:ℚ) ∈ unitSeg := by norm_num [unitSeg]
  refine ⟨⟨f,fpl,?_,?_,?_,?_,?_⟩⟩
  · rw [← draw_image]
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ he
    rw [hf _ hp,hf _ hq] at he
    exact (same p q hp hq).mpr he
  · rw [← draw_image,himg _ _ Subset.rfl Subset.rfl,hc]
  · have hole : draw '' (clockSeg ×ˢ {1}) = rim 1 2 1 2 := by
      rw [image_at,← level_one]
      ext p
      exact (draw_level one).symm
    rw [← hole,himg _ _ Subset.rfl (singleton_subset_iff.mpr one),hc]
  · have hT : Icc (1:ℚ) 4 ⊆ clockSeg := fun t ht => ⟨by linarith [ht.1],ht.2⟩
    rw [← draw_return, ← image_at,himg _ _ hT (singleton_subset_iff.mpr zero)]
    have hsub : c '' Icc 1 4 ⊆ B := hc ▸ image_mono hT
    have hr : c '' Icc 1 4 = arc x y b := rimClock_return ..
    rw [← hr]
    ext p
    constructor
    · rintro ⟨⟨z,u⟩,⟨hz,hu⟩,rfl⟩
      change u = 0 at hu
      subst u
      rwa [h₀ _ (hsub hz)]
    · intro hp
      exact ⟨(p,0),⟨hp,rfl⟩,h₀ _ (hsub hp)⟩
  · intro t ht
    have ht' : t ∈ clockSeg := ⟨ht.1,by linarith [ht.2]⟩
    rw [← draw_shared ht,hf _ ⟨ht',zero⟩]
    exact (h₀ _ (hc ▸ mem_image_of_mem c ht')).trans (rimClock_left _ _ _ _ ht.2)

theorem collar_pl {p s : Loop} (C : Collar p s) : PL (cylinder p) C.map := by
  classical
  let S (t : Fin 3 → Point × ℚ) := convexHull ℚ (range t)
  have ht (t) (hm : t ∈ C.faces) : PL (S t) C.map := by
    obtain ⟨A,hA⟩ := C.affineOn t hm
    exact (PL.affine _ (Poly.finiteHull (finite_range t)) A).congr hA.symm
  unfold PL
  convert Poly.biUnion C.faces.toFinset (fun t => graphOn (S t) C.map)
    (fun t hm => ht t (List.mem_toFinset.mp hm)) using 1
  rw [← C.cover]
  ext ⟨p,v⟩
  simp [graphOn,S]
  grind

end
end Submission.Obl.Piccirillo__sewCollarToLongitudeStrip
