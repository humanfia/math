import Submission.Obl.Piccirillo__traceOfKirbyReductions.ArcMotion
import Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL.Geometry

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Function LeanEval.KnotTheory
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL
open scoped unitInterval

noncomputable section

private theorem reversible_deformation {Q S T : Set R3}
    (f : ArcDeformation Q S T) (g : R3 → R3) (cg : ContinuousOn g (T ∪ Q))
    (F : Finset (R3 →ᵃ[ℝ] R3)) (choices : ∀ x ∈ T ∪ Q, ∃ A ∈ F, g x = A x)
    (fixed : EqOn g id Q) (left : LeftInvOn g f.map (S ∪ Q)) :
    ArcExchanges Q S T := by
  have cover : f.map '' (S ∪ Q) = T ∪ Q := by rw [image_union,f.image,f.fixed.image_eq_self]
  have e : g '' T = S := by
    rw [← f.image,image_image]
    exact (show EqOn (g ∘ f.map) id S from fun x hx => left (Or.inl hx)).image_eq_self
  refine Relation.ReflTransGen.single ⟨⟨f⟩,⟨g,cg,F,choices,fixed,e,?_⟩⟩
  intro t
  rw [← cover]
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ eq
  apply congrArg f.map
  apply f.injective ⟨1-(t:ℝ),by constructor <;> linarith [t.property.1,t.property.2]⟩ hx hy
  change x + (1-(t:ℝ)) • (f.map x-x) = y + (1-(t:ℝ)) • (f.map y-y)
  dsimp only at eq
  rw [left hx,left hy] at eq
  calc
    _ = f.map x + (t:ℝ) • (x-f.map x) := by module
    _ = f.map y + (t:ℝ) • (y-f.map y) := eq
    _ = _ := by module

set_option maxHeartbeats 650000 in
/-- An empty real triangle is a reversible piecewise affine deformation of its
boundary arc relative to any closed protected set meeting just its two ends. -/
theorem arc_triangle (a b c : R3) (hi : Independent a b c) (Q : Set R3) (hQ : IsClosed Q)
    (meet : Q ∩ disk a b c ⊆ {a,b}) :
    ArcExchanges Q (segment ℝ a b) (segment ℝ a c ∪ segment ℝ c b) := by
  classical
  let S := segment ℝ a b
  let T := segment ℝ a c ∪ segment ℝ c b
  obtain ⟨L,l0,l1,l2⟩ := hi 0 1 (1/2)
  let m := a+(1/2:ℝ) • (b-a)
  let w := c-m
  have linear (x y : R3) : L.linear (x-y) = L x - L y := L.linear_apply_vsub _ _
  have linear_add (x y : R3) : L (x+y) = L x + L.linear y := by
    rw [add_comm x y]; simpa [vadd_eq_add,add_comm] using L.map_vadd x y
  have mid : L m = 1/2 := by simp [m,linear_add,linear,l0,l1]
  have zero : L.linear w = 0 := by simp [w,linear,l2,mid]
  have base (s : ℝ) : L (a+s • (b-a)) = s := by simp [linear_add,linear,l0,l1]
  let f (x : R3) := if x ∈ S then x + tent (L x) • w else x
  let p (s : ℝ) := a + s • (b-a)
  let proj (x : R3) := p (L x)
  have fS {x} (hx : x ∈ S) : f x = x + tent (L x) • w := ite_eq_left hx
  have fQ : EqOn f id Q := by
    intro x hx
    by_cases xb : x ∈ S
    · rw [fS xb]
      rcases meet ⟨hx,(disk_sides a b c).1 xb⟩ with e | e
      · rw [e]; simp [tent,l0]
      · rw [show x=b from e]; simp [tent,l1]
    · exact ite_eq_right xb
  have contL := L.continuous_of_finiteDimensional
  have fc : ContinuousOn f (S ∪ Q) :=
    ((show Continuous (fun x : R3 => x+tent (L x) • w) by dsimp [tent]; fun_prop).continuousOn.congr
      (fun _ hx => fS hx)).union_of_isClosed (continuous_id.continuousOn.congr fQ)
      (closed_segment a b) hQ
  let W := ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight w).toAffineMap
  let idA := AffineMap.id ℝ R3
  let left := idA + W.comp ((2:ℝ) • L)
  let right := idA + W.comp ((2:ℝ) • (AffineMap.const ℝ R3 1 - L))
  let formulas := ({idA,left,right} : Finset _)
  have poly (x) (hx : x ∈ S ∪ Q) : ∃ A ∈ formulas, f x = A x := by
    rcases hx with xb | xq
    · rw [fS xb,tent]
      rcases le_total (2*L x) (2*(1-L x)) with le | le
      · exact ⟨left,by simp [formulas],by rw [min_eq_left le]; rfl⟩
      · exact ⟨right,by simp [formulas],by rw [min_eq_right le]; rfl⟩
    · exact ⟨idA,by simp [formulas],fQ xq⟩
  let h (t : I) (x : R3) := x+(t:ℝ) • (f x-x)
  have fixed (t : I) : EqOn (h t) id Q := fun x hx => by simp [h,fQ hx]
  have src : S = p '' Icc 0 1 := segment_eq_image' ℝ a b
  have along (t : I) (s : ℝ) (hs : s ∈ Icc 0 1) : h t (p s) = tentPoint a b w t s := by
    have hs' : p s ∈ S := src ▸ mem_image_of_mem _ hs
    simp only [h,fS hs',add_sub_cancel_left,p,base,tentPoint]
  have img (t : I) : h t '' S = segment ℝ a (m+(t:ℝ) • w) ∪ segment ℝ b (m+(t:ℝ) • w) := by
    rw [src,image_image,← tent_endpoint]
    exact image_congr (along t)
  have f1 : h 1 = f := by funext x; simp [h]
  have endImg : f '' S = T := by
    rw [← f1,img,show m+(↑(1:I):ℝ) • w = c by simp [w]]
    exact congrArg (segment ℝ a c ∪ ·) (segment_symm ℝ b c)
  obtain ⟨ha,hb,hc⟩ := disk_vertices a b c
  have hd := convex_convexHull ℝ ({a,b,c} : Set R3)
  have hm : m ∈ disk a b c := hd.add_smul_sub_mem ha hb (by constructor <;> norm_num : (1/2:ℝ) ∈ Icc 0 1)
  have track (t : I) : h t '' S ⊆ disk a b c := by
    have tip : m+(t:ℝ) • w ∈ disk a b c := hd.add_smul_sub_mem hm hc t.property
    rw [img]; exact union_subset (hd.segment_subset ha tip) (hd.segment_subset hb tip)
  have recover (t : I) {x : R3} (hx : x ∈ S) : proj (h t x) = x := by
    rw [src] at hx
    obtain ⟨s,hs,rfl⟩ := hx
    apply congrArg p
    rw [along t s hs]
    simp [tentPoint,linear_add,zero,linear,l0,l1]
  have cross (t : I) {x y : R3} (hx : x ∈ S) (hy : y ∈ Q) (eq : h t x = h t y) : x = y := by
    have xy := eq.trans (fixed t hy)
    have d := track t (mem_image_of_mem _ hx)
    rw [xy] at d
    have r := recover t hx
    rw [xy] at r
    rcases meet ⟨hy,d⟩ with e | e
    · rw [e] at r ⊢; simpa [proj,p,l0] using r.symm
    · rw [show y=b from e] at r ⊢; simpa [proj,p,l1] using r.symm
  have inj (t : I) : InjOn (h t) (S ∪ Q) := by
    rintro x (xs | xq) y (ys | yq) eq
    · exact (recover t xs).symm.trans ((congrArg proj eq).trans (recover t ys))
    · exact cross t xs yq eq
    · exact (cross t ys xq eq.symm).symm
    · exact (fixed t xq).symm.trans (eq.trans (fixed t yq))
  let g (x : R3) := if x ∈ T then proj x else x
  have rc {x : R3} (hx : x ∈ S) : proj (f x) = x := by simpa only [f1] using recover 1 hx
  have gQ : EqOn g id Q := by
    intro x hx
    by_cases e : x ∈ T
    · rw [show g x = proj x from ite_eq_left e]
      have ed : x ∈ disk a b c := e.elim (fun z => (disk_sides a b c).2.1 z) (fun z => (disk_sides a b c).2.2 z)
      rcases meet ⟨hx,ed⟩ with eq | eq
      · rw [eq]; simp [proj,p,l0]
      · rw [show x=b from eq]; simp [proj,p,l1]
    · exact ite_eq_right e
  let P := (AffineMap.const ℝ R3 a) + (((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (b-a)).toAffineMap.comp L)
  have projA : ∀ x, proj x = P x := fun x => rfl
  have gT : EqOn g P T := fun _ hx => (ite_eq_left hx).trans (projA _)
  refine reversible_deformation (S := S) (T := T) ⟨f,fc,formulas,poly,fQ,endImg,inj⟩ g
    ((P.continuous_of_finiteDimensional.continuousOn.congr gT).union_of_isClosed
      (continuous_id.continuousOn.congr gQ) ((closed_segment a c).union (closed_segment c b)) hQ)
    {idA,P} ?_ gQ ?_
  · intro x hx
    rcases hx with hx | hx
    · exact ⟨P,by simp,gT hx⟩
    · exact ⟨idA,by simp,gQ hx⟩
  · intro x hx
    rcases hx with xs | xq
    · have ft : f x ∈ T := endImg ▸ mem_image_of_mem _ xs
      change g (f x) = x
      exact (ite_eq_left ft).trans (rc xs)
    · change g (f x) = x
      rw [fQ xq]
      exact gQ xq

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
