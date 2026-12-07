import Submission.Obl.Piccirillo__traceOfKirbyReductions.LinearGerms
import Submission.Lib.KirbyIsotopy

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Function Set Filter Metric LeanEval.KnotTheory
open Submission.Lib.ProjectedCurveSmoothing
open Submission.Obl.Piccirillo__projectVertexStep
open scoped Topology unitInterval

noncomputable section

def tent (s : ℝ) := min (2*s) (2*(1-s))

def tentPoint (a b w : R3) (t s : ℝ) : R3 :=
  a + s • (b-a) + t • tent s • w

theorem tent_endpoint (a b w : R3) (t : ℝ) :
    tentPoint a b w t '' Icc 0 1 =
      segment ℝ a (a+(1/2:ℝ) • (b-a)+t • w) ∪ segment ℝ b (a+(1/2:ℝ) • (b-a)+t • w) := by
  let c := a+(1/2:ℝ) • (b-a)+t • w
  have left (s : ℝ) (hs : s ≤ 1/2) : tentPoint a b w t s = a + (2*s) • (c-a) := by
    dsimp [tentPoint,tent,c]
    rw [min_eq_left (by linarith)]
    module
  have right (s : ℝ) (hs : 1/2 ≤ s) : tentPoint a b w t s = b + (2*(1-s)) • (c-b) := by
    dsimp [tentPoint,tent,c]
    rw [min_eq_right (by linarith)]
    module
  rw [segment_eq_image',segment_eq_image']
  apply Subset.antisymm
  · rintro _ ⟨s,hs,rfl⟩
    rcases le_total s (1/2) with h | h
    · exact Or.inl ⟨2*s,⟨by linarith [hs.1],by linarith⟩,(left s h).symm⟩
    · exact Or.inr ⟨2*(1-s),⟨by linarith [hs.2],by linarith⟩,(right s h).symm⟩
  · rintro _ (⟨s,hs,rfl⟩ | ⟨s,hs,rfl⟩)
    · refine ⟨s/2,⟨by linarith [hs.1],by linarith [hs.2]⟩,?_⟩
      rw [left _ (by linarith [hs.2]),show 2*(s/2) = s by ring]
    · refine ⟨1-s/2,⟨by linarith [hs.2],by linarith [hs.1]⟩,?_⟩
      rw [right _ (by linarith [hs.2]),show 2*(1-(1-s/2)) = s by ring]

theorem closed_segment (a b : R3) : IsClosed (segment ℝ a b) := by
  rw [segment_eq_image']; exact (isCompact_Icc.image (by fun_prop)).isClosed

set_option maxHeartbeats 600000 in
/-- Lift the middle of one polygonal arc to an apex while keeping every cell of
the remaining arc fixed. The family is parametrically regular even when either
endpoint of the base lies strictly inside an input edge. -/
theorem triangle_motion {ι : Type*} [Finite ι] (C : ι → Set R3)
    (closed : ∀ i, IsClosed (C i)) (convex : ∀ i, Convex ℝ (C i))
    {f : ℝ → R3} (regular : RegularParameter f) (germs : LinearGerms f)
    (a b c : R3) (L : R3 →L[ℝ] ℝ) (baseCoord : L (b-a) = 1) (tipCoord : L (c-a) = 1/2)
    (clear : (⋃ i, C i) ∩ convexHull ℝ ({a,b,c} : Set R3) ⊆ {a,b})
    (source : range f = (⋃ i, C i) ∪ segment ℝ a b) :
    ∃ q : I → ℝ → R3, Continuous (uncurry q) ∧ LocallyProjected q ∧
      (∀ t, RegularParameter (q t)) ∧ q 0 = f ∧
      range (q 1) = ((⋃ i, C i) ∪ segment ℝ a c) ∪ segment ℝ c b ∧
      ∀ t, range (q t) ⊆ (⋃ i, C i) ∪ convexHull ℝ ({a,b,c} : Set R3) := by
  classical
  let R := ⋃ i, C i
  let B := segment ℝ a b
  let D := convexHull ℝ ({a,b,c} : Set R3)
  let m := a + (1/2:ℝ) • (b-a)
  let w := c-m
  let A : R3 →ᵃ[ℝ] ℝ := L.toLinearMap.toAffineMap - AffineMap.const ℝ R3 (L a)
  have coord (x) : A x = L (x-a) := (map_sub L x a).symm
  have ca : Continuous A := by simp_rw [funext coord]; fun_prop
  have base (s : ℝ) : A (a + s • (b-a)) = s := by simp [coord,baseCoord]
  have axw : L w = 0 := by
    rw [show w = (c-a) - (1/2:ℝ) • (b-a) by dsimp [w,m]; abel, map_sub,map_smul,tipCoord,baseCoord]
    simp
  let height (x : R3) := if x ∈ B then tent (A x) • w else 0
  have hbase {x : R3} (hx : x ∈ B) : height x = tent (A x) • w := ite_eq_left hx
  have hD : Convex ℝ D := convex_convexHull _ _
  have aD : a ∈ D := subset_convexHull ℝ _ (by simp)
  have bD : b ∈ D := subset_convexHull ℝ _ (by simp)
  have cD : c ∈ D := subset_convexHull ℝ _ (by simp)
  have baseD : B ⊆ D := hD.segment_subset aD bD
  have mD : m ∈ D := hD.add_smul_sub_mem aD bD (by constructor <;> norm_num : (1/2:ℝ) ∈ Icc 0 1)
  have fixed {x : R3} (hx : x ∈ R) : height x = 0 := by
    by_cases h : x ∈ B
    · rw [hbase h]
      rcases clear ⟨hx,baseD h⟩ with eq | eq
      · rw [eq]; simp [tent,coord]
      · rw [show x=b from eq]; simp [tent,coord,baseCoord]
    · exact ite_eq_right h
  have height_cont : ContinuousOn height (R ∪ B) :=
    (continuousOn_const.congr fun _ hx => fixed hx).union_of_isClosed
      ((show Continuous (fun x => tent (A x) • w) by dsimp [tent]; fun_prop).continuousOn.congr
        (fun _ hx => hbase hx)) (isClosed_iUnion_of_finite closed) (closed_segment a b)
  have lands : MapsTo f univ (R ∪ B) := fun x _ => source ▸ mem_range_self x
  have ch : Continuous (height ∘ f) := continuousOn_univ.mp (height_cont.comp regular.cont.continuousOn lands)
  let cell : ι ⊕ Bool → Set R3 := Sum.elim C (fun b =>
    if b then B ∩ A ⁻¹' Iic (1/2:ℝ) else B ∩ A ⁻¹' Ici (1/2:ℝ))
  let W := ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight w).toAffineMap
  let Bmap : ι ⊕ Bool → R3 →ᵃ[ℝ] R3 := Sum.elim (fun _ => 0) (fun b =>
    W.comp (if b then (2:ℝ) • A else (2:ℝ) • (AffineMap.const ℝ R3 1 - A)))
  have gh : LinearGerms (height ∘ f) := by
    refine germs.comp_on_cells height cell ?_ ?_ ?_ Bmap ?_
    · intro i; cases i with
      | inl i => exact closed i
      | inr j => cases j
                 · exact (closed_segment a b).inter (isClosed_Ici.preimage ca)
                 · exact (closed_segment a b).inter (isClosed_Iic.preimage ca)
    · intro i; cases i with
      | inl i => exact convex i
      | inr j => cases j
                 · exact (convex_segment a b).inter (Convex.affine_preimage A (convex_Ici _))
                 · exact (convex_segment a b).inter (Convex.affine_preimage A (convex_Iic _))
    · intro s
      rcases lands (mem_univ s) with h | h
      · obtain ⟨i,hi⟩ := mem_iUnion.mp h
        exact ⟨.inl i,hi⟩
      · rcases le_total (A (f s)) (1/2) with le | le
        · exact ⟨.inr true,h,le⟩
        · exact ⟨.inr false,h,le⟩
    · intro i x hx
      cases i with
      | inl i => exact fixed (mem_iUnion_of_mem i hx)
      | inr j =>
        cases j
        · change x ∈ B ∩ A ⁻¹' Ici (1/2:ℝ) at hx
          change height x = (2*(1-A x)) • w
          rw [hbase hx.1,tent,min_eq_right (by linarith [show 1/2 ≤ A x from hx.2])]
        · change x ∈ B ∩ A ⁻¹' Iic (1/2:ℝ) at hx
          change height x = (2*A x) • w
          rw [hbase hx.1,tent,min_eq_left (by linarith [show A x ≤ 1/2 from hx.2])]
  let act (t : I) (x : R3) := x + (t:ℝ) • height x
  let q (t : I) := act t ∘ f
  have cq : Continuous (uncurry q) := by
    change Continuous (fun p : I × ℝ => f p.2 + (p.1:ℝ) • (height ∘ f) p.2)
    exact (regular.cont.comp continuous_snd).add ((continuous_subtype_val.comp continuous_fst).smul (ch.comp continuous_snd))
  have corners : MovingCorners q := movingCorners_of_linear (fun t : I => (t:ℝ)) continuous_subtype_val germs gh
  have per (t : I) : Periodic (q t) period := regular.per.comp (act t)
  have on_base (t : I) (s : ℝ) (hs : s ∈ Icc 0 1) :
      act t (a + s • (b-a)) = tentPoint a b w t s := by
    have hmem : a + s • (b-a) ∈ B := by
      change _ ∈ segment ℝ a b
      rw [segment_eq_image']; exact ⟨s,hs,rfl⟩
    simp only [act,hbase hmem,base,tentPoint]
  have on_rest (t : I) : EqOn (act t) id R := fun x hx => by simp [act,fixed hx]
  have base_image (t : I) : act t '' B = segment ℝ a (m+(t:ℝ) • w) ∪ segment ℝ b (m+(t:ℝ) • w) := by
    rw [show B = _ from segment_eq_image' ℝ a b,image_image,← tent_endpoint]
    exact image_congr (on_base t)
  have track (t : I) : act t '' B ⊆ D := by
    have tip : m + (t:ℝ) • w ∈ D := hD.add_smul_sub_mem mD cD t.property
    rw [base_image]
    exact union_subset (hD.segment_subset aD tip) (hD.segment_subset bD tip)
  have recover (t : I) {x : R3} (hx : x ∈ B) : a + A (act t x) • (b-a) = x := by
    rw [show B = _ from segment_eq_image' ℝ a b] at hx
    obtain ⟨s,hs,rfl⟩ := hx
    rw [on_base t s hs,coord]
    have : tentPoint a b w (t:ℝ) s - a = s • (b-a) + (t:ℝ) • tent s • w := by
      dsimp [tentPoint]; abel
    rw [this]
    simp [baseCoord,axw]
  have cross (t : I) {x y : R3} (hx : x ∈ B) (hy : y ∈ R) (he : act t x = act t y) : x = y := by
    have xy : act t x = y := he.trans (on_rest t hy)
    have yd : y ∈ D := xy ▸ track t (mem_image_of_mem _ hx)
    have hrec := recover t hx
    rw [xy] at hrec
    rcases clear ⟨hy,yd⟩ with ey | ey
    · rw [ey] at hrec ⊢
      simpa [coord] using hrec.symm
    · rw [show y=b from ey] at hrec ⊢
      simpa [coord,baseCoord] using hrec.symm
  have inj (t : I) : InjOn (q t) (Ico 0 period) := by
    intro x hx y hy he
    apply regular.inj hx hy
    change act t (f x) = act t (f y) at he
    rcases lands (mem_univ x) with xc | xb <;> rcases lands (mem_univ y) with yc | yb
    · exact (on_rest t xc).symm.trans (he.trans (on_rest t yc))
    · exact (cross t yb xc he.symm).symm
    · exact cross t xb yc he
    · rw [← recover t xb,← recover t yb,he]
  have image_q (t : I) : range (q t) = R ∪ act t '' B := by
    change range (act t ∘ f) = _
    rw [range_comp,source,image_union,(on_rest t).image_eq_self]
  refine ⟨q,cq,corners.projected per inj,fun t => corners.regular
    (cq.comp (continuous_const.prodMk continuous_id)) (per t) (inj t),?_,?_,?_⟩
  · funext s; simp [q,act]
  · rw [image_q,base_image,show m+(↑(1:I):ℝ) • w = c by simp [w],segment_symm (𝕜 := ℝ) b c,union_assoc]
  · intro t; rw [image_q]; exact union_subset_union_right _ (track t)

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
