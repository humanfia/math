import Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants.FaceCuts
import Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants.Moves
import Submission.Lib.KirbyIsotopy.Triangle

namespace Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants

open Set Function AffineMap LeanEval.KnotTheory
open Submission.Lib.KirbyPants Submission.Lib.KirbyIsotopy
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL

noncomputable section

def ArcSweep (f : R3 → R3) (a b c : R3) : Prop :=
  ∀ Q : Set R3, IsClosed Q → (∀ x ∈ disk a b c, f x ∈ Q → x = a ∨ x = b) →
    Moves f Q (side a b) (side a c ∪ side c b)

theorem side_comm (a b : R3) : side a b = side b a := segment_symm ..

private theorem ArcSweep.swap {f a b c} (h : ArcSweep f a b c) : ArcSweep f b a c := by
  intro Q hQ clear
  have h' := h Q hQ (fun x hx hq => (clear x (disk_swap a b c ▸ hx) hq).symm)
  rwa [side_comm b a,side_comm b c,side_comm c a,union_comm]

private theorem segment_compact (p q : R3) : IsCompact (side p q) := by
  rw [side,segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

private theorem affine_sweep {f : R3 → R3} {a b c : R3}
    (hi : Independent a b c) (inj : InjOn f (disk a b c))
    (A : R3 →ᵃ[ℝ] R3) (e : EqOn f A (disk a b c)) : ArcSweep f a b c := by
  obtain ⟨ha,hb,hc⟩ := disk_vertices a b c
  have chord {x y} (hx : x ∈ disk a b c) (hy : y ∈ disk a b c) :
      f '' side x y = side (f x) (f y) := by
    rw [image_congr (e.mono ((convex_convexHull ..).segment_subset hx hy)),side,image_segment,e hx,e hy]
  have noMid {x y z} (hx : x ∈ disk a b c) (hy : y ∈ disk a b c) (hz : z ∈ disk a b c)
      (h : Independent x y z) : ¬ Wbtw ℝ (f x) (f y) (f z) := by
    intro w
    have hw : f y ∈ side (f x) (f z) := w.mem_segment
    rw [← chord hx hz] at hw
    obtain ⟨q,hq,eq⟩ := hw
    obtain rfl := inj ((convex_convexHull ..).segment_subset hx hz hq) hy eq
    obtain ⟨L,lx,lq,lz⟩ := h 0 1 0
    have val := mem_image_of_mem L hq
    rw [side,image_segment,lx,lq,lz,segment_same] at val
    norm_num at val
  have ij : Independent (f a) (f b) (f c) := by
    rcases independent_or_collinear (fun h => hi.ne (inj ha hb h)) (c := f c) with H|H
    · exact H
    exact (H.wbtw_or_wbtw_or_wbtw.elim (noMid ha hb hc hi)
      (fun h => h.elim (noMid hb hc ha hi.rotate) (noMid hc ha hb hi.rotate.rotate))).elim
  obtain ⟨K,ka,kb,_⟩ := ij 0 1 0
  obtain ⟨H,ea,eb,ec⟩ := ij 0 0 1
  have linear (L : R3 →ᵃ[ℝ] ℝ) (x y : R3) : L.linear (x-y) = L x-L y :=
    L.linear_apply_vsub x y
  have hull : f '' disk a b c = disk (f a) (f b) (f c) := by
    rw [image_congr e]
    simp [disk,A.image_convexHull,e ha,e hb,e hc]
  intro Q hQ free
  obtain ⟨Φ,move,fix⟩ := triangle_isotopy (f a) (f b) (f c)
    K.linear.toContinuousLinearMap H.linear.toContinuousLinearMap
    (by change K.linear _ = _; rw [linear,ka,kb]; norm_num)
    (by change H.linear _ = _; rw [linear,ea,eb]; norm_num)
    (by change H.linear _ = _; rw [linear,ea,ec]; norm_num)
    hQ (by
      rintro u ⟨hq,hu⟩
      change u ∈ disk (f a) (f b) (f c) at hu
      rw [← hull] at hu
      obtain ⟨v,hv,rfl⟩ := hu
      rcases free v hv hq with rfl|rfl <;> simp)
  exact ⟨Φ,fix 1,by rw [chord ha hb,image_union,chord ha hc,chord hc hb,move]⟩

private def AllSweeps (f : R3 → R3) (V : Set R3) : Prop :=
  ∀ a b c, ({a,b,c} : Set R3) = V → Independent a b c → ArcSweep f a b c

private theorem any_order {f V} (h : AllSweeps f V) {a b c : R3}
    (he : ∀ q, (q = a ∨ q = b ∨ q = c) ↔ q ∈ V) (hi : Independent a b c) :
    ArcSweep f a b c := h a b c (Set.ext he) hi

private theorem base_and_side {f : R3 → R3} {a b c p : R3}
    (inj : InjOn f (disk a b c)) (ct : ContinuousOn f (disk a b c))
    (hi : Independent a b c) (hp : p ∈ openSegment ℝ a b)
    (left : AllSweeps f {a,p,c}) (right : AllSweeps f {p,b,c}) :
    ArcSweep f a b c ∧ ArcSweep f a c b := by
  obtain ⟨L,la,lb,lp,lc,sl,sr⟩ := hi.split_separator hp
  obtain ⟨ha,hb,hc⟩ := disk_vertices a b c
  have hm := openSegment_subset_segment ℝ _ _ hp
  have hpd := (disk_sides a b c).1 hm
  have dl := disk_le (convex_convexHull ℝ ({a,b,c}:Set R3)) ha hpd hc
  have dr := disk_le (convex_convexHull ℝ ({a,b,c}:Set R3)) hpd hb hc
  have hleft := hi.split_left hp
  have hright := (hi.swap.split_left (openSegment_symm ℝ a b ▸ hp)).swap
  have guard {Q : Set R3} {x u v} (hx : x ∈ disk a b c)
      (hu : u ∈ disk a b c) (hv : v ∈ disk a b c) (h : f x ∈ Q ∪ f '' side u v) :
      f x ∈ Q ∨ x ∈ side u v := by
    rcases h with h|⟨z,hz,ez⟩
    · exact Or.inl h
    · exact Or.inr (inj ((convex_convexHull ..).segment_subset hu hv hz) hx ez ▸ hz)
  have closed {u v} (hu : u ∈ disk a b c) (hv : v ∈ disk a b c) :
      IsClosed (f '' side u v) :=
    ((segment_compact u v).image_of_continuousOn (ct.mono ((convex_convexHull ..).segment_subset hu hv))).isClosed
  have eqAC : disk a c b = disk a b c := by simp only [disk, pair_comm c b]
  have eqCP : disk c b p = disk p b c := by apply congrArg (convexHull ℝ); ext; simp only [mem_insert_iff,mem_singleton_iff]; tauto
  have eqAP : disk a c p = disk a p c := by simp only [disk,pair_comm c p]
  have eqPC : disk p c b = disk p b c := by simp only [disk,pair_comm c b]
  constructor
  · intro Q hQ free
    have hl := left _ _ _ rfl hleft (Q ∪ f '' side p b) (hQ.union (closed hpd hb)) (by
      intro x hx h
      rcases guard (dl hx) hpd hb h with h|h
      · rcases free _ (dl hx) h with rfl|rfl
        · exact Or.inl rfl
        · exact (lb.not_ge (sl _ hx)).elim
      · exact Or.inr (endpoint_of_nonpos lp lb h (sl _ hx)))
    have hr := (any_order right (a := c) (b := b) (c := p) (by intro; simp only [mem_insert_iff,mem_singleton_iff]; tauto)
      hright.rotate.swap) (Q ∪ f '' side a c) (hQ.union (closed ha hc)) (by
      rw [eqCP]
      intro x hx h
      rcases guard (dr hx) ha hc h with h|h
      · rcases free x (dr hx) h with rfl|rfl
        · exact (la.not_ge (sr _ hx)).elim
        · exact Or.inr rfl
      · exact Or.inl (endpoint_of_nonneg lc la (side_comm a c ▸ h) (sr _ hx)))
    rw [← split_side hm]
    apply hl.frame.trans
    convert hr.symm.frame using 1 <;> ext <;> simp only [mem_union,side_comm c p] <;> tauto
  · intro Q hQ free
    rw [eqAC] at free
    have hl := (any_order left (a := a) (b := c) (c := p) (by intro; simp only [mem_insert_iff,mem_singleton_iff]; tauto)
      hleft.rotate.rotate.swap) Q hQ (by rw [eqAP]; exact fun x hx => free x (dl hx))
    have hr := (any_order right (a := p) (b := c) (c := b) (by intro; simp only [mem_insert_iff,mem_singleton_iff]; tauto)
      hright.rotate.rotate.swap) (Q ∪ f '' side a p) (hQ.union (closed ha hpd)) (by
      rw [eqPC]
      intro x hx h
      rcases guard (dr hx) ha hpd h with h|h
      · rcases free x (dr hx) h with rfl|rfl
        · exact (la.not_ge (sr _ hx)).elim
        · exact Or.inr rfl
      · exact Or.inl (endpoint_of_nonneg lp la (side_comm a p ▸ h) (sr _ hx)))
    apply hl.trans
    rw [← split_side hm]
    convert hr.frame using 1 <;> ext <;> simp only [mem_union,side_comm b c] <;> tauto

theorem sheet_sweep {D X Y Z : Set R3} (E : EmbeddedPants D X Y Z) {a b c : R3}
    (inc : disk a b c ⊆ floorMap '' realPants) (hi : Independent a b c) :
    ArcSweep (E.f ∘ toPlane) a b c := by
  let f := E.f ∘ toPlane
  let U := floorMap '' realPants
  have inj : InjOn f U := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
    exact congrArg floorMap ((injOn_iff_injective.mpr E.embedding.injective) hx hy h)
  have ct : ContinuousOn f U :=
    (continuousOn_iff_continuous_domRestrict.mpr E.embedding.continuous).comp
      toPlane.continuous_of_finiteDimensional.continuousOn (by rintro _ ⟨x,hx,rfl⟩; exact hx)
  let P (V : Set R3) := convexHull ℝ V ⊆ U → AllSweeps f V
  suffices P {a,b,c} from this inc a b c rfl hi
  apply pants_triangle_induction E P _ _ inc
  · intro a b c A e sub x y z he hind
    apply affine_sweep hind (inj.mono (show disk x y z ⊆ U from by simpa only [disk,he] using sub)) A
    simpa only [disk,he] using e
  · intro a b c p hp hl hr sub
    obtain ⟨ha,hb,hc⟩ := disk_vertices a b c
    have hpd := (disk_sides a b c).1 (openSegment_subset_segment ℝ _ _ hp)
    have L := hl (Subset.trans (disk_le (convex_convexHull ..) ha hpd hc) sub)
    have R := hr (Subset.trans (disk_le (convex_convexHull ..) hpd hb hc) sub)
    have get (ind : Independent a b c) :
        ArcSweep f a b c ∧ ArcSweep f a c b ∧ ArcSweep f b c a := by
      obtain ⟨h1,h2⟩ := base_and_side (inj.mono sub) (ct.mono sub) ind hp L R
      have rev : disk b a c ⊆ U := disk_swap a b c ▸ sub
      have l' : ({b,p,c} : Set R3) = {p,b,c} := insert_comm ..
      have r' : ({p,a,c} : Set R3) = {a,p,c} := insert_comm ..
      exact ⟨h1,h2,(base_and_side (inj.mono rev) (ct.mono rev) ind.swap
        (openSegment_symm ℝ a b ▸ hp) (l'.symm ▸ R) (r'.symm ▸ L)).2⟩
    intro x y z he ind
    have mx : x ∈ ({a,b,c} : Set R3) := he ▸ mem_insert ..
    have my : y ∈ ({a,b,c} : Set R3) := he ▸ (by simp)
    have mz : z ∈ ({a,b,c} : Set R3) := he ▸ (by simp)
    have xy := ind.ne
    have yz := ind.rotate.ne
    have zx := ind.rotate.rotate.ne
    rcases mx with rfl|rfl|rfl <;> rcases my with rfl|rfl|rfl <;> rcases mz with rfl|rfl|rfl
    all_goals first
      | contradiction
      | (have hh := get (by first | exact ind | exact ind.swap | exact ind.rotate | exact ind.rotate.rotate
                                               | exact ind.rotate.swap | exact ind.rotate.rotate.swap)
         first | exact hh.1 | exact hh.1.swap | exact hh.2.1 | exact hh.2.1.swap
                            | exact hh.2.2 | exact hh.2.2.swap)

end
end Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants
