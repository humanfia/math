import Submission.Obl.Piccirillo__zeroLinkOfBalancedCone.Local

/-! Signed local classes on a rational triangle with finitely many interior punctures. -/

namespace Submission.Obl.Piccirillo__zeroLinkOfBalancedCone
open Set Filter Submission.Lib.KirbyBands
open scoped Topology
noncomputable section

structure Mark (Q : Set Point) where
  point : Point
  direction : Point
  value : Classes Q
  germ : LocalClass Q point direction value

structure Coord where
  u : ℚ
  v : ℚ
  w : ℚ

def Coord.strict (k : Coord) : Prop := 0<k.u ∧ 0<k.v ∧ 0<k.w ∧ k.u+k.v+k.w=1

def Coord.eval (k : Coord) (a b c : Point) := bary a b c k.u k.v k.w

def Coord.cycle (k : Coord) : Coord := ⟨k.v,k.w,k.u⟩

def Coord.angle (k : Coord) := k.w / (k.v+k.w)

private theorem angle_bounds {k : Coord} (h : k.strict) : k.angle ∈ Ioo 0 1 := by
  obtain ⟨_,hv,hw,_⟩ := h
  exact ⟨div_pos hw (add_pos hv hw),(div_lt_one (add_pos hv hw)).mpr (by linarith)⟩

private theorem cycle_strict {k : Coord} (h : k.strict) : k.cycle.strict :=
  ⟨h.2.1,h.2.2.1,h.1,by dsimp [Coord.cycle]; linarith only [h.2.2.2]⟩

private theorem coord_eq {k l : Coord} (hk : k.strict) (hl : l.strict)
    (h₁ : k.angle = l.angle) (h₂ : k.cycle.angle=l.cycle.angle) : k=l := by
  obtain ⟨ka,kb,kc,ks⟩ := hk
  obtain ⟨la,lb,lc,ls⟩ := hl
  have e := (div_eq_div_iff (add_pos kb kc).ne' (add_pos lb lc).ne').mp h₁
  have f := (div_eq_div_iff (add_pos kc ka).ne' (add_pos lc la).ne').mp h₂
  have he : k.w*l.v = l.w*k.v := by linarith only [e]
  change k.u*(l.w+l.u)=l.u*(k.w+k.u) at f
  have hf : k.u*l.w = l.u*k.w := by linarith only [f]
  have hw : k.w=l.w := by linear_combination l.w*ks - k.w*ls + he - hf
  have hv : k.v=l.v := by rw [hw] at he; exact ((mul_left_cancel₀ lc.ne') he).symm
  have hu : k.u=l.u := by linarith only [hv,hw,ks,ls]
  cases k; cases l; congr

private theorem coords_unique {a b c d : Point} {k l : Coord}
    (hk : k.u+k.v+k.w=1) (hl : l.u+l.v+l.w=1)
    (he : k.eval a b c = l.eval a b c) (hd : 0 < area d (b-a) (c-a)) : k=l := by
  have form (m : Coord) (hm : m.u+m.v+m.w=1) : m.eval a b c =
      a + m.v • (b-a) + m.w • (c-a) := by
    unfold Coord.eval bary
    rw [show m.u=1-m.v-m.w by linarith]
    module
  rw [form k hk,form l hl] at he
  have E : (k.v-l.v) • (b-a) + (k.w-l.w) • (c-a) = 0 := by
    linear_combination (norm := module) he
  have H := congrArg (area d (b-a)) E
  have H' := congrArg (area d (c-a)) E
  simp only [map_add,map_smul,area_self,smul_eq_mul,mul_zero,zero_add,add_zero,map_zero,
    area_swap d (b-a) (c-a)] at H H'
  have hw := sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_right hd.ne')
  have hv := sub_eq_zero.mp ((mul_eq_zero.mp H').resolve_right (neg_ne_zero.mpr hd.ne'))
  have hu : k.u=l.u := by linarith only [hv,hw,hk,hl]
  cases k; cases l; congr

/-- All intersections of the current oriented triangle are marked. -/
structure Marked {ι : Type*} {Q : Set Point} (P : ι → Mark Q) (s : Finset ι)
    (K : ι → Coord) (a b c : Point) : Prop where
  strict : ∀ i ∈ s, (K i).strict
  point_eq : ∀ i ∈ s, (P i).point = (K i).eval a b c
  orient : ∀ i ∈ s, 0 < area (P i).direction (b-a) (c-a)
  exhaust : ∀ z ∈ disk a b c, z ∈ Q → ∃ i ∈ s, (P i).point = z

private theorem Marked.cycle {ι Q} {P : ι → Mark Q} {s K a b c}
    (H : Marked P s K a b c) : Marked P s (fun i => (K i).cycle) b c a where
  strict i hi := cycle_strict (H.strict i hi)
  point_eq i hi := by rw [H.point_eq i hi]; unfold Coord.eval Coord.cycle bary; abel
  orient i hi := by
    have e : area (P i).direction (c-b) (a-b) = area (P i).direction (b-a) (c-a) := by
      simp [area_eq,Submission.Lib.KirbyPictures.triple]; ring
    rw [e]; exact H.orient i hi
  exhaust z hz hq := H.exhaust z (by simpa only [disk,show ({b,c,a} : Set Point)={a,b,c} by ext; simp [or_comm,or_left_comm]] using hz) hq

private theorem single_mark {Q : Set Point} {a b c : Point} (p : Mark Q) (k : Coord)
    (hk : k.strict) (he : p.point=k.eval a b c) (hd : 0 < area p.direction (b-a) (c-a))
    (hq : ∀ z ∈ disk a b c, z ∈ Q → p.point=z) : face Q a b c = p.value := by
  let x := p.point
  have hp := positive_weights hk.1 hk.2.1 hk.2.2.1 hk.2.2.2 he hd
  have P : Positive p.direction 0 (a-x) (b-x) (c-x) := by simpa only [Positive,sub_zero] using hp
  have near : ∀ᶠ r : ℚ in smallPos, r < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr,hr₁,hg⟩ := (small_pos.and (near.and (p.germ _ _ _ P))).exists
  let W := disk a b c
  have cv : Convex ℚ W := convex_convexHull ..
  have hx : x ∈ W := disk_weights.mpr ⟨_,_,_,hk.1.le,hk.2.1.le,hk.2.2.1.le,hk.2.2.2,he⟩
  have inW : a ∈ W ∧ b ∈ W ∧ c ∈ W :=
    ⟨subset_convexHull _ _ (by simp),subset_convexHull _ _ (by simp),subset_convexHull _ _ (by simp)⟩
  have less (z : Point) (hz : z ∈ W) := cv.add_smul_sub_mem hx hz (show r ∈ Icc 0 1 from ⟨hr.le,hr₁.le⟩)
  have ax : x ∈ axis x p.direction := ⟨0,by simp⟩
  have eqn := axis_prism (x := x) (y := x) (a := a-x) (b := b-x) (c := c-x) cv
    (fun z hz hzQ => (hq z hz hzQ) ▸ ax) ax hr P
    (by simpa only [add_sub_cancel] using inW) ⟨less _ inW.1,less _ inW.2.1,less _ inW.2.2⟩
  simpa only [add_sub_cancel] using eqn.trans hg

private def leftCoord (r : ℚ) (k : Coord) : Coord :=
  ⟨k.u,k.v-(1-r)*(k.w/r),k.w/r⟩
private def rightCoord (r : ℚ) (k : Coord) : Coord :=
  ⟨k.u,k.v/(1-r),k.w-r*(k.v/(1-r))⟩
private def fromLeft (r : ℚ) (k : Coord) : Coord := ⟨k.u,k.v+(1-r)*k.w,r*k.w⟩
private def fromRight (r : ℚ) (k : Coord) : Coord := ⟨k.u,(1-r)*k.v,k.w+r*k.v⟩

private theorem left_eval (r : ℚ) (k : Coord) (a b c : Point) :
    (fromLeft r k).eval a b c = k.eval a b (mix b c r) := by
  unfold fromLeft Coord.eval mix bary; module

private theorem right_eval (r : ℚ) (k : Coord) (a b c : Point) :
    (fromRight r k).eval a b c = k.eval a (mix b c r) c := by
  unfold fromRight Coord.eval mix bary; module

private theorem left_strict {k : Coord} (hk : k.strict) {r : ℚ} (hr : r ∈ Ioo 0 1)
    (h : k.angle < r) : (leftCoord r k).strict := by
  obtain ⟨ha,hb,hc,hh⟩ := hk
  have h' := (div_lt_iff₀ (add_pos hb hc)).mp h
  refine ⟨ha,?_,div_pos hc hr.1,?_⟩ <;> dsimp [leftCoord]
  · rw [sub_pos,← mul_div_assoc,div_lt_iff₀ hr.1]; linarith only [h']
  · field_simp [hr.1.ne']; linear_combination r*hh

private theorem right_strict {k : Coord} (hk : k.strict) {r : ℚ} (hr : r ∈ Ioo 0 1)
    (h : r < k.angle) : (rightCoord r k).strict := by
  obtain ⟨ha,hb,hc,hh⟩ := hk
  have h' := (lt_div_iff₀ (add_pos hb hc)).mp h
  have hr' := sub_pos.mpr hr.2
  refine ⟨ha,div_pos hb hr',?_,?_⟩ <;> dsimp [rightCoord]
  · field_simp [hr']; linarith
  · field_simp; linear_combination (1-r)*hh

private theorem Marked.split {ι Q} {P : ι → Mark Q} {s K a b c}
    (H : Marked P s K a b c) {r : ℚ} (hr : r ∈ Ioo 0 1)
    (avoid : ∀ i ∈ s, (K i).angle ≠ r) :
    let m := mix b c r
    let test := fun i => (K i).angle < r
    Marked P (s.filter test) (fun i => leftCoord r (K i)) a b m ∧
    Marked P (s.filter fun i => ¬test i) (fun i => rightCoord r (K i)) a m c ∧
    face Q a b c = face Q a b m + face Q a m c := by
  let m := mix b c r
  let T := disk a b c
  have cv : Convex ℚ T := convex_convexHull ..
  have vert : a ∈ T ∧ b ∈ T ∧ c ∈ T :=
    ⟨subset_convexHull _ _ (by simp),subset_convexHull _ _ (by simp),subset_convexHull _ _ (by simp)⟩
  have hm : m ∈ segment ℚ b c := ⟨1-r,r,(sub_pos.mpr hr.2).le,hr.1.le,by ring,rfl⟩
  have seg := cv.segment_subset vert.2.1 vert.2.2
  have ml : disk a b m ⊆ T := disk_subset cv vert.1 vert.2.1 (seg hm)
  have mr : disk a m c ⊆ T := disk_subset cv vert.1 (seg hm) vert.2.2
  have subm : m-a=(1-r) • (b-a)+r • (c-a) := by unfold m mix; module
  have rne := hr.1.ne'
  have rne' := (sub_pos.mpr hr.2).ne'
  refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,?_⟩
  · intro i hi
    obtain ⟨hi,h⟩ := Finset.mem_filter.mp hi
    exact left_strict (H.strict i hi) hr h
  · intro i hi
    rw [H.point_eq i (Finset.mem_filter.mp hi).1,← left_eval]
    congr 1
    cases K i
    unfold fromLeft leftCoord
    congr <;> field_simp
    ring
  · intro i hi
    change 0 < area (P i).direction (b-a) (m-a)
    rw [subm,map_add,map_smul,map_smul,area_self]
    simpa only [smul_eq_mul,mul_zero,zero_add] using mul_pos hr.1 (H.orient i (Finset.mem_filter.mp hi).1)
  · intro z hz hzQ
    obtain ⟨i,hi,he⟩ := H.exhaust z (ml hz) hzQ
    obtain ⟨u,v,w,hu,hv,hw,hs,hh⟩ := disk_weights.mp hz
    let l : Coord := ⟨u,v,w⟩
    have eqn : K i = fromLeft r l := coords_unique (H.strict i hi).2.2.2
      (by dsimp [l,fromLeft]; linarith only [hs])
      (by rw [← H.point_eq i hi,left_eval]; exact he.trans hh) (H.orient i hi)
    refine ⟨i,Finset.mem_filter.mpr ⟨hi,lt_of_le_of_ne ?_ (avoid i hi)⟩,he⟩
    apply (div_le_iff₀ (add_pos (H.strict i hi).2.1 (H.strict i hi).2.2.1)).mpr
    rw [eqn]
    dsimp [fromLeft,l]
    nlinarith only [mul_nonneg hr.1.le hv]
  · intro i hi
    obtain ⟨hi,h⟩ := Finset.mem_filter.mp hi
    exact right_strict (H.strict i hi) hr (lt_of_le_of_ne (le_of_not_gt h) (Ne.symm (avoid i hi)))
  · intro i hi
    rw [H.point_eq i (Finset.mem_filter.mp hi).1,← right_eval]
    congr 1
    cases K i
    unfold fromRight rightCoord
    congr <;> field_simp
    ring
  · intro i hi
    change 0 < area (P i).direction (m-a) (c-a)
    rw [subm,map_add,map_smul,map_smul]
    simp only [LinearMap.add_apply,LinearMap.smul_apply,area_self,smul_eq_mul,mul_zero,add_zero]
    exact mul_pos (sub_pos.mpr hr.2) (H.orient i (Finset.mem_filter.mp hi).1)
  · intro z hz hzQ
    obtain ⟨i,hi,he⟩ := H.exhaust z (mr hz) hzQ
    obtain ⟨u,v,w,hu,hv,hw,hs,hh⟩ := disk_weights.mp hz
    let l : Coord := ⟨u,v,w⟩
    have eqn : K i = fromRight r l := coords_unique (H.strict i hi).2.2.2
      (by dsimp [l,fromRight]; linarith only [hs])
      (by rw [← H.point_eq i hi,right_eval]; exact he.trans hh) (H.orient i hi)
    refine ⟨i,Finset.mem_filter.mpr ⟨hi,not_lt.mpr ?_⟩,he⟩
    apply (le_div_iff₀ (add_pos (H.strict i hi).2.1 (H.strict i hi).2.2.1)).mpr
    rw [eqn]
    dsimp [fromRight,l]
    nlinarith only [mul_nonneg (sub_pos.mpr hr.2).le hw]
  · have clear : face Q m b c = 0 := by
      apply face_clear (disjoint_left.mpr ?_)
      intro z hz hzQ
      have hzs := disk_subset (convex_segment ..) hm (left_mem_segment ..) (right_mem_segment ..) hz
      obtain ⟨i,hi,he⟩ := H.exhaust z (seg hzs) hzQ
      obtain ⟨v,w,_,_,hs,hz'⟩ := hzs
      have eqn : K i = ⟨0,v,w⟩ := coords_unique (H.strict i hi).2.2.2
        (by simpa only [zero_add] using hs)
        (by rw [← H.point_eq i hi,he,← hz']; simp [Coord.eval,bary]) (H.orient i hi)
      have hp := (H.strict i hi).1
      rw [eqn] at hp
      exact (lt_irrefl (0:ℚ)) hp
    rw [face_star Q a b c m,clear,add_zero,← face_cyclic Q m a b,face_cyclic Q a m c]

/-- Resolve a cone face by cutting recursively between distinct marked points.
Each cut preserves both the oriented boundary and the partition of the marks. -/
theorem resolve_marks {ι : Type*} {Q : Set Point} (P : ι → Mark Q)
    (inj : Function.Injective fun i => (P i).point) (s : Finset ι)
    {K : ι → Coord} {a b c : Point} (H : Marked P s K a b c) :
    face Q a b c = ∑ i ∈ s, (P i).value := by
  classical
  induction s using Finset.strongInductionOn generalizing K a b c with
  | _ s ih =>
    by_cases big : 1 < s.card
    · obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp big
      have splitAt {K : ι → Coord} {a b c : Point} (h : Marked P s K a b c)
          {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hne : (K i).angle ≠ (K j).angle) :
          face Q a b c = ∑ n ∈ s, (P n).value := by
        wlog hlt : (K i).angle < (K j).angle generalizing i j
        · exact this hj hi hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
        obtain ⟨r,hr,avoid⟩ := (Ioo_infinite hlt).exists_notMem_finset (s.image fun k => (K k).angle)
        have hr' : r ∈ Ioo 0 1 := ⟨(angle_bounds (h.strict i hi)).1.trans hr.1,
          hr.2.trans (angle_bounds (h.strict j hj)).2⟩
        obtain ⟨hL,hR,he⟩ := h.split hr' (fun k hk eqn => avoid (eqn ▸ Finset.mem_image_of_mem _ hk))
        rw [he,ih _ ((Finset.filter_ssubset (p := fun k => (K k).angle < r)).mpr ⟨j,hj,not_lt_of_gt hr.2⟩) hL,
          ih _ ((Finset.filter_ssubset (p := fun k => ¬(K k).angle < r)).mpr ⟨i,hi,not_not_intro hr.1⟩) hR]
        exact Finset.sum_filter_add_sum_filter_not ..
      by_cases he : (K i).angle = (K j).angle
      · rw [← face_cyclic Q a b c]
        apply splitAt H.cycle hi hj
        intro he'
        have eqn := coord_eq (H.strict i hi) (H.strict j hj) he he'
        exact ne (inj ((H.point_eq i hi).trans ((congrArg (fun k : Coord => k.eval a b c) eqn).trans
          (H.point_eq j hj).symm)))
      · exact splitAt H hi hj he
    · by_cases hempty : s = ∅
      · subst s
        simp only [Finset.sum_empty]
        exact face_clear (disjoint_left.mpr fun z hz hq => by simpa using H.exhaust z hz hq)
      · have cardpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty)
        obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show s.card=1 by omega)
        have hi : i ∈ ({i} : Finset ι) := Finset.mem_singleton_self _
        simpa only [Finset.sum_singleton] using single_mark (P i) (K i)
          (H.strict i hi) (H.point_eq i hi) (H.orient i hi) (by
            intro z hz hq
            simpa only [Finset.mem_singleton,exists_prop,exists_eq_left] using H.exhaust z hz hq)

end
end Submission.Obl.Piccirillo__zeroLinkOfBalancedCone
