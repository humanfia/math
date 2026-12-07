import Submission.Obl.Piccirillo__zeroLinkOfBalancedCone.Geometry

/-! Comparison of small transverse triangles in a convex neighborhood of a straight edge. -/

namespace Submission.Obl.Piccirillo__zeroLinkOfBalancedCone
open Set Filter Submission.Lib.KirbyBands
open scoped Topology
noncomputable section

structure AxisChart (Q : Set Point) (x d : Point) where
  U : Set Point
  convex : Convex ℚ U
  isOpen : IsOpen U
  center : x ∈ U
  onAxis : ∀ z ∈ U, z ∈ Q → z ∈ axis x d

private def turn (d x a b : Point) := area d (a-x) (b-x)

private theorem turn_swap (d x a b : Point) : turn d x b a = -turn d x a b :=
  area_swap ..

/-- A triangle in the chart vanishes when the two other vertices lie strictly
on the same side of the plane spanned by the axis and its first vertex. -/
private theorem tangent {Q x d} (C : AxisChart Q x d) {a b c}
    (ha : a ∈ C.U) (hb : b ∈ C.U) (hc : c ∈ C.U)
    (h : 0 < turn d x a b * turn d x a c) : face Q a b c = 0 := by
  apply face_clear (Set.disjoint_left.mpr ?_)
  intro z hz hzQ
  have hax := C.onAxis z (disk_subset C.convex ha hb hc hz) hzQ
  obtain ⟨u,v,w,hu,hv,hw,hs,hz'⟩ := disk_weights.mp hz
  have H := side_axis hax (a-x)
  rw [sideForm_apply, hz', show bary a b c u v w - x =
    u • (a-x) + v • (b-x) + w • (c-x) by unfold bary; rw [show u=1-v-w by linarith]; module] at H
  simp only [map_add,map_smul,area_self,smul_eq_mul,mul_zero,zero_add] at H
  change v * turn d x a b + w * turn d x a c = 0 at H
  have hvw : v = 0 ∧ w = 0 := by
    rcases mul_pos_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · constructor <;> by_contra! hn
      · nlinarith only [H,mul_nonneg hw h₂.le,mul_pos (lt_of_le_of_ne hv (Ne.symm hn)) h₁]
      · nlinarith only [H,mul_nonneg hv h₁.le,mul_pos (lt_of_le_of_ne hw (Ne.symm hn)) h₂]
    · constructor <;> by_contra! hn
      · nlinarith only [H,mul_nonpos_of_nonneg_of_nonpos hw h₂.le,mul_neg_of_pos_of_neg (lt_of_le_of_ne hv (Ne.symm hn)) h₁]
      · nlinarith only [H,mul_nonpos_of_nonneg_of_nonpos hv h₁.le,mul_neg_of_pos_of_neg (lt_of_le_of_ne hw (Ne.symm hn)) h₂]
  obtain ⟨rfl,rfl⟩ := hvw
  simp_all only [add_zero,bary,zero_smul,one_smul]
  have H' := side_axis hax (b-x)
  rw [sideForm_apply,area_swap d (a-x) (b-x)] at H'
  change 0 < area d (a-x) (b-x) * _ at h
  rw [neg_eq_zero.mp H',zero_mul] at h
  exact lt_irrefl _ h

private theorem upper_halves {Q x d} (C : AxisChart Q x d) {p m a b : Point}
    (hp : p ∈ C.U) (hm : m ∈ C.U) (ha : a ∈ C.U) (hb : b ∈ C.U)
    (hpm : m-x = -(p-x))
    (hab : 0 < turn d x p a * turn d x p b) : face Q m p a = face Q m p b := by
  have h₁ := tangent C hp ha hb hab
  have h₂ : face Q m a b = 0 := by
    apply tangent C hm ha hb
    simpa only [turn,hpm,map_neg,LinearMap.neg_apply,neg_mul_neg] using hab
  have h := face_star Q m p a b
  rw [← face_cyclic Q b m p,← face_cyclic Q b p a,← face_cyclic Q b a m,
    face_swap Q a b m,face_cyclic Q m a b,h₁,h₂] at h
  simpa using h

/-- In a positively oriented triangle the oriented boundary crosses a chosen
generic ray exactly once. Star at p and retain that summand. -/
private theorem pick_half {Q x d} (C : AxisChart Q x d) {p m a b c : Point}
    (hp : p ∈ C.U) (hm : m ∈ C.U) (ha : a ∈ C.U) (hb : b ∈ C.U) (hc : c ∈ C.U)
    (hpm : m-x = -(p-x)) (h : Positive d x a b c)
    (na : turn d x p a ≠ 0) (nb : turn d x p b ≠ 0) (nc : turn d x p c ≠ 0) :
    ∃ i ∈ C.U, ∃ j ∈ C.U, 0 < turn d x p i ∧ turn d x p j < 0 ∧
      face Q a b c = face Q m p i - face Q m p j := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  change 0 < turn d x a b at h₁
  change 0 < turn d x b c at h₂
  change 0 < turn d x c a at h₃
  have step {a b c : Point} (ha : a ∈ C.U) (hb : b ∈ C.U) (hc : c ∈ C.U)
      (ab : 0 < turn d x a b) (bc : 0 < turn d x b c) (ca : 0 < turn d x c a)
      (u : 0 < turn d x p a) (v : turn d x p b < 0) :
      face Q a b c = face Q m p a - face Q m p b := by
    have Hbc : face Q p b c = 0 := by
      rw [← face_cyclic Q p b c]
      apply tangent C hb hc hp
      rw [turn_swap d x p b]
      exact mul_pos bc (neg_pos.mpr v)
    have Hca : face Q p c a = 0 := by
      rw [face_cyclic Q a p c]
      apply tangent C ha hp hc
      rw [turn_swap d x p a,turn_swap d x c a]
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos u) (neg_neg_of_pos ca)
    have Hab : face Q m a b = 0 := by
      rw [← face_cyclic Q m a b]
      apply tangent C ha hb hm
      have H : turn d x a m = turn d x p a := by simp only [turn,hpm,map_neg,area_swap d (p-x) (a-x),neg_neg]
      rw [H]
      exact mul_pos ab u
    rw [face_star Q a b c p,Hbc,Hca,add_zero,add_zero,face_star Q p a b m,Hab,
      face_swap Q m p b,add_zero,sub_eq_add_neg]
  have pl : turn d x b c * turn d x p a + turn d x c a * turn d x p b +
      turn d x a b * turn d x p c = 0 := by
    unfold turn
    simp only [area_eq,Submission.Lib.KirbyPictures.triple]
    ring
  rcases lt_or_gt_of_ne na with a'|a' <;> rcases lt_or_gt_of_ne nb with b'|b' <;>
    rcases lt_or_gt_of_ne nc with c'|c'
  all_goals first
    | exact ⟨a,ha,b,hb,a',b',step ha hb hc h₁ h₂ h₃ a' b'⟩
    | exact ⟨b,hb,c,hc,b',c',(face_cyclic Q a b c).symm.trans (step hb hc ha h₂ h₃ h₁ b' c')⟩
    | exact ⟨c,hc,a,ha,c',a',(face_cyclic Q c a b).trans (step hc ha hb h₃ h₁ h₂ c' a')⟩
    | exfalso; linarith only [pl, mul_pos h₂ a',mul_pos h₃ b',mul_pos h₁ c']
    | exfalso; linarith only [pl, mul_neg_of_pos_of_neg h₂ a',mul_neg_of_pos_of_neg h₃ b',mul_neg_of_pos_of_neg h₁ c']

theorem AxisChart.compare {Q x d} (C : AxisChart Q x d) {a b c u v w : Point}
    (ha : a ∈ C.U) (hb : b ∈ C.U) (hc : c ∈ C.U) (hu : u ∈ C.U) (hv : v ∈ C.U) (hw : w ∈ C.U)
    (h : Positive d x a b c) (k : Positive d x u v w) : face Q a b c = face Q u v w := by
  let f (i : Fin 6) := area d (![a,b,c,u,v,w] i - x)
  obtain ⟨R,hR⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists f (by
    intro i
    have hh := h; have kk := k
    fin_cases i
    · exact ⟨b-x,hh.1.ne'⟩
    · exact ⟨c-x,hh.2.1.ne'⟩
    · exact ⟨a-x,hh.2.2.ne'⟩
    · exact ⟨v-x,kk.1.ne'⟩
    · exact ⟨w-x,kk.2.1.ne'⟩
    · exact ⟨u-x,kk.2.2.ne'⟩)
  have near (V : Point) : ∀ᶠ s : ℚ in 𝓝[>] 0, x + s • V ∈ C.U :=
    (shifted_mem C.isOpen C.center V).filter_mono nhdsWithin_le_nhds
  have pos : ∀ᶠ s : ℚ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨s,hs,hp,hm⟩ := (pos.and ((near R).and (near (-R)))).exists
  let p := x+s • R
  let m := x+s • (-R)
  have H : m-x = -(p-x) := by dsimp [m,p]; module
  have hg (i : Fin 6) : turn d x p (![a,b,c,u,v,w] i) ≠ 0 := by
    simp only [turn,p,add_sub_cancel_left,map_smul,LinearMap.smul_apply,smul_eq_mul,
      area_swap d _ R]
    exact mul_ne_zero (ne_of_gt hs) (neg_ne_zero.mpr (hR i))
  obtain ⟨i,hi,j,hj,pi',pj',hij⟩ := pick_half C hp hm ha hb hc H h (hg 0) (hg 1) (hg 2)
  obtain ⟨k',hk,l,hl,pk,pl,hkl⟩ := pick_half C hp hm hu hv hw H k (hg 3) (hg 4) (hg 5)
  rw [hij,hkl,upper_halves C hp hm hi hk H (mul_pos pi' pk),
    upper_halves C hp hm hj hl H (mul_pos_of_neg_of_neg pj' pl)]

abbrev smallPos := 𝓝[>] (0:ℚ)

theorem small_pos : ∀ᶠ r : ℚ in smallPos, 0 < r := self_mem_nhdsWithin

def localFace (Q : Set Point) (x a b c : Point) (r : ℚ) :=
  face Q (x+r • a) (x+r • b) (x+r • c)

def LocalClass (Q : Set Point) (x d : Point) (g : Classes Q) : Prop :=
  ∀ a b c : Point, Positive d 0 a b c →
    ∀ᶠ r : ℚ in smallPos, localFace Q x a b c r = g

theorem positive_frame {d a b : Point} (h : 0 < area d a b) :
    Positive d 0 a b (-a-b) := by
  simp only [Positive,sub_zero,map_sub,map_neg,LinearMap.sub_apply,LinearMap.neg_apply,
    area_swap d a b,area_self,neg_neg,sub_zero,neg_zero,zero_sub, h, and_self]

theorem positive_scale {d a b c : Point} (h : Positive d 0 a b c) (x : Point) {r : ℚ} (hr : 0 < r) :
    Positive d x (x+r • a) (x+r • b) (x+r • c) := by
  simpa only [Positive,add_sub_cancel_left,map_smul,LinearMap.smul_apply,smul_eq_mul,
    mul_pos_iff_of_pos_left hr,sub_zero] using (show Positive d 0 a b c from h)

theorem near_triple {U : Set Point} (hU : IsOpen U) {x : Point} (hx : x ∈ U) (a b c : Point) :
    ∀ᶠ r : ℚ in smallPos, x+r • a ∈ U ∧ x+r • b ∈ U ∧ x+r • c ∈ U :=
  ((shifted_mem hU hx a).and ((shifted_mem hU hx b).and (shifted_mem hU hx c))).filter_mono nhdsWithin_le_nhds

theorem AxisChart.exists_localClass {Q x d} (C : AxisChart Q x d) {u v : Point} (hd : 0 < area d u v) :
    ∃ g, LocalClass Q x d g := by
  obtain ⟨s,hs,h₁,h₂,h₃⟩ := (small_pos.and (near_triple C.isOpen C.center u v (-u-v))).exists
  refine ⟨localFace Q x u v (-u-v) s,fun a b c h => ?_⟩
  filter_upwards [small_pos,near_triple C.isOpen C.center a b c] with r hr H
  exact C.compare H.1 H.2.1 H.2.2 h₁ h₂ h₃ (positive_scale h x hr)
    (positive_scale (positive_frame hd) x hs)

theorem area_neg_dir (d a b : Point) : area (-d) a b = -area d a b := by
  simp only [area_eq,Submission.Lib.KirbyPictures.triple,Pi.neg_apply]; ring

theorem LocalClass.reverse {Q x d g} (h : LocalClass Q x d g) : LocalClass Q x (-d) (-g) := by
  intro a b c hp
  have h' : Positive d 0 a c b := by
    obtain ⟨h₁,h₂,h₃⟩ := hp
    simp only [area_neg_dir,sub_zero,neg_pos] at h₁ h₂ h₃
    simp only [Positive,sub_zero,area_swap d c a,area_swap d b c,area_swap d a b,neg_pos]
    exact ⟨h₃,h₂,h₁⟩
  filter_upwards [h a c b h'] with r hr
  simpa only [localFace,face_swap Q (x+r • a) (x+r • b) (x+r • c),neg_eq_iff_eq_neg] using hr

/-- The sides of a prism about an oriented line miss the line when its ends
differ by positive dilation and translation along the line. -/
theorem axis_prism {Q W : Set Point} {x d y a b c : Point} {r : ℚ}
    (hcW : Convex ℚ W) (hQ : ∀ z ∈ W, z ∈ Q → z ∈ axis x d)
    (hy : y ∈ axis x d) (hr : 0 < r) (hp : Positive d 0 a b c)
    (h₀ : x+a ∈ W ∧ x+b ∈ W ∧ x+c ∈ W)
    (h₁ : y+r • a ∈ W ∧ y+r • b ∈ W ∧ y+r • c ∈ W) :
    face Q (x+a) (x+b) (x+c) = localFace Q y a b c r := by
  obtain ⟨s,rfl⟩ := hy
  let y := x + s • d
  have side {a b : Point} (hab : 0 < area d a b)
      (ha : x+a ∈ W) (hb : x+b ∈ W) (ha' : y+r • a ∈ W) (hb' : y+r • b ∈ W) :
      Disjoint (convexHull ℚ ({x+a,x+b,y+r • a,y+r • b} : Set Point)) Q := by
    let L := sideForm x d (a-b)
    have K (v : Point) (hv : 0 < area d (a-b) v) :
        0 < L (x+v) ∧ 0 < L (y+r • v) := by
      simp only [L,sideForm_apply,y,add_sub_cancel_left,show x+s • d+r • v-x=s • d+r • v by abel,
        map_add,map_smul,area_dir,smul_eq_mul,mul_zero,zero_add]
      exact ⟨hv,mul_pos hr hv⟩
    have k₁ := K a (by simp only [map_sub,LinearMap.sub_apply,area_self,area_swap d a b,zero_sub,neg_neg]; exact hab)
    have k₂ := K b (by simpa only [map_sub,LinearMap.sub_apply,area_self,sub_zero] using hab)
    apply disjoint_left.mpr
    intro z hz hzQ
    have hh : z ∈ W := convexHull_min (insert_subset ha (insert_subset hb (insert_subset ha' (singleton_subset_iff.mpr hb')))) hcW hz
    have hpos : z ∈ L ⁻¹' Ioi 0 := convexHull_min (by simpa only [insert_subset_iff,singleton_subset_iff,mem_preimage,mem_Ioi] using And.intro k₁.1 (And.intro k₂.1 (And.intro k₁.2 k₂.2)))
      (Convex.affine_preimage L (convex_Ioi 0)) hz
    exact (ne_of_gt hpos) (side_axis (hQ z hh hzQ) _)
  simp only [Positive,sub_zero] at hp
  apply face_prism
  intro i j k l HH
  rcases HH with HH|HH|HH <;> cases HH
  · exact side hp.1 h₀.1 h₀.2.1 h₁.1 h₁.2.1
  · exact side hp.2.1 h₀.2.1 h₀.2.2 h₁.2.1 h₁.2.2
  · exact side hp.2.2 h₀.2.2 h₀.1 h₁.2.2 h₁.1

end
end Submission.Obl.Piccirillo__zeroLinkOfBalancedCone
