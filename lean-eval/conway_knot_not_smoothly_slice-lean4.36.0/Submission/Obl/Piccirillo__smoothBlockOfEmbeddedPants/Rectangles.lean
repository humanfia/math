import Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants.Patch

namespace Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants

open Set Function LeanEval.KnotTheory Submission.Lib.KirbyPants

noncomputable section

def box (a b c d : ℝ) : Set RealPlane := uIcc a b ×ˢ uIcc c d

def fourSides (a b c d : ℝ) : Set RealPlane :=
  ({a} ×ˢ uIcc c d ∪ {b} ×ˢ uIcc c d) ∪
    (uIcc a b ×ˢ {c} ∪ uIcc a b ×ˢ {d})

theorem rim_eq (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    fourSides a b c d = (Icc a b ×ˢ Icc c d) \ (Ioo a b ×ˢ Ioo c d) := by
  ext ⟨x,y⟩
  simp only [fourSides,uIcc_of_le hab,uIcc_of_le hcd,
    mem_union,mem_prod,mem_singleton_iff,mem_Icc,mem_Ioo,mem_sdiff]
  grind

theorem edge_horizontal (a b c : ℝ) :
    edge (a,c) (b,c) = uIcc a b ×ˢ {c} := by
  let L := (AffineMap.id ℝ ℝ).prod (AffineMap.const ℝ ℝ c)
  rw [show edge (a,c) (b,c) = _ from (image_segment ℝ L a b).symm,segment_eq_uIcc]
  ext ⟨x,y⟩
  change (∃ z ∈ uIcc a b, (z,c) = (x,y)) ↔ x ∈ uIcc a b ∧ y = c
  simp [eq_comm]

theorem edge_vertical (a c d : ℝ) :
    edge (a,c) (a,d) = {a} ×ˢ uIcc c d := by
  let L := (AffineMap.const ℝ ℝ a).prod (AffineMap.id ℝ ℝ)
  rw [show edge (a,c) (a,d) = _ from (image_segment ℝ L c d).symm,segment_eq_uIcc]
  ext ⟨x,y⟩
  change (∃ z ∈ uIcc c d, (a,z) = (x,y)) ↔ x = a ∧ y ∈ uIcc c d
  simp [eq_comm,and_comm]

private abbrev A : RealPlane := (0,0)
private abbrev B : RealPlane := (0,1)
private abbrev C : RealPlane := (1,1)
private abbrev D : RealPlane := (1,0)
private abbrev tile := box 0 1 0 1

private theorem independent_ABD : PlanarIndependent A B D := by
  intro u v w
  refine ⟨AffineMap.const ℝ RealPlane u + (w-u) • AffineMap.fst + (v-u) • AffineMap.snd,?_⟩
  change u + (w-u)*0 + (v-u)*0 = u ∧ u + (w-u)*0 + (v-u)*1 = v ∧ u + (w-u)*1 + (v-u)*0 = w
  exact ⟨by ring,by ring,by ring⟩

private theorem independent_DBC : PlanarIndependent D B C := by
  intro u v w
  refine ⟨AffineMap.const ℝ RealPlane (u+v-w) + (w-v) • AffineMap.fst + (w-u) • AffineMap.snd,?_⟩
  change u+v-w+(w-v)*1+(w-u)*0=u ∧ u+v-w+(w-v)*0+(w-u)*1=v ∧ u+v-w+(w-v)*1+(w-u)*1=w
  exact ⟨by ring,by ring,by ring⟩

private theorem tile_convex : Convex ℝ tile :=
  (convex_Icc ..).prod (convex_Icc ..)

private theorem lower_hull : tri A B D ⊆ tile := by
  apply convexHull_min _ tile_convex
  norm_num [A,B,D,box,insert_subset_iff,singleton_subset_iff,mem_prod]

private theorem upper_hull : tri D B C ⊆ tile := by
  apply convexHull_min _ tile_convex
  norm_num [B,C,D,box,insert_subset_iff,singleton_subset_iff,mem_prod]

private theorem upper_sum (p : RealPlane) (h : p ∈ tri D B C) : 1 ≤ p.1+p.2 := by
  let L : RealPlane →ᵃ[ℝ] ℝ := AffineMap.fst + AffineMap.snd
  apply (convexHull_min (s := ({D,B,C} : Set RealPlane)) (t := L ⁻¹' Ici 1) ?_
    (.affine_preimage L (convex_Ici _))) h
  simp only [insert_subset_iff,singleton_subset_iff]
  change (1:ℝ) ≤ 1+0 ∧ (1:ℝ) ≤ 0+1 ∧ (1:ℝ) ≤ 1+1
  norm_num

/-- Expanding the right side of a rectangle by one unit square uses the two
parameter triangles on either side of the descending diagonal. -/
private theorem expand_unit {f : RealPlane → R3} {U : Set RealPlane} (h : SheetPatch f U)
    (k : ℝ) (hk : k < 0) (hs : tile ⊆ U) (hr : fourSides k 0 0 1 ⊆ U)
    (Q : Set R3) (hQ : IsClosed Q) (hq : Disjoint (f '' tile) Q) :
    Moves f Q (fourSides k 0 0 1) (fourSides k 1 0 1) := by
  let W : Set RealPlane := {k} ×ˢ Icc 0 1 ∪ (Icc k 0 ×ˢ {0} ∪ Icc k 0 ×ˢ {1})
  have cw : IsCompact W := (isCompact_singleton.prod isCompact_Icc).union
    ((isCompact_Icc.prod isCompact_singleton).union (isCompact_Icc.prod isCompact_singleton))
  have wr : W ⊆ fourSides k 0 0 1 := by
    dsimp [W,fourSides]
    rw [uIcc_of_le hk.le,uIcc_of_le zero_le_one]
    exact fun _ ht => ht.elim (fun hw => Or.inl (Or.inl hw)) Or.inr
  have wu := wr.trans hr
  have ew : IsClosed (f '' W) := (cw.image_of_continuousOn (h.cont.mono wu)).isClosed
  have meet {p : RealPlane} (hp : p ∈ tile) (hw : f p ∈ f '' W) : p = A ∨ p = B := by
    obtain ⟨z,hz,hz'⟩ := hw
    have ze := h.inj (wu hz) (hs hp) hz'
    subst z
    rcases p with ⟨x,y⟩
    simp only [W,mem_union,mem_prod,mem_singleton_iff,mem_Icc] at hz
    simp only [box,uIcc_of_le zero_le_one,mem_prod,mem_Icc] at hp
    simp only [A,B,Prod.mk.injEq]
    grind
  have keep {p : RealPlane} (hp : p ∈ tile) (he : f p ∈ Q ∪ f '' W) : p = A ∨ p = B :=
    he.elim (fun hmem => (disjoint_left.mp hq (mem_image_of_mem f hp) hmem).elim) (meet hp)
  have move₁ := h.sweep A B D (lower_hull.trans hs) independent_ABD _ (hQ.union ew)
    (fun p hp => keep (lower_hull hp))
  have ad : edge A D ⊆ tile := tile_convex.segment_subset (by norm_num [A,box]) (by norm_num [D,box])
  have ca : IsCompact (edge A D) := (edge_horizontal 0 1 0) ▸ isCompact_uIcc.prod isCompact_singleton
  have cea : IsClosed (f '' edge A D) :=
    (ca.image_of_continuousOn (h.cont.mono (ad.trans hs))).isClosed
  have move₂ := h.sweep D B C (upper_hull.trans hs) independent_DBC _ ((hQ.union ew).union cea) (by
    intro p hp he
    have hp' := upper_hull hp
    have bound := upper_sum p hp
    rcases he with he | ⟨z,hz,he⟩
    · rcases keep hp' he with rfl | rfl
      · norm_num [A] at bound
      · exact Or.inr rfl
    · have ze := h.inj (hs (ad hz)) (hs hp') he
      subst z
      rcases p with ⟨x,y⟩
      rw [show edge A D = _ from edge_horizontal 0 1 0] at hz
      simp only [uIcc_of_le zero_le_one,mem_prod,mem_Icc,mem_singleton_iff] at hz
      left
      exact Prod.ext (by change x = 1; grind) hz.2)
  have move₃ : Moves f (Q ∪ f '' W) (edge A D ∪ edge D B) (edge A D ∪ (edge D C ∪ edge C B)) := by
    convert move₂.frame using 1 <;> rw [union_comm]
  have motion := (move₁.trans move₃).frame
  have old : edge A B ∪ W = fourSides k 0 0 1 := by
    rw [show edge A B = _ from edge_vertical 0 0 1]
    simp only [W,fourSides,uIcc_of_le hk.le,uIcc_of_le zero_le_one]
    ext p
    simp only [mem_union]
    tauto
  have newRim : (edge A D ∪ (edge D C ∪ edge C B)) ∪ W = fourSides k 1 0 1 := by
    rw [show edge A D = _ from edge_horizontal 0 1 0,
      show edge D C = _ from edge_vertical 1 0 1,
      show edge C B = _ from edge_horizontal 1 0 1]
    ext ⟨x,y⟩
    simp only [W,fourSides,uIcc_of_le (hk.le.trans zero_le_one),uIcc_of_le zero_le_one,
      uIcc_of_ge zero_le_one,mem_union,mem_prod,mem_Icc,mem_singleton_iff]
    grind
  rwa [old,newRim] at motion

private def axis (a b : ℝ) (h : a ≠ b) : ℝ ≃ᵃ[ℝ] ℝ :=
  AffineEquiv.ofBijective (φ := AffineMap.lineMap a b) (by
    have hn : b-a ≠ 0 := sub_ne_zero.mpr h.symm
    constructor
    · intro x y e
      simp only [AffineMap.lineMap_apply_module',smul_eq_mul] at e
      exact mul_right_cancel₀ hn (add_right_cancel e)
    · intro y
      refine ⟨(y-a)/(b-a),?_⟩
      simp only [AffineMap.lineMap_apply_module',smul_eq_mul]
      field_simp
      ring)

private theorem axis_apply (a b t : ℝ) (h : a ≠ b) :
    axis a b h t = t*(b-a)+a := AffineMap.lineMap_apply_module' ..

private theorem axis_interval (e : ℝ ≃ᵃ[ℝ] ℝ) (a b : ℝ) :
    e '' uIcc a b = uIcc (e a) (e b) := by
  rw [← segment_eq_uIcc,← segment_eq_uIcc]
  exact image_segment ℝ e.toAffineMap a b

private theorem map_box (X Y : ℝ ≃ᵃ[ℝ] ℝ) (a b c d : ℝ) :
    X.prodCongr Y '' box a b c d = box (X a) (X b) (Y c) (Y d) := by
  change Prod.map X Y '' _ ×ˢ _ = _
  rw [prodMap_image_prod,axis_interval,axis_interval]
  rfl

private theorem map_rim (X Y : ℝ ≃ᵃ[ℝ] ℝ) (a b c d : ℝ) :
    X.prodCongr Y '' fourSides a b c d = fourSides (X a) (X b) (Y c) (Y d) := by
  change Prod.map X Y '' fourSides a b c d = _
  simp only [fourSides,image_union,prodMap_image_prod,image_singleton,axis_interval]

private theorem expand_x {f : RealPlane → R3} {U : Set RealPlane} (h : SheetPatch f U)
    {a b b' c d : ℝ} (hord : (a < b ∧ b < b') ∨ (b' < b ∧ b < a)) (hcd : c ≠ d)
    (hs : box b b' c d ⊆ U) (hr : fourSides a b c d ⊆ U)
    (Q : Set R3) (hQ : IsClosed Q) (hq : Disjoint (f '' box b b' c d) Q) :
    Moves f Q (fourSides a b c d) (fourSides a b' c d) := by
  have n : b ≠ b' := hord.elim (fun z => z.2.ne) (fun z => z.1.ne')
  let X := axis b b' n
  let Y := axis c d hcd
  let m := X.prodCongr Y
  let k := (a-b)/(b'-b)
  have hk : k < 0 := hord.elim (fun z => div_neg_of_neg_of_pos (sub_neg.mpr z.1) (sub_pos.mpr z.2))
    (fun z => div_neg_of_pos_of_neg (sub_pos.mpr z.2) (sub_neg.mpr z.1))
  have xa : X k = a := by
    rw [show X k = _ from axis_apply ..]
    dsimp [k]
    field_simp [sub_ne_zero.mpr n.symm]
    ring
  have x0 : X 0 = b := by simp [X,axis_apply]
  have x1 : X 1 = b' := by simp [X,axis_apply]
  have y0 : Y 0 = c := by simp [Y,axis_apply]
  have y1 : Y 1 = d := by simp [Y,axis_apply]
  have tb : m '' tile = box b b' c d := by simp only [m,map_box,x0,x1,y0,y1]
  have rb : m '' fourSides k 0 0 1 = fourSides a b c d := by simp only [m,map_rim,xa,x0,y0,y1]
  have rb' : m '' fourSides k 1 0 1 = fourSides a b' c d := by simp only [m,map_rim,xa,x1,y0,y1]
  have q := expand_unit (h.pull m (V := m ⁻¹' U) (fun _ hmem => hmem)) k hk
    (show MapsTo m tile U from mapsTo_iff_image_subset.mpr (by rwa [tb]))
    (show MapsTo m (fourSides k 0 0 1) U from mapsTo_iff_image_subset.mpr (by rwa [rb])) Q hQ (by
      rwa [image_comp,tb])
  simpa only [rb,rb'] using q.of_comp_image

private abbrev flipPlane := AffineEquiv.prodComm ℝ ℝ ℝ

private theorem flip_box (a b c d : ℝ) : flipPlane '' box a b c d = box c d a b := by
  change Prod.swap '' _ ×ˢ _ = _
  exact Set.image_swap_prod _ _

private theorem flip_rim (a b c d : ℝ) : flipPlane '' fourSides a b c d = fourSides c d a b := by
  change Prod.swap '' _ = _
  simp only [fourSides,image_union,Set.image_swap_prod]
  rw [union_comm]

private theorem expand_y {f : RealPlane → R3} {U : Set RealPlane} (h : SheetPatch f U)
    {a b c d d' : ℝ} (hord : (c < d ∧ d < d') ∨ (d' < d ∧ d < c)) (hab : a ≠ b)
    (hs : box a b d d' ⊆ U) (hr : fourSides a b c d ⊆ U)
    (Q : Set R3) (hQ : IsClosed Q) (hq : Disjoint (f '' box a b d d') Q) :
    Moves f Q (fourSides a b c d) (fourSides a b c d') := by
  have q := expand_x (h.pull flipPlane (V := flipPlane ⁻¹' U) (fun _ hmem => hmem)) hord hab
    (show MapsTo flipPlane (box d d' a b) U from mapsTo_iff_image_subset.mpr (by rwa [flip_box]))
    (show MapsTo flipPlane (fourSides c d a b) U from mapsTo_iff_image_subset.mpr (by rwa [flip_rim])) Q hQ (by rwa [image_comp,flip_box])
  simpa only [flip_rim] using q.of_comp_image

/-- An ordered closed rectangle with nonempty interior. -/
structure Window where
  l : ℝ
  r : ℝ
  b : ℝ
  t : ℝ
  lr : l < r
  bt : b < t

def Window.closed (w : Window) : Set RealPlane := Icc w.l w.r ×ˢ Icc w.b w.t
def Window.inside (w : Window) : Set RealPlane := Ioo w.l w.r ×ˢ Ioo w.b w.t
def Window.rim (w : Window) : Set RealPlane := w.closed \ w.inside
def Window.band (u v : Window) : Set RealPlane := v.closed \ u.inside

theorem Window.band_compact (u v : Window) : IsCompact (u.band v) :=
  (isCompact_Icc.prod isCompact_Icc).diff (isOpen_Ioo.prod isOpen_Ioo)

theorem Window.rim_coords (w : Window) :
    fourSides w.l w.r w.b w.t = w.rim := rim_eq _ _ _ _ w.lr.le w.bt.le

theorem Window.expand {f : RealPlane → R3} {U : Set RealPlane} (h : SheetPatch f U)
    (small large : Window) (nested : large.l < small.l ∧ small.r < large.r ∧
      large.b < small.b ∧ small.t < large.t) (sub : small.band large ⊆ U)
    (Q : Set R3) (hQ : IsClosed Q) (clear : Disjoint (f '' small.band large) Q) :
    Moves f Q small.rim large.rim := by
  let V := small.band large
  have patch : SheetPatch f V := h.mono sub
  obtain ⟨hl,hr,hb,ht⟩ := nested
  have slr := small.lr
  have sbt := small.bt
  have llr := large.lr
  have lbt := large.bt
  have free {S : Set RealPlane} (inc : S ⊆ V) := clear.mono_left (image_mono inc)
  have step₁ := expand_x patch (a := small.l) (b := small.r) (b' := large.r)
    (Or.inl ⟨slr,hr⟩) sbt.ne
  have step₂ := expand_x patch (a := large.r) (b := small.l) (b' := large.l)
    (Or.inr ⟨hl,slr.trans hr⟩) sbt.ne
  have step₃ := expand_y patch (c := small.b) (d := small.t) (d' := large.t)
    (Or.inl ⟨sbt,ht⟩) llr.ne
  have step₄ := expand_y patch (c := large.t) (d := small.b) (d' := large.b)
    (Or.inr ⟨hb,sbt.trans ht⟩) llr.ne
  have rx (a b c d : ℝ) : fourSides a b c d = fourSides b a c d := by
    simp only [fourSides,uIcc_comm b a,union_comm ({a} ×ˢ uIcc c d)]
  have ry (a b c d : ℝ) : fourSides a b c d = fourSides a b d c := by
    simp only [fourSides,uIcc_comm d c,union_comm (uIcc a b ×ˢ {c})]
  rw [← Window.rim_coords,← Window.rim_coords]
  apply (step₁ ?_ ?_ Q hQ (free ?_)).trans
  rw [rx small.l large.r]
  apply (step₂ ?_ ?_ Q hQ (free ?_)).trans
  rw [rx large.r large.l]
  apply (step₃ ?_ ?_ Q hQ (free ?_)).trans
  rw [ry large.l large.r small.b large.t,ry large.l large.r large.b large.t]
  apply step₄ ?_ ?_ Q hQ (free ?_)
  all_goals
    rintro ⟨x,y⟩ he
    simp only [V,band,closed,inside,fourSides,box,Set.uIcc,mem_sdiff,mem_prod,
      mem_union,mem_singleton_iff,mem_Ioo,mem_Icc,inf_le_iff,le_sup_iff] at *
    grind

end
end Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants
