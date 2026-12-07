import Submission.Obl.Piccirillo__traceOfKirbyReductions.SheetPatch
import Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants.Rectangles

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Function LeanEval.KnotTheory
open Submission.Lib.KirbyPants
open Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants
  (Window box fourSides tri edge PlanarIndependent edge_vertical edge_horizontal)

noncomputable section

private abbrev O : RealPlane := (0,0)
private abbrev I₁ : RealPlane := (1,0)
private abbrev I₂ : RealPlane := (0,1)
private abbrev I₁₂ : RealPlane := (1,1)
private abbrev tile := box 0 1 0 1

private theorem exchange_tile {f : RealPlane → R3} {U : Set RealPlane} (h : SheetExchanges f U)
    {k : ℝ} (hk : k < 0) (tileU : tile ⊆ U) (oldU : fourSides k 0 0 1 ⊆ U)
    {Q : Set R3} (cl : IsClosed Q) (free : Disjoint (f '' tile) Q) :
    ArcExchanges Q (f '' fourSides k 0 0 1) (f '' fourSides k 1 0 1) := by
  let W : Set RealPlane := ({k} ×ˢ Icc 0 1) ∪ ((Icc k 0 ×ˢ {0}) ∪ (Icc k 0 ×ˢ {1}))
  have rectangle : Convex ℝ tile := (convex_Icc ..).prod (convex_Icc ..)
  have below : tri O I₂ I₁ ⊆ tile := by
    apply convexHull_min _ rectangle
    norm_num [box,insert_subset_iff,singleton_subset_iff,mem_prod]
  have above : tri I₁ I₂ I₁₂ ⊆ tile := by
    apply convexHull_min _ rectangle
    norm_num [box,insert_subset_iff,singleton_subset_iff,mem_prod]
  have side : edge O I₁ ⊆ tile :=
    ((convex_convexHull ℝ ({O,I₂,I₁} : Set RealPlane)).segment_subset
      (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))).trans below
  have low : PlanarIndependent O I₂ I₁ := by
    intro u v w
    refine ⟨AffineMap.const ℝ RealPlane u + (v-u) • AffineMap.snd + (w-u) • AffineMap.fst,?_⟩
    change u+(v-u)*0+(w-u)*0=u ∧ u+(v-u)*1+(w-u)*0=v ∧ u+(v-u)*0+(w-u)*1=w
    exact ⟨by ring,by ring,by ring⟩
  have high : PlanarIndependent I₁ I₂ I₁₂ := by
    intro u v w
    refine ⟨AffineMap.const ℝ RealPlane (u+v-w) + (w-u) • AffineMap.snd + (w-v) • AffineMap.fst,?_⟩
    change u+v-w+(w-u)*0+(w-v)*1=u ∧ u+v-w+(w-u)*1+(w-v)*0=v ∧ u+v-w+(w-u)*1+(w-v)*1=w
    exact ⟨by ring,by ring,by ring⟩
  let sum : RealPlane →ᵃ[ℝ] ℝ := AffineMap.fst + AffineMap.snd
  have diag : tri I₁ I₂ I₁₂ ⊆ sum ⁻¹' Ici 1 := by
    apply convexHull_min _ (Convex.affine_preimage sum (convex_Ici _))
    norm_num [sum,insert_subset_iff,singleton_subset_iff,mem_preimage]
  have old : edge O I₂ ∪ W = fourSides k 0 0 1 := by
    rw [edge_vertical]; ext ⟨x,y⟩
    simp only [fourSides,W,mem_union,uIcc_of_le hk.le,uIcc_of_le zero_le_one,mem_prod,mem_singleton_iff]
    tauto
  have fin : ((edge I₁ I₁₂ ∪ edge I₁₂ I₂) ∪ edge O I₁) ∪ W = fourSides k 1 0 1 := by
    rw [edge_vertical,edge_horizontal,edge_horizontal]
    ext ⟨x,y⟩
    simp only [W,fourSides,uIcc_of_le (hk.trans zero_lt_one).le,uIcc_of_le zero_le_one,
      uIcc_of_ge zero_le_one,mem_union,mem_prod,mem_Icc,mem_singleton_iff]
    grind
  have wu : W ⊆ U := (subset_union_right.trans old.le).trans oldU
  have compactW : IsCompact W := (isCompact_singleton.prod isCompact_Icc).union
    ((isCompact_Icc.prod isCompact_singleton).union (isCompact_Icc.prod isCompact_singleton))
  have cw : IsClosed (f '' W) := (compactW.image_of_continuousOn (h.continuous.mono wu)).isClosed
  have cs : IsClosed (f '' edge O I₁) := by
    have cmp : IsCompact (edge O I₁) := by rw [edge_horizontal]; exact isCompact_Icc.prod isCompact_singleton
    exact (cmp.image_of_continuousOn (h.continuous.mono (side.trans tileU))).isClosed
  have meets {p} (pt : p ∈ tile) (pw : f p ∈ f '' W) : p = O ∨ p = I₂ := by
    obtain ⟨a,ha,eq⟩ := pw
    obtain rfl := h.injective (wu ha) (tileU pt) eq
    rcases a with ⟨x,y⟩
    simp only [W,box,uIcc_of_le zero_le_one,mem_prod,mem_union,mem_singleton_iff,mem_Icc] at ha pt
    simp only [Prod.mk.injEq]
    grind
  have first := h.triangle _ _ _ (below.trans tileU) low (Q ∪ f '' W) (cl.union cw) (by
    intro p hp hq
    exact hq.elim (fun hq => (disjoint_left.mp free (mem_image_of_mem _ (below hp)) hq).elim)
      (meets (below hp)))
  have second := h.triangle _ _ _ (above.trans tileU) high ((Q ∪ f '' W) ∪ f '' edge O I₁)
    ((cl.union cw).union cs) (by
      intro p hp pq
      have d : 1 ≤ p.1+p.2 := diag hp
      rcases pq with (hq | w) | s
      · exact (disjoint_left.mp free (mem_image_of_mem _ (above hp)) hq).elim
      · rcases meets (above hp) w with rfl | e
        · norm_num at d
        · exact Or.inr e
      · obtain ⟨z,hz,eq⟩ := s
        obtain rfl := h.injective (tileU (side hz)) (tileU (above hp)) eq
        rw [edge_horizontal] at hz
        rcases z with ⟨x,y⟩
        have hxy : x ∈ Icc (0:ℝ) 1 ∧ y=0 := hz
        left
        exact Prod.ext (le_antisymm hxy.1.2 (by dsimp at d; linarith [hxy.2])) hxy.2)
  rw [← old,← fin]
  simp only [image_union]
  apply first.frame.trans
  convert second.frame.frame using 1
  ext
  simp only [mem_union]
  tauto

private def axisEquiv (b d : ℝ) (ne : b ≠ d) : ℝ ≃ᵃ[ℝ] ℝ :=
  AffineEquiv.ofBijective (φ := AffineMap.lineMap b d) ⟨AffineMap.lineMap_injective ℝ ne, by
    intro y
    refine ⟨(y-b)/(d-b),?_⟩
    rw [AffineMap.lineMap_apply_module',smul_eq_mul,div_mul_cancel₀ _ (sub_ne_zero.mpr ne.symm)]
    ring⟩

private theorem on_interval (e : ℝ ≃ᵃ[ℝ] ℝ) (x y : ℝ) : e '' uIcc x y = uIcc (e x) (e y) := by
  rw [← segment_eq_uIcc,← segment_eq_uIcc]; exact image_segment ℝ e.toAffineMap _ _

private theorem on_box (X Y : ℝ ≃ᵃ[ℝ] ℝ) (a b c d : ℝ) :
    X.prodCongr Y '' box a b c d = box (X a) (X b) (Y c) (Y d) := by
  change Prod.map X Y '' _ ×ˢ _ = _
  simp only [prodMap_image_prod,box,on_interval]

private theorem on_rim (X Y : ℝ ≃ᵃ[ℝ] ℝ) (a b c d : ℝ) :
    X.prodCongr Y '' fourSides a b c d = fourSides (X a) (X b) (Y c) (Y d) := by
  change Prod.map X Y '' _ = _
  simp only [fourSides,image_union,prodMap_image_prod,image_singleton,on_interval]

private theorem shift_x {f : RealPlane → R3} {U : Set RealPlane} (h : SheetExchanges f U)
    {a b e c d : ℝ} (order : (a < b ∧ b < e) ∨ (e < b ∧ b < a)) (cd : c ≠ d)
    (tileU : box b e c d ⊆ U) (rimU : fourSides a b c d ⊆ U)
    {K : Set R3} (cl : IsClosed K) (free : Disjoint (f '' box b e c d) K) :
    ArcExchanges K (f '' fourSides a b c d) (f '' fourSides a e c d) := by
  have be : b ≠ e := order.elim (fun h => h.2.ne) (fun h => h.1.ne')
  let X := axisEquiv b e be
  let Y := axisEquiv c d cd
  let M := X.prodCongr Y
  let k := (a-b)/(e-b)
  have pos : k < 0 := order.elim (fun h => div_neg_of_neg_of_pos (sub_neg.mpr h.1) (sub_pos.mpr h.2))
    (fun h => div_neg_of_pos_of_neg (sub_pos.mpr h.2) (sub_neg.mpr h.1))
  have Xk : X k = a := by
    change k*(e-b)+b=a
    rw [show k*(e-b) = a-b from div_mul_cancel₀ _ (sub_ne_zero.mpr be.symm),sub_add_cancel]
  have X0 : X 0 = b := AffineMap.lineMap_apply_zero ..
  have X1 : X 1 = e := AffineMap.lineMap_apply_one ..
  have Y0 : Y 0 = c := AffineMap.lineMap_apply_zero ..
  have Y1 : Y 1 = d := AffineMap.lineMap_apply_one ..
  have imT : M '' tile = box b e c d := (on_box X Y 0 1 0 1).trans (by rw [X0,X1,Y0,Y1])
  have imS : M '' fourSides k 0 0 1 = fourSides a b c d :=
    (on_rim X Y k 0 0 1).trans (by rw [Xk,X0,Y0,Y1])
  have imE : M '' fourSides k 1 0 1 = fourSides a e c d :=
    (on_rim X Y k 1 0 1).trans (by rw [Xk,X1,Y0,Y1])
  have step := exchange_tile (h.pull M) pos (mapsTo_iff_image_subset (f := M) |>.mpr (imT ▸ tileU))
    (mapsTo_iff_image_subset (f := M) |>.mpr (imS ▸ rimU)) cl (by rwa [image_comp,imT])
  simpa only [image_comp,imS,imE] using step

private abbrev swapAxes := AffineEquiv.prodComm ℝ ℝ ℝ

private theorem swap_rim (a b c d : ℝ) :
    swapAxes '' fourSides a b c d = fourSides c d a b := by
  change Prod.swap '' _ = _
  simp only [fourSides,image_union,image_swap_prod]
  rw [union_comm]

private theorem shift_y {f : RealPlane → R3} {U : Set RealPlane} (h : SheetExchanges f U)
    {a b c d e : ℝ} (order : (c < d ∧ d < e) ∨ (e < d ∧ d < c)) (ab : a ≠ b)
    (tileU : box a b d e ⊆ U) (rimU : fourSides a b c d ⊆ U)
    {K : Set R3} (cl : IsClosed K) (free : Disjoint (f '' box a b d e) K) :
    ArcExchanges K (f '' fourSides a b c d) (f '' fourSides a b c e) := by
  have eq : swapAxes '' box d e a b = box a b d e := image_swap_prod _ _
  have T : MapsTo swapAxes (box d e a b) U := mapsTo_iff_image_subset.mpr (eq ▸ tileU)
  have S : MapsTo swapAxes (fourSides c d a b) U := mapsTo_iff_image_subset.mpr (by rwa [swap_rim])
  have m := shift_x (h.pull swapAxes) order ab T S cl (by rwa [image_comp,eq])
  simpa only [image_comp,swap_rim] using m

/-- Sweep all four sides of a nested rectangular band relative to a fixed
closed set disjoint from its image. The record retains smooth control of the
roundings of any labelled PL link through both directions of this sweep. -/
theorem nested_window_exchanges {f : RealPlane → R3} {U : Set RealPlane}
    (h : SheetExchanges f U) (u v : Window)
    (nested : v.l < u.l ∧ u.r < v.r ∧ v.b < u.b ∧ u.t < v.t)
    (sub : u.band v ⊆ U) {Q : Set R3} (cl : IsClosed Q) (free : Disjoint (f '' u.band v) Q) :
    ArcExchanges Q (f '' u.rim) (f '' v.rim) := by
  have X {a b e c d : ℝ} (order : (a < b ∧ b < e) ∨ (e < b ∧ b < a)) (cd : c ≠ d)
      (t : box b e c d ⊆ u.band v) (r : fourSides a b c d ⊆ u.band v) :=
    shift_x h order cd (t.trans sub) (r.trans sub) cl (free.mono_left (image_mono t))
  have Y {a b c d e : ℝ} (order : (c < d ∧ d < e) ∨ (e < d ∧ d < c)) (ab : a ≠ b)
      (t : box a b d e ⊆ u.band v) (r : fourSides a b c d ⊆ u.band v) :=
    shift_y h order ab (t.trans sub) (r.trans sub) cl (free.mono_left (image_mono t))
  have flipX (a b c d : ℝ) : fourSides a b c d = fourSides b a c d := by
    simp only [fourSides,uIcc_comm b a,union_comm ({a} ×ˢ uIcc c d)]
  have flipY (a b c d : ℝ) : fourSides a b c d = fourSides a b d c := by
    simp only [fourSides,uIcc_comm d c,union_comm (uIcc a b ×ˢ {c})]
  obtain ⟨ll,rr,bb,tt⟩ := nested
  have ur := u.lr
  have ub := u.bt
  have vr := v.lr
  have vb := v.bt
  rw [← u.rim_coords,← v.rim_coords]
  apply (X (Or.inl ⟨ur,rr⟩) ub.ne ?_ ?_).trans
  rw [flipX u.l v.r]
  apply (X (Or.inr ⟨ll,ur.trans rr⟩) ub.ne ?_ ?_).trans
  rw [flipX v.r v.l]
  apply (Y (Or.inl ⟨ub,tt⟩) vr.ne ?_ ?_).trans
  rw [flipY v.l v.r u.b v.t,flipY v.l v.r v.b v.t]
  apply Y (Or.inr ⟨bb,ub.trans tt⟩) vr.ne
  all_goals
    rintro ⟨x,y⟩ mem
    simp only [Window.band,Window.closed,Window.inside,fourSides,box,uIcc,mem_sdiff,mem_union,
      mem_prod,mem_Icc,mem_Ioo,mem_singleton_iff] at mem ⊢
    grind

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
