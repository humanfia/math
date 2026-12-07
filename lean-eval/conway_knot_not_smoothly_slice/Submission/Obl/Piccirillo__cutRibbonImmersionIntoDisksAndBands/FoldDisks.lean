import Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands.RegularSlabs

namespace Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands

open Function Filter Set Topology Metric
open Submission.Lib.RibbonSurface
open scoped ContDiff

noncomputable section

theorem ThickAt.inter_nhds {S V : Set ℝ} {y : ℝ} (h : ThickAt S y) (v : V ∈ 𝓝 y) :
    ThickAt (S ∩ V) y := by
  obtain ⟨l,u,lu,⟨ly,yu⟩,inc⟩ := h
  obtain ⟨a,ha,av⟩ := nhds_basis_closedBall.mem_iff.mp v
  rw [Real.closedBall_eq_Icc] at av
  by_cases hy : y < u
  · refine ⟨y,min u (y+a),lt_min hy (by linarith),⟨le_rfl,le_min yu (by linarith)⟩,?_⟩
    rintro z ⟨h1,h2⟩
    exact ⟨inc ⟨ly.trans h1,h2.trans (min_le_left ..)⟩,av ⟨by linarith,h2.trans (min_le_right ..)⟩⟩
  · refine ⟨max l (y-a),y,max_lt (by linarith) (by linarith),⟨max_le ly (by linarith),le_rfl⟩,?_⟩
    rintro z ⟨h1,h2⟩
    exact ⟨inc ⟨(le_max_left ..).trans h1,h2.trans yu⟩,av ⟨(le_max_right ..).trans h1,by linarith⟩⟩

theorem DiskFamily.union {S T : Set Plane} (s : DiskFamily S) (t : DiskFamily T)
    (dis : Disjoint S T) : DiskFamily (S ∪ T) := by
  let F (b : Bool) := cond b T S
  have cover : (⋃ b, F b) = S ∪ T := by
    ext p
    constructor
    · intro hp
      obtain ⟨b,hb⟩ := mem_iUnion.mp hp
      cases b with
      | false => exact Or.inl hb
      | true => exact Or.inr hb
    · rintro (hs | ht)
      · exact mem_iUnion_of_mem false hs
      · exact mem_iUnion_of_mem true ht
  rw [← cover]
  apply DiskFamily.of_union
  · intro b; cases b <;> assumption
  · intro a b ne
    cases a <;> cases b <;> first | exact dis | exact dis.symm | exact (ne rfl).elim

private theorem cap_disk {f : ℝ → ℝ} {a b l s h : ℝ} (cf : Continuous f)
    (cv : ConvexOn ℝ (Icc l h) f) (ls : l < s) (sh : s < h) (ac : a < f s) (cb : f s < b) :
    DiskFamily {p : Plane | p.1 ∈ Icc a b ∧ p.2 ∈ Icc l h ∧ f p.2 ≤ p.1} := by
  let E := {p : Plane | p.1 ∈ Icc a b ∧ p.2 ∈ Icc l h ∧ f p.2 ≤ p.1}
  apply diskFamily_convex
  · apply (isCompact_Icc.prod (isCompact_Icc (a := l) (b := h))).of_isClosed_subset
    · exact (isClosed_Icc.preimage continuous_fst).inter ((isClosed_Icc.preimage continuous_snd).inter
        (isClosed_le (cf.comp continuous_snd) continuous_fst))
    · exact fun _ v => ⟨v.1,v.2.1⟩
  · rintro x ⟨hx,hx',hfx⟩ y ⟨hy,hy',hfy⟩ u v hu hv he
    refine ⟨convex_Icc _ _ hx hy hu hv he,cv.1 hx' hy' hu hv he,(cv.2 hx' hy' hu hv he).trans ?_⟩
    exact add_le_add (smul_le_smul_of_nonneg_left hfx hu) (smul_le_smul_of_nonneg_left hfy hv)
  · obtain ⟨m,cm,mb⟩ := exists_between cb
    let O := {p : Plane | p.1 ∈ Ioo a b ∧ p.2 ∈ Ioo l h ∧ f p.2 < p.1}
    have op : IsOpen O := (isOpen_Ioo.preimage continuous_fst).inter ((isOpen_Ioo.preimage continuous_snd).inter
      (isOpen_lt (cf.comp continuous_snd) continuous_fst))
    refine ⟨(m,s),interior_maximal (t := O) (fun p hp => ?_) op ⟨⟨ac.trans cm,mb⟩,⟨ls,sh⟩,cm⟩⟩
    exact ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2.1,hp.2.2.le⟩

private theorem notch_disk {S : Set ℝ} (J : Intervals S) {a : ℝ} (g : ℝ → ℝ)
    (cg : Continuous g) (pos : ∀ y, a < g y) :
    DiskFamily {p : Plane | p.2 ∈ S ∧ p.1 ∈ Icc a (g p.2)} := by
  let F (p : Plane) : Plane := (segAt a (g p.2) p.1,p.2)
  have cf : Continuous F := by unfold F segAt; fun_prop
  have fi : Injective F := by
    rintro ⟨x,y⟩ ⟨u,v⟩ eq
    obtain ⟨eq,rfl⟩ := Prod.mk.inj eq
    exact Prod.ext ((segAt_mono (pos y)).injective eq) rfl
  have cov : F '' (Icc (0:ℝ) 1 ×ˢ S) = {p : Plane | p.2 ∈ S ∧ p.1 ∈ Icc a (g p.2)} := by
    ext p
    constructor
    · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
      exact ⟨hy,(segAt_mem (pos y)).mpr hx⟩
    · rintro ⟨hy,hx⟩
      obtain ⟨t,ht,he⟩ := (segAt_image (pos p.2)).superset hx
      exact ⟨(t,p.2),⟨ht,hy⟩,Prod.ext he rfl⟩
  rw [← cov]
  exact (J.diskProduct zero_lt_one).image cf.continuousOn fi.injOn

/-- A strictly convex graph at its minimum bounds a convex cap on one
side. On the other side it shortens horizontal segments of a product. -/
theorem bowl_disk {K : Set Plane} {S : Set ℝ} {a b c l s h : ℝ}
    (cs : IsCompact S) (fs : (frontier S).Finite)
    (th : ∀ y ∈ S, y ≠ s → ThickAt S y) (ls : l < s) (sh : s < h) (ac : a < c) (cb : c < b)
    (f : ℝ → ℝ) (cf : Continuous f) (fc : f s = c) (bowl : Bowl f s (Icc l h))
    (bl : b < f l) (bh : b < f h) (up : Bool)
    (atc : ∀ y ∈ Icc l h, y ∈ S ↔ side up (f y) c)
    (inside : ∀ x ∈ Icc a b, ∀ y ∈ Icc l h, (x,y) ∈ K ↔ side up (f y) x)
    (outside : ∀ x ∈ Icc a b, ∀ y, y ∉ Ioo l h → ((x,y) ∈ K ↔ y ∈ S)) :
    DiskFamily (slabSet K a b) := by
  have ab := ac.trans cb
  have lh := ls.trans sh
  have ge (y : ℝ) (hy : y ∈ Icc l h) : c ≤ f y := by
    rcases eq_or_ne y s with rfl | ne
    · exact fc.ge
    · exact fc ▸ (bowl.2 _ hy ne).le
  cases up with
  | true =>
    let A := S \ Ioo l h
    have emptyends {y : ℝ} (hy : y ∈ A) : y ∉ Icc l h := by
      intro hj
      have le := (atc y hj).mp hy.1
      change f y ≤ c at le
      exact hy.2 (show y ∈ Ioo l h from (show y = s from by
        by_contra ne
        have z := bowl.2 y hj ne
        linarith [fc]) ▸ ⟨ls,sh⟩)
    have fa : (frontier A).Finite := by
      have fn : (frontier (Ioo l h)ᶜ).Finite := by rw [frontier_compl,frontier_Ioo lh]; simp
      apply (fs.union fn).subset
      exact (frontier_inter_subset S (Ioo l h)ᶜ).trans (union_subset_union inter_subset_left inter_subset_right)
    obtain ⟨J⟩ := intervals_of_compact (cs.diff isOpen_Ioo : IsCompact A) fa (fun y hy => by
      have h := (th y hy.1 (fun e => emptyends hy (e ▸ ⟨ls.le,sh.le⟩))).inter_nhds
        (isClosed_Icc.isOpen_compl.mem_nhds (emptyends hy))
      obtain ⟨l',h',lt,mem,sub⟩ := h
      exact ⟨l',h',lt,mem,fun v hv => ⟨(sub hv).1,fun u => (sub hv).2 (Ioo_subset_Icc_self u)⟩⟩)
    let cap := {p : Plane | p.1 ∈ Icc a b ∧ p.2 ∈ Icc l h ∧ f p.2 ≤ p.1}
    have capD : DiskFamily cap := cap_disk cf bowl.1 ls sh (fc ▸ ac) (fc ▸ cb)
    have dis : Disjoint (Icc a b ×ˢ A) cap := disjoint_left.mpr fun _ hp hc => emptyends hp.2 hc.2.1
    have cov : slabSet K a b = (Icc a b ×ˢ A) ∪ cap := by
      ext p
      constructor
      · rintro ⟨hk,hx⟩
        by_cases hy : p.2 ∈ Ioo l h
        · exact Or.inr ⟨hx,Ioo_subset_Icc_self hy,(inside _ hx _ (Ioo_subset_Icc_self hy)).mp hk⟩
        · exact Or.inl ⟨hx,(outside _ hx _ hy).mp hk,hy⟩
      · rintro (⟨hx,hy,hn⟩ | ⟨hx,hy,le⟩)
        · exact ⟨(outside _ hx _ hn).mpr hy,hx⟩
        · exact ⟨(inside _ hx _ hy).mpr le,hx⟩
    rw [cov]
    exact (J.diskProduct ab).union capD dis
  | false =>
    have inS (y : ℝ) (hy : y ∈ Icc l h) : y ∈ S := (atc y hy).mpr (ge y hy)
    obtain ⟨J⟩ := intervals_of_compact cs fs (fun y hy => by
      rcases eq_or_ne y s with rfl | n
      · exact ⟨l,h,lh,⟨ls.le,sh.le⟩,fun v hv => inS v hv⟩
      · exact th y hy n)
    let clamp (y : ℝ) := max l (min h y)
    have clamp_in (y : ℝ) : clamp y ∈ Icc l h := ⟨le_max_left ..,max_le lh.le (min_le_left ..)⟩
    let top (y : ℝ) := min b (f (clamp y))
    have cont : Continuous top := by unfold top clamp; fun_prop
    have pos (y) : a < top y := lt_min ab (ac.trans_le (ge _ (clamp_in y)))
    have tg {y : ℝ} (hy : y ∈ Icc l h) : top y = min b (f y) := by
      simp [top,clamp,min_eq_right hy.2,max_eq_right hy.1]
    have rest {y : ℝ} (hy : y ∉ Ioo l h) : top y = b := by
      rcases le_or_gt y l with yl | ly
      · simp [top,clamp,min_eq_right (yl.trans lh.le),max_eq_left yl,min_eq_left bl.le]
      · have hy' : h ≤ y := le_of_not_gt fun n => hy ⟨ly,n⟩
        simp [top,clamp,min_eq_left hy',max_eq_right lh.le,min_eq_left bh.le]
    have cov : slabSet K a b = {p : Plane | p.2 ∈ S ∧ p.1 ∈ Icc a (top p.2)} := by
      ext p
      change (p ∈ K ∧ p.1 ∈ Icc a b) ↔ _
      by_cases hy : p.2 ∈ Ioo l h
      · have hj := Ioo_subset_Icc_self hy
        have it := inS _ hj
        change _ ↔ p.2 ∈ S ∧ a ≤ p.1 ∧ p.1 ≤ top p.2
        rw [tg hj,and_iff_right it,le_min_iff]
        constructor
        · rintro ⟨hk,hx⟩; exact ⟨hx.1,hx.2,(inside _ hx _ hj).mp hk⟩
        · rintro ⟨ha,hb,hf⟩; exact ⟨(inside _ ⟨ha,hb⟩ _ hj).mpr hf,ha,hb⟩
      · change _ ↔ _ ∧ p.1 ∈ Icc a (top p.2)
        rw [rest hy]
        exact and_congr_left fun hx => outside _ hx _ hy
    rw [cov]
    exact notch_disk J top cont pos

private def reflectX (p : Plane) : Plane := (-p.1,p.2)

private theorem neg_side (b : Bool) (y x : ℝ) : side (!b) (-y) (-x) ↔ side b y x := by
  cases b <;> simp [side]

private theorem reflect_disks {K : Set Plane} {a b : ℝ}
    (d : DiskFamily (slabSet (reflectX ⁻¹' K) (-b) (-a))) : DiskFamily (slabSet K a b) := by
  have inv (v : Plane) : reflectX (reflectX v) = v := by simp [reflectX]
  have cont : Continuous reflectX := continuous_fst.neg.prodMk continuous_snd
  have im : reflectX '' (slabSet (reflectX ⁻¹' K) (-b) (-a)) = slabSet K a b := by
    ext p
    constructor
    · rintro ⟨u,⟨hx,⟨l,h⟩⟩,rfl⟩
      exact ⟨hx,⟨by change a ≤ -u.1; linarith,by change -u.1 ≤ b; linarith⟩⟩
    · rintro ⟨hk,⟨l,h⟩⟩
      refine ⟨reflectX p,⟨?_,⟨neg_le_neg h,neg_le_neg l⟩⟩,inv p⟩
      change reflectX (reflectX p) ∈ K
      rwa [inv]
  rw [← im]
  exact d.image cont.continuousOn (LeftInverse.injective inv).injOn

theorem fold_model_slabs {K : Set Plane} {S : Set ℝ} {c l s h : ℝ}
    (cs : IsCompact S) (fs : (frontier S).Finite) (th : ∀ y ∈ S, y ≠ s → ThickAt S y)
    (ls : l < s) (sh : s < h) (f : ℝ → ℝ) (cf : Continuous f) (fc : f s = c)
    (shape : Bowl f s (Icc l h) ∨ Bowl (-f) s (Icc l h)) (up : Bool)
    (atc : ∀ y ∈ Icc l h, y ∈ S ↔ side up (f y) c)
    {V : Set ℝ} (hv : V ∈ 𝓝 c)
    (inside : ∀ x ∈ V, ∀ y ∈ Icc l h, (x,y) ∈ K ↔ side up (f y) x)
    (outside : ∀ x ∈ V, ∀ y, y ∉ Ioo l h → ((x,y) ∈ K ↔ y ∈ S)) :
    ∃ U ∈ 𝓝 c, ∀ a b, a < c → c < b → Icc a b ⊆ U → DiskFamily (slabSet K a b) := by
  have lm := left_mem_Icc.mpr (ls.trans sh).le
  have hm := right_mem_Icc.mpr (ls.trans sh).le
  rcases shape with bowl | bowl
  · have lo : c < f l := fc ▸ bowl.2 l lm ls.ne
    have hi : c < f h := fc ▸ bowl.2 h hm sh.ne'
    refine ⟨V ∩ Iio (min (f l) (f h)),inter_mem hv (Iio_mem_nhds (lt_min lo hi)),fun a b ac cb sub => ?_⟩
    have xb := (sub (right_mem_Icc.mpr (ac.trans cb).le)).2
    exact bowl_disk cs fs th ls sh ac cb f cf fc bowl (xb.trans_le (min_le_left ..))
      (xb.trans_le (min_le_right ..)) up atc (fun x hx => inside x (sub hx).1) (fun x hx => outside x (sub hx).1)
  · have lo : f l < c := by simpa [fc] using bowl.2 l lm ls.ne
    have hi : f h < c := by simpa [fc] using bowl.2 h hm sh.ne'
    refine ⟨V ∩ Ioi (max (f l) (f h)),inter_mem hv (Ioi_mem_nhds (max_lt lo hi)),fun a b ac cb sub => ?_⟩
    have xa := (sub (left_mem_Icc.mpr (ac.trans cb).le)).2
    have inside' {x : ℝ} (hx : x ∈ Icc (-b) (-a)) : -x ∈ V :=
      (sub ⟨by linarith [hx.2],by linarith [hx.1]⟩).1
    apply reflect_disks
    apply bowl_disk cs fs th ls sh (neg_lt_neg cb) (neg_lt_neg ac) (-f) cf.neg (congrArg Neg.neg fc)
      bowl (neg_lt_neg ((le_max_left ..).trans_lt xa)) (neg_lt_neg ((le_max_right ..).trans_lt xa)) (!up)
    · intro y hy; exact (atc _ hy).trans (neg_side up _ _).symm
    · intro x hx y hy
      exact (inside _ (inside' hx) _ hy).trans (by simpa only [Pi.neg_apply,neg_neg] using (neg_side up (f y) (-x)).symm)
    · intro x hx y hy; exact outside _ (inside' hx) _ hy

theorem singular_slabs {K R : Set Plane} (P : SweepRegion K R) {c : ℝ}
    (turn : c ∈ Prod.fst '' P.turns) :
    ∃ U ∈ 𝓝 c, ∀ a b, a < c → c < b → Icc a b ⊆ U → DiskFamily (slabSet K a b) := by
  obtain ⟨⟨u,s⟩,hs,e⟩ := turn
  change u = c at e; subst u
  have other (y : ℝ) (ne : y ≠ s) : (c,y) ∉ P.turns :=
    fun hy => ne (congrArg Prod.snd (P.injective hy hs rfl))
  obtain ⟨D,norm,fix⟩ := normalize_fiber P c
  obtain ⟨G,d1,d2⟩ := P.fold _ hs
  have sg : Tendsto (Prod.swap : Plane → Plane) (𝓝 (c,s)) (𝓝 (s,c)) := continuous_swap.continuousAt
  have germ : ∀ᶠ p in 𝓝 (c,s), D.plane p ∈ K ↔ side G.up (G.graph p.2) p.1 := by
    filter_upwards [fix _ hs,sg.eventually G.germ] with p hp h
    rw [hp]; exact h.1
  obtain ⟨U,hU,V,hV,chart⟩ := mem_nhds_prod_iff.mp germ
  obtain ⟨m,hm,bowl⟩ := bowl_of_fold G.smooth d1 d2
  obtain ⟨δ,δpos,sub⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hV (closedBall_mem_nhds s hm))
  let l := s-δ
  let h := s+δ
  have ls : l < s := by dsimp [l]; linarith
  have sh : s < h := by dsimp [h]; linarith
  have win : Icc l h ⊆ V ∩ closedBall s m := by rwa [Real.closedBall_eq_Icc] at sub
  have shape : Bowl G.graph s (Icc l h) ∨ Bowl (-G.graph) s (Icc l h) := by
    have small : Icc l h ⊆ closedBall s m := win.trans inter_subset_right
    exact bowl.imp (fun b => b.mono small (convex_Icc ..)) (fun b => b.mono small (convex_Icc ..))
  have out := D.uniform P isOpen_Ioo.isClosed_compl
    (A := (Ioo l h)ᶜ) (fun y hy => norm y (other y (fun eq => hy (eq ▸ ⟨ls,sh⟩))))
  let H := D.plane ⁻¹' K
  have ins (x : ℝ) (hx : x ∈ U) (y : ℝ) (hy : y ∈ Icc l h) :
      (x,y) ∈ H ↔ side G.up (G.graph y) x := chart (mk_mem_prod hx (win hy).1)
  have atc (y : ℝ) (hy : y ∈ Icc l h) : y ∈ fiber K c ↔ side G.up (G.graph y) c := by
    have eq : D.plane (c,y) = (c,y) := Prod.ext rfl (D.center y)
    have z := ins c (mem_of_mem_nhds hU) y hy
    change D.plane (c,y) ∈ K ↔ _ at z
    rwa [eq] at z
  obtain ⟨T,hT,disks⟩ := fold_model_slabs (K := H) (compact_fiber P.compact c)
    ((P.finite_fiber c).subset (P.fiber_frontier c)) (fun y hy ne => P.thick_regular hy (other _ ne))
    ls sh G.graph G.smooth.continuous G.value shape G.up atc (inter_mem hU out)
    (fun x hx => ins x hx.1) (fun x hx y hy => (hx.2 y hy).1)
  refine ⟨_,inter_mem hT D.diffeo,fun a b ac cb inc => ?_⟩
  have iso (x) (hx : x ∈ Icc a b) : Bijective (fun v : ℝ => D.y (x,v)) := by
    obtain ⟨e,he⟩ := (inc hx).2
    rw [← funext he]; exact e.bijective
  have ds := disks a b ac cb (fun _ hx => (inc hx).1)
  rw [← D.image_slice K (fun x hx => (iso x hx).2)]
  exact ds.image D.smooth_plane.continuous.continuousOn ((D.injOn (fun x hx => (iso x hx).1)).mono (fun p hp => hp.2))

end
end Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands
