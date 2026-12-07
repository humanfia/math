-- Adapted from this LOT tree, o011/x0328 at 6b9377e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Caps/CapSlide.lean.
-- Adapted from o108/x0322, CapSlide.lean at ec54978.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.Caps.Diameter
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.Caps.DiskSlide
import Submission.Obl.Piccirillo__matchSplitRims.CapFamilies

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands.Caps

open Set Function Filter Topology Metric LeanEval.KnotTheory
open Submission.Lib.RibbonSurface Submission.Lib.BandedUnlink
open Submission.Obl.Piccirillo__matchSplitRims (Cap)
open scoped unitInterval ContDiff

noncomputable section

private def Touch (a b : C(I,Plane)) := ∀ {t u}, a t = b u → t = u ∧ (t = 0 ∨ t = 1)

private theorem touch_of_endpoints {a b : C(I,Plane)} (ia : Injective a)
    (z : a 0 = b 0) (o : a 1 = b 1)
    (dis : ∀ t, t ≠ 0 → t ≠ 1 → ∀ u, a u ≠ b t) : Touch a b := by
  intro s t eq
  by_cases h : t = 0
  · subst t; obtain rfl := ia (eq.trans z.symm); exact ⟨rfl,Or.inl rfl⟩
  by_cases h' : t = 1
  · subst t; obtain rfl := ia (eq.trans o.symm); exact ⟨rfl,Or.inr rfl⟩
  exact (dis t h h' s eq).elim

private def theta (a b c : C(I,Plane)) (ia : Injective a) (ib : Injective b) (ic : Injective c)
    (ab : Touch a b) (bc : Touch b c) (ac : Touch a c)
    (bz : b 0 = a 0) (bo : b 1 = a 1) (cz : c 0 = a 0) (co : c 1 = a 1) : ArcSlide.Theta where
  edge := ![a,b,c]
  time_eq := by
    intro i j t u h
    fin_cases i <;> fin_cases j <;>
      first | exact ia h | exact ib h | exact ic h | exact (ab h).1 | exact (ac h).1 |
        exact (bc h).1 | exact (ab h.symm).1.symm | exact (ac h.symm).1.symm | exact (bc h.symm).1.symm
  end_eq := by
    intro i j t ne h
    fin_cases i <;> fin_cases j <;>
      first | exact (ne rfl).elim | exact (ab h).2 | exact (ac h).2 | exact (bc h).2 |
        exact (ab h.symm).2 | exact (ac h.symm).2 | exact (bc h.symm).2
  start := by intro i; fin_cases i <;> first | rfl | exact bz | exact cz
  finish := by intro i; fin_cases i <;> first | rfl | exact bo | exact co

private theorem Touch.symm {a b : C(I,Plane)} (h : Touch a b) : Touch b a := by
  intro t u eq
  obtain ⟨rfl,he⟩ := h eq.symm
  exact ⟨rfl,he⟩

private theorem image_arcs {f g : Plane → R3} (F : R3 ≃ₜ R3)
    (a b c : C(I,Plane)) (mv : ∀ t, F (f (a t)) = g (b t)) (fix : ∀ t, F (f (c t)) = g (c t)) :
    F '' (f '' (range a ∪ range c)) = g '' (range b ∪ range c) := by
  simp only [image_union,← range_comp]
  exact congrArg₂ (· ∪ ·) (congrArg range (funext mv)) (congrArg range (funext fix))

private theorem first_slide {d} (B : Presentation d) (i : Fin B.disks) (P : FootPatch (diskSet B i))
    (S : BoundaryArcs (diskSet B i)) (v : C(I,ℝ)) (iv : Injective v)
    (localArc : ∀ t, S.short t = P.coord (0,v t)) (D : Diameter v)
    (space : D.chart '' disk2 ⊆ ball 0 P.radius)
    {V : Set R3} (oV : IsOpen V) (room : B.spatial '' diskSet B i ⊆ V) :
    ∃ F : R3 ≃ₜ R3, GraphSlide.Supported F V ∧
      F '' (B.spatial '' frontier (diskSet B i)) =
        (B.spatial ∘ P.coord) '' (range D.leftSide ∪ range (fun t : I => ((0,v t) : Plane))) := by
  have circSub : D.chart '' circle1 ⊆ D.chart '' disk2 := image_mono fun _ h => le_of_eq h
  have useL (t : I) : D.leftSide t ∈ ball 0 P.radius :=
    space (circSub (D.circle ▸ Or.inl (mem_range_self t)))
  let l : C(I,Plane) := ⟨P.coord ∘ D.leftSide,P.smooth.continuous.comp D.leftSide.continuous⟩
  have il : Injective l := fun t u h => iv ((D.ordinates t).1.symm.trans
    ((congrArg Prod.snd (P.coord.injOn (P.available (useL t)) (P.available (useL u)) h)).trans (D.ordinates u).1))
  have shz : l 0 = S.short 0 := by change P.coord (D.leftSide 0) = _; rw [D.atZero.1,localArc]
  have sho : l 1 = S.short 1 := by change P.coord (D.leftSide 1) = _; rw [D.atOne.1,localArc]
  have ls (t : I) : S.long t ∈ frontier (diskSet B i) := S.cover ▸ Or.inl (mem_range_self t)
  have ss (t : I) : S.short t ∈ frontier (diskSet B i) := S.cover ▸ Or.inr (mem_range_self t)
  have inside (t : I) (h0 : t ≠ 0) (h1 : t ≠ 1) : l t ∈ interior (diskSet B i) :=
    P.inner (useL t) (D.signs t h0 h1).1
  have ct : Touch S.long S.short := by
    intro t u h
    rcases S.meet h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  let T := theta S.long l S.short S.long_inj il S.short_inj
    (touch_of_endpoints S.long_inj (S.zero.trans shz.symm) (S.one.trans sho.symm)
      (fun t h0 h1 u e => (ls u).2 (e ▸ inside t h0 h1)))
    (Touch.symm (touch_of_endpoints S.short_inj shz.symm sho.symm
      (fun t h0 h1 u e => (ss u).2 (e ▸ inside t h0 h1)))) ct
    (shz.trans S.zero.symm) (sho.trans S.one.symm) S.zero.symm S.one.symm
  have hsub (k : Fin 3) (t : I) : T.edge k t ∈ diskSet B i := by
    fin_cases k
    · exact (diskSet_closed B i).frontier_subset (ls t)
    · change l t ∈ diskSet B i
      by_cases h : t = 0
      · simpa [h,shz] using (diskSet_closed B i).frontier_subset (ss 0)
      by_cases h' : t = 1
      · simpa [h',sho] using (diskSet_closed B i).frontier_subset (ss 1)
      exact interior_subset (inside t h h')
    · exact (diskSet_closed B i).frontier_subset (ss t)
  obtain ⟨F,hF,mv,fix⟩ := replace_disk_arc B i T hsub ss oV room
  refine ⟨F,hF,?_⟩
  rw [← S.cover,image_arcs F S.long l S.short mv fix]
  simp only [image_union,← range_comp]
  exact congrArg₂ (· ∪ ·) rfl (congrArg range (funext fun t => congrArg B.spatial (localArc t)))

private theorem second_slide (E : OpenPartialHomeomorph (Plane × ℝ) R3)
    (v : C(I,ℝ)) (iv : Injective v) (D : Diameter v) {V : Set R3} (oV : IsOpen V)
    (room : ∀ p ∈ D.chart '' disk2, (p,(0:ℝ)) ∈ E.source ∧ E (p,0) ∈ V) :
    ∃ F : R3 ≃ₜ R3, GraphSlide.Supported F V ∧
      F '' ((fun p => E (p,0)) '' (range D.leftSide ∪ range (fun t : I => ((0,v t) : Plane)))) =
        (fun p => E (p,0)) '' (D.chart '' circle1) := by
  let a : C(I,Plane) := ⟨fun t => (0,v t), continuous_const.prodMk v.continuous⟩
  let b := D.rightSide
  let c := D.leftSide
  have ia : Injective a := fun _ _ h => iv (congrArg Prod.snd h)
  have ib : Injective b := fun t u h => iv ((D.ordinates t).2.symm.trans ((congrArg Prod.snd h).trans (D.ordinates u).2))
  have ic : Injective c := fun t u h => iv ((D.ordinates t).1.symm.trans ((congrArg Prod.snd h).trans (D.ordinates u).1))
  have ac : Touch a c := touch_of_endpoints ia D.atZero.1.symm D.atOne.1.symm
    (fun t h0 h1 u h => (D.signs t h0 h1).1.ne (congrArg Prod.fst h).symm)
  have ab : Touch a b := touch_of_endpoints ia D.atZero.2.symm D.atOne.2.symm
    (fun t h0 h1 u h => (D.signs t h0 h1).2.ne (congrArg Prod.fst h))
  have bc : Touch b c := by
    intro t u h
    obtain rfl := iv ((D.ordinates t).2.symm.trans ((congrArg Prod.snd h).trans (D.ordinates u).1))
    refine ⟨rfl,?_⟩
    by_contra! hn
    have pair := D.signs t hn.1 hn.2
    exact (pair.1.trans pair.2).ne (congrArg Prod.fst h).symm
  let T := theta a b c ia ib ic ab bc ac D.atZero.2 D.atOne.2 D.atZero.1 D.atOne.1
  have fr : frontier (D.chart '' disk2) = D.chart '' circle1 := by
    rw [← D.chart.image_frontier]
    congr 1
    simpa [domain,rim] using Piccirillo__cutRibbonImmersionIntoDisksAndBands.frontier_rim 0
  have circleSub : D.chart '' circle1 ⊆ D.chart '' disk2 := image_mono fun _ h => le_of_eq h
  have left (t : I) : c t ∈ D.chart '' circle1 := D.circle ▸ Or.inl (mem_range_self t)
  have right (t : I) : b t ∈ D.chart '' circle1 := D.circle ▸ Or.inr (mem_range_self t)
  have sub (k : Fin 3) (t : I) : T.edge k t ∈ D.chart '' disk2 := by
    fin_cases k
    exacts [D.diameter t,circleSub (right t),circleSub (left t)]
  obtain ⟨F,hF,mv,fix⟩ := replace_in_chart_disk E (D.chart.image disk2) T sub
    (fun t => fr ▸ left t) oV room
  refine ⟨F,hF,?_⟩
  rw [← D.circle,union_comm (range D.leftSide) (range D.rightSide),union_comm (range D.leftSide)]
  exact image_arcs F a b c mv fix

/-- Replace one lower boundary by a smooth cap, inside an arbitrary neighborhood
of its disk. The original chart on that disk need only be continuous. -/
theorem cap_of_lower_disk {d} (B : Presentation d) (hb : 0 < B.bands) (i : Fin B.disks)
    {V : Set R3} (oV : IsOpen V) (room : B.spatial '' diskSet B i ⊆ V) :
    ∃ (C : Cap) (F : R3 ≃ₜ R3), C.disk ⊆ V ∧ GraphSlide.Supported F V ∧
      F '' (B.spatial '' frontier (diskSet B i)) = C.boundary := by
  obtain ⟨P⟩ := exists_footPatch B hb i
  obtain ⟨E,atZero,src⟩ := lower_normal_chart B
  let J := (P.coord.prod ((Homeomorph.refl ℝ).toOpenPartialHomeomorph)).trans E
  have eval (p : Plane) : J (p,0) = B.spatial (P.coord p) := atZero _
  have ctr := (diskSet_closed B i).frontier_subset P.center
  have cover : diskSet B i ⊆ diskPart d B.band := diskSet_cover B ▸ subset_iUnion _ i
  have s0 : ((0:Plane),(0:ℝ)) ∈ J.source :=
    ⟨⟨P.available (mem_ball_self P.positive),mem_univ _⟩,src ⟨cover ctr,rfl⟩⟩
  have near : ∀ᶠ p in 𝓝 (0:Plane), (p,(0:ℝ)) ∈ J.source ∧
      B.spatial (P.coord p) ∈ V ∧ Injective (fderiv ℝ B.spatial (P.coord p)) := by
    have w : ∀ᶠ p in 𝓝 (0:Plane), (p,(0:ℝ)) ∈ J.source := (J.open_source.preimage (continuous_id.prodMk continuous_const)).mem_nhds s0
    have v : ∀ᶠ p in 𝓝 (0:Plane), B.spatial (P.coord p) ∈ V := (oV.preimage (B.smooth.continuous.comp P.smooth.continuous)).mem_nhds
      (room (mem_image_of_mem _ ctr))
    have r : ∀ᶠ p in 𝓝 (0:Plane), Injective (fderiv ℝ B.spatial (P.coord p)) := (ContinuousLinearMap.isOpen_injective.preimage
      ((B.smooth.continuous_fderiv (by decide)).comp P.smooth.continuous)).mem_nhds
      (B.immersion _ (cover ctr).1)
    exact w.and (v.and r)
  obtain ⟨r,hr,use⟩ := Metric.mem_nhds_iff.mp near
  let ε := min r P.radius / 2
  have εpos : 0 < ε := half_pos (lt_min hr P.positive)
  have εr : 2*ε ≤ r := by dsimp [ε]; linarith [min_le_left r P.radius]
  have εp : 2*ε ≤ P.radius := by dsimp [ε]; linarith [min_le_right r P.radius]
  obtain ⟨S,v,iv,bv,loc⟩ := local_boundary_arcs B i P εpos (by linarith : ε ≤ P.radius)
  obtain ⟨D⟩ := make_diameter v iv
  have sm := D.small (bv 0) (bv 1)
  have roomP := sm.trans (ball_subset_ball εp)
  have sup := sm.trans (ball_subset_ball εr)
  obtain ⟨F,hF,mv⟩ := first_slide B i P S v iv loc D roomP oV room
  obtain ⟨G,hG,mv'⟩ := second_slide J v iv D oV (fun p hp =>
    ⟨(use (sup hp)).1,eval p ▸ (use (sup hp)).2.1⟩)
  let f := B.spatial ∘ P.coord ∘ D.chart
  let C : Cap := {
    map := f
    smooth := B.smooth.comp (P.smooth.comp D.smooth)
    inj := by
      intro x hx y hy eq
      have ex := (use (sup (mem_image_of_mem D.chart hx))).1
      have ey := (use (sup (mem_image_of_mem D.chart hy))).1
      exact D.chart.injective (congrArg Prod.fst (J.injOn ex ey
        ((eval _).trans (eq.trans (eval _).symm))))
    immersion := by
      intro p hp
      unfold f
      rw [fderiv_comp p (B.smooth.differentiable (by decide) _) ((P.smooth.comp D.smooth).differentiable (by decide) _),
        fderiv_comp p (P.smooth.differentiable (by decide) _) (D.smooth.differentiable (by decide) _)]
      exact (use (sup (mem_image_of_mem D.chart hp))).2.2.comp
        ((P.regular _ (roomP (mem_image_of_mem D.chart hp))).comp (D.regular p)) }
  refine ⟨C,F.trans G,?_,hF.trans hG,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact (use (sup (mem_image_of_mem D.chart hp))).2.1
  · simp only [eval] at mv'
    exact (image_image G F _).symm.trans
      ((congrArg (G '' ·) mv).trans (mv'.trans (image_image _ _ _)))

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands.Caps
