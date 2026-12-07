import Submission.Obl.Piccirillo__cancelHandleAtMeridianFiber.Physical

namespace Submission.Obl.Piccirillo__cancelHandleAtMeridianFiber

open Set Function Filter LeanEval.KnotTheory
open Submission.Lib.KnotTrace Submission.Lib.MeridianModels
open Submission.Lib.KirbyMeridians (extendedFloor absorb_open_collar)
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open scoped Topology ContDiff

noncomputable section

/-- Absorb the part of the positive-radius handle above the floor. -/
private theorem collapse (V : Set R3) (vo : IsOpen V) :
    ∃ e : Coord (extendedFloor V) zeroHandle,
      ∀ a ∈ zeroHandle, a.1 ∉ V → e.f a = a := by
  obtain ⟨c,cs,ct,sc,si,fix⟩ := absorb_open_collar V vo
  have hc : MapsTo c zeroHandle (extendedFloor V) := cs ▸ ct ▸ c.mapsTo
  have hi : MapsTo c.symm (extendedFloor V) zeroHandle := ct ▸ cs ▸ c.symm.mapsTo
  have hj : LeftInvOn c.symm c zeroHandle := cs ▸ c.leftInvOn
  have hk : LeftInvOn c c.symm (extendedFloor V) := ct ▸ c.rightInvOn
  have wo : IsOpen (extendedFloor V) := ct ▸ c.open_target
  refine ⟨⟨c.symm,c,hi,hc,hk,hj,fun a ha => ?_,fun a ha => ?_⟩,fun a ha hv => ?_⟩
  · apply regularAt_of_leftInverse (si.contDiffAt (wo.mem_nhds ha))
      ((sc.contDiffAt (zero_open.mem_nhds (hi ha))).differentiableAt (by simp))
    filter_upwards [wo.mem_nhds ha] with x hx
    exact hk hx
  · apply regularAt_of_leftInverse (sc.contDiffAt (zero_open.mem_nhds ha))
      ((si.contDiffAt (wo.mem_nhds (hc ha))).differentiableAt (by simp))
    filter_upwards [zero_open.mem_nhds ha] with x hx
    exact hj hx
  · change c.symm a = a
    have h := hj ha
    rwa [fix a.1 hv a.2 ha] at h

private theorem finish {K : Knot} {t : Tube} {u : Plane} (hf : IsZeroFraming K t) (hu : u ∈ circle1)
    (W : Set FourSpace) (C : Coord W zeroHandle)
    (b : FourSpace → FourSpace) (h : Model → FourSpace)
    (bi : InjOn b (fiberCarved t u)) (hi : InjOn h twoHandle)
    (br : ∀ a ∈ fiberCarved t u, RegularAt b a) (hr : ∀ p ∈ twoHandle, RegularAt h p)
    (cover : W = b '' fiberCarved t u ∪ h '' twoHandle)
    (meet : ∀ a ∈ fiberCarved t u, ∀ p ∈ twoHandle, b a = h p ↔ p ∈ overlap ∧ a = attach t p)
    (fix : ∀ a ∈ fiberCarved t u, a.1 ∉ outerTube t → C.f (b a) = a) :
    Nonempty (FiberCancellation t u) := by
  have bm : MapsTo b (fiberCarved t u) W := fun _ ha => cover ▸ Or.inl (mem_image_of_mem _ ha)
  have hm : MapsTo h twoHandle W := fun _ hp => cover ▸ Or.inr (mem_image_of_mem _ hp)
  obtain ⟨B,bo,bc,be⟩ := chart_of_regular (f := C.f ∘ b) rfl (carved_open hf hu)
    (C.inj.comp bi bm) fun p hp => (C.reg _ (bm hp)).comp (br p hp)
  obtain ⟨H,ho,hc,he⟩ := chart_of_regular (f := C.f ∘ h)
    (by norm_num [Model,FourSpace,R3,Plane,Module.finrank_prod,finrank_euclideanSpace_fin])
    handle_open (C.inj.comp hi hm) fun p hp => (C.reg _ (hm hp)).comp (hr p hp)
  refine ⟨⟨bc.chart (carved_open hf hu) bo,hc.chart handle_open ho,rfl,rfl,?_,
    fun x hx => (bc.reg x hx).smooth.contDiffWithinAt,fun x hx => (bc.ireg x hx).smooth.contDiffWithinAt,
    fun x hx => (hc.reg x hx).smooth.contDiffWithinAt,fun x hx => (hc.ireg x hx).smooth.contDiffWithinAt,
    fun a ha p hp => ?_,fun a ha hfar => ?_⟩⟩
  · change zeroHandle = B ∪ H
    rw [← bc.image,← hc.image,be,he,image_comp,image_comp,← image_union,← cover,C.image]
  · change bc.f a = hc.f p ↔ _
    rw [be,he,comp_apply,comp_apply,C.inj.eq_iff (bm ha) (hm hp),meet _ ha _ hp]
  · change bc.f a = a
    rw [be]; exact fix _ ha hfar

/-- Interpret the relative model change in the physical attaching tube and
extend over the exterior using its stationary collar. -/
theorem assemble {K : Knot} {t : Tube} {u : Plane} (hf : IsZeroFraming K t) (hu : u ∈ circle1) :
    Nonempty (FiberCancellation t u) := by
  classical
  let V := openTube t 2
  let W := extendedFloor (openTube t 1)
  let S := fiberCarved t u
  let D := filled \ drill u
  have vo : IsOpen V := openTube_open hf le_rfl
  have so : IsOpen S := carved_open hf hu
  have small : openTube t 1 ⊆ V := image_mono fun p hp => ⟨hp.1,hp.2.trans (by norm_num : (1:ℝ)<2)⟩
  have outer : openTube t 1 ⊆ outerTube t := image_mono fun p hp =>
    ⟨hp.1,hp.2.le.trans (by norm_num : (1:ℝ) ≤ 15/8)⟩
  obtain ⟨C,cf⟩ := collapse (openTube t 1) (openTube_open hf (by norm_num))
  obtain ⟨B,H,be,he⟩ := physical_coords hf
  obtain ⟨E,ef⟩ := model_cancellation hu
  let M : Coord D (localPart t W) := E.trans H
  have handleSub : twoHandle ⊆ D := handle_in_model hu
  have bf {p : Model} (hp : p ∈ basePart) : attach t p ∈ localPart t zeroHandle := be ▸ B.fm hp
  have coord {a : FourSpace} (ha : a ∈ S) (hv : a.1 ∈ V) : B.g a ∈ D := by
    have hh : a ∈ localPart t zeroHandle := ⟨ha.1,hv⟩
    have hp := B.gm hh
    refine ⟨base_filled hp,(carved_iff hf hu hp).mp ?_⟩
    rwa [← be,B.right hh]
  let b (a : FourSpace) := if a.1 ∈ V then M.f (B.g a) else a
  have inside {a : FourSpace} (hv : a.1 ∈ V) : b a = M.f (B.g a) := ite_eq_left hv
  have outside {a : FourSpace} (hv : a.1 ∉ V) : b a = a := ite_eq_right hv
  have stays {a : FourSpace} (ha : a ∈ S) : (b a).1 ∈ V ↔ a.1 ∈ V := by
    by_cases hv : a.1 ∈ V
    · rw [inside hv]
      exact iff_of_true (M.fm (coord ha hv)).2 hv
    · rw [outside hv]
  have fixes {a : FourSpace} (ha : a ∈ S) (hne : a.1 ∉ outerTube t) : b a = a := by
    by_cases hv : a.1 ∈ V
    · let p := B.g a
      have hh : a ∈ localPart t zeroHandle := ⟨ha.1,hv⟩
      have hp : p ∈ basePart := B.gm hh
      have ea : attach t p = a := be ▸ B.right hh
      have far : 29/16 ≤ radius p.2 := by
        apply le_of_not_gt
        intro hh'
        apply hne
        rw [← ea]
        exact ⟨(direction p.1,p.2),⟨direction_mem (zero_lt_one.trans hp.1),
          by change radius p.2 ≤ 15/8; linarith⟩,rfl⟩
      rw [inside hv]
      change H.f (E.f p) = a
      rw [ef p (coord ha hv) far,he,ea]
    · exact outside hv
  have onBase {p : Model} (hp : p ∈ basePart) : b (attach t p) = M.f p := by
    rw [inside (bf hp).2,← be,B.left hp]
  have bi : InjOn b S := by
    intro a ha d hd eq
    by_cases hv : a.1 ∈ V
    · have h' := (stays ha).mpr hv
      rw [eq] at h'
      have hv' := (stays hd).mp h'
      rw [inside hv,inside hv'] at eq
      exact B.symm.inj ⟨ha.1,hv⟩ ⟨hd.1,hv'⟩ (M.inj (coord ha hv) (coord hd hv') eq)
    · have hv' : d.1 ∉ V := fun h => hv ((stays ha).mp (eq ▸ (stays hd).mpr h))
      rwa [outside hv,outside hv'] at eq
  have br (a) (ha : a ∈ S) : RegularAt b a := by
    by_cases hv : a.1 ∈ V
    · apply ((M.reg _ (coord ha hv)).comp (B.ireg a ⟨ha.1,hv⟩)).congr
      filter_upwards [(vo.preimage (continuous_fst (X := R3) (Y := ℝ))).mem_nhds hv] with d hd
      exact inside hd
    · have ho := (outer_closed hf).isOpen_compl.preimage (continuous_fst (X := R3) (Y := ℝ))
      have hn : a.1 ∉ outerTube t := fun h => hv (outer_sub t h)
      apply (regularAt_id a).congr
      filter_upwards [so.mem_nhds ha,ho.mem_nhds hn] with d ds dh
      exact fixes ds dh
  apply finish hf hu W C b M.f bi (M.inj.mono handleSub) br (fun p hp => M.reg _ (handleSub hp))
  · apply Subset.antisymm
    · intro a ha
      by_cases hv : a.1 ∈ V
      · have hm : a ∈ localPart t W := ⟨ha,hv⟩
        let p := M.g a
        have hp : p ∈ D := M.gm hm
        rcases model_cases hp.1 with h | h
        · refine Or.inl ⟨attach t p,(carved_iff hf hu h).mpr hp.2,?_⟩
          rw [onBase h]
          exact M.right hm
        · exact Or.inr ⟨p,h,M.right hm⟩
      · have hz : a ∈ zeroHandle := ha.elim id (fun h => (hv (small h.1)).elim)
        exact Or.inl ⟨a,far_carved hu hz hv,outside hv⟩
    · rintro a (⟨d,hd,rfl⟩ | ⟨p,hp,rfl⟩)
      · by_cases hv : d.1 ∈ V
        · rw [inside hv]
          exact (M.fm (coord hd hv)).1
        · rw [outside hv]
          exact Or.inl hd.1
      · exact (M.fm (handleSub hp)).1
  · intro a ha p hp
    constructor
    · intro eq
      have hv' := (M.fm (handleSub hp)).2
      have hv := (stays ha).mp (eq.symm ▸ hv')
      rw [inside hv] at eq
      have ep := M.inj (coord ha hv) (handleSub hp) eq
      have hh : a ∈ localPart t zeroHandle := ⟨ha.1,hv⟩
      have hg := B.gm hh
      exact ⟨⟨hp,ep ▸ hg.1⟩,by rw [← ep,← be,B.right hh]⟩
    · rintro ⟨ho,rfl⟩
      exact onBase ⟨ho.2,hp.2.trans (by norm_num : (1:ℝ) < 2)⟩
  · intro a ha hv
    rw [fixes ha hv]
    exact cf a ha.1 fun h => hv (outer h)

end
end Submission.Obl.Piccirillo__cancelHandleAtMeridianFiber
