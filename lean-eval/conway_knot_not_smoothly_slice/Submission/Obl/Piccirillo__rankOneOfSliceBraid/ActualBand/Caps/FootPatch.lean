-- Adapted from this LOT tree, o011/x0328 at 6b9377e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Caps/FootPatch.lean.
-- Adapted from o108/x0322, FootPatch.lean at ec54978.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.Caps.DiskBoundary
import Submission.Lib.TraceGluing

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands.Caps

open Set Function Filter Topology Metric LeanEval.KnotTheory
open Submission.Lib.RibbonSurface Submission.Lib.BandedUnlink
open Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands (frontier_rim)
open scoped ContDiff

noncomputable section

/-- A half-plane chart at a regular point of a zero-handle boundary. -/
structure FootPatch (K : Set Plane) where
  coord : OpenPartialHomeomorph Plane Plane
  smooth : ContDiff ℝ ∞ coord
  center : coord 0 ∈ frontier K
  radius : ℝ
  positive : 0 < radius
  available : ball 0 radius ⊆ coord.source
  regular : ∀ x ∈ ball 0 radius, Injective (fderiv ℝ coord x)
  side : ∀ x ∈ ball 0 radius, coord x ∈ K ↔ x.1 ≤ 0

theorem FootPatch.inner {K : Set Plane} (P : FootPatch K) {x : Plane}
    (hx : x ∈ ball 0 P.radius) (hl : x.1 < 0) : P.coord x ∈ interior K := by
  let U := ball (0:Plane) P.radius ∩ {x | x.1 < 0}
  have op : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_fst continuous_const)
  have sub : U ⊆ P.coord.source := inter_subset_left.trans P.available
  exact interior_maximal (show P.coord '' U ⊆ K by
    rintro _ ⟨p,hp,rfl⟩; exact (P.side p hp.1).mpr hp.2.le)
    (P.coord.isOpen_image_of_subset_source op sub) ⟨x,⟨hx,hl⟩,rfl⟩

variable {d : ℕ} (B : Presentation d)

private theorem incident_of_bands (hb : 0 < B.bands) (i : Fin B.disks) :
    ∃ j s, footDisk B j s = i := by
  classical
  by_contra! h
  let r := Setoid.ker (fun k : Fin B.disks => decide (k = i))
  let j : Fin B.bands := ⟨0,hb⟩
  have e := foot_disks_connected B r (fun a b eq => by
    have := Equiv.Perm.sameCycle_one.mp eq
    subst b; rfl) (fun k _ => by change decide _ = decide _; simp [h]) i (footDisk B j false)
  change decide (i=i) = decide (footDisk B j false=i) at e
  simp [h] at e

private def inStrip (s : Bool) (x : Plane) : Plane :=
  (if s then 1-x.1 else x.1, x.2 + 1/2)

private theorem inStrip_smooth (s : Bool) : ContDiff ℝ ∞ (inStrip s) := by
  cases s <;> unfold inStrip <;> dsimp <;> fun_prop

private theorem inStrip_regular (s : Bool) (x : Plane) : Injective (fderiv ℝ (inStrip s) x) := by
  let inv (y : Plane) : Plane := (if s then 1-y.1 else y.1, y.2-1/2)
  have dinv : ContDiff ℝ ∞ inv := by cases s <;> dsimp [inv] <;> fun_prop
  apply Injective.of_comp (f := fderiv ℝ inv (inStrip s x))
  change Injective ((fderiv ℝ inv (inStrip s x)).comp (fderiv ℝ (inStrip s) x))
  rw [← fderiv_comp x (dinv.differentiable (by decide) _) ((inStrip_smooth s).differentiable (by decide) x)]
  rw [show inv ∘ inStrip s = id from funext fun y => by cases s <;> simp [inv,inStrip]]
  simpa using (injective_id : Injective (id : Plane → Plane))

/-- Every lower disk has a regular foot chart, even when its original disk
parametrization has no smoothness. -/
theorem exists_footPatch (hb : 0 < B.bands) (i : Fin B.disks) :
    Nonempty (FootPatch (diskSet B i)) := by
  obtain ⟨j,s,rfl⟩ := incident_of_bands B hb i
  let b := B.band j
  let g := b ∘ inStrip s
  have sb := B.bandSmooth j
  have sg : ContDiff ℝ ∞ g := sb.comp (inStrip_smooth s)
  have x0 : inStrip s 0 ∈ strip := by cases s <;> norm_num [inStrip,strip]
  have foot0 : g 0 ∈ foot B j s := ⟨1/2,by norm_num,by cases s <;> simp [g,inStrip,b]⟩
  have disk0 := foot_subset_disk B j s foot0
  have mark := foot_subset_disk_frontier B j s foot0
  let i := footDisk B j s
  have fr0 : g 0 ∈ frontier (diskSet B i) := by
    refine ⟨subset_closure disk0,fun hi => mark.2 (interior_mono ?_ hi)⟩
    exact diskSet_cover B ▸ subset_iUnion _ i
  have reg0 : Injective (fderiv ℝ g 0) := by
    rw [show fderiv ℝ g 0 = _ from fderiv_comp 0 (sb.differentiable (by decide) _)
      ((inStrip_smooth s).differentiable (by decide) 0)]
    exact (B.bandRegular j _ x0).comp (inStrip_regular s 0)
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ g 0) (LinearMap.ker_eq_bot.mpr reg0)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp reg0))
  have hd : HasFDerivAt g (L : Plane →L[ℝ] Plane) 0 := (sg.differentiable (by decide) 0).hasFDerivAt
  let e := sg.contDiffAt.toOpenPartialHomeomorph g hd (by decide)
  have eq : ⇑e = g := rfl
  have src := sg.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by decide)
  have ib : InjOn b strip := by
    intro x hx y hy h
    exact congrArg (fun z : Fin B.bands × ↥strip => z.2.val)
      (band_injective B (a₁ := (j,⟨x,hx⟩)) (a₂ := (j,⟨y,hy⟩)) h)
  obtain ⟨W,oW,sw,iw⟩ := ib.exists_isOpen_superset (isCompact_Icc.prod isCompact_Icc)
    (fun _ _ => sb.continuous.continuousAt) (by
      intro p hp
      obtain ⟨f,_,h⟩ := Lib.TraceGluing.local_left_inverse sb.contDiffAt (B.bandRegular j p hp)
      exact ⟨_,h,fun x hx y hy eq => hx.symm.trans ((congrArg f eq).trans hy)⟩)
  have elsewhere (k : Fin B.bands) : ∀ᶠ x in 𝓝 (0:Plane), g x ∈ bandSet B k → k = j := by
    by_cases h : k=j
    · exact Eventually.of_forall fun _ _ => h
    · have bad : g 0 ∉ bandSet B k := fun hk => h (band_eq_of_meet B hk ⟨_,x0,rfl⟩)
      filter_upwards [((bandSet_closed B k).isOpen_compl.preimage sg.continuous).mem_nhds bad] with x hx
        using fun h' => (hx h').elim
  have interior0 : g 0 ∈ interior (domain d) := by
    have ⟨dom,r⟩ := B.bandLocation j _ x0
    by_contra neg
    have hf : g 0 ∈ frontier (domain d) := ⟨subset_closure dom,neg⟩
    rw [frontier_rim] at hf
    have h := r.mp hf
    norm_num [inStrip] at h
  have germ : ∀ᶠ x in 𝓝 (0:Plane), e x ∈ diskSet B i ↔ x.1 ≤ 0 := by
    filter_upwards [(sg.continuous.continuousAt.eventually (diskPart_germ B disk0)),
      sg.continuous.continuousAt.eventually (mem_interior_iff_mem_nhds.mp interior0),
      ((inStrip_smooth s).continuous.continuousAt.eventually (oW.mem_nhds (sw x0))),
      eventually_all.mpr elsewhere, (isOpen_lt (g := fun _ : Plane => (1:ℝ)) continuous_fst continuous_const).mem_nhds (x := (0:Plane)) (by norm_num), (isOpen_Ioo.preimage continuous_snd).mem_nhds (by
        norm_num : (0:Plane).2 ∈ Ioo (-(1/2:ℝ)) (1/2))] with x hx dom win others lx ly
    change g x ∈ diskSet B i ↔ _
    rw [← hx]
    have coords : (inStrip s x ∈ Ioo (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) ↔ 0 < x.1 := by
      rcases ly with ⟨ly,uy⟩
      cases s <;> simp [inStrip] <;> grind
    constructor
    · intro h
      exact le_of_not_gt fun ht => h.2 (mem_iUnion_of_mem j ⟨_,coords.mpr ht,rfl⟩)
    · intro nonpos
      refine ⟨dom,fun h => ?_⟩
      obtain ⟨k,y,hy,he⟩ := mem_iUnion.mp h
      have full : y ∈ strip := ⟨Ioo_subset_Icc_self hy.1,hy.2⟩
      obtain rfl := others k ⟨y,full,he⟩
      have eq := iw (sw full) win he
      exact nonpos.not_gt (coords.mp (eq ▸ hy))
  have all : ∀ᶠ x in 𝓝 (0:Plane), x ∈ e.source ∧ Injective (fderiv ℝ e x) ∧
      (e x ∈ diskSet B i ↔ x.1 ≤ 0) := by
    have hs : ∀ᶠ x in 𝓝 (0:Plane), x ∈ e.source := e.open_source.mem_nhds src
    have rg : ∀ᶠ x in 𝓝 (0:Plane), Injective (fderiv ℝ g x) :=
      (ContinuousLinearMap.isOpen_injective.preimage (sg.continuous_fderiv (by decide))).mem_nhds reg0
    exact hs.and (rg.and germ)
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp all
  exact ⟨⟨e,sg,fr0,r,hr,fun _ h => (ball h).1,fun _ h => (ball h).2.1,fun _ h => (ball h).2.2⟩⟩

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands.Caps
