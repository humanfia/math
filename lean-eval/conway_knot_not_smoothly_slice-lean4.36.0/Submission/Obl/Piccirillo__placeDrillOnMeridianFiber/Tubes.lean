import Submission.Obl.Piccirillo__placeDrillOnMeridianFiber.Motion
import Submission.Obl.Piccirillo__compressZeroFramingInCollar.Tube

namespace Submission.Obl.Piccirillo__placeDrillOnMeridianFiber

open Set Filter Topology Function Metric
open LeanEval.KnotTheory Lib.KnotTrace Lib.MeridianModels
open Lib.MarkedHandles (tubeImage floorPoint)
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open Submission.Obl.Piccirillo__embedTraceOfTransverseDisk (norm_le_radius)
open Submission.Obl.Piccirillo__compressZeroFramingInCollar (collar collar_open tubeDomain_subset attach_unit tube_continuousOn)
open scoped ContDiff

noncomputable section

private theorem collar_mem {u v : Plane} (hu : u ∈ circle1) (hv : radius v < 2) :
    (u,v) ∈ collar := tubeDomain_subset ⟨hu,hv⟩

theorem fiber_smooth {J : Knot} {t : Tube} (hf : IsZeroFraming J t) {u : Plane}
    (hu : u ∈ circle1) {v : Plane} (hv : radius v < 2) :
    ContDiffAt ℝ ∞ (fun w => t (u,w)) v := by
  have hs := hf.1.contDiffAt (collar_open.mem_nhds (collar_mem hu hv))
  apply ((hs.comp v (contDiffAt_const.prodMk contDiffAt_id)).fst).congr_of_eventuallyEq
  exact Eventually.of_forall fun w => (congrArg Prod.fst (attach_unit t hu w)).symm

theorem tube_injective {J : Knot} {t : Tube} (hf : IsZeroFraming J t) :
    InjOn t (circle1 ×ˢ {v | radius v < 2}) := by
  rintro ⟨u,v⟩ hu ⟨u',v'⟩ hu' eq
  apply hf.2.1 (collar_mem hu.1 hu.2) (collar_mem hu'.1 hu'.2)
  rw [attach_unit t hu.1,attach_unit t hu'.1,eq]

theorem radiusDisk_compact (r : ℝ) : IsCompact {p : Plane | radius p ≤ r} :=
  (isCompact_closedBall (0 : Plane) r).of_isClosed_subset
    (isClosed_le radius_cont continuous_const)
    (fun p hp => by simpa only [mem_closedBall,dist_zero_right] using (norm_le_radius p).trans hp)

theorem tubeImage_compact {J : Knot} {t : Tube} (hf : IsZeroFraming J t)
    {k : ℝ} (hk : k ∈ Ioc 0 1) : IsCompact (tubeImage (narrow k t)) := by
  apply (circle_compact.prod (radiusDisk_compact (3/2))).image_of_continuousOn
  apply (tube_continuousOn hf).comp (f := fun p : Plane × Plane => (p.1,k • p.2))
    (continuous_fst.prodMk ((continuous_const (y := k)).smul continuous_snd)).continuousOn
  rintro ⟨u,v⟩ ⟨hu,hv⟩
  refine ⟨hu,?_⟩
  change radius (k • v) < 2
  rw [radius_smul,abs_of_pos hk.1]
  have bound := mul_le_mul_of_nonneg_right hk.2 (radius_nonneg v)
  linarith [show radius v ≤ 3/2 from hv]

private theorem core_compact {J : Knot} {t : Tube} (hf : IsZeroFraming J t) :
    IsCompact (range J.curve) := by
  rw [← hf.2.2.2.1]
  apply circle_compact.image_of_continuousOn
  exact (tube_continuousOn hf).comp (f := fun u : Plane => (u,0))
    (continuous_id.prodMk continuous_const).continuousOn (fun _ h => ⟨h,by norm_num [radius_zero]⟩)

private theorem eventually_outer_subset {J : Knot} {t : Tube} (hf : IsZeroFraming J t)
    {V : Set R3} (hV : IsOpen V) (sub : range J.curve ⊆ V) :
    ∀ᶠ k : ℝ in 𝓝 0, outerTube (narrow k t) ⊆ V := by
  let C := circle1 ×ˢ {p : Plane | radius p ≤ 15/8}
  have ev : ∀ᶠ k : ℝ in 𝓝 0, ∀ p ∈ C, (attach t (p.1,k • p.2)).1 ∈ V := by
    apply (circle_compact.prod (radiusDisk_compact (15/8))).eventually_forall_of_forall_eventually
    intro p hp
    have hc : t (p.1,0) ∈ range J.curve := hf.2.2.2.1 ▸ mem_image_of_mem _ hp.1
    have cs := hf.1.contDiffAt (collar_open.mem_nhds (collar_mem hp.1 (by norm_num [radius_zero] : radius 0 < 2)))
    have c : ContinuousAt (fun z : ℝ × (Plane × Plane) => (attach t (z.2.1,z.1 • z.2.2)).1) (0,p) := by
      apply ContinuousAt.fst
      apply ContinuousAt.comp (g := attach t) (f := fun z : ℝ × (Plane × Plane) => (z.2.1,z.1 • z.2.2))
      · simpa only [zero_smul] using cs.continuousAt
      · fun_prop
    apply c.preimage_mem_nhds
    simpa only [zero_smul,attach_unit t hp.1] using hV.mem_nhds (sub hc)
  filter_upwards [ev] with k hk
  rintro _ ⟨p,hp,rfl⟩
  simpa only [attach_unit t hp.1,narrow] using hk p hp

theorem tube_subset_outer (t : Tube) : tubeImage t ⊆ outerTube t :=
  image_mono (prod_mono_right fun v (hv : radius v ≤ 3/2) => by
    change radius v ≤ 15/8
    linarith)

def obstacles (t : Bool → Tube) (k : ℝ) :=
  tubeImage (narrow k (t false)) ∪ tubeImage (narrow k (t true))

/-- Compactness of the cores supplies a single scale, with an arbitrary
upper bound, that clears a given closed rim track. -/
theorem choose_scale {J : Bool → Knot} {t : Bool → Tube} (ax : AxialPassage J)
    (hf : ∀ i, IsZeroFraming (J i) (t i)) {K : Set R3} (hK : IsClosed K)
    (kblue : Disjoint (range (J false).curve) K)
    (kb : K ⊆ closedBall 0 2) {ε : ℝ} (he : 0 < ε) :
    ∃ k ∈ Ioc (0 : ℝ) 1, k < ε ∧
      Disjoint (outerTube (narrow k (t false))) (tubeImage (narrow k (t true))) ∧
      Disjoint (obstacles t k) K ∧ Disjoint (tubeImage (narrow k (t true))) (closedBall 0 2) := by
  obtain ⟨U,V,hU,hV,hu,hv,sep⟩ := SeparatedNhds.of_isCompact_isCompact
    (core_compact (hf false)) (core_compact (hf true)) ax.disjoint
  have hb := eventually_outer_subset (hf false) (hU.inter hK.isOpen_compl)
    (subset_inter hu (disjoint_left.mp kblue))
  have hg := eventually_outer_subset (hf true) (hV.inter isClosed_closedBall.isOpen_compl)
    (subset_inter hv (disjoint_left.mp ax.survivor))
  have ev := ((hb.and hg).and (gt_mem_nhds he)).and (gt_mem_nhds (by norm_num : (0:ℝ) < 1))
  obtain ⟨k,⟨⟨⟨bh,gh⟩,ke⟩,k1⟩,kp⟩ := (ev.and_frequently (frequently_gt_nhds (0:ℝ))).exists
  have gsub := (tube_subset_outer (narrow k (t true))).trans gh
  refine ⟨k,⟨kp,k1.le⟩,ke,disjoint_left.mpr (fun _ hx hy => disjoint_left.mp sep (bh hx).1 (gsub hy).1),
    disjoint_left.mpr ?_,disjoint_left.mpr fun _ h => (gsub h).2⟩
  intro x hx h
  rcases hx with b | g
  · exact (bh (tube_subset_outer _ b)).2 h
  · exact (gsub g).2 (kb h)

theorem xy_floor (p : Plane) : xy (floorPoint p) = p :=
  Submission.Obl.Piccirillo__axialMarkingOfPiercedTriangle.horizontal_floor p
theorem xy_axis (z : ℝ) : xy (BraidClosure.mkR3 0 0 z) = 0 := rfl

theorem off_core {J : Bool → Knot} (ax : AxialPassage J) {x : R3}
    (hb : x ∈ closedBall 0 2) (hxy : xy x ≠ 0) : x ∉ range (J false).curve := by
  intro h
  obtain ⟨z,rfl⟩ := (show x ∈ range (fun z : ℝ => BraidClosure.mkR3 0 0 z) ∩ closedBall 0 2
    from ax.crossing ▸ (show x ∈ range (J false).curve ∩ closedBall 0 2 from ⟨h,hb⟩)).1
  exact hxy (xy_axis z)

theorem exists_center {J : Bool → Knot} {t : Tube} (ax : AxialPassage J)
    (hf : IsZeroFraming (J false) t) : ∃ u ∈ circle1, t (u,0) = 0 := by
  have zero_axis : BraidClosure.mkR3 0 0 0 = 0 := by ext i; fin_cases i <;> rfl
  have z : (0 : R3) ∈ range (J false).curve ∩ closedBall 0 2 := by
    rw [ax.crossing]
    exact ⟨⟨0,zero_axis⟩,mem_closedBall_self (by norm_num)⟩
  change (0 : R3) ∈ (fun u => t (u,0)) '' circle1
  exact hf.2.2.2.1.symm ▸ z.1

/-- The angular variables contribute no horizontal derivative along the
straight core. Surjectivity of the full attachment derivative therefore
forces surjectivity, hence injectivity, in the two fiber variables. -/
theorem horizontal_regular {J : Bool → Knot} {t : Tube} (ax : AxialPassage J)
    (hf : IsZeroFraming (J false) t) {u : Plane} (hu : u ∈ circle1) (hz : t (u,0) = 0) :
    RegularAt (fun v => xy (t (u,v))) 0 := by
  let a : Plane × Plane := (u,0)
  have ha : a ∈ collar := collar_mem hu (by norm_num [radius_zero])
  have cs := hf.1.contDiffAt (collar_open.mem_nhds ha)
  let D := fderiv ℝ (attach t) a
  have da : HasFDerivAt (attach t) D a := (cs.differentiableAt (by decide)).hasFDerivAt
  have sur : Surjective D := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D.toLinearMap) (by norm_num [Plane,FourSpace,R3,Module.finrank_prod,finrank_euclideanSpace_fin])).mp
    (hf.2.2.1 a ha)
  let pr := xy.comp (ContinuousLinearMap.fst ℝ R3 ℝ)
  let f (p : Plane × Plane) := pr (attach t p)
  let L := pr.comp D
  have d : HasFDerivAt f L a := pr.hasFDerivAt.comp a da
  have base : (fun p : Plane => f (p,0)) =ᶠ[𝓝 u] 0 := by
    have cc : ContinuousAt (fun p : Plane => (attach t (p,0)).1) u :=
      (cs.continuousAt.comp (f := fun p : Plane => (p,0)) (continuous_id.prodMk continuous_const).continuousAt).fst
    have near : ∀ᶠ p in 𝓝 u, (attach t (p,0)).1 ∈ ball 0 2 := by
      apply cc.preimage_mem_nhds
      rw [attach_unit t hu,hz]
      exact ball_mem_nhds _ (by norm_num)
    have pos : ∀ᶠ p in 𝓝 u, 0 < radius p := radius_cont.continuousAt.eventually_const_lt (by rw [mem_circle.mp hu]; norm_num)
    filter_upwards [near,pos] with p hp hr
    have core : (attach t (p,0)).1 ∈ range (J false).curve :=
      hf.2.2.2.1 ▸ mem_image_of_mem _ (direction_mem hr)
    by_contra h
    exact off_core ax (ball_subset_closedBall hp) h core
  have db := d.comp u (f := fun p : Plane => (p,0))
    ((hasFDerivAt_id (𝕜 := ℝ) u).prodMk (hasFDerivAt_const 0 u))
  have kill (v : Plane) : L (v,0) = 0 := by
    have de := base.fderiv_eq (𝕜 := ℝ)
    change fderiv ℝ (f ∘ fun p : Plane => (p,0)) u = _ at de
    rw [db.fderiv] at de
    simpa using congrArg (fun M : Plane →L[ℝ] Plane => M v) de
  have df := d.comp (0 : Plane) (f := fun v : Plane => (u,v))
    ((hasFDerivAt_const u (0 : Plane)).prodMk (hasFDerivAt_id _))
  have fiber_eq : (fun v => xy (t (u,v))) = (f ∘ fun v => (u,v)) := by
    funext v
    change xy (t (u,v)) = xy (attach t (u,v)).1
    rw [attach_unit t hu]
  rw [fiber_eq]
  refine ⟨(pr.contDiff.contDiffAt.comp a cs).comp 0 (contDiffAt_const.prodMk contDiffAt_id), ?_⟩
  rw [df.fderiv]
  apply LinearMap.injective_iff_surjective.mpr
  intro v
  obtain ⟨p,hp⟩ := sur (floorPoint v,0)
  refine ⟨p.2,?_⟩
  change L (0,p.2) = v
  have eq : L p = v := (congrArg pr hp).trans (xy_floor v)
  rwa [show p = (p.1,0)+(0,p.2) by simp, map_add, kill, zero_add] at eq

/-- Extend the smooth fiber germ for free use in parameter families. -/
theorem smooth_fiber_germ {J : Knot} {t : Tube} (hf : IsZeroFraming J t)
    {u : Plane} (hu : u ∈ circle1) : ∃ F : Plane → R3, ContDiff ℝ ∞ F ∧
    F =ᶠ[𝓝 0] (fun v => t (u,v)) := by
  let U := {v : Plane | radius v < 1}
  let K := {v : Plane | radius v ≤ 1/2}
  have hU : IsOpen U := isOpen_lt radius_cont continuous_const
  have hK : IsCompact K := radiusDisk_compact _
  obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between hK hU (fun _ h => lt_of_le_of_lt h (by norm_num : (1/2:ℝ)<1))
  obtain ⟨β,hβ,_,support,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior hK.isClosed hKL
  refine ⟨fun v => β v • t (u,v),contDiff_iff_contDiffAt.mpr (fun x => ?_),?_⟩
  · by_cases hx : x ∈ L
    · exact hβ.contDiffAt.smul (fiber_smooth hf hu ((hLU hx).trans (by norm_num : (1:ℝ)<2)))
    · apply (contDiffAt_const (c := (0 : R3))).congr_of_eventuallyEq
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hx] with v hv
      rw [notMem_support.mp (fun h => hv (interior_subset (support ▸ h))),zero_smul]
  · have e : ∀ᶠ v in 𝓝 (0 : Plane), radius v < 1/2 :=
      radius_cont.continuousAt.eventually_lt_const (by norm_num [radius_zero])
    filter_upwards [e] with v hv
    rw [(one _).mp hv.le,one_smul]

end
end Submission.Obl.Piccirillo__placeDrillOnMeridianFiber
