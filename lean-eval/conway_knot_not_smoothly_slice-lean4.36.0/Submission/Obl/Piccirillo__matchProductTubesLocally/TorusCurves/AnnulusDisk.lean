-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/AnnulusDisk.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.DiskExterior

/-! Marked disk fillings of nullhomotopic embedded circles in a meridian annulus. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves

open Set Function Topology Metric Submission.Lib.SquareTubeGeometry

/-- The exponential covering of the open annulus, with unbounded height. -/
def planeToAnnulus : C(Plane,ℝ × Square) :=
  ContinuousMap.fst.prodMk
    ((Submission.Lib.RoundTubeGeometry.squareAngle.symm : C(Circle,Square)).comp
      ((⟨Circle.exp,Circle.exp.continuous⟩ : C(ℝ,Circle)).comp ContinuousMap.snd))

private theorem annulus_period {x y : Plane} (h : planeToAnnulus x = planeToAnnulus y) (z : Plane) :
    planeToAnnulus (z + (y-x)) = planeToAnnulus z := by
  have first : x.1 = y.1 := congrArg (Prod.fst (α := ℝ) (β := Square)) h
  have second : Circle.exp x.2 = Circle.exp y.2 :=
    Submission.Lib.RoundTubeGeometry.squareAngle.symm.injective (congrArg (Prod.snd (α := ℝ) (β := Square)) h)
  apply Prod.ext
  · change z.1 + (y.1-x.1) = z.1
    simp [first]
  · apply congrArg Submission.Lib.RoundTubeGeometry.squareAngle.symm
    change Circle.exp (z.2+(y.2-x.2)) = Circle.exp z.2
    simp [sub_eq_add_neg,Circle.exp_add,←second]

private theorem planeToAnnulus_open : IsOpenMap planeToAnnulus :=
  IsOpenMap.id.prodMap
    (Submission.Lib.RoundTubeGeometry.squareAngle.symm.isOpenMap.comp Circle.isCoveringMap_exp.isOpenMap)

private theorem planeToAnnulus_locallyInjective : IsLocallyInjective planeToAnnulus := by
  intro z
  obtain ⟨V,Vo,hv,Vi⟩ := Circle.isCoveringMap_exp.isLocalHomeomorph.isLocallyInjective z.2
  refine ⟨univ ×ˢ V, isOpen_univ.prod Vo, ⟨mem_univ _,hv⟩, ?_⟩
  intro x hx y hy h
  exact Prod.ext (congrArg (Prod.fst (α := ℝ) (β := Square)) h)
    (Vi hx.2 hy.2 (Submission.Lib.RoundTubeGeometry.squareAngle.symm.injective
      (congrArg (Prod.snd (α := ℝ) (β := Square)) h)))

/-- A local homeomorphism injective on a compact region carries its frontier
onto the frontier of its image. -/
theorem frontier_compact_image {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] (f : C(X,Y)) (fo : IsOpenMap f) (fl : IsLocallyInjective f)
    {B : Set X} (hc : IsCompact B) (fi : InjOn f B) : frontier (f '' B) = f '' frontier B := by
  obtain ⟨W,Wo,Wsub,Wi⟩ := fi.exists_isOpen_superset hc
    (fun _ _ => f.continuous.continuousAt) (fun x _ => by
      obtain ⟨N,No,xN,Ni⟩ := fl x
      exact ⟨N,No.mem_nhds xN,Ni⟩)
  have hi : interior (f '' B) = f '' interior B := by
    refine Subset.antisymm ?_ (fo.image_interior_subset B)
    intro y hy
    obtain ⟨x,hx,rfl⟩ := interior_subset hy
    refine ⟨x, mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset ((Wo.inter (isOpen_interior.preimage f.continuous)).mem_nhds
        (show x ∈ W ∩ f ⁻¹' interior (f '' B) from ⟨Wsub hx,hy⟩)) ?_),rfl⟩
    rintro a ⟨ha,ha'⟩
    obtain ⟨b,hb,he⟩ := interior_subset ha'
    exact Wi (Wsub hb) ha he ▸ hb
  rw [frontier,(hc.image f.continuous).isClosed.closure_eq,hi,frontier,hc.isClosed.closure_eq,
    fi.image_sdiff_subset interior_subset]

private theorem max_on_frontier {X : Type*} [TopologicalSpace X] {B : Set X}
    (hc : IsCompact B) (hn : B.Nonempty) (f : C(X,ℝ)) (fo : IsOpenMap f) :
    ∃ z ∈ frontier B, ∀ x ∈ B, f x ≤ f z := by
  obtain ⟨z,hz,hm⟩ := hc.exists_isMaxOn hn f.continuous.continuousOn
  refine ⟨z,⟨subset_closure hz,?_⟩,fun _ hx => hm hx⟩
  intro h
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp (fo _ isOpen_interior) (f z) (mem_image_of_mem f h)
  have hb : f z + r / 2 ∈ ball (f z) r := by
    rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  obtain ⟨x,hx,he⟩ := hs hb
  have hm' := hm (interior_subset hx)
  exact (not_lt_of_ge hm') (he ▸ lt_add_of_pos_right _ (half_pos hr))

/-- A compact plane disk is strictly between the same two height levels as its rim. -/
theorem heights_of_compact_frontier {B : Set Plane} (hc : IsCompact B) (hn : B.Nonempty)
    {a b : ℝ} (hb : ∀ z ∈ frontier B, a < z.1 ∧ z.1 < b) :
    ∀ z ∈ B, a < z.1 ∧ z.1 < b := by
  obtain ⟨u,hu,hm⟩ := max_on_frontier hc hn (ContinuousMap.fst : C(Plane,ℝ)) isOpenMap_fst
  let f : C(Plane,ℝ) := ⟨fun z => -z.1,continuous_fst.neg⟩
  have fo : IsOpenMap f := (Homeomorph.neg ℝ).isOpenMap.comp isOpenMap_fst
  obtain ⟨v,hv,hm'⟩ := max_on_frontier hc hn f fo
  intro x hx
  exact ⟨(hb v hv).1.trans_le (neg_le_neg_iff.mp (hm' x hx)),(hm x hx).trans_lt (hb u hu).2⟩

/-- Include a compact meridian annulus in the open annulus by retaining its height. -/
def includeMeridian : C(unitInterval × Square,ℝ × Square) :=
  ((ContinuousMap.subtypeVal _).comp ContinuousMap.fst).prodMk ContinuousMap.snd

theorem includeMeridian_injective : Injective includeMeridian :=
  fun _ _ h => Prod.ext (Subtype.ext (congrArg (Prod.fst (α := ℝ) (β := Square)) h)) (congrArg (Prod.snd (α := ℝ) (β := Square)) h)

private theorem annulus_lift (f : C(Square,ℝ × Square)) (hn : f.Nullhomotopic) :
    ∃ g : C(Square,Plane), ∀ z, planeToAnnulus (g z) = f z := by
  let e := Submission.Lib.RoundTubeGeometry.squareAngle
  let p := (e : C(Square,Circle)).comp (ContinuousMap.snd : C(ℝ × Square,Square))
  obtain ⟨v,hv⟩ := circle_log_of_nullhomotopic (p.comp f) (hn.comp_right p)
  refine ⟨(ContinuousMap.fst.comp f).prodMk v, fun z => Prod.ext rfl ?_⟩
  change e.symm (Circle.exp (v z)) = (f z).2
  rw [hv]
  exact e.symm_apply_apply _

/-- A compact disk cut off by a meridian loop together with its two sides
in the open annulus. -/
structure MeridianDisk (w : C(Square,unitInterval × Square)) where
  disk : C(CellDisk Plane,unitInterval × Square)
  inj : Injective disk
  rim : ∀ z : Square, disk ⟨z.val,sphere_subset_closedBall z.2⟩ = w z
  height : ∀ z, (disk z).1.val ∈ Ioo (0 : ℝ) 1
  frontier_eq : frontier (range (includeMeridian.comp disk)) = range (includeMeridian.comp w)
  exterior : IsPreconnected (range (includeMeridian.comp disk))ᶜ

/-- An embedded nullhomotopic loop in the interior of a compact meridian annulus
bounds a marked embedded disk wholly inside the same open height interval. -/
theorem meridian_disk_of_planar_jordan
    (jordan : ∀ g : C(Square,Plane), Injective g → ∃ e : Plane ≃ₜ Plane, e '' sphere 0 1 = range g)
    (w : C(Square,unitInterval × Square)) (wi : Injective w) (wn : w.Nullhomotopic)
    (wh : ∀ z, (w z).1.val ∈ Ioo (0 : ℝ) 1) :
    Nonempty (MeridianDisk w) := by
  let f := includeMeridian.comp w
  have fi : Injective f := includeMeridian_injective.comp wi
  obtain ⟨g,hg⟩ := annulus_lift f (wn.comp_right includeMeridian)
  have gi : Injective g := fun _ _ h => fi ((hg _).symm.trans ((congrArg planeToAnnulus h).trans (hg _)))
  obtain ⟨e,he⟩ := jordan g gi
  obtain ⟨d,di,db,dr,qi⟩ := disk_with_lifted_image planeToAnnulus annulus_period f fi g hg e he
  let B := e '' closedBall (0:Plane) 1
  have hc : IsCompact B := (isCompact_closedBall _ _).image e.continuous
  have hn : B.Nonempty := (nonempty_closedBall.mpr zero_le_one).image e
  have hr : frontier B = range g := by
    rw [show B = e '' closedBall 0 1 from rfl, ← e.image_frontier,frontier_closedBall _ one_ne_zero,he]
  have bh := heights_of_compact_frontier hc hn (a:=0) (b:=1) (by
    rw [hr]
    rintro _ ⟨z,rfl⟩
    exact (show (g z).1 = (w z).1.val from congrArg (Prod.fst (α := ℝ) (β := Square)) (hg z)) ▸ wh z)
  have dh (z : CellDisk Plane) : (d z).1 ∈ Ioo (0 : ℝ) 1 := by
    have hz := mem_range_self (f:=d) z
    rw [dr] at hz
    obtain ⟨y,hy,hyz⟩ := hz
    rw [←hyz]
    exact bh y hy
  let t : C(CellDisk Plane,unitInterval) := ⟨fun z => ⟨(d z).1,⟨(dh z).1.le,(dh z).2.le⟩⟩,
    (continuous_fst.comp d.continuous).subtype_mk _⟩
  let D := t.prodMk (ContinuousMap.snd.comp d)
  have DE (z) : includeMeridian (D z) = d z := rfl
  have hD : range (includeMeridian.comp D) = planeToAnnulus '' B := dr
  have hf : frontier (range (includeMeridian.comp D)) = range f := by
    rw [hD,frontier_compact_image planeToAnnulus planeToAnnulus_open
      planeToAnnulus_locallyInjective hc qi,hr,←range_comp]
    exact congrArg range (funext hg)
  let F := planeToAnnulus.comp (e : C(Plane,Plane))
  have Fi : InjOn F (closedBall (0:Plane) 1) := fun _ hx _ hy h => e.injective
    (qi (mem_image_of_mem e hx) (mem_image_of_mem e hy) h)
  have Fo : IsOpenMap F := by
    intro U hU
    change IsOpen ((planeToAnnulus ∘ e) '' U)
    rw [image_comp]
    exact planeToAnnulus_open _ (e.isOpenMap _ hU)
  have Fl : IsLocallyInjective F := by
    change IsLocallyInjective (planeToAnnulus ∘ (e : Plane → Plane))
    exact planeToAnnulus_locallyInjective.comp_right (g := (e : Plane → Plane)) e.continuous e.injective
  let : ConnectedSpace Square :=
    Submission.Lib.RoundTubeGeometry.squareAngle.connectedSpace_iff.mpr inferInstance
  have extD := preconnected_disk_exterior F Fo Fl Fi
  have er : range (includeMeridian.comp D) = F '' closedBall (0:Plane) 1 :=
    hD.trans (image_image planeToAnnulus e _)
  exact ⟨⟨D,fun x y h => di ((DE x).symm.trans ((congrArg includeMeridian h).trans (DE y))),
    fun z => includeMeridian_injective (db z),dh,hf,er.symm ▸ extD⟩⟩

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves
