-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/PlaneLifts.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Collar
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.CutBalls
import Submission.Lib.RoundTubeGeometry.Square
import Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.Characters

/-! A disk in the plane cover of the torus projects injectively as soon as
its boundary does. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves

open Set Function Metric Topology Submission.Lib.SquareTubeGeometry

private def dot (v z : Plane) : ℝ := v.1*z.1 + v.2*z.2

private theorem dot_self_pos {v : Plane} (hv : v ≠ 0) : 0 < dot v v := by
  by_cases h : v.1 = 0
  · have h' : v.2 ≠ 0 := fun h' => hv (Prod.ext h h')
    simpa [dot,h] using mul_self_pos.mpr h'
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg v.2)

private theorem frontier_escapes {D : Set Plane} (hc : IsCompact D) (hn : D.Nonempty)
    {v : Plane} (hv : v ≠ 0) : ∃ z ∈ frontier D, z+v ∉ D := by
  have hdot : Continuous (dot v) := by unfold dot; fun_prop
  obtain ⟨z,hz,hm⟩ := hc.exists_isMaxOn hn hdot.continuousOn
  have inc {t : ℝ} (ht : 0 < t) : dot v z < dot v (z+t • v) := by
    have he : dot v (z+t • v) = dot v z + t*dot v v := by
      change v.1*(z.1+t*v.1)+v.2*(z.2+t*v.2) = _ + t * _
      dsimp [dot]; ring
    rw [he]
    exact lt_add_of_pos_right _ (mul_pos ht (dot_self_pos hv))
  have out {t : ℝ} (ht : 0 < t) : z+t • v ∉ D := fun h => (inc ht).not_ge (hm h)
  refine ⟨z, ⟨subset_closure hz, ?_⟩, by simpa using out (t := 1) one_pos⟩
  intro hi
  let f (t : ℝ) := z + t • v
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hz' : (0:ℝ) ∈ f ⁻¹' interior D := by simpa [f] using hi
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage hf) _ hz'
  have hhalf : 0 < δ/2 := half_pos hδ
  apply out hhalf
  apply interior_subset (hsub _)
  simpa [Real.dist_eq,abs_of_pos hδ] using half_lt_self hδ

private theorem connected_outside {X : Type*} [TopologicalSpace X] {K D : Set X}
    (hc : IsPreconnected K) (hf : Disjoint K (frontier D)) (out : (K \ D).Nonempty) : K ⊆ Dᶜ := by
  have sides : K ⊆ interior D ∨ K ⊆ interior Dᶜ := by
    apply hc.subset_or_subset isOpen_interior isOpen_interior
      (disjoint_left.mpr (fun _ h hi => (interior_subset (s := Dᶜ) hi) (interior_subset h)))
    rw [← compl_frontier_eq_union_interior]
    exact disjoint_left.mp hf
  obtain ⟨x,hx,ho⟩ := out
  exact (sides.resolve_left (fun h => ho (interior_subset (h hx)))).trans interior_subset

/-- Two distinct translates of a compact connected planar region with
connected boundary are disjoint whenever their boundaries are disjoint. -/
theorem disjoint_translates_of_boundaries {D : Set Plane} (hc : IsCompact D) (hD : IsConnected D)
    (hb : IsPreconnected (frontier D)) {v : Plane} (hv : v ≠ 0)
    (hf : ∀ x ∈ frontier D, x+v ∉ frontier D) : ∀ x ∈ D, x+v ∉ D := by
  have side {w : Plane} (hw : w ≠ 0) (hh : ∀ x ∈ frontier D, x+w ∉ frontier D) :
      ∀ x ∈ frontier D, x+w ∉ D := by
    let f (x : Plane) := x+w
    have hpc := hb.image f (continuous_id.add continuous_const).continuousOn
    have dis : Disjoint (f '' frontier D) (frontier D) :=
      disjoint_left.mpr (by rintro _ ⟨x,hx,rfl⟩; exact hh x hx)
    obtain ⟨a,ha,ho⟩ := frontier_escapes hc hD.nonempty hw
    have hout := connected_outside hpc dis ⟨f a,mem_image_of_mem _ ha,ho⟩
    exact fun x hx => hout (mem_image_of_mem f hx)
  have hi := side hv hf
  have hneg (x : Plane) (hx : x ∈ frontier D) : x + -v ∉ D := by
    apply side (neg_ne_zero.mpr hv) _ x hx
    intro z hz he
    exact hf _ he (by simpa using hz)
  let f (x : Plane) := x+v
  have hdis : Disjoint (f '' D) (frontier D) := disjoint_left.mpr (by
    rintro _ ⟨x,hx,rfl⟩ he
    exact hneg _ he (by simpa [f] using hx))
  obtain ⟨a,ha,_⟩ := frontier_escapes hc hD.nonempty hv
  have hout := connected_outside (hD.isPreconnected.image f (continuous_id.add continuous_const).continuousOn)
    hdis ⟨f a,mem_image_of_mem _ (hc.isClosed.frontier_subset ha),hi a ha⟩
  exact fun x hx => hout (mem_image_of_mem f hx)

/-- Quotient the two real coordinates by the angular periods. -/
def planeToTorus : C(Plane,Torus) :=
  let e := Submission.Lib.RoundTubeGeometry.squareAngle
  ((e.symm.prodCongr e.symm : (Circle × Circle) ≃ₜ Torus) : C(_, _)).comp
    Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.torusExp

private theorem period_of_eq {x y : Plane} (he : planeToTorus x = planeToTorus y)
    (z : Plane) : planeToTorus (z+(y-x)) = planeToTorus z := by
  let e := Submission.Lib.RoundTubeGeometry.squareAngle
  let q := Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.torusExp
  have hq : q x = q y := (e.symm.prodCongr e.symm).injective he
  have h₁ : Circle.exp x.1 = Circle.exp y.1 := congrArg Prod.fst hq
  have h₂ : Circle.exp x.2 = Circle.exp y.2 := congrArg Prod.snd hq
  apply congrArg (e.symm.prodCongr e.symm)
  apply Prod.ext
  · change Circle.exp (z.1+(y.1-x.1)) = Circle.exp z.1
    simp [sub_eq_add_neg,Circle.exp_add,←h₁]
  · change Circle.exp (z.2+(y.2-x.2)) = Circle.exp z.2
    simp [sub_eq_add_neg,Circle.exp_add,←h₂]

/-- A quotient by translation periods is injective on a compact connected
planar region as soon as it is injective on its connected frontier. -/
theorem periodic_projection_injOn_of_frontier {Y : Type*} (q : Plane → Y)
    (period : ∀ {x y}, q x = q y → ∀ z, q (z+(y-x)) = q z) {D : Set Plane} (hc : IsCompact D) (hD : IsConnected D)
    (hb : IsPreconnected (frontier D)) (hi : InjOn q (frontier D)) :
    InjOn q D := by
  intro x hx y hy h
  by_contra hne
  have hv : y-x ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hf (z : Plane) (hz : z ∈ frontier D) (he : z+(y-x) ∈ frontier D) : False := by
    have heq := hi he hz (period h z)
    exact hv (add_eq_left.mp heq)
  exact disjoint_translates_of_boundaries hc hD hb hv hf x hx (by simpa using hy)

/-- Compact connected planar disk regions with embedded projected boundary
descend without any additional interior identifications. -/
theorem planeToTorus_injOn_of_frontier {D : Set Plane} (hc : IsCompact D) (hD : IsConnected D)
    (hb : IsPreconnected (frontier D)) (hi : InjOn planeToTorus (frontier D)) :
    InjOn planeToTorus D :=
  periodic_projection_injOn_of_frontier planeToTorus period_of_eq hc hD hb hi

theorem circle_log_of_nullhomotopic {A : Type*} [TopologicalSpace A] (f : C(A,Circle))
    (hn : f.Nullhomotopic) : ∃ g : C(A,ℝ), ∀ a, Circle.exp (g a) = f a := by
  obtain ⟨z,hz⟩ := hn
  have h₀ : (ContinuousMap.const A 1).Homotopic (ContinuousMap.const A z) :=
    ⟨(PathConnectedSpace.somePath 1 z).toHomotopyConst⟩
  exact Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.exists_log_of_nullhomotopic
    f (h₀.trans hz.symm)

/-- Lift a nullhomotopic torus curve to a closed curve in its plane cover. -/
theorem plane_lift_of_nullhomotopic {A : Type*} [TopologicalSpace A] (f : C(A,Torus))
    (hn : f.Nullhomotopic) : ∃ g : C(A,Plane), ∀ a, planeToTorus (g a) = f a := by
  let e := Submission.Lib.RoundTubeGeometry.squareAngle
  let p : C(Torus,Circle) := (e : C(Square,Circle)).comp .fst
  let q : C(Torus,Circle) := (e : C(Square,Circle)).comp .snd
  obtain ⟨g,hg⟩ := circle_log_of_nullhomotopic (p.comp f) (hn.comp_right p)
  obtain ⟨k,hk⟩ := circle_log_of_nullhomotopic (q.comp f) (hn.comp_right q)
  refine ⟨g.prodMk k,fun a => Prod.ext ?_ ?_⟩
  · change e.symm (Circle.exp (g a)) = (f a).1
    rw [hg]; exact e.symm_apply_apply _
  · change e.symm (Circle.exp (k a)) = (f a).2
    rw [hk]; exact e.symm_apply_apply _

/-- In a quotient by translations, the filled disk of a lifted embedded
curve descends with its prescribed boundary parametrization. -/
theorem disk_with_lifted_image {Y : Type*} [TopologicalSpace Y] (q : C(Plane,Y))
    (period : ∀ {x y}, q x = q y → ∀ z, q (z+(y-x)) = q z) (f : C(Square,Y)) (hf : Injective f)
    (g : C(Square,Plane)) (lifted : ∀ z, q (g z) = f z)
    (e : Plane ≃ₜ Plane) (he : e '' (sphere 0 1) = range g) :
    ∃ d : C(CellDisk Plane,Y), Injective d ∧
      (∀ z : Square, d ⟨z.val,sphere_subset_closedBall z.2⟩ = f z) ∧
      range d = q '' (e '' closedBall 0 1) ∧ InjOn q (e '' closedBall 0 1) := by
  let : Nonempty (CellSphere Plane) := ⟨⟨(1,0),by simp [Prod.norm_def]⟩⟩
  let B := e '' closedBall (0:Plane) 1
  have hB : IsCompact B := (isCompact_closedBall _ _).image e.continuous
  have hconn : IsConnected B := (isConnected_closedBall zero_le_one).image _ e.continuous.continuousOn
  have hr : frontier B = range g := by
    rw [show B = e '' closedBall 0 1 from rfl, ← e.image_frontier,frontier_closedBall _ one_ne_zero,he]
  have hs := isPreconnected_univ.image Submission.Lib.RoundTubeGeometry.squareAngle.symm
    Submission.Lib.RoundTubeGeometry.squareAngle.symm.continuous.continuousOn
  rw [image_univ,Submission.Lib.RoundTubeGeometry.squareAngle.symm.surjective.range_eq] at hs
  have hb : IsPreconnected (frontier B) := by simpa [hr] using hs.image g g.continuous.continuousOn
  have hi : InjOn q B := periodic_projection_injOn_of_frontier q period hB hconn hb (by
    rw [hr]
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ h
    exact congrArg g (hf ((lifted u).symm.trans (h.trans (lifted v)))))
  have gi : Injective g := fun u v h => hf ((lifted u).symm.trans
    ((congrArg q h).trans (lifted v)))
  let a := (g.continuous.isClosedEmbedding gi).isEmbedding.toHomeomorph
  let b := (e.image (sphere 0 1)).trans (Homeomorph.setCongr he)
  let k := a.trans b.symm
  have hval (z : Square) : e (k z).val = g z := congrArg Subtype.val (b.apply_symm_apply (a z))
  obtain ⟨w,hw⟩ := extend_wall k
  let d := q.comp ((e : C(Plane,Plane)).comp ((ContinuousMap.subtypeVal _).comp
    (w : C(CellDisk Plane,CellDisk Plane))))
  have memB (z : CellDisk Plane) : e (w z).val ∈ B := mem_image_of_mem _ (w z).2
  refine ⟨d,fun u v h => w.injective (Subtype.ext (e.injective (hi (memB u) (memB v) h))),
    fun z => ?_, ?_, hi⟩
  · change q (e (w ⟨z.val,sphere_subset_closedBall z.2⟩).val) = f z
    rw [hw,hval,lifted]
  · ext p
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨e (w z).val,memB z,rfl⟩
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      refine ⟨w.symm ⟨z,hz⟩,?_⟩
      change q (e (w (w.symm ⟨z,hz⟩)).val) = _
      rw [w.apply_symm_apply]

/-- The compact lifted disk and its marked boundary, for the torus quotient. -/
theorem torus_disk_with_lifted_image (f : C(Square,Torus)) (hf : Injective f)
    (g : C(Square,Plane)) (lifted : ∀ z, planeToTorus (g z) = f z)
    (e : Plane ≃ₜ Plane) (he : e '' (sphere 0 1) = range g) :
    ∃ d : C(CellDisk Plane,Torus), Injective d ∧
      (∀ z : Square, d ⟨z.val,sphere_subset_closedBall z.2⟩ = f z) ∧
      range d = planeToTorus '' (e '' closedBall 0 1) ∧ InjOn planeToTorus (e '' closedBall 0 1) :=
  disk_with_lifted_image planeToTorus period_of_eq f hf g lifted e he

/-- An embedded lift straightened in the plane gives a parametrized partner
disk on the torus. -/
theorem torus_disk_of_plane_straightening (f : C(Square,Torus)) (hf : Injective f)
    (g : C(Square,Plane)) (lifted : ∀ z, planeToTorus (g z) = f z)
    (e : Plane ≃ₜ Plane) (he : e '' (sphere 0 1) = range g) :
    ∃ d : C(CellDisk Plane,Torus), Injective d ∧
      ∀ z : Square, d ⟨z.val,sphere_subset_closedBall z.2⟩ = f z := by
  obtain ⟨d,hd,hb,_,_⟩ := torus_disk_with_lifted_image f hf g lifted e he
  exact ⟨d,hd,hb⟩

/-- A planar Jordan straightening theorem supplies all embedded partner
disks needed on a torus for the innermost-circle argument. -/
theorem torus_disk_of_planar_jordan
    (jordan : ∀ g : C(Square,Plane), Injective g → ∃ e : Plane ≃ₜ Plane, e '' sphere 0 1 = range g)
    (f : C(Square,Torus)) (hf : Injective f) (hn : f.Nullhomotopic) :
    ∃ d : C(CellDisk Plane,Torus), Injective d ∧
      ∀ z : Square, d ⟨z.val,sphere_subset_closedBall z.2⟩ = f z := by
  obtain ⟨g,hg⟩ := plane_lift_of_nullhomotopic f hn
  obtain ⟨e,he⟩ := jordan g (fun u v h => hf ((hg u).symm.trans
    ((congrArg planeToTorus h).trans (hg v))))
  exact torus_disk_of_plane_straightening f hf g hg e he

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves
