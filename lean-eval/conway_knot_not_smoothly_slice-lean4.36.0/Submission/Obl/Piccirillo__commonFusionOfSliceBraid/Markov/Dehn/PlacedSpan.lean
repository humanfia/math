import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.ParameterFrame
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.ProtectedSpan
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.DiskDescent.Source.PlacedDoublePolygons
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.DiskDescent.Source.InnermostDoubleCap
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Meridian.PartialSelection

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower

open Set Function Topology Geometry LeanEval.KnotTheory Lib.PolyhedralRegions
open Submission.Obl.Piccirillo__commonFusionOfSliceBraid.DiskDescent.Source

theorem DoubleCoverStep.at_most_two {X : Type} [TopologicalSpace X] {f : C(X,R3)} {L : LiftedDisk f} (S : DoubleCoverStep L)
    (a b c : S.space) (ab : S.down a = S.down b) (ac : S.down a = S.down c) : a = b ∨ a = c ∨ b = c := by
  let T := S.cover ⁻¹' {S.cover a}
  obtain ⟨u,v,_,eq⟩ := Set.ncard_eq_two.mp (show T.ncard = 2 from S.twoSheets _)
  have fiber (x : S.space) (hx : S.down a = S.down x) : x = u ∨ x = v := by
    have mem : x ∈ T := (Subtype.ext hx : S.cover a = S.cover x).symm
    simpa only [eq,mem_insert_iff,mem_singleton_iff] using mem
  rcases fiber a rfl with ha|ha <;> rcases fiber b ab with hb|hb <;> rcases fiber c ac with hc|hc <;> simp [ha,hb,hc]

/-- The lower projection of a placed upper disk, retaining its actual
cover lift, its affine mesh and the open constraints at every double point. -/
structure PlacedSpan {D B U : Set R3} {h : R3 ≃ₜ R3} {A : PreparedMeridian D B U h}
    {L : LiftedDisk (A.flatDisk.restrict D)} (S : DoubleCoverStep L) (W : Set L.ambient) where
  mesh : SimplicialComplex ℝ R3
  finite : mesh.faces.Finite
  space : mesh.space = D
  lift : R3 → S.space
  continuous : ContinuousOn lift D
  embedded : InjOn lift D
  within : ∀ x ∈ D, S.down (lift x) ∈ W ∧ S.next.projection (lift x) ∈ A.side
  fixed : ∀ x : D, x.val ∈ frontier B → lift x.val = S.lift x
  affine : ∀ s ∈ mesh.faces, ∃ M : R3 →ᵃ[ℝ] R3, EqOn (S.next.projection ∘ lift) M (sourceHull s)
  diagram : CrossingDiagram mesh (S.down ∘ lift)
  general : ∀ e : CrossingPair mesh (S.down ∘ lift), ∀ u : Finset R3, u ⊆ e.s ∪ e.t → u.card ≤ 4 →
    AffineIndependent ℝ (fun v : u => S.next.projection (lift v))
  clear : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → S.down (lift x) = S.down (lift y) →
    x ∉ frontier B ∧ S.next.projection (lift x) ∈ interior A.side

theorem protected_placement {D B U : Set R3} {h : R3 ≃ₜ R3} {A : PreparedMeridian D B U h}
    {L : LiftedDisk (A.flatDisk.restrict D)} {S : DoubleCoverStep L} {W : Set L.ambient}
    (P : ProtectedSpan S W) (H : MeridianFrame D B) (hd : IsCompact D) (cuts : HasCutPlanes D) :
    Nonempty (PlacedSpan S W) := by
  classical
  let := S.hausdorff
  let := L.hausdorff
  obtain ⟨a,ha⟩ := A.domainNonempty
  let f (x : R3) : S.space := if hx : x ∈ D then (P.chart ⟨x,hx⟩).val else (P.chart ⟨a,ha⟩).val
  have read (x : D) : f x.val = (P.chart x).val := by simp [f,x.property]
  have cf : ContinuousOn f D := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtype_val.comp P.chart.continuous).congr (fun x => (read x).symm))
  have inj : InjOn f D := by
    intro x hx y hy eq
    exact congrArg Subtype.val (P.chart.injective (Subtype.ext ((read ⟨x,hx⟩).symm.trans (eq.trans (read ⟨y,hy⟩)))))
  obtain ⟨F,pieces⟩ := P.formulas
  have motion := Meridian.displacement_of_selection hd cuts (S.next.projection ∘ f) (S.next.projection.continuous.comp_continuousOn cf) F (by
    intro x hx
    obtain ⟨M,hm,eq⟩ := pieces ⟨x,hx⟩
    exact ⟨M,hm,(congrArg S.next.projection (read ⟨x,hx⟩)).trans eq⟩)
  obtain ⟨K,fin,space,aff,_⟩ := motion.triangulation hd cuts (fun _ : Unit => D) (fun _ => Subset.rfl) (fun _ => cuts)
  subst D
  let c := H.coords (K := K) rfl
  have plane : c.project '' K.space = H.triangle := H.projected
  have reg : closure (interior (c.project '' K.space)) = c.project '' K.space := plane.symm ▸ H.regular
  let R := Subtype.val '' P.mark
  have cr : IsCompact R := P.compactMark.image continuous_subtype_val
  have rim (x : R3) (hx : x ∈ K.space) (off : c.project x ∉ interior (c.project '' K.space)) : x ∈ R := by
    refine ⟨⟨x,hx⟩,?_,rfl⟩
    exact interior_subset (P.rim _ ((H.rim_iff hx).mpr
      ⟨subset_closure (H.projected.subset (mem_image_of_mem H.project hx)),fun h => off (plane.symm ▸ h)⟩))
  have clean (x : R3) (hx : x ∈ R) (y : R3) (hy : y ∈ K.space) (eq : S.down (f x) = S.down (f y)) : x = y := by
    obtain ⟨z,hz,rfl⟩ := hx
    exact congrArg Subtype.val (P.clean z hz ⟨y,hy⟩
      ((congrArg S.down (read z)).symm.trans (eq.trans (congrArg S.down (read ⟨y,hy⟩)))))
  have dl : IsLocalHomeomorph S.down := S.openNeighborhood.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp S.covering.isLocalHomeomorph
  obtain ⟨J,g,V,M,finite,equal,cg,ig,graph,_,cover,stay,form,generic,_,_⟩ :=
    place_double_polygons S.down dl S.at_most_two L.projection L.localProjection K fin c reg f cf inj aff cr rim clean
      P.allowed P.openAllowed (fun x => (congrArg (fun y : S.space => (x,y)) (read x)).symm ▸ P.graph x)
  have stationary (x : K.space) (hx : x ∈ P.mark) : g x.val = (P.chart x).val :=
    (stay ⟨x.property,cover (mem_image_of_mem _ hx)⟩).trans (read x)
  have keep := P.placement (fun x => g x.val) graph stationary
  have good : closure (interior ((H.coords equal).project '' J.space)) = (H.coords equal).project '' J.space := by
    change closure (interior (H.project '' J.space)) = H.project '' J.space
    rw [equal,H.projected,H.regular]
  have pure := (H.coords equal).triangles_cover finite good
  refine ⟨⟨J,finite,equal,g,cg,ig,fun x hx => ⟨(keep ⟨x,hx⟩).1,(keep ⟨x,hx⟩).2.1⟩,?_,form,M,fun e => (generic e).2,?_⟩⟩
  · intro x hx
    exact (stationary x (interior_subset (P.rim x hx))).trans (P.fixed x hx)
  · intro x hx y hy ne eq
    obtain ⟨s,hs,sc,xs⟩ := pure x (equal.symm.subset hx)
    obtain ⟨t,ht,tc,yt⟩ := pure y (equal.symm.subset hy)
    let e : CrossingPair J (S.down ∘ g) := ⟨s,t,hs,ht,sc,tc,⟨(x,y),xs,yt,ne,eq⟩⟩
    have off : (⟨x,hx⟩ : K.space) ∉ P.mark := fun hin => Set.disjoint_left.mp (generic e).1 xs (cover (mem_image_of_mem _ hin))
    refine ⟨fun hr => off (interior_subset (P.rim _ hr)),?_⟩
    by_contra outside
    exact off (interior_subset ((keep ⟨x,hx⟩).2.2 ⟨subset_closure (keep ⟨x,hx⟩).2.1,outside⟩))

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower
