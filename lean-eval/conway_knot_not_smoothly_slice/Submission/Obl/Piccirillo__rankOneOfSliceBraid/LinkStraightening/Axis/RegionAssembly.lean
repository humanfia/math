-- Adapted from this LOT tree, o154 at 3c63de7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/RegionAssembly.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.PhysicalTile
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.RegionSeams
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.ExposedRim
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Arcs.PolygonalTiles
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SeamAssembly
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.ExposedRectangle
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.ChartedLevels

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SurfaceCuts

open Set Geometry SimpleGraph LeanEval.KnotTheory TileExchange BallPlaneFrame
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh)
open Submission.Obl.Piccirillo__collarTriangulatedRegion

variable {K : Mesh} {n : ℕ} (D : SurfaceCuts K n)

private theorem seam_belongs {r : D.Region} {g : D.GluedSeam} {b : Bool} {t : D.Tile}
    (member : D.region t = r) (eq : D.side g b = t) : Sum.inr g ∈ r.supp := by
  subst t
  have mp : Sum.inl (D.side g b) ∈ r.supp := member
  exact r.mem_supp_of_adj_mem_supp mp ((seamIncidence_adj_iff D.side).mpr ⟨g,b,Or.inl ⟨rfl,rfl⟩⟩)

theorem region_assembly (fin : K.faces.Finite) {r : D.Region} (tree : r.toSimpleGraph.IsTree)
    (common : D.intersectsAlongSeams r) :
    ∃ A : Assembly (SeamPieces r), (A.graph.induce univ).IsTree ∧
      (∀ t, A.tile t = D.physicalTile t.val) ∧ A.rim univ = D.exposed r := by
  classical
  let := finite_coarse_edges fin
  let := finite_coarse_triangles fin
  let side := componentSeamSide r
  let closed (g : ComponentSeams r) := D.closedSeam g.val.1.val g.val.2
  let opened (g : ComponentSeams r) := D.seam g.val.1.val g.val.2
  let tile (p : SeamPieces r) := D.physicalTile p.val
  have different (g : ComponentSeams r) : side g false ≠ side g true :=
    fun eq => D.side_distinct g.val (congrArg Subtype.val eq)
  obtain ⟨ac,unique⟩ := seamPairGraph_of_tree_component D.side_distinct r tree
  have sides (g : ComponentSeams r) (b : Bool) : (tile (side g b)).HasSide (closed g) (opened g) :=
    D.physicalTile_seam_side _ _ (bothPages g.val.1 b)
  have touches (p q : SeamPieces r) (diff : p ≠ q) (x : R3) (hit : x ∈ (tile p).body ∩ (tile q).body) :
      ∃ g : ComponentSeams r, s(side g false,side g true) = s(p,q) ∧ x ∈ closed g := by
    obtain ⟨g,eq,hx⟩ := common p.val q.val p.property q.property (fun e => diff (Subtype.ext e)) x hit
    rcases Sym2.eq_iff.mp eq with h | h
    · let g' : ComponentSeams r := ⟨g,D.seam_belongs p.property h.1⟩
      exact ⟨g',Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h.1,Subtype.ext h.2⟩),hx⟩
    · let g' : ComponentSeams r := ⟨g,D.seam_belongs q.property h.1⟩
      exact ⟨g',Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h.1,Subtype.ext h.2⟩),hx⟩
  let A := assembleSeams side tile closed opened different unique sides touches
  refine ⟨A,(seamPairGraph side).induceUnivIso.isTree_iff.mpr ac,fun _ => rfl,?_⟩
  change (assembleSeams side tile closed opened different unique sides touches).rim univ = _
  rw [assembleSeams_rim_univ]
  ext x
  constructor
  · rintro ⟨p,hp,off⟩
    refine ⟨p.val,p.property,hp,fun g b eq => ?_⟩
    let g' : ComponentSeams r := ⟨g,D.seam_belongs p.property eq⟩
    exact off g' b (Subtype.ext eq)
  · rintro ⟨p,hr,hp,off⟩
    exact ⟨⟨p,hr⟩,hp,fun g b eq => off g.val b (congrArg Subtype.val eq)⟩

/-- Each crosscut contains an interior point away from all old edges. Distinct
selected tiles can only meet on those edges, so this point is a PL donor
whenever the full crosscut belongs to the assembled rim. -/
theorem rectangle_on_crosscut (fin : K.faces.Finite) {r : D.Region} (tree : r.toSimpleGraph.IsTree)
    (common : D.intersectsAlongSeams r)
    (i : Fin n) (on : D.path i '' Icc 0 1 ⊆ D.exposed r) :
    ∃ q : R3 ≃ₜ R3, q '' modelRectangle = D.exposed r ∧
      ∃ y ∈ D.path i '' Icc 0 1, PLAt q (q.symm y) := by
  classical
  let := finite_coarse_triangles fin
  let d := D.gaps i
  let j : Fin (d.cuts.card+1) := 0
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr (d.order.increasing j)
  let y := D.path i t
  have hy : y ∈ D.path i '' Icc 0 1 := mem_image_of_mem _ (d.order.closedGap_subset j (Ioo_subset_Icc_self ht))
  have free : y ∉ edgeSkeleton K := Set.disjoint_left.mp (d.open_arc j) (mem_image_of_mem _ ht)
  obtain ⟨A,atree,tiles,rim⟩ := D.region_assembly fin tree common
  have single (u : SeamPieces r) (_ : u ∈ (univ : Set (SeamPieces r))) (v : SeamPieces r)
      (_ : v ∈ (univ : Set (SeamPieces r))) (hu : y ∈ (A.tile u).body) (hv : y ∈ (A.tile v).body) : u = v := by
    by_contra ne
    rw [tiles] at hu hv
    obtain ⟨g,_,hit⟩ := common u.val v.val u.property v.property (fun e => ne (Subtype.ext e)) y ⟨hu,hv⟩
    exact free (g.1.val.hull_skeleton (D.closedSeam_hull _ _ hit))
  have charts (u : SeamPieces r) : AffineCharts (A.tile u).chart := by
    rw [tiles]
    let H := (faceChart u.val.1).frame
    exact ⟨Formulas.affine H.toAffineMap,Formulas.affine H.symm.toAffineMap⟩
  obtain ⟨q,im,donor⟩ := A.rectangle_at_exposed_point Set.finite_univ atree y (rim.symm ▸ on hy)
    single (fun u _ => (tiles u).symm ▸ ArcDissection.actual_tile_polygonal D u.val) (fun u _ => charts u)
  exact ⟨q,im.trans rim,y,hy,donor⟩

/-- The surface selection step supplies a tree component whose exposed rim
is the lower and upper crosscut joined by the two original polar connectors. -/
theorem charted_pair_of_region {h : R3 ≃ₜ R3} (S : MeasurableShell h) {n : ℕ}
    (m : MeasuredLevels S.marks S.mesh.space (polarMark h S.width) (fun y => ‖h.symm y‖)
      S.radius S.vertexRadii (1-S.width) 1 n) (cuts : SurfaceCuts S.mesh n)
    {i j : Fin n} (ij : i < j) (start : ∀ k, cuts.path k 0 = h (axialPoint (-(m.level k))))
    (endpt : ∀ k, cuts.path k 1 = h (axialPoint (m.level k)))
    (level : ∀ k, MapsTo (cuts.path k) (Icc 0 1) (m.K.space ∩ m.height ⁻¹' {m.level k}))
    (r : cuts.Region)
    (tree : r.toSimpleGraph.IsTree) (common : cuts.intersectsAlongSeams r)
    (rim : cuts.exposed r =
      polarRim h (m.level i) (m.level j) (cuts.path i '' Icc 0 1) (cuts.path j '' Icc 0 1)) :
    Nonempty (ChartedLevelPair S) := by
  obtain ⟨q,img,donor⟩ := cuts.rectangle_on_crosscut S.finite tree common i
    (rim.symm ▸ (fun _ hx => Or.inl (Or.inl hx)))
  obtain ⟨F,good⟩ := cuts.polygonal i
  exact ⟨⟨n,m,i,j,ij,cuts.path i,cuts.path j,cuts.continuous i,cuts.injective i,⟨F,fun x _ => good x⟩,
    start i,endpt i,endpt j,level i,level j,q,img.trans rim,donor⟩⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SurfaceCuts
