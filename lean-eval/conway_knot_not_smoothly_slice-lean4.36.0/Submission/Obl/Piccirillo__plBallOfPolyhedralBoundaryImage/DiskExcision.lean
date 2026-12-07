-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/DiskExcision.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.DiskWelding
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.TrianglePolygon
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.PolyhedralExcision

noncomputable section
open Set Topology Geometry LeanEval.KnotTheory Submission.Lib.PolyhedralPairs Submission.Lib.PolyhedralTorus
open Submission.Obl.Piccirillo__collarTriangulatedRegion
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

/-- Change the model tetrahedron of an intrinsic ball chart. -/
theorem change_ball_model (s t : AffineBasis (Fin 4) ℝ R3) :
    ∃ d : solid s ≃ₜ solid t, ChartFormulas d := by
  let A : R3 →ᵃ[ℝ] R3 := ∑ i, (LinearMap.toSpanSingleton ℝ R3 (t i)).toAffineMap.comp (s.coord i)
  have hv (i : Fin 4) : A (s i) = t i := by
    fin_cases i <;> simp [A,Fin.sum_univ_four,s.coord_apply]
  have hspan : range t ⊆ (A.range : Set R3) := fun _ ⟨i,hi⟩ => ⟨s i,(hv i).trans hi⟩
  have htop : A.range = ⊤ := top_unique ((congrArg (· ≤ A.range) t.tot).mp (affineSpan_le.mpr hspan))
  have hsur := A.range_eq_top_iff_surjective.mp htop
  have hi := A.linear_injective_iff.mp (LinearMap.injective_iff_surjective.mpr (A.linear_surjective_iff.mpr hsur))
  have him : A '' solid s = solid t := by
    change A '' convexHull ℝ (range s) = convexHull ℝ (range t)
    rw [A.image_convexHull,← range_comp,show (A ∘ s) = t from funext hv]
  let d := compactImageChart ((finite_range s).isCompact_convexHull ℝ) A
    A.continuous_of_finiteDimensional.continuousOn hi.injOn him
  exact ⟨d,.of_ambient (.affine A) (fun _ => rfl)⟩

/-- Parametrize any embedded disk in the boundary of an unmarked ball by its
entire specified triangular face map. -/
theorem mark_ball_facet (s : AffineBasis (Fin 4) ℝ R3) {B D : Set R3} (q : solid s ≃ₜ B)
    (hq : HasAffineFormulas q (solid s)) (b : AffineBasis (Fin 3) ℝ DiskPlane)
    (hD : D ⊆ frontier B) (d : convexHull ℝ (range b) ≃ₜ D) (hd : ChartFormulas d) :
    ∃ g : solid (Pyramid.basis b) ≃ₜ B, HasAffineFormulas g (solid (Pyramid.basis b)) ∧
      ∀ x : convexHull ℝ (range b), (g ⟨linkLift x.val,(FacetRoof.base_mem b _).mpr x.2⟩).val = (d x).val := by
  let p := Pyramid.basis b
  obtain ⟨v,hv⟩ := change_ball_model p s
  obtain ⟨F,hF⟩ := hq
  obtain ⟨G,hG⟩ := hv.trans (show ChartFormulas q from ⟨F,fun x => hF x x.2⟩)
  let C := convexHull ℝ (range b)
  let K := linkLift '' C
  have hK : K ⊆ frontier (solid p) := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨subset_closure ((FacetRoof.base_mem b x).mpr hx),fun h => ?_⟩
    have hn := ((congrArg (linkLift x ∈ ·) p.interior_convexHull).mp h : ∀ i, 0 < p.coord i (linkLift x)) 0
    rw [Pyramid.height_coord] at hn
    exact (lt_irrefl (0:ℝ)) (by simpa only [show linkLift x 2 = 1 from rfl,sub_self] using hn)
  have hi : Function.Injective linkLift := fun x y he =>
    calc x = (FacetRoof.coords b (linkLift x)).1 := (congrArg Prod.fst (FacetRoof.coords_base b x)).symm
         _ = (FacetRoof.coords b (linkLift y)).1 := congrArg (fun w => (FacetRoof.coords b w).1) he
         _ = y := congrArg Prod.fst (FacetRoof.coords_base b y)
  let k := compactImageChart ((finite_range b).isCompact_convexHull ℝ) linkLift
    Pyramid.lift.continuous_of_finiteDimensional.continuousOn hi.injOn (rfl : linkLift '' C = K)
  have hk : ChartFormulas k := .of_ambient (.affine Pyramid.lift) (fun _ => rfl)
  let J := trianglePolygon b
  let a : J.closedRegion ≃ₜ C := Homeomorph.setCongr (trianglePolygon_region b)
  have ha : ChartFormulas a := .of_ambient Formulas.id (fun _ => rfl)
  obtain ⟨g,hg,he⟩ := mark_ball_disk p (v.trans q) ⟨G,fun x _ => hG x⟩
    J hK hD (a.trans k) (a.trans d) (ha.trans hk) (ha.trans hd)
  refine ⟨g,hg,fun x => ?_⟩
  let y : J.closedRegion := ⟨x.val,(trianglePolygon_region b).symm.subset x.2⟩
  exact he y

/-- Glue or excise an unmarked PL ball along an embedded PL disk in the boundary
of a compact regular polyhedron. No alignment of the initial ball chart with the
attaching disk is required. The equivalence fixes the rest of the frontier. -/
theorem excise_along_disk {E B : Set R3} (hc : IsCompact E) (hr : closure (interior E) = E)
    (K : SimplicialComplex ℝ R3) (hK : K.faces.Finite) (hs : K.space = frontier E)
    (hm : Nonempty (ChartedSpace DiskPlane (frontier E)))
    (s : AffineBasis (Fin 4) ℝ R3) (q : solid s ≃ₜ B) (hq : HasAffineFormulas q (solid s))
    (b : AffineBasis (Fin 3) ℝ DiskPlane) (d : convexHull ℝ (range b) ≃ₜ (E ∩ B : Set R3))
    (hd : ChartFormulas d) (hDE : E ∩ B ⊆ frontier E) (hDB : E ∩ B ⊆ frontier B) :
    ∃ g : E ≃ₜ (E ∪ B : Set R3), HasAffineFormulas g E ∧ HasAffineFormulas g.symm (E ∪ B) ∧
      ∀ x : E, x.val ∈ frontier E \ B → (g x).val = x.val := by
  obtain ⟨g,hg,hbase⟩ := mark_ball_facet s q hq b hDB d hd
  apply polyhedral_ball_excision hc hr K hK hs hm b g hg hDE
  intro x
  let C := convexHull ℝ (range b)
  let i (z : C) : solid (Pyramid.basis b) := ⟨linkLift z.val,(FacetRoof.base_mem b _).mpr z.2⟩
  constructor
  · intro hx
    let y : (E ∩ B : Set R3) := ⟨(g x).val,hx,(g x).2⟩
    let z := d.symm y
    have he : i z = x := g.injective (Subtype.ext ((hbase z).trans (congrArg Subtype.val (d.apply_symm_apply y))))
    exact he ▸ congrArg Prod.snd (FacetRoof.coords_base b z.val)
  · intro hh
    let z : C := ⟨(FacetRoof.coords b x.val).1,FacetRoof.foot_mem b x⟩
    have he : i z = x := Subtype.ext ((FacetRoof.coords b).injective ((FacetRoof.coords_base b z.val).trans
      (Prod.ext rfl hh.symm)))
    exact he ▸ (hbase z).symm ▸ (d z).2.1

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
