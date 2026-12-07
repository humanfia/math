-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/RoofDisks.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.DoublePyramid
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SphereFilling

open Set Topology LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)
noncomputable section
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.FacetRoof

def graphMap (g : RoofSpace ≃ₜ R3) (f : ModelPlane → ℝ) (z : ModelPlane) := g (z,f z)

theorem graph_mem (g : RoofSpace ≃ₜ R3) (f : ModelPlane → ℝ) (A : Set ModelPlane) (w : RoofSpace) :
    g w ∈ graphMap g f '' A ↔ w.1 ∈ A ∧ w.2 = f w.1 := by
  obtain ⟨z,t⟩ := w
  constructor
  · rintro ⟨y,hy,he⟩
    have h : (y,f y) = (z,t) := g.injective he
    exact ⟨congrArg Prod.fst h ▸ hy,(congrArg Prod.snd h).symm.trans (congrArg f (congrArg Prod.fst h))⟩
  · rintro ⟨hz,he⟩
    exact ⟨z,hz,congrArg g (Prod.ext rfl he.symm)⟩

theorem graph_disk (g : RoofSpace ≃ₜ R3) (hg : AffineCharts g) (J : PolygonalCircle)
    (f : ModelPlane → ℝ) (cf : Continuous f) (ff : Formulas f) :
    ∃ d : J.closedRegion ≃ₜ (graphMap g f '' J.closedRegion), ChartFormulas d ∧ ChartFormulas d.symm ∧
      ∀ x, (d x).val = graphMap g f x.val := by
  let v := graphMap g f
  have cv : Continuous v := g.continuous.comp (continuous_id.prodMk cf)
  have iv : Function.Injective v := fun x y he => congrArg Prod.fst (g.injective he)
  let d := compactImageChart J.isCompact_closedRegion v cv.continuousOn iv.injOn rfl
  have de (z : J.closedRegion) : (d z).val = g (z.val,f z.val) := rfl
  refine ⟨d,ChartFormulas.of_ambient (hg.forward.comp (Formulas.id.pair ff)) de,
    ChartFormulas.of_ambient hg.backward.fst ?_,fun _ => rfl⟩
  intro x
  obtain ⟨z,rfl⟩ := d.surjective x
  rw [Homeomorph.symm_apply_apply,de]
  exact congrArg Prod.fst (g.symm_apply_apply (z.val,f z.val)).symm

/-- The equatorial and roof disks have identical rim markings, and their union
bounds a tetrahedron in the prescribed ambient coordinates. -/
theorem marked_roof_disks (c : AffineBasis (Fin 3) ℝ ModelPlane) (g : RoofSpace ≃ₜ R3)
    (hg : AffineCharts g) :
    let J := trianglePolygon c
    let u := graphMap g (fun _ => 0)
    let E := u '' J.closedRegion
    let K := graphMap g (height c) '' J.closedRegion
    ∃ B : DiskDivision (E ∪ K) J u, B.side false = E ∧ B.side true = K ∧ BoundsPLBall (E ∪ K) := by
  intro J u E K
  let H := height c
  have overlap : E ∩ K = u '' J.carrier := by
    ext y
    obtain ⟨w,rfl⟩ := g.surjective y
    change (_ ∈ (graphMap g (fun _ => 0) '' J.closedRegion) ∧ _ ∈ (graphMap g H '' J.closedRegion)) ↔
      _ ∈ graphMap g (fun _ => 0) '' J.carrier
    rw [graph_mem,graph_mem,graph_mem]
    constructor
    · rintro ⟨⟨_,h⟩,_,h'⟩
      exact ⟨(height_zero c _).mp (h'.symm.trans h),h⟩
    · rintro ⟨hr,h⟩
      have hx := J.closedRegion_eq_union.symm.subset (Or.inr hr)
      exact ⟨⟨hx,h⟩,hx,h.trans ((height_zero c _).mpr hr).symm⟩
  obtain ⟨e,ef,eg,ee⟩ := graph_disk g hg J (fun _ => 0) continuous_const (Formulas.const 0)
  obtain ⟨d,df,dg,de⟩ := graph_disk g hg J H (continuous_height c) (formulas_height c)
  let sides (i : Bool) := if i then K else E
  let k (i : Bool) : J.closedRegion ≃ₜ sides i := match i with | false => e | true => d
  refine ⟨⟨sides,k,rfl,overlap,?_,?_,?_⟩,rfl,rfl,?_⟩
  · rintro (_|_) x hx
    · exact ee x
    · exact (de x).trans (congrArg g (Prod.ext rfl ((height_zero c _).mpr hx)))
  · rintro (_|_); exact ef; exact df
  · rintro (_|_); exact eg; exact dg
  let p := (coords c).toContinuousAffineEquiv.toHomeomorph
  let f := p.trans g
  let M := solid (Pyramid.basis c)
  have im : p '' M = upperPyramid c := by
    ext w
    obtain ⟨x,rfl⟩ := p.surjective w
    rw [p.injective.mem_set_image]
    exact mem_iff c x
  have he : f '' M = g '' upperPyramid c := by rw [← im,image_image]; rfl
  refine ⟨f '' M,Pyramid.basis c,f.image M,
    .of_ambient (hg.forward.comp (Formulas.affine (coords c).toAffineMap)) (fun _ => rfl),?_⟩
  rw [he,← g.image_frontier]
  ext y
  obtain ⟨w,rfl⟩ := g.surjective y
  change g w ∈ g '' frontier (between (fun _ => 0) (height c)) ↔
    g w ∈ graphMap g (fun _ => 0) '' J.closedRegion ∨ g w ∈ graphMap g H '' J.closedRegion
  rw [g.injective.mem_set_image,between_frontier continuous_const (continuous_height c),graph_mem,graph_mem,
    ← height_nonneg c]
  change (0 ≤ w.2 ∧ w.2 ≤ H w.1) ∧ (w.2 = 0 ∨ w.2 = H w.1) ↔
    (0 ≤ H w.1 ∧ w.2 = 0) ∨ (0 ≤ H w.1 ∧ w.2 = H w.1)
  constructor
  · rintro ⟨⟨ha,hb⟩,hz|hz⟩
    · exact Or.inl ⟨ha.trans hb,hz⟩
    · exact Or.inr ⟨ha.trans hb,hz⟩
  · rintro (⟨h,z⟩|⟨h,z⟩)
    · exact ⟨⟨z.ge,z ▸ h⟩,Or.inl z⟩
    · exact ⟨⟨z ▸ h,z.le⟩,Or.inr z⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.FacetRoof
