-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Orientation/MarkedPatch.lean.
-- Adapted from o150/x0392 at 715ed45, Orientation/MarkedPatch.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/DiskDescent/MarkedPatch.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.SheetPatch

/-! Recovering the marked source polygon from the two transverse coordinates. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Set Function Topology
open Piccirillo__plBallOfPolyhedralBoundaryImage (DiskPlane)
open Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)
open SpatialPrism

noncomputable section
variable {Y E : Type*} [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : Y → E} {K P : Set Y} {ε : ℝ} (T : ProjectedTube q K P ε)

theorem ProjectedTube.patch_of_flat (s : Bool) {J : PolygonalCircle} {g : DiskPlane → Y}
    (width : 0 ≤ ε) (interiorCore : K ⊆ interior P)
    (center : ∀ k : K, (T.chart ⟨(k.val,0),k.property,⟨⟨neg_nonpos.mpr width,width⟩,neg_nonpos.mpr width,width⟩⟩).val = k.val)
    (mark : J.carrier ≃ₜ K) (param : ∀ x, (mark x).val = g x.val)
    {W : Set DiskPlane} (op : IsOpen W) (contains : J.carrier ⊆ W) (cf : ContinuousOn g W) (inj : InjOn g W)
    (flat : ∀ x ∈ W, g x ∈ P → T.scalar (!s) (g x) = 0) :
    ∃ C : SheetPatch T g J s, C.domain ⊆ W := by
  let D := W ∩ g ⁻¹' interior P
  have inside : J.carrier ⊆ D := by
    intro x hx
    have mem : g x ∈ K := param ⟨x,hx⟩ ▸ (mark ⟨x,hx⟩).property
    exact ⟨contains hx,interiorCore mem⟩
  have inP : MapsTo g D P := fun _ h => interior_subset h.2
  have zero (k : K) : (0 : ℝ × ℝ) ∈ square ε := ⟨⟨neg_nonpos.mpr width,width⟩,neg_nonpos.mpr width,width⟩
  let axisPoint (k : K) : K ×ˢ square ε := ⟨(k.val,0),k.property,zero k⟩
  have reads (k : K) (hk : k.val ∈ P) : T.chart.symm ⟨k.val,hk⟩ = axisPoint k := by
    exact T.chart.injective ((T.chart.apply_symm_apply _).trans (Subtype.ext (center k).symm))
  refine ⟨⟨D,cf.isOpen_inter_preimage op isOpen_interior,inside,inP,cf.mono inter_subset_left,inj.mono inter_subset_left,
    fun x hx => flat x hx.1 (inP hx),?_⟩,inter_subset_left⟩
  intro x hx
  let y : P := ⟨g x,inP hx⟩
  let z := T.chart.symm y
  have scalar (t : Bool) : T.scalar t (g x) = takeAxis t z.val.2 := T.scalar_in t y
  constructor
  · intro h
    have main := (scalar s).symm.trans h
    have other := (scalar (!s)).symm.trans (flat x hx.1 y.property)
    have both : z.val.2 = 0 := by
      cases s
      · exact Prod.ext other main
      · exact Prod.ext main other
    let k : K := ⟨z.val.1,z.property.1⟩
    have z0 : z = axisPoint k := Subtype.ext (Prod.ext rfl both)
    have gx : g x = k.val := ((congrArg Subtype.val (T.chart.apply_symm_apply y)).symm.trans
      (congrArg (fun v : K ×ˢ square ε => (T.chart v).val) z0)).trans (center k)
    obtain ⟨u,hu⟩ := mark.surjective k
    have eq := inj hx.1 (contains u.property) (gx.trans ((congrArg Subtype.val hu).symm.trans (param u)))
    exact eq ▸ u.property
  · intro h
    let k := mark ⟨x,h⟩
    have eq : y.val = k.val := (param ⟨x,h⟩).symm
    have kp : k.val ∈ P := eq ▸ y.property
    have z0 : z = axisPoint k := (congrArg T.chart.symm (Subtype.ext eq : y = ⟨k.val,kp⟩)).trans (reads k kp)
    rw [scalar,z0]
    cases s <;> rfl

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
