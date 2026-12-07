-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/WeightSheets.lean.
-- Adapted from o150/x0392 at 715ed45, WeightSheets.lean.
import Submission.Lib.LiftedPolyhedra

open Set Function Geometry LeanEval.KnotTheory
open Submission.Lib.AffineArrangement Submission.Lib.PolyhedralRegions
open Submission.Lib.LiftedPolyhedra Submission.Lib.LiftedPolyhedra.MarkedWeights

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

theorem cuts_intersection {P Q : Set R3} (p : HasCutPlanes P) (q : HasCutPlanes Q) :
    HasCutPlanes (P ∩ Q) := by
  classical
  obtain ⟨F,hF⟩ := p
  obtain ⟨G,hG⟩ := q
  exact ⟨F ∪ G,fun A a => (hF A (Finset.union_subset_iff.mp a).1).inter
    (hG A (Finset.union_subset_iff.mp a).2)⟩

theorem cuts_halfspace (L : R3 →ᵃ[ℝ] ℝ) (c : ℝ) :
    HasCutPlanes (L ⁻¹' Ici c) := by
  classical
  let A := L - AffineMap.const ℝ R3 c
  refine ⟨{A},fun T inc x hx y hy => ?_⟩
  exact sub_nonneg.mp (hy A (inc (Finset.mem_singleton_self _)) (sub_nonneg.mpr hx))

private theorem cuts_plane (L : R3 →ᵃ[ℝ] ℝ) (c : ℝ) : HasCutPlanes (L ⁻¹' {c}) := by
  have eq : L ⁻¹' {c} = (L ⁻¹' Ici c) ∩ ((-L) ⁻¹' Ici (-c)) := by
    ext x
    change L x = c ↔ c ≤ L x ∧ -c ≤ -(L x)
    constructor <;> intro h <;> grind
  exact eq ▸ cuts_intersection (cuts_halfspace L c) (cuts_halfspace (-L) (-c))

private noncomputable def massForm {V : Type*} [Fintype V] (M : Finset V) :
    (V → ℝ) →ₗ[ℝ] ℝ := ∑ i ∈ M, LinearMap.proj i

private theorem massForm_apply {V : Type*} [Fintype V] (M : Finset V) (w : V → ℝ) :
    massForm M w = mass M w := by classical simp [massForm,mass,LinearMap.sum_apply]

/-- The ambient weight has an ordinary affine formula on each individual
physical sheet. The inverse barycentric coordinates may differ on other sheets. -/
theorem weight_on_lifted_simplices {Y ι : Type*} [TopologicalSpace Y] [Fintype ι]
    {q : Y → R3} {K : SimplicialComplex ℝ R3} (F : LiftedCells q K ι)
    [Fintype F.vertices] [DecidableEq F.vertices] (M : Finset F.vertices)
    (e : body F.faces ≃ₜ F.space)
    (form : ∀ i (w : body F.faces), w.val ∈ face (F.lifts i) →
      (e w).val = F.sheet i (evaluate F.pos w.val)) (i : ι) :
    ∃ L : R3 →ᵃ[ℝ] ℝ, ∀ x ∈ F.hull i, ambientMass e M (F.sheet i x) = L x := by
  classical
  obtain ⟨C,inv⟩ := affine_inverse_on_face (F.independent i)
  refine ⟨(massForm M).toAffineMap.comp C,fun x hx => ?_⟩
  obtain ⟨w,hw,rfl⟩ := (F.image_weights i).symm.subset hx
  let z : body F.faces := ⟨w,mem_iUnion₂.mpr ⟨_,F.in_faces.mpr ⟨i,rfl⟩,hw⟩⟩
  have same := form i z hw
  change ambientMass e M (F.sheet i (evaluate F.pos z.val)) = (massForm M) (C (evaluate F.pos z.val))
  rw [← same,ambientMass_apply,inv z.val hw,massForm_apply]

/-- A positive closed level or superlevel has a finite presentation by compact
polyhedral sheets for the same physical local projection. -/
theorem weight_region_sheets {Y ι : Type*} [TopologicalSpace Y] [Fintype ι] {q : Y → R3}
    {K : SimplicialComplex ℝ R3} (F : LiftedCells q K ι) [Fintype F.vertices]
    [DecidableEq F.vertices] (M : Finset F.vertices) (e : body F.faces ≃ₜ F.space)
    (form : ∀ i (w : body F.faces), w.val ∈ face (F.lifts i) →
      (e w).val = F.sheet i (evaluate F.pos w.val)) (E : Set ℝ) (closed : IsClosed E)
    (pos : ∀ a ∈ E, 0 < a) (cuts : ∀ L : R3 →ᵃ[ℝ] ℝ, HasCutPlanes (L ⁻¹' E)) :
    ∃ P : ι → PolyhedralSheet q, (⋃ i, (P i).image) = (ambientMass e M) ⁻¹' E := by
  classical
  choose L law using weight_on_lifted_simplices F M e form
  let P (i : ι) : PolyhedralSheet q :=
    { base := F.hull i ∩ (L i) ⁻¹' E
      compact := ((F.simplex i).finite_toSet.isCompact_convexHull ℝ).inter_right
        (closed.preimage (L i).continuous_of_finiteDimensional)
      cuts := cuts_intersection (cuts_convexHull (F.simplex i)) (cuts (L i))
      sectionMap := F.sheet i
      continuous := (F.continuous i).mono inter_subset_left
      project := fun x hx => F.section_eq i x hx.1 }
  refine ⟨P,Subset.antisymm ?_ ?_⟩
  · intro y hy
    obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hy
    change ambientMass e M (F.sheet i x) ∈ E
    rw [law i x hx.1]
    exact hx.2
  · intro y hy
    have yd := belongs_of_positive e M (pos _ hy)
    obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp yd
    refine mem_iUnion.mpr ⟨i,x,⟨hx,?_⟩,rfl⟩
    change L i x ∈ E
    rw [← law i x hx]
    exact hy

/-- Both parts needed when passing to another covering stage: the solid
neighborhood lifts as finite sheets, as does its entire regular boundary. -/
theorem weight_half_sheets {Y ι : Type*} [TopologicalSpace Y] [Fintype ι] {q : Y → R3}
    {K : SimplicialComplex ℝ R3} (F : LiftedCells q K ι) [Fintype F.vertices]
    [DecidableEq F.vertices] (M : Finset F.vertices) (e : body F.faces ≃ₜ F.space)
    (form : ∀ i (w : body F.faces), w.val ∈ face (F.lifts i) →
      (e w).val = F.sheet i (evaluate F.pos w.val)) :
    (∃ P : ι → PolyhedralSheet q, (⋃ i, (P i).image) = {y | 1/2 ≤ ambientMass e M y}) ∧
    (∃ P : ι → PolyhedralSheet q, (⋃ i, (P i).image) = {y | ambientMass e M y = 1/2}) := by
  have pos : 0 < (1/2 : ℝ) := by norm_num
  exact ⟨weight_region_sheets F M e form _ isClosed_Ici (fun a ha => pos.trans_le ha)
    (fun L => cuts_halfspace L (1/2)),
    weight_region_sheets F M e form _ isClosed_singleton (fun a ha => (mem_singleton_iff.mp ha).symm ▸ pos)
    (fun L => cuts_plane L (1/2))⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
