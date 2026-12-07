import Submission.Lib.GraphingTools.Families
import Submission.Lib.DeploymentCore.Relations
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Constructions.Polish.Basic

namespace Submission.Obl.DeploymentSubdivision

open MeasureTheory Set
open scoped ENNReal
open Submission.Lib.GraphingTools

section Sheets

variable {I Y : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableSpace Y] {η : Measure Y} [IsFiniteMeasure η]

noncomputable def sheetMeasure (η : Measure Y) : Measure (I × Y) :=
  (Measure.count : Measure I).prod η

def sheet (r : I) (s : Set Y) : Set (I × Y) := {r} ×ˢ s

theorem measurableSet_sheet (r : I) {s : Set Y} (hs : MeasurableSet s) :
    MeasurableSet (sheet r s) := (measurableSet_singleton r).prod hs

theorem sheetMeasure_restrict (r : I) (s : Set Y) :
    (sheetMeasure (I := I) η).restrict (sheet r s) =
      Measure.map (Prod.mk r) (η.restrict s) := by
  rw [sheetMeasure, sheet, ← Measure.prod_restrict, Measure.restrict_singleton,
    Measure.count_singleton, one_smul, Measure.dirac_prod]

theorem sheetMeasure_sheet (r : I) (s : Set Y) :
    sheetMeasure η (sheet r s) = η s := by
  rw [sheetMeasure, sheet, Measure.prod_prod, Measure.count_singleton, one_mul]

theorem sheetMeasure_finite :
    IsFiniteMeasure (sheetMeasure (I := I) η) := by
  unfold sheetMeasure
  infer_instance

theorem sheetMeasure_univ [IsProbabilityMeasure η] :
    sheetMeasure (I := I) η univ = (Fintype.card I : ENNReal) := by
  rw [sheetMeasure, ← univ_prod_univ, Measure.prod_prod]
  simp [Measure.count_apply_finite]

/-- Lift a partial bijection between two copies of the base space. -/
noncomputable def liftPartial (r s : I) (φ : FixedPrice.PartialPMPBij η) :
    FixedPrice.PartialPMPBij (sheetMeasure (I := I) η) where
  dom := sheet r φ.dom
  cod := sheet s φ.cod
  toFun z := (s, φ.toFun z.2)
  invFun z := (r, φ.invFun z.2)
  measurableSet_dom := measurableSet_sheet r φ.measurableSet_dom
  measurableSet_cod := measurableSet_sheet s φ.measurableSet_cod
  measurable_invFun := measurable_const.prodMk (φ.measurable_invFun.comp measurable_snd)
  mapsTo_toFun := fun z hz => ⟨rfl, φ.mapsTo_toFun hz.2⟩
  mapsTo_invFun := fun z hz => ⟨rfl, φ.mapsTo_invFun hz.2⟩
  invOn := by
    constructor
    · rintro ⟨i, x⟩ ⟨hi, hx⟩
      exact Prod.ext hi.symm (φ.invOn.1 hx)
    · rintro ⟨i, x⟩ ⟨hi, hx⟩
      exact Prod.ext hi.symm (φ.invOn.2 hx)
  measurePreserving := by
    refine ⟨measurable_const.prodMk (φ.measurePreserving.measurable.comp measurable_snd), ?_⟩
    have hm : Measurable (fun z : I × Y => (s, φ.toFun z.2)) :=
      measurable_const.prodMk (φ.measurePreserving.measurable.comp measurable_snd)
    rw [sheetMeasure_restrict, sheetMeasure_restrict,
      Measure.map_map hm (measurable_prodMk_left : Measurable (Prod.mk r : Y → I × Y))]
    change Measure.map (Prod.mk s ∘ φ.toFun) (η.restrict φ.dom) = _
    rw [← Measure.map_map measurable_prodMk_left φ.measurePreserving.measurable,
      φ.measurePreserving.map_eq]

@[simp] theorem liftPartial_dom (r s : I) (φ : FixedPrice.PartialPMPBij η) :
    (liftPartial r s φ).dom = sheet r φ.dom := rfl

@[simp] theorem liftPartial_apply (r s : I) (φ : FixedPrice.PartialPMPBij η) (z : I × Y) :
    (liftPartial r s φ).toFun z = (s, φ.toFun z.2) := rfl

theorem liftPartial_cost (r s : I) (φ : FixedPrice.PartialPMPBij η) :
    sheetMeasure η (liftPartial r s φ).dom = η φ.dom := sheetMeasure_sheet _ _

end Sheets

section Projections

variable {Γ I Y : Type} [Group Γ] [Countable Γ] [Fintype I]
  [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableSpace Y] [MulAction Γ Y] {η : Measure Y} [IsFiniteMeasure η]

def projection (a : I → Γ) (z : I × Y) : Y := a z.1 • z.2

theorem measurable_projection (hη : FixedPrice.IsPMPAction Γ η) (a : I → Γ) :
    Measurable (projection (Y := Y) a) :=
  measurable_from_prod_countable_right (fun r => (hη (a r)).measurable)

/-- The subgroup orbit relation pulled back to finitely many sheets. -/
def pullback (K : Subgroup Γ) (a : I → Γ) : Setoid (I × Y) :=
  ⟨Submission.Lib.DeploymentCore.SubOrbit K (projection a),
    Submission.Lib.DeploymentCore.SubOrbit.equivalence K (projection a)⟩

theorem measurableSet_pullback [MeasurableEq Y]
    (hη : FixedPrice.IsPMPAction Γ η) (K : Subgroup Γ) (a : I → Γ) :
    MeasurableSet {p : (I × Y) × (I × Y) | (pullback K a).r p.1 p.2} := by
  have he : {p : (I × Y) × (I × Y) | (pullback K a).r p.1 p.2} =
      ⋃ g : K, {p | projection a p.1 = (g : Γ) • projection a p.2} := by
    ext p
    change (∃ g ∈ K, projection a p.1 = g • projection a p.2) ↔ _
    simp only [mem_iUnion, mem_setOf_eq]
    exact ⟨fun ⟨g, hg, he⟩ => ⟨⟨g, hg⟩, he⟩,
      fun ⟨g, he⟩ => ⟨g, g.property, he⟩⟩
  rw [he]
  exact MeasurableSet.iUnion fun g => measurableSet_eq_fun
    ((measurable_projection hη a).comp measurable_fst)
    ((hη (g : Γ)).measurable.comp ((measurable_projection hη a).comp measurable_snd))

noncomputable def ambientEnumeration (hη : FixedPrice.IsPMPAction Γ η) :
    FixedPrice.Graphing (sheetMeasure (I := I) η) :=
  Families.ofCountable (fun p : I × I × Γ =>
    liftPartial p.1 p.2.1 (Partial.translation hη p.2.2))

theorem ambientEnumeration_step (hη : FixedPrice.IsPMPAction Γ η) (a : I → Γ)
    (z w : I × Y) :
    (pullback ⊤ a).r z w ↔ FixedPrice.Graphing.Step (ambientEnumeration hη) z w := by
  rw [ambientEnumeration, Families.step_ofCountable]
  constructor
  · rintro ⟨g, _, hg⟩
    refine ⟨(z.1, w.1, (a w.1)⁻¹ * g⁻¹ * a z.1), ⟨rfl, mem_univ _⟩, ?_⟩
    refine Prod.ext (by rfl) ?_
    change ((a w.1)⁻¹ * g⁻¹ * a z.1) • z.2 = w.2
    change a z.1 • z.2 = g • (a w.1 • w.2) at hg
    simp only [mul_smul, hg, inv_smul_smul]
  · rintro ⟨⟨r, s, g⟩, ⟨hr, _⟩, he⟩
    have hw : w = (s, g • z.2) := he.symm
    refine ⟨a z.1 * g⁻¹ * (a s)⁻¹, Subgroup.mem_top _, ?_⟩
    rw [hw]
    change a z.1 • z.2 = (a z.1 * g⁻¹ * (a s)⁻¹) • (a s • (g • z.2))
    simp only [mul_smul, inv_smul_smul]

end Projections

end Submission.Obl.DeploymentSubdivision
