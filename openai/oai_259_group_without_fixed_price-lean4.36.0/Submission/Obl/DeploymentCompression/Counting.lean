import Submission.Obl.DeploymentCompression.Selection
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

set_option autoImplicit false

namespace Submission.Obl.DeploymentCompression

open MeasureTheory Set
open Submission.Lib.GraphingTools Submission.Lib.DeploymentCore
open scoped ENNReal

variable {Z : Type*} [MeasurableSpace Z] [MeasurableEq Z] {ν : Measure Z}

theorem classMass_congr (U : Setoid Z) {x y : Z} (hxy : U.r x y) :
    classMass U.r x = classMass U.r y := by
  have h : {z | U.r x z} = {z | U.r y z} := by
    ext z
    exact ⟨fun hxz => U.trans (U.symm hxy) hxz, fun hyz => U.trans hxy hyz⟩
  simp only [classMass, h]

/-- Retain only the first occurrence of each ordered pair in an enumeration. -/
def uniqueEnum (A : FixedPrice.Graphing ν) : FixedPrice.Graphing ν := fun j =>
  Partial.restrict (A j)
    {x | j ∈ firstIndexSet (fun i => (A i).dom) (fun i => (A i).toFun) x}
    (((measurable_set_iff.mp (measurable_firstIndexSet
      (fun i => (A i).measurableSet_dom) (fun i => Partial.measurable (A i)))) j).setOf)

theorem mem_uniqueEnum (A : FixedPrice.Graphing ν) (j : ℕ) (x : Z) :
    x ∈ (uniqueEnum A j).dom ↔
      j ∈ firstIndexSet (fun i => (A i).dom) (fun i => (A i).toFun) x := by
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem step_uniqueEnum (A : FixedPrice.Graphing ν) (x y : Z) :
    FixedPrice.Graphing.Step (uniqueEnum A) x y ↔ FixedPrice.Graphing.Step A x y := by
  change (∃ j, x ∈ (uniqueEnum A j).dom ∧ (A j).toFun x = y) ↔ _
  simp only [mem_uniqueEnum]
  have h := firstIndexSet_image (fun i => (A i).dom) (fun i => (A i).toFun) x
  exact Set.ext_iff.mp h y

theorem uniqueEnum_unique (A : FixedPrice.Graphing ν) {i j : ℕ} {x : Z}
    (hi : x ∈ (uniqueEnum A i).dom) (hj : x ∈ (uniqueEnum A j).dom)
    (he : (uniqueEnum A i).toFun x = (uniqueEnum A j).toFun x) : i = j :=
  firstIndexSet_injOn _ _ x ((mem_uniqueEnum A i x).mp hi)
    ((mem_uniqueEnum A j x).mp hj) he

theorem measurable_classMass_enum (A : FixedPrice.Graphing ν) (U : Setoid Z)
    (hA : ∀ x y, FixedPrice.Graphing.Step A x y ↔ U.r x y) :
    Measurable (classMass U.r) :=
  measurable_classMass_of_enumeration (fun i => (A i).measurableSet_dom)
    (fun i => Partial.measurable (A i)) (fun x y => (hA x y).symm)

/-- The finite-class counting identity, proved by disjointly enumerating the
images of a partial transversal under the ambient partial bijections. -/
theorem integral_sat_transversal (A : FixedPrice.Graphing ν) (U : Setoid Z)
    (hA : ∀ x y, FixedPrice.Graphing.Step A x y ↔ U.r x y)
    {B : Set Z} (hB : MeasurableSet B) (htr : IsPartialTransversal U B)
    (hfin : ∀ x ∈ B, {y | U.r x y}.Finite) :
    ∫⁻ x in sat U B, classMass U.r x ∂ν = ν B := by
  classical
  let C : FixedPrice.Graphing ν := fun j => Partial.restrict (uniqueEnum A j) B hB
  have hCr : ∀ j x, x ∈ (C j).dom → U.r x ((C j).toFun x) := by
    intro j x hx
    exact (hA _ _).mp ((step_uniqueEnum A _ _).mp ⟨j, hx.1, rfl⟩)
  have hcod : (⋃ j, (C j).cod) = sat U B := by
    ext y
    constructor
    · intro hy
      obtain ⟨j, hj⟩ := mem_iUnion.mp hy
      refine ⟨(C j).invFun y, ((C j).mapsTo_invFun hj).2, ?_⟩
      have hr := hCr j _ ((C j).mapsTo_invFun hj)
      rw [Partial.toFun_inv (C j) hj] at hr
      exact U.symm hr
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨j, hj, rfl⟩ := (step_uniqueEnum A x y).mpr ((hA x y).mpr (U.symm hxy))
      exact mem_iUnion.mpr ⟨j, (C j).mapsTo_toFun ⟨hj, hx⟩⟩
  have hdisj : Pairwise (fun i j => Disjoint (C i).cod (C j).cod) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro y hi hj
    have hxi := (C i).mapsTo_invFun hi
    have hxj := (C j).mapsTo_invFun hj
    have hri := hCr i _ hxi
    have hrj := hCr j _ hxj
    rw [Partial.toFun_inv (C i) hi] at hri
    rw [Partial.toFun_inv (C j) hj] at hrj
    have he := htr hxi.2 hxj.2 (U.trans hri (U.symm hrj))
    apply hij
    apply uniqueEnum_unique A hxi.1
    · simpa only [he] using hxj.1
    · change (C i).toFun ((C i).invFun y) = (C j).toFun ((C i).invFun y)
      rw [he, Partial.toFun_inv (C j) hj]
      rw [← he, Partial.toFun_inv (C i) hi]
  have hm := measurable_classMass_enum A U hA
  have hpres : ∀ j, (∫⁻ x in (C j).cod, classMass U.r x ∂ν) =
      ∫⁻ x in (C j).dom, classMass U.r x ∂ν := by
    intro j
    rw [← (C j).measurePreserving.lintegral_comp hm]
    apply setLIntegral_congr_fun (C j).measurableSet_dom
    intro x hx
    exact (classMass_congr U (hCr j x hx)).symm
  have hpoint : ∀ x, (∑' j, ((C j).dom).indicator (classMass U.r) x) =
      B.indicator (fun _ => (1 : ℝ≥0∞)) x := by
    intro x
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      let I := firstIndexSet (fun i => (A i).dom) (fun i => (A i).toFun) x
      have he : (fun j => ((C j).dom).indicator (classMass U.r) x) =
          I.indicator (fun _ => classMass U.r x) := by
        funext j
        have hd : x ∈ (C j).dom ↔ j ∈ I := by
          change (x ∈ (uniqueEnum A j).dom ∧ x ∈ B) ↔ j ∈ I
          simp only [hx, and_true, mem_uniqueEnum, I]
        simp only [Set.indicator_apply, hd]
      rw [he, ← tsum_subtype, ENNReal.tsum_set_const]
      have hcard : I.encard = {y | U.r x y}.encard := by
        have himg : (fun j => (A j).toFun x) '' I = {y | U.r x y} := by
          dsimp only [I]
          rw [firstIndexSet_image]
          ext y
          exact (hA x y)
        rw [← himg, (firstIndexSet_injOn _ _ x).encard_image]
      rw [hcard, classMass]
      apply ENNReal.mul_inv_cancel
      · intro hz
        exact (Set.encard_ne_zero.mpr (show ({y | U.r x y} : Set Z).Nonempty from
          ⟨x, U.refl x⟩)) (ENat.toENNReal_eq_zero.mp hz)
      · exact ENat.toENNReal_ne_top.mpr (Set.encard_ne_top_iff.mpr (hfin x hx))
    · rw [Set.indicator_of_notMem hx]
      apply ENNReal.tsum_eq_zero.mpr
      intro j
      exact Set.indicator_of_notMem (show x ∉ (C j).dom from fun h => hx h.2) _
  calc
    (∫⁻ x in sat U B, classMass U.r x ∂ν) =
        ∑' j, ∫⁻ x in (C j).cod, classMass U.r x ∂ν := by
      rw [← hcod]
      exact lintegral_iUnion (fun j => (C j).measurableSet_cod) hdisj _
    _ = ∑' j, ∫⁻ x in (C j).dom, classMass U.r x ∂ν := tsum_congr hpres
    _ = ∫⁻ x, ∑' j, ((C j).dom).indicator (classMass U.r) x ∂ν := by
      rw [lintegral_tsum (fun j => (hm.indicator (C j).measurableSet_dom).aemeasurable)]
      exact tsum_congr fun j => (lintegral_indicator (C j).measurableSet_dom _).symm
    _ = ∫⁻ x, B.indicator (fun _ => (1 : ℝ≥0∞)) x ∂ν := lintegral_congr hpoint
    _ = ν B := by simp [lintegral_indicator hB]

end Submission.Obl.DeploymentCompression
