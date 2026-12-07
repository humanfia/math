-- Adapted from o123 `hs304_cw_integral_em_homotopy_equiv` (this tree), branch x0445,
-- file Submission/Obl/hs304_cw_integral_em_homotopy_equiv/ClassicalCW.lean at commit d39704d
-- (session x0445's adaptation; where it adapts LeanPool.WhiteheadTheorem, its own comments say so).
import Mathlib

/-! Continuity from characteristic maps of a Hausdorff classical CW complex. -/
namespace Submission.Obl.hs304_simply_connected_cw_whitehead
namespace ClassicalCW

open Set Metric Topology

universe u v
variable {X : Type u} [TopologicalSpace X] [T2Space X]
variable (C : Set X) [Topology.CWComplex C]

/-- A characteristic map with its closed disk as domain and the complex as codomain. -/
def characteristic (n : ℕ) (j : Topology.CWComplex.cell C n) :
    C(closedBall (0 : Fin n → ℝ) 1, C) where
  toFun x := ⟨Topology.CWComplex.map n j x,
    Topology.RelCWComplex.closedCell_subset_complex n j ⟨x, x.property, rfl⟩⟩
  continuous_toFun := ((Topology.CWComplex.continuousOn n j).domRestrict).subtype_mk _

@[simp] theorem characteristic_coe (n : ℕ) (j : Topology.CWComplex.cell C n)
    (x : closedBall (0 : Fin n → ℝ) 1) :
    (characteristic C n j x : X) = Topology.CWComplex.map n j x := rfl

/-- Closedness in the weak topology can be tested on characteristic disks. -/
theorem isClosed_of_characteristic (A : Set C)
    (hA : ∀ n j, IsClosed (characteristic C n j ⁻¹' A)) : IsClosed A := by
  have hc : IsClosed (Subtype.val '' A : Set X) := by
    apply (Topology.CWComplex.closed C _ (by rintro x ⟨y, hy, rfl⟩; exact y.property)).mpr
    intro n j
    let B := characteristic C n j ⁻¹' A
    have hB : IsCompact B := (hA n j).isCompact
    have heq : (Subtype.val '' A : Set X) ∩ Topology.CWComplex.closedCell n j =
        (fun x : closedBall (0 : Fin n → ℝ) 1 =>
          (characteristic C n j x : X)) '' B := by
      ext x
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, z, hz, he⟩
        refine ⟨⟨z, hz⟩, ?_, he⟩
        change characteristic C n j ⟨z, hz⟩ ∈ A
        rw [show characteristic C n j ⟨z, hz⟩ = y from Subtype.ext he]
        exact hy
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨characteristic C n j z, hz, rfl⟩, z, z.property, rfl⟩
    rw [heq]
    exact (hB.image ((characteristic C n j).continuous.subtype_val)).isClosed
  convert hc.preimage continuous_subtype_val using 1
  exact (Set.preimage_image_eq _ Subtype.val_injective).symm

/-- The weak topology can be tested on the closed disks of the characteristic maps. -/
theorem continuous_of_characteristic {Y : Type v} [TopologicalSpace Y] (f : C → Y)
    (hf : ∀ n j, Continuous (f ∘ characteristic C n j)) : Continuous f := by
  rw [continuous_iff_isClosed]
  intro A hA
  exact isClosed_of_characteristic C _ (fun n j => hA.preimage (hf n j))

/-- The forward implication is often convenient when giving a map by cells. -/
theorem continuous_iff_characteristic {Y : Type v} [TopologicalSpace Y] (f : C → Y) :
    Continuous f ↔ ∀ n j, Continuous (f ∘ characteristic C n j) :=
  ⟨fun h n j => h.comp (characteristic C n j).continuous,
    continuous_of_characteristic C f⟩

/-- The disjoint union of all closed characteristic disks. -/
abbrev CellDisks := Σ n, Σ _ : Topology.CWComplex.cell C n,
  closedBall (0 : Fin n → ℝ) 1

def characteristicSum : CellDisks C → C := fun ⟨n, j, x⟩ => characteristic C n j x

theorem continuous_characteristicSum : Continuous (characteristicSum C) :=
  continuous_sigma (fun n => continuous_sigma (fun j => (characteristic C n j).continuous))

theorem surjective_characteristicSum : Function.Surjective (characteristicSum C) := by
  rintro ⟨x, hx⟩
  rw [← Topology.CWComplex.union (C := C)] at hx
  simp only [Set.mem_iUnion] at hx
  obtain ⟨n, j, z, hz, he⟩ := hx
  exact ⟨⟨n, j, z, hz⟩, Subtype.ext he⟩

theorem isQuotientMap_characteristicSum : IsQuotientMap (characteristicSum C) := by
  rw [isQuotientMap_iff_isClosed]
  refine ⟨surjective_characteristicSum C, fun A => ⟨fun h =>
    h.preimage (continuous_characteristicSum C), fun h => ?_⟩⟩
  apply isClosed_of_characteristic C A
  intro n j
  exact h.preimage (show Continuous (fun x : closedBall (0 : Fin n → ℝ) 1 =>
    (⟨n, j, x⟩ : CellDisks C)) from continuous_sigmaMk.comp continuous_sigmaMk)

end ClassicalCW
end Submission.Obl.hs304_simply_connected_cw_whitehead
