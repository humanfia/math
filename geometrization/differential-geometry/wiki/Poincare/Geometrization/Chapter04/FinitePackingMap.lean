module

public import Poincare.Geometrization.Chapter04.LocalRoughDimension

@[expose] public section

/-!
# GC blueprint, Chapter 4: finite maps and rough packing numbers

This file isolates the order-theoretic step used in AC32.  Because the
packing number is defined as a supremum over finite separated sets, it is
enough to transport each such finite set to a separated finite set of the
same cardinality.  No choice of one global map is required.
-/

open Set
open scoped ENNReal NNReal

namespace Poincare.Geometrization.Chapter04

noncomputable section

/-- A finite-set-by-finite-set cardinality-preserving transport bounds the
corresponding non-strict rough packing numbers. -/
theorem roughPackingNumber_le_of_finite_transport
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {A : Set X} {B : Set Y} {ε δ : ℝ}
    (htransport : ∀ (s : Finset X), (s : Set X) ⊆ A →
      (s : Set X).Pairwise (fun x y ↦ ε ≤ dist x y) →
      ∃ t : Finset Y, (t : Set Y) ⊆ B ∧ t.card = s.card ∧
        (t : Set Y).Pairwise (fun x y ↦ δ ≤ dist x y)) :
    roughPackingNumber A ε ≤ roughPackingNumber B δ := by
  unfold roughPackingNumber
  refine iSup_le fun s ↦ iSup_le fun hs ↦ iSup_le fun hsep ↦ ?_
  obtain ⟨t, htB, hcard, htsep⟩ := htransport s hs hsep
  rw [← hcard]
  exact le_iSup_of_le t (le_iSup_of_le htB
    (le_iSup_of_le htsep le_rfl))

/-- A finite-domain injective expanding map is a convenient constructor for
the transported finite set required above. -/
theorem roughPackingNumber_le_of_finite_subtype_maps
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {A : Set X} {B : Set Y} {ε δ : ℝ}
    (hmap : ∀ (s : Finset X), (s : Set X) ⊆ A →
      (s : Set X).Pairwise (fun x y ↦ ε ≤ dist x y) →
      ∃ f : (↥s) → Y, Function.Injective f ∧
        (∀ x, f x ∈ B) ∧
        ∀ x y, x ≠ y → δ ≤ dist (f x) (f y)) :
    roughPackingNumber A ε ≤ roughPackingNumber B δ := by
  classical
  apply roughPackingNumber_le_of_finite_transport
  intro s hsA hssep
  obtain ⟨f, hfinj, hfB, hfsep⟩ := hmap s hsA hssep
  let g : ↥s → Y := f
  let t : Finset Y := Finset.univ.image g
  refine ⟨t, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, _hx, rfl⟩ := Finset.mem_image.mp hy
    exact hfB x
  · calc
      t.card = Finset.univ.card := Finset.card_image_of_injective _ hfinj
      _ = Fintype.card ↥s := Finset.card_univ
      _ = s.card := Fintype.card_coe s
  · intro y hy z hz hyz
    obtain ⟨x, _hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨w, _hw, rfl⟩ := Finset.mem_image.mp hz
    apply hfsep
    intro hxw
    exact hyz (congrArg f hxw)

end

end Poincare.Geometrization.Chapter04
