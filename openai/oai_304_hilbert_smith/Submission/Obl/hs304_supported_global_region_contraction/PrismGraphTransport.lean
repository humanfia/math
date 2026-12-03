-- Adapted from this LOT tree, o250 session x1221, commit dc79c2a434.
-- Source: Submission/Obl/hs304_translated_region_contraction/PrismGraphTransport.lean. Existing attributions below are retained.
-- Adapted from this LOT tree, o242, session x1074, Submission/Obl/hs304_translated_pole_localization_data/PrismGraphTransport.lean.
-- Existing source attribution follows; source-model APIs are imported from accepted o241.
-- Adapted from this LOT tree, o194 session x0978, commit 1a770f83.
-- Source: Submission/Obl/hs304_geometric_pole_rows/PrismGraphTransport.lean.
import Submission.Obl.hs304_supported_global_region_contraction.PrismCoordinates

set_option autoImplicit false

namespace Submission.Obl.hs304_supported_global_region_contraction

open Set
open Submission.Lib.HS304SphereWittInputs
open Submission.Obl.hs304_simplex_dual_semialgebraic_image

noncomputable section

/-- Reindexing the added parameter as the first Euclidean source
coordinate identifies the full homotopy graph with the prism graph. -/
theorem polynomialSet_prismCoordinateGraph {n : ℕ} {κ : Type}
    (s : Set (Fin n → ℝ)) (F : ℝ → s → (κ → ℝ))
    (hF : PolynomialSet (Option (Fin n) ⊕ κ)
      {x | 0 ≤ x (Sum.inl none) ∧ x (Sum.inl none) ≤ 1 ∧
        ∃ y : s, (∀ i, x (Sum.inl (some i)) = y.val i) ∧
          ∀ i, x (Sum.inr i) = F (x (Sum.inl none)) y i}) :
    PolynomialSet (Fin (n + 1) ⊕ κ)
      (coordinateGraph (intervalPrismSet s)
        (fun x => F (x.val 0) ⟨Fin.tail x.val, x.property.2⟩)) := by
  let e : Option (Fin n) ⊕ κ → Fin (n + 1) ⊕ κ := Sum.elim
    (fun i => Option.elim i (Sum.inl 0) (fun j => Sum.inl j.succ)) Sum.inr
  convert PolynomialSets.coordinate_preimage e hF using 1
  ext x
  change (∃ y : intervalPrismSet s,
      (∀ i, x (Sum.inl i) = y.val i) ∧
        ∀ i, x (Sum.inr i) = F (y.val 0) ⟨Fin.tail y.val, y.property.2⟩ i) ↔
    0 ≤ x (Sum.inl 0) ∧ x (Sum.inl 0) ≤ 1 ∧
      ∃ y : s, (∀ i, x (Sum.inl i.succ) = y.val i) ∧
        ∀ i, x (Sum.inr i) = F (x (Sum.inl 0)) y i
  constructor
  · rintro ⟨y, hy, hz⟩
    refine ⟨by rw [hy 0]; exact y.property.1.1,
      by rw [hy 0]; exact y.property.1.2,
      ⟨Fin.tail y.val, y.property.2⟩, fun i => hy i.succ, ?_⟩
    rw [hy 0]
    exact hz
  · rintro ⟨ht₀, ht₁, y, hy, hz⟩
    let z : intervalPrismSet s := ⟨Fin.cons (x (Sum.inl 0)) y.val, by
      simpa only [intervalPrismSet, mem_ofPred_eq, mem_Icc, Fin.cons_zero, Fin.tail_cons]
        using And.intro (And.intro ht₀ ht₁) y.property⟩
    refine ⟨z, ?_, hz⟩
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact hy i

end

end Submission.Obl.hs304_supported_global_region_contraction
