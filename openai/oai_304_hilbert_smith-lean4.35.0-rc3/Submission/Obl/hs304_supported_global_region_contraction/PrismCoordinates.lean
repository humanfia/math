-- Adapted from this LOT tree, o250 session x1221, commit dc79c2a434.
-- Source: Submission/Obl/hs304_translated_region_contraction/PrismCoordinates.lean. Existing attributions below are retained.
-- Adapted from this LOT tree, o242, session x1074, Submission/Obl/hs304_translated_pole_localization_data/PrismCoordinates.lean.
-- Existing source attribution follows; source-model APIs are imported from accepted o241.
-- Adapted from this LOT tree, o194 session x0978, commit 1a770f83.
-- Source: Submission/Obl/hs304_geometric_pole_rows/PrismCoordinates.lean.
import Submission.Obl.hs304_supported_global_region_contraction.CoordinateGraphs

set_option autoImplicit false

namespace Submission.Obl.hs304_supported_global_region_contraction

open Set MvPolynomial
open Submission.Lib.HS304SphereWittInputs
open Submission.Obl.hs304_simplex_dual_semialgebraic_image

noncomputable section

/-- The interval product in one additional literal Euclidean coordinate. -/
def intervalPrismSet {n : ℕ} (s : Set (Fin n → ℝ)) :
    Set (Fin (n + 1) → ℝ) :=
  {x | x 0 ∈ Icc 0 1 ∧ Fin.tail x ∈ s}

/-- The coordinate prism is the actual interval product. -/
def intervalPrismHomeomorph {n : ℕ} (s : Set (Fin n → ℝ)) :
    intervalPrismSet s ≃ₜ unitInterval × s where
  toFun x := (⟨x.val 0, x.property.1⟩, ⟨Fin.tail x.val, x.property.2⟩)
  invFun x := ⟨Fin.cons x.1.val x.2.val, by
    simpa only [intervalPrismSet, mem_ofPred_eq, Fin.cons_zero, Fin.tail_cons] using
      And.intro x.1.property x.2.property⟩
  left_inv x := Subtype.ext (Fin.cons_self_tail _)
  right_inv x := by ext <;> rfl
  continuous_toFun := by
    apply Continuous.prodMk
    · exact ((continuous_apply 0).comp continuous_subtype_val).subtype_mk _
    · apply Continuous.subtype_mk
      exact continuous_pi (fun i =>
        (continuous_apply i.succ).comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    have h₁ : Continuous (fun x : unitInterval × s => x.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have h₂ : Continuous (fun x : unitInterval × s => x.2.val) :=
      continuous_subtype_val.comp continuous_snd
    exact h₁.finCons h₂

theorem intervalPrismSet_isCompact {n : ℕ} {s : Set (Fin n → ℝ)}
    (hs : IsCompact s) : IsCompact (intervalPrismSet s) := by
  haveI : CompactSpace s := isCompact_iff_compactSpace.mp hs
  haveI : CompactSpace (intervalPrismSet s) :=
    (intervalPrismHomeomorph s).symm.compactSpace
  exact isCompact_iff_compactSpace.mpr inferInstance

theorem intervalPrismSet_nonempty {n : ℕ} {s : Set (Fin n → ℝ)}
    (hs : s.Nonempty) : (intervalPrismSet s).Nonempty := by
  obtain ⟨x, hx⟩ := hs
  refine ⟨Fin.cons 0 x, ?_⟩
  simpa only [intervalPrismSet, mem_ofPred_eq, Fin.cons_zero, Fin.tail_cons] using
    And.intro (show (0 : ℝ) ∈ Icc 0 1 by simp) hx

theorem polynomialSet_intervalPrismSet {n : ℕ} {s : Set (Fin n → ℝ)}
    (hs : PolynomialSet (Fin n) s) :
    PolynomialSet (Fin (n + 1)) (intervalPrismSet s) := by
  convert ((PolynomialSets.nonnegative (X (0 : Fin (n + 1)))).inter
      (PolynomialSets.nonnegative (1 - X (0 : Fin (n + 1))))).inter
        (PolynomialSets.coordinate_preimage Fin.succ hs) using 1
  ext x
  simp only [intervalPrismSet, mem_ofPred_eq, mem_Icc, mem_inter_iff, mem_preimage,
    eval_sub, map_one, eval_X, sub_nonneg]
  rfl

end

end Submission.Obl.hs304_supported_global_region_contraction
