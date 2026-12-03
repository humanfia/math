/-
Adapted from: here:o040
Source: Submission/Obl/br3_transport_of_cap_bounds/OriginalFrameProducts.lean,
branch x0145 through f1e1d91f (OriginalFrameProducts from the same session).
Earlier attributions are retained below.
-/

import Submission.Lib.BR3OriginalMiddle.PairedCoordinateCodes
import Submission.Lib.BR3OriginalMiddle.ColumnGroupProducts

namespace Submission.Lib.BR3OriginalMiddle

open Finset Submission.Lib.BR3FiniteCore
open scoped Classical

/-- Recode the ORIGINAL scalar X, joint middle pair, and scalar Z
product as the actual masked frame tuple. Off-support tuples have
zero mass, so arbitrary code alphabets create no extra assumption. -/
theorem frame_group_product_of_original_bins {P : Type*} [Fintype P]
    (p : P → ℝ) (hp : ∀ x, 0 ≤ p x) (ρ : ℝ) (X Y W Z : P → ℝ)
    {K M : ℝ} (hK : 0 ≤ K)
    (hprod : ∀ t : Fin 4 → ℤ,
      fiberIn p univ (fun x => (![FiniteBlocks.bin ρ (X x), FiniteBlocks.bin ρ (Y x),
        FiniteBlocks.bin ρ (W x), FiniteBlocks.bin ρ (Z x)] : Fin 4 → ℤ)) t * M ^ 2 ≤
        K * fiberIn p univ (fun x => FiniteBlocks.bin ρ (X x)) (t 0) *
          fiberIn p univ (fun x => (FiniteBlocks.bin ρ (Y x), FiniteBlocks.bin ρ (W x))) (t 1, t 2) *
          fiberIn p univ (fun x => FiniteBlocks.bin ρ (Z x)) (t 3))
    (a : Fin 3 → PairedCoordinateCode) :
    fiberIn p univ (fun x => fun g => frameGroupCode ρ X Y W Z g x) a * M ^ 2 ≤
      K * ∏ g, fiberIn p univ (frameGroupCode ρ X Y W Z g) (a g) := by
  by_cases ha : ∃ x, (fun g => frameGroupCode ρ X Y W Z g x) = a
  · obtain ⟨x, rfl⟩ := ha
    have hfull : fiberIn p univ (fun y => fun g => frameGroupCode ρ X Y W Z g y)
        (fun g => frameGroupCode ρ X Y W Z g x) =
        fiberIn p univ (fun y => (![FiniteBlocks.bin ρ (X y), FiniteBlocks.bin ρ (Y y),
          FiniteBlocks.bin ρ (W y), FiniteBlocks.bin ρ (Z y)] : Fin 4 → ℤ))
          ![FiniteBlocks.bin ρ (X x), FiniteBlocks.bin ρ (Y x), FiniteBlocks.bin ρ (W x), FiniteBlocks.bin ρ (Z x)] := by
      unfold fiberIn
      congr 1
      ext y
      simp [frameGroupCode, funext_iff, Fin.forall_fin_succ, and_assoc]
    have hX : fiberIn p univ (frameGroupCode ρ X Y W Z 0) (frameGroupCode ρ X Y W Z 0 x) =
        fiberIn p univ (fun y => FiniteBlocks.bin ρ (X y)) (FiniteBlocks.bin ρ (X x)) := by
      unfold fiberIn
      congr 1
      ext y
      simp [frameGroupCode, funext_iff, Fin.forall_fin_succ]
    have hU : fiberIn p univ (frameGroupCode ρ X Y W Z 1) (frameGroupCode ρ X Y W Z 1 x) =
        fiberIn p univ (fun y => (FiniteBlocks.bin ρ (Y y), FiniteBlocks.bin ρ (W y)))
          (FiniteBlocks.bin ρ (Y x), FiniteBlocks.bin ρ (W x)) := by
      unfold fiberIn
      congr 1
      ext y
      simp [frameGroupCode, funext_iff, Fin.forall_fin_succ]
    have hZ : fiberIn p univ (frameGroupCode ρ X Y W Z 2) (frameGroupCode ρ X Y W Z 2 x) =
        fiberIn p univ (fun y => FiniteBlocks.bin ρ (Z y)) (FiniteBlocks.bin ρ (Z x)) := by
      unfold fiberIn
      congr 1
      ext y
      simp [frameGroupCode, funext_iff, Fin.forall_fin_succ]
    rw [Fin.prod_univ_three, hfull, hX, hU, hZ]
    have h := hprod ![FiniteBlocks.bin ρ (X x), FiniteBlocks.bin ρ (Y x),
      FiniteBlocks.bin ρ (W x), FiniteBlocks.bin ρ (Z x)]
    change _ ≤ K * fiberIn p univ (fun y => FiniteBlocks.bin ρ (X y)) (FiniteBlocks.bin ρ (X x)) *
      fiberIn p univ (fun y => (FiniteBlocks.bin ρ (Y y), FiniteBlocks.bin ρ (W y)))
        (FiniteBlocks.bin ρ (Y x), FiniteBlocks.bin ρ (W x)) *
      fiberIn p univ (fun y => FiniteBlocks.bin ρ (Z y)) (FiniteBlocks.bin ρ (Z x)) at h
    simpa only [mul_assoc] using h
  · have hz : fiberIn p univ (fun x => fun g => frameGroupCode ρ X Y W Z g x) a = 0 := by
      unfold fiberIn
      rw [filter_false_of_mem (fun x _ h => ha ⟨x, h⟩), sum_empty]
    rw [hz, zero_mul]
    exact mul_nonneg hK (prod_nonneg (fun g _ => fiberIn_nonneg hp _ _ _))

end Submission.Lib.BR3OriginalMiddle
