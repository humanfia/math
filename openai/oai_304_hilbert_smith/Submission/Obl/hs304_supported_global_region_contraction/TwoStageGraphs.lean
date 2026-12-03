-- Adapted from this LOT tree, o250 session x1221, commit dc79c2a434.
-- Source: Submission/Obl/hs304_translated_region_contraction/TwoStageGraphs.lean. Existing attributions below are retained.
import Submission.Obl.hs304_supported_global_region_contraction.CenteredGraphs

set_option autoImplicit false

namespace Submission.Obl.hs304_supported_global_region_contraction

open Set MvPolynomial
open Submission.Lib.HS304SphereWittInputs
open Submission.Obl.hs304_simplex_dual_semialgebraic_image
open scoped InnerProductSpace

noncomputable section

/-- Change only the retained time coordinate by an affine map. -/
def timeChangeCoordinates {ι κ : Type} (a b : ℝ)
    (x : (Option ι ⊕ κ) → ℝ) : (Option ι ⊕ κ) → ℝ :=
  Sum.elim (Option.elim · (a * x (Sum.inl none) + b)
    (fun i => x (Sum.inl (some i)))) (fun i => x (Sum.inr i))

theorem polynomialSet_timeChange {ι κ : Type} (a b : ℝ)
    {S : Set ((Option ι ⊕ κ) → ℝ)} (hS : PolynomialSet (Option ι ⊕ κ) S) :
    PolynomialSet (Option ι ⊕ κ) ((timeChangeCoordinates a b) ⁻¹' S) := by
  let q : Option ι ⊕ κ → MvPolynomial (Option ι ⊕ κ) ℝ :=
    Sum.elim (Option.elim · (C a * X (Sum.inl none) + C b)
      (fun i => X (Sum.inl (some i)))) (fun i => X (Sum.inr i))
  convert PolynomialSets.preimage q hS using 1
  ext x
  apply Iff.of_eq
  apply congrArg (fun y => y ∈ S)
  funext i
  cases i with
  | inl i => cases i <;> simp [q, timeChangeCoordinates]
  | inr i => simp [q, timeChangeCoordinates]

/-- First contract the input to c; then travel from c to p. -/
def twoStageScale {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c p : E) (t : ℝ) (x : E) : E :=
  if t ≤ 1 / 2 then CenteredPole.scale (1 - 2 * t) c x
  else CenteredPole.scale (2 * t - 1) c p

def twoStageGraph {ι : Type} {n : ℕ} (s : Set (ι → ℝ))
    (f : s → EuclideanSpace ℝ (Fin (n + 1)))
    (c p : EuclideanSpace ℝ (Fin (n + 1))) :
    Set ((Option ι ⊕ Fin (n + 1)) → ℝ) :=
  {x | 0 ≤ x (Sum.inl none) ∧ x (Sum.inl none) ≤ 1 ∧
    ∃ y : s, (∀ i, x (Sum.inl (some i)) = y.val i) ∧
      ∀ i, x (Sum.inr i) = (twoStageScale c p (x (Sum.inl none)) (f y)) i}

theorem polynomialSet_twoStageGraph {ι : Type} {n : ℕ}
    (s : Set (ι → ℝ)) (hs : PolynomialSet ι s)
    (f : s → EuclideanSpace ℝ (Fin (n + 1)))
    (hf : PolynomialSet (ι ⊕ Fin (n + 1)) (coordinateGraph s (fun y i => f y i)))
    (c p : EuclideanSpace ℝ (Fin (n + 1))) (hc : ‖c‖ = 1)
    (hfc₀ : ∀ y, -1 < ⟪f y, c⟫_ℝ) (hfc₁ : ∀ y, ⟪f y, c⟫_ℝ ≤ 1)
    (hpc₀ : -1 < ⟪p, c⟫_ℝ) (hpc₁ : ⟪p, c⟫_ℝ ≤ 1) :
    PolynomialSet (Option ι ⊕ Fin (n + 1)) (twoStageGraph s f c p) := by
  have hconst := polynomialSet_coordinateGraph_const s hs (fun i => p i)
  have h₀ := polynomialSet_timeChange 2 0
    (polynomialSet_centerHomotopyGraph s hs f hf c hc hfc₀ hfc₁)
  have h₁ := polynomialSet_timeChange (-2) 2
    (polynomialSet_centerHomotopyGraph s hs (fun _ => p) hconst c hc
      (fun _ => hpc₀) (fun _ => hpc₁))
  convert h₀.union h₁ using 1
  ext x
  let t := x (Sum.inl none)
  have htime₀ : 1 - (2 * t + 0) = 1 - 2 * t := by ring
  have htime₁ : 1 - (-2 * t + 2) = 2 * t - 1 := by ring
  simp only [twoStageGraph, centerHomotopyGraph, mem_ofPred_eq, mem_union, mem_preimage,
    timeChangeCoordinates, Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some]
  change (0 ≤ t ∧ t ≤ 1 ∧ ∃ y : s,
      (∀ i, x (Sum.inl (some i)) = y.val i) ∧
        ∀ i, x (Sum.inr i) = (twoStageScale c p t (f y)) i) ↔
    (0 ≤ 2 * t + 0 ∧ 2 * t + 0 ≤ 1 ∧ ∃ y : s,
      (∀ i, x (Sum.inl (some i)) = y.val i) ∧
        ∀ i, x (Sum.inr i) = (CenteredPole.scale (1 - (2 * t + 0)) c (f y)) i) ∨
    (0 ≤ -2 * t + 2 ∧ -2 * t + 2 ≤ 1 ∧ ∃ y : s,
      (∀ i, x (Sum.inl (some i)) = y.val i) ∧
        ∀ i, x (Sum.inr i) = (CenteredPole.scale (1 - (-2 * t + 2)) c p) i)
  rw [htime₀, htime₁]
  constructor
  · rintro ⟨ht₀, ht₁, y, hy, hz⟩
    by_cases ht : t ≤ 1 / 2
    · left
      exact ⟨by linarith, by linarith, y, hy, by simpa only [twoStageScale, if_pos ht] using hz⟩
    · right
      exact ⟨by linarith, by linarith, y, hy, by simpa only [twoStageScale, if_neg ht] using hz⟩
  · rintro (⟨ht₀, ht₁, y, hy, hz⟩ | ⟨ht₀, ht₁, y, hy, hz⟩)
    · refine ⟨by linarith, by linarith, y, hy, ?_⟩
      simpa only [twoStageScale, if_pos (by linarith : t ≤ 1 / 2)] using hz
    · refine ⟨by linarith, by linarith, y, hy, ?_⟩
      by_cases ht : t ≤ 1 / 2
      · have hteq : t = 1 / 2 := by linarith
        have hzero : 2 * t - 1 = 0 := by rw [hteq]; norm_num
        have hzero' : 1 - 2 * t = 0 := by rw [hteq]; norm_num
        simpa only [twoStageScale, if_pos ht, hzero, hzero',
          CenteredPole.scale_zero c p hpc₀, CenteredPole.scale_zero c (f y) (hfc₀ y)] using hz
      · simpa only [twoStageScale, if_neg ht] using hz

end
end Submission.Obl.hs304_supported_global_region_contraction
