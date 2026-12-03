-- Adapted from this LOT tree, o250 session x1221, commit dc79c2a434.
-- Source: Submission/Obl/hs304_translated_region_contraction/CenteredGraphs.lean. Existing attributions below are retained.
import Submission.Obl.hs304_supported_global_region_contraction.CenteredSphere
import Submission.Obl.hs304_supported_global_region_contraction.PrismGraphTransport

set_option autoImplicit false

namespace Submission.Obl.hs304_supported_global_region_contraction

open Set MvPolynomial
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Obl.hs304_simplex_dual_semialgebraic_image
open Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels
open scoped InnerProductSpace

noncomputable section

/-- The time coordinate is retained in the source of this literal graph. -/
def centerHomotopyGraph {ι : Type} {n : ℕ} (s : Set (ι → ℝ))
    (f : s → EuclideanSpace ℝ (Fin (n + 1))) (c : EuclideanSpace ℝ (Fin (n + 1))) :
    Set ((Option ι ⊕ Fin (n + 1)) → ℝ) :=
  {x | 0 ≤ x (Sum.inl none) ∧ x (Sum.inl none) ≤ 1 ∧
    ∃ y : s, (∀ i, x (Sum.inl (some i)) = y.val i) ∧
      ∀ i, x (Sum.inr i) = (CenteredPole.scale (1 - x (Sum.inl none)) c (f y)) i}

/-- Rational inversion on nonconstant slices, and the source predicate on the
constant slice, give a polynomial graph without eliminating coordinates. -/
theorem polynomialSet_centerHomotopyGraph {ι : Type} {n : ℕ}
    (s : Set (ι → ℝ)) (hs : PolynomialSet ι s)
    (f : s → EuclideanSpace ℝ (Fin (n + 1)))
    (hf : PolynomialSet (ι ⊕ Fin (n + 1)) (coordinateGraph s (fun y i => f y i)))
    (c : EuclideanSpace ℝ (Fin (n + 1))) (hc : ‖c‖ = 1)
    (hfc₀ : ∀ y, -1 < ⟪f y, c⟫_ℝ) (hfc₁ : ∀ y, ⟪f y, c⟫_ℝ ≤ 1) :
    PolynomialSet (Option ι ⊕ Fin (n + 1)) (centerHomotopyGraph s f c) := by
  let t : MvPolynomial (Option ι ⊕ Fin (n + 1)) ℝ := X (Sum.inl none)
  let b : MvPolynomial (Option ι ⊕ Fin (n + 1)) ℝ := 1 - t
  let v : MvPolynomial (Option ι ⊕ Fin (n + 1)) ℝ :=
    ∑ i : Fin (n + 1), X (Sum.inr i) * C (c i)
  let d : MvPolynomial (Option ι ⊕ Fin (n + 1)) ℝ := (1 - v) + b ^ 2 * (1 + v)
  let a : ι ⊕ Fin (n + 1) → MvPolynomial (Option ι ⊕ Fin (n + 1)) ℝ := Sum.elim
    (fun i => X (Sum.inl (some i)) * d)
    (fun i => 2 * b * X (Sum.inr i) + ((b ^ 2 - 1) + (1 - b) ^ 2 * v) * C (c i))
  have hp := ((PolynomialSets.nonnegative t).inter (PolynomialSet.positive b)).inter
    (polynomialSet_rational_preimage a d hf)
  have he := ((PolynomialSets.equal t 1).inter
    (PolynomialSets.coordinate_preimage (fun i => Sum.inl (some i)) hs)).inter
    (PolynomialSets.all (fun i : Fin (n + 1) =>
      {x : (Option ι ⊕ Fin (n + 1)) → ℝ | x (Sum.inr i) = c i})
      (fun i => by simpa using PolynomialSets.equal (X (Sum.inr i)) (C (c i))))
  convert hp.union he using 1
  ext x
  let τ := x (Sum.inl none)
  let z : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (fun i => x (Sum.inr i))
  have hv : eval x v = ⟪z, c⟫_ℝ := by
    simp [v, PiLp.inner_apply, RCLike.inner_apply, z, mul_comm]
  have hd : eval x d = CenteredPole.inverseDenominator (1 - τ) ⟪z, c⟫_ℝ := by
    simp [d, b, t, hv, CenteredPole.inverseDenominator, τ]
  have hr (hD : eval x d ≠ 0) :
      (fun i => eval x (a i) / eval x d) =
        Sum.elim (fun i => x (Sum.inl (some i)))
          (fun i => (CenteredPole.unscale (1 - τ) c z) i) := by
    funext i
    cases i with
    | inl i => simp [a, hD]
    | inr i =>
        simp [a, b, t, hv, hd, CenteredPole.unscale, CenteredPole.inverseWeight,
          τ, z, div_eq_mul_inv, mul_comm]
        <;> ring
  simp only [mem_union, mem_inter_iff, mem_ofPred_eq, mem_preimage, t, b,
    eval_sub, eval_X, map_one]
  change (0 ≤ τ ∧ τ ≤ 1 ∧ ∃ y : s,
      (∀ i, x (Sum.inl (some i)) = y.val i) ∧
        ∀ i, z i = (CenteredPole.scale (1 - τ) c (f y)) i) ↔
    ((0 ≤ τ ∧ 0 < 1 - τ) ∧
      (0 < eval x d ∧ (fun i => eval x (a i) / eval x d) ∈
        coordinateGraph s (fun y i => f y i))) ∨
      ((τ = 1 ∧ (fun i => x (Sum.inl (some i))) ∈ s) ∧ ∀ i, z i = c i)
  constructor
  · rintro ⟨ht₀, ht₁, y, hy, hz⟩
    have hz' : z = CenteredPole.scale (1 - τ) c (f y) :=
      (WithLp.ext_iff 2).mpr (funext hz)
    by_cases ht : τ = 1
    · right
      refine ⟨⟨ht, ?_⟩, ?_⟩
      · rw [funext hy]
        exact y.property
      · rw [hz', ht, sub_self, CenteredPole.scale_zero c (f y) (hfc₀ y)]
        intro i
        rfl
    · have hb : 0 < 1 - τ := sub_pos.mpr (lt_of_le_of_ne ht₁ ht)
      have hD : 0 < eval x d := by
        rw [hd, hz', CenteredPole.inner_scale _ _ _ hc,
          CenteredPole.inverseDenominator_transformed _ _
            (CenteredPole.denominator_pos _ _ (hfc₀ y) (hfc₁ y)).ne']
        exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos hb))
          (CenteredPole.denominator_pos _ _ (hfc₀ y) (hfc₁ y))
      left
      refine ⟨⟨ht₀, hb⟩, hD, ?_⟩
      rw [hr hD.ne']
      refine ⟨y, hy, ?_⟩
      rw [hz', CenteredPole.unscale_scale _ _ _ hc hb.ne'
        (CenteredPole.denominator_pos _ _ (hfc₀ y) (hfc₁ y)).ne']
      intro i
      rfl
  · rintro (⟨⟨ht₀, hb⟩, hD, h⟩ | ⟨⟨ht, hsx⟩, hz⟩)
    · rw [hr hD.ne'] at h
      rcases h with ⟨y, hy, hz⟩
      have hz' : CenteredPole.unscale (1 - τ) c z = f y :=
        (WithLp.ext_iff 2).mpr (funext hz)
      refine ⟨ht₀, by linarith, y, hy, ?_⟩
      rw [← hz', CenteredPole.scale_unscale _ _ _ hc hb.ne'
        (by rw [← hd]; exact hD.ne')]
      intro i
      rfl
    · let y : s := ⟨fun i => x (Sum.inl (some i)), hsx⟩
      refine ⟨by rw [ht]; norm_num, by rw [ht], y, fun _ => rfl, ?_⟩
      rw [ht, sub_self, CenteredPole.scale_zero c (f y) (hfc₀ y)]
      exact hz

end
end Submission.Obl.hs304_supported_global_region_contraction
