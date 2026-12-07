import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.ReactionTerms
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.ReactionSourceBounds

/-! The coefficient constants depend only on derivative order. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

def baseReactionCost : ℝ :=
  5314410 * reactionSourceWeight (.curvature 0) * reactionSourceWeight .ricci +
    108 * (reactionSourceWeight .ricci)^2

def commutatorReactionCost (k : ℕ) : ℝ :=
  let N := (3:ℝ)^k*9
  3*N^3*reactionSourceWeight (.variation k) +
    1458*N^4*reactionSourceWeight (.curvature k) +
    177147*N^5*reactionSourceWeight (.curvature (k+1))

def reactionCost : ℕ → ℝ
  | 0 => baseReactionCost
  | k+1 => 6*reactionCost k + commutatorReactionCost k

theorem baseReactionCost_nonneg : 0 ≤ baseReactionCost := by
  unfold baseReactionCost
  exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (reactionSourceWeight_nonneg _))
    (reactionSourceWeight_nonneg _)) (mul_nonneg (by norm_num) (sq_nonneg _))

theorem commutatorReactionCost_nonneg (k : ℕ) : 0 ≤ commutatorReactionCost k := by
  unfold commutatorReactionCost
  have h1 := reactionSourceWeight_nonneg (.variation k)
  have h2 := reactionSourceWeight_nonneg (.curvature k)
  have h3 := reactionSourceWeight_nonneg (.curvature (k+1))
  positivity

theorem reactionCost_nonneg : ∀ k, 0 ≤ reactionCost k := by
  intro k
  induction k with
  | zero => exact baseReactionCost_nonneg
  | succ k ih => exact add_nonneg (mul_nonneg (by norm_num) ih) (commutatorReactionCost_nonneg k)

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  (d : Fin 3 → Derivation ℝ R R) (Γ : Fin 3 → Fin 3 → Fin 3 → R)
  (g P : Fin 3 → Fin 3 → R)
  (hmet : ∀ m i j, d m (g i j) = ∑ k, (Γ k m i * g k j + g i k * Γ k m j))
  (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
  (good : (R →ₐ[ℝ] ℝ) → Prop)
  (hg0 : ∀ φ, good φ → ∀ i j, |φ (g i j)| ≤ 1)
  (hP0 : ∀ φ, good φ → ∀ i j, |φ (P i j)| ≤ 1)

set_option maxHeartbeats 1200000 in
theorem baseReactionTerms_weight :
    quadraticWeight reactionSourceWeight (baseReactionTerms d Γ g P hmet hP good hg0 hP0) = baseReactionCost := by
  norm_num [quadraticWeight, baseReactionTerms, QuadraticTensorTerm.weightedWeight, QuadraticTensorTerm.weight,
    ricciReactionOperation, ricciNormMetricOperation, traceTimesOperation, curvatureTraceOperation,
    endomorphismApplyOperation, transposeTwoOperation, pairTimesOperation,
    BoundedParallelBilinear.add, BoundedParallelBilinear.scale, BoundedParallelBilinear.postcomp,
    BoundedParallelBilinear.liftLeft, BoundedParallelLinear.comp,
    card_jetIndex, ReactionIndex, Fintype.card_prod, reactionSourceWeight, inducedConnectionCost,
    baseReactionCost]
  dsimp only [ReactionIndex, reactionIndexFintype, jetIndexFintype]
  norm_num [Fintype.card_prod]

set_option maxHeartbeats 1600000 in
theorem commutatorReactionTerms_weight (k : ℕ) :
    quadraticWeight reactionSourceWeight (commutatorReactionTerms d Γ P hP good hP0 k) = commutatorReactionCost k := by
  simp only [quadraticWeight, commutatorReactionTerms, List.map_cons, List.sum_cons,
    List.map_nil, List.sum_nil, add_zero, QuadraticTensorTerm.weightedWeight, QuadraticTensorTerm.weight,
    variationActionOperation, curvatureGradientOperation, prolongedCurvatureOperation,
    curvatureDerivativeOperation, endomorphismApplyOperation, traceTwoOperation, swapTwoOperation,
    BoundedParallelBilinear.scale, BoundedParallelBilinear.postcomp, BoundedParallelBilinear.liftLeft,
    BoundedParallelBilinear.liftRight, BoundedParallelBilinear.flip,
    BoundedParallelLinear.comp, BoundedParallelLinear.lift,
    card_jetIndex, ReactionIndex, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_zero, one_mul, abs_neg, abs_one,
    reactionSourceWeight, commutatorReactionCost, pow_succ]
  ring

theorem reactionTerms_weight : ∀ k,
    quadraticWeight reactionSourceWeight (reactionTerms d Γ g P hmet hP good hg0 hP0 k) = reactionCost k := by
  intro k
  induction k with
  | zero => exact baseReactionTerms_weight d Γ g P hmet hP good hg0 hP0
  | succ k ih =>
    erw [reactionTerms]
    change quadraticWeight reactionSourceWeight
      (List.append (quadraticDerivative (reactionTerms d Γ g P hmet hP good hg0 hP0 k))
        (commutatorReactionTerms d Γ P hP good hP0 k)) = _
    have hadd : ∀ (L K : List (QuadraticTensorTerm ReactionIndex d Γ (reactionConnection Γ)
        (jetConnection (covTwoConnection Γ) Γ (k+1)) good)),
        quadraticWeight reactionSourceWeight (L++K) = quadraticWeight reactionSourceWeight L +
          quadraticWeight reactionSourceWeight K := by
      intro L K
      simp only [quadraticWeight, List.map_append, List.sum_append]
    erw [hadd, quadraticDerivative_weight, ih, commutatorReactionTerms_weight]
    norm_num [reactionCost]

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
