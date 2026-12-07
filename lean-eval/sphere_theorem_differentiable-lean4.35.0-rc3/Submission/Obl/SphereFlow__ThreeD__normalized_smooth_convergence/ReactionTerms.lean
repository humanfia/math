import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.ReactionSources
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.GradedQuadratic
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.RawQuadraticReaction
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.QuadraticCommutator

/-! An explicit homogeneous quadratic expression for every differentiated reaction. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  (d : Fin 3 → Derivation ℝ R R) (Γ : Fin 3 → Fin 3 → Fin 3 → R)
  (g P : Fin 3 → Fin 3 → R)
  (hmet : ∀ m i j, d m (g i j) = ∑ k, (Γ k m i * g k j + g i k * Γ k m j))
  (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
  (good : (R →ₐ[ℝ] ℝ) → Prop)
  (hg0 : ∀ φ, good φ → ∀ i j, |φ (g i j)| ≤ 1)
  (hP0 : ∀ φ, good φ → ∀ i j, |φ (P i j)| ≤ 1)

noncomputable def baseReactionTerms : List (QuadraticTensorTerm ReactionIndex d Γ
    (reactionConnection Γ) (covTwoConnection Γ) good) := [
  { left := .curvature 0, right := .ricci, leftOrder := 0, rightOrder := 0,
    operation := ricciReactionOperation d Γ P hP good hP0 },
  { left := .ricci, right := .ricci, leftOrder := 0, rightOrder := 0,
    operation := (ricciNormMetricOperation d Γ g P hmet hP good hg0 hP0).scale (-2/3) },
  { left := .ricci, right := .ricci, leftOrder := 0, rightOrder := 0,
    operation := (traceTimesOperation d (covTwoConnection Γ) Γ P hP good hP0).scale (2/3) }]

noncomputable def commutatorReactionTerms (k : ℕ) : List (QuadraticTensorTerm ReactionIndex d Γ
    (reactionConnection Γ) (jetConnection (covTwoConnection Γ) Γ (k+1)) good) := [
  { left := .variation k, right := .tracefree, leftOrder := 0, rightOrder := k,
    operation := variationActionOperation d (jetConnection (covTwoConnection Γ) Γ k) Γ good },
  { left := .curvature k, right := .tracefree, leftOrder := 0, rightOrder := k+1,
    operation := (curvatureGradientOperation d (jetConnection (covTwoConnection Γ) Γ k) Γ P hP good hP0).scale (-1) },
  { left := .curvature (k+1), right := .tracefree, leftOrder := 0, rightOrder := k+1,
    operation := (prolongedCurvatureOperation d (jetConnection (covTwoConnection Γ) Γ k) Γ P hP good hP0).scale (-1) },
  { left := .curvature k, right := .tracefree, leftOrder := 1, rightOrder := k,
    operation := (curvatureDerivativeOperation d (jetConnection (covTwoConnection Γ) Γ k) Γ P hP good hP0).scale (-1) }]

noncomputable def reactionTerms : (k : ℕ) → List (QuadraticTensorTerm ReactionIndex d Γ
    (reactionConnection Γ) (jetConnection (covTwoConnection Γ) Γ k) good)
  | 0 => baseReactionTerms d Γ g P hmet hP good hg0 hP0
  | k+1 => List.append (α := QuadraticTensorTerm ReactionIndex d Γ (reactionConnection Γ)
      (jetConnection (covTwoConnection Γ) Γ (k+1)) good)
      (quadraticDerivative (reactionTerms k)) (commutatorReactionTerms d Γ P hP good hP0 k)

theorem baseReactionTerms_grade :
    ∀ T ∈ baseReactionTerms d Γ g P hmet hP good hg0 hP0, T.grade reactionOffset = 0 := by
  intro T hT
  simp only [baseReactionTerms, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl <;> rfl

theorem commutatorReactionTerms_grade (k : ℕ) :
    ∀ T ∈ commutatorReactionTerms d Γ P hP good hP0 k, T.grade reactionOffset = k+1 := by
  intro T hT
  simp only [commutatorReactionTerms, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl <;>
    simp only [QuadraticTensorTerm.grade, reactionOffset] <;> omega

theorem reactionTerms_grade : ∀ k, ∀ T ∈ reactionTerms d Γ g P hmet hP good hg0 hP0 k,
    T.grade reactionOffset = k := by
  intro k
  induction k with
  | zero => exact baseReactionTerms_grade d Γ g P hmet hP good hg0 hP0
  | succ k ih =>
    intro T hT
    change T ∈ List.append (α := QuadraticTensorTerm ReactionIndex d Γ (reactionConnection Γ)
      (jetConnection (covTwoConnection Γ) Γ (k+1)) good)
      (quadraticDerivative (reactionTerms d Γ g P hmet hP good hg0 hP0 k))
      (commutatorReactionTerms d Γ P hP good hP0 k) at hT
    rcases List.mem_append.mp hT with h | h
    · exact quadraticDerivative_grade reactionOffset _ ih T h
    · exact commutatorReactionTerms_grade d Γ P hP good hP0 k T h

theorem baseReactionTerms_value (dt : Derivation ℝ R R) (Rc : Fin 3 → Fin 3 → R) (S : R)
    (hS : S = ∑ i, ∑ j, P i j * Rc i j) :
    quadraticValue (baseReactionTerms d Γ g P hmet hP good hg0 hP0)
      (reactionSourceTensor d dt Γ g Rc S) =
      Function.uncurry (tracefreeRawReaction d Γ g P Rc S) := by
  have he := tracefreeRawReaction_quadratic d Γ g P Rc S hmet hP hS good hg0 hP0
  simp only [baseReactionTerms, quadraticValue, List.map_cons, List.sum_cons, List.map_nil,
    List.sum_nil, add_zero, QuadraticTensorTerm.value, reactionSourceTensor, jetSection, jetConnection]
  convert he.symm using 1 <;> abel

theorem quadraticValue_append {ν : Type} [Fintype ν]
    {D : Fin 3 → ν → ν → R}
    (L K : List (QuadraticTensorTerm ReactionIndex d Γ (reactionConnection Γ) D good))
    (q : (s : ReactionSource) → ReactionIndex s → R) :
    quadraticValue (L++K) q = quadraticValue L q + quadraticValue K q := by
  simp only [quadraticValue, List.map_append, List.sum_append]

set_option maxHeartbeats 1200000 in
theorem reactionTerms_value
    (dt : Derivation ℝ R R) (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (hdt : ∀ i f, dt (d i f) = d i (dt f))
    (hΓ : ∀ k i j, Γ k i j = Γ k j i) (hPs : ∀ i j, P i j = P j i)
    (Rc : Fin 3 → Fin 3 → R) (S : R) (hS : S = ∑ i, ∑ j, P i j * Rc i j)
    (hbase : jetReaction d dt (covTwoConnection Γ) Γ P (Function.uncurry (tracefreeTensor g Rc S)) 0 =
      Function.uncurry (tracefreeRawReaction d Γ g P Rc S)) :
    ∀ k, quadraticValue (reactionTerms d Γ g P hmet hP good hg0 hP0 k)
      (reactionSourceTensor d dt Γ g Rc S) =
      jetReaction d dt (covTwoConnection Γ) Γ P (Function.uncurry (tracefreeTensor g Rc S)) k := by
  intro k
  induction k with
  | zero => exact (baseReactionTerms_value d Γ g P hmet hP good hg0 hP0 dt Rc S hS).trans hbase.symm
  | succ k ih =>
    erw [reactionTerms, quadraticValue_append d Γ good, ← quadraticDerivative_value, ih,
      jetReaction_succ_operations d dt hd hdt (covTwoConnection Γ) Γ hΓ P hPs hP good hP0]
    simp only [commutatorReactionTerms, quadraticValue, List.map_cons, List.sum_cons,
      List.map_nil, List.sum_nil, add_zero, QuadraticTensorTerm.value,
      reactionSourceTensor, reactionConnection, BoundedParallelBilinear.scale]
    dsimp only [jetSection, jetConnection]
    erw [arrayBilinear_coeff_real_smul (-1) (curvatureGradientOperation d (jetConnection (covTwoConnection Γ) Γ k) Γ P hP good hP0).coeff,
      arrayBilinear_coeff_real_smul (-1) (prolongedCurvatureOperation d (jetConnection (covTwoConnection Γ) Γ k) Γ P hP good hP0).coeff,
      arrayBilinear_coeff_real_smul (-1) (curvatureDerivativeOperation d (jetConnection (covTwoConnection Γ) Γ k) Γ P hP good hP0).coeff]
    simp only [neg_one_smul]
    abel

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
