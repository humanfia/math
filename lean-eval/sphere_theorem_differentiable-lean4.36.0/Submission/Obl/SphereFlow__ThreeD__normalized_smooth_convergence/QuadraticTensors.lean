import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.ParallelBilinear

/-! Quadratic tensor expressions retain their form under covariant differentiation. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

universe u

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {ι ν σ : Type u} [Fintype ι] [Fintype ν]
  (J : σ → Type u) [∀ s, Fintype (J s)]
  (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R)
  (A : (s : σ) → ι → J s → J s → R)
  (D : ι → ν → ν → R) (good : (R →ₐ[ℝ] ℝ) → Prop)

/-- One parallel contraction of two differentiated source tensors. -/
structure QuadraticTensorTerm where
  left : σ
  right : σ
  leftOrder : ℕ
  rightOrder : ℕ
  operation : BoundedParallelBilinear d (jetConnection (A left) Γ leftOrder)
    (jetConnection (A right) Γ rightOrder) D good

variable {J d Γ A D good}

def QuadraticTensorTerm.degree (T : QuadraticTensorTerm J d Γ A D good) : ℕ :=
  T.leftOrder + T.rightOrder

noncomputable def QuadraticTensorTerm.value
    (T : QuadraticTensorTerm J d Γ A D good) (q : (s : σ) → J s → R) : ν → R :=
  arrayBilinear T.operation.coeff (jetSection d (A T.left) Γ (q T.left) T.leftOrder)
    (jetSection d (A T.right) Γ (q T.right) T.rightOrder)

noncomputable def QuadraticTensorTerm.deriveLeft
    (T : QuadraticTensorTerm J d Γ A D good) :
    QuadraticTensorTerm J d Γ A (prolongedConnection D Γ) good where
  left := T.left
  right := T.right
  leftOrder := T.leftOrder+1
  rightOrder := T.rightOrder
  operation := T.operation.liftLeft Γ

noncomputable def QuadraticTensorTerm.deriveRight
    (T : QuadraticTensorTerm J d Γ A D good) :
    QuadraticTensorTerm J d Γ A (prolongedConnection D Γ) good where
  left := T.left
  right := T.right
  leftOrder := T.leftOrder
  rightOrder := T.rightOrder+1
  operation := T.operation.liftRight Γ

theorem QuadraticTensorTerm.deriveLeft_degree
    (T : QuadraticTensorTerm J d Γ A D good) : T.deriveLeft.degree = T.degree+1 := by
  simp only [degree, deriveLeft]
  omega

theorem QuadraticTensorTerm.deriveRight_degree
    (T : QuadraticTensorTerm J d Γ A D good) : T.deriveRight.degree = T.degree+1 := by
  simp only [degree, deriveRight]
  omega

/-- Covariant differentiation differentiates either source, and the contraction
remains parallel with a bounded coefficient array. -/
theorem QuadraticTensorTerm.derivative
    (T : QuadraticTensorTerm J d Γ A D good) (q : (s : σ) → J s → R) :
    (fun p : ι × ν => bundleD d D p.1 (T.value q) p.2) =
      T.deriveLeft.value q + T.deriveRight.value q :=
  parallelBilinear_derivative T.operation.parallel _ _

noncomputable def QuadraticTensorTerm.weight
    (T : QuadraticTensorTerm J d Γ A D good) : ℝ :=
  (Fintype.card (JetIndex ι (J T.left) T.leftOrder) : ℝ) *
    (Fintype.card (JetIndex ι (J T.right) T.rightOrder) : ℝ) * T.operation.bound

theorem QuadraticTensorTerm.weight_nonneg
    (T : QuadraticTensorTerm J d Γ A D good) : 0 ≤ T.weight := by
  unfold weight
  exact mul_nonneg (by positivity) T.operation.bound_nonneg

theorem QuadraticTensorTerm.value_bound
    (T : QuadraticTensorTerm J d Γ A D good) (q : (s : σ) → J s → R)
    (φ : R →ₐ[ℝ] ℝ) (hφ : good φ) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hq : ∀ s n p, |φ (jetSection d (A s) Γ (q s) n p)| ≤ a n) (c : ν) :
    |φ (T.value q c)| ≤ T.weight * a T.leftOrder * a T.rightOrder :=
  abs_arrayBilinear_le φ T.operation.coeff _ _ T.operation.bound_nonneg (ha T.leftOrder)
    (T.operation.coeff_bound φ hφ) (hq T.left T.leftOrder) (hq T.right T.rightOrder) c

theorem QuadraticTensorTerm.value_convolution_bound
    (T : QuadraticTensorTerm J d Γ A D good) (q : (s : σ) → J s → R)
    (φ : R →ₐ[ℝ] ℝ) (hφ : good φ) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hq : ∀ s n p, |φ (jetSection d (A s) Γ (q s) n p)| ≤ a n)
    {k : ℕ} (hk : T.degree = k) (c : ν) :
    |φ (T.value q c)| ≤ T.weight * ∑ p ∈ antidiagonal k, a p.1 * a p.2 := by
  have hm : (T.leftOrder,T.rightOrder) ∈ (antidiagonal k : Finset (ℕ × ℕ)) :=
    mem_antidiagonal.mpr hk
  have hs : a T.leftOrder * a T.rightOrder ≤ ∑ p ∈ antidiagonal k, a p.1 * a p.2 :=
    single_le_sum (fun p _ => mul_nonneg (ha p.1) (ha p.2)) hm
  calc
    _ ≤ T.weight * a T.leftOrder * a T.rightOrder := T.value_bound q φ hφ a ha hq c
    _ = T.weight * (a T.leftOrder * a T.rightOrder) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs T.weight_nonneg

noncomputable def quadraticValue
    (L : List (QuadraticTensorTerm J d Γ A D good)) (q : (s : σ) → J s → R) : ν → R :=
  (L.map (fun T => T.value q)).sum

noncomputable def quadraticDerivative
    (L : List (QuadraticTensorTerm J d Γ A D good)) :
    List (QuadraticTensorTerm J d Γ A (prolongedConnection D Γ) good) :=
  L.flatMap (fun T => [T.deriveLeft, T.deriveRight])

theorem quadraticDerivative_value
    (L : List (QuadraticTensorTerm J d Γ A D good)) (q : (s : σ) → J s → R) :
    (fun p : ι × ν => bundleD d D p.1 (quadraticValue L q) p.2) =
      quadraticValue (quadraticDerivative L) q := by
  induction L with
  | nil =>
    funext ⟨i,c⟩
    simp [quadraticValue, quadraticDerivative, bundleD]
  | cons T L ih =>
    have hT := T.derivative q
    funext ⟨i,c⟩
    have ht := congrFun hT (i,c)
    have hi := congrFun ih (i,c)
    simp only [quadraticValue, quadraticDerivative, List.flatMap_cons, List.map_append,
      List.sum_append, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
      List.cons_append, List.nil_append, add_zero, bundleD_add, Pi.add_apply] at hi ht ⊢
    rw [ht, hi]
    ring

theorem quadraticDerivative_degree
    (L : List (QuadraticTensorTerm J d Γ A D good)) {k : ℕ}
    (hL : ∀ T ∈ L, T.degree = k) :
    ∀ T ∈ quadraticDerivative L, T.degree = k+1 := by
  intro T hT
  obtain ⟨S,hS,hT⟩ := List.mem_flatMap.mp hT
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl
  · rw [S.deriveLeft_degree, hL S hS]
  · rw [S.deriveRight_degree, hL S hS]

theorem quadraticValue_convolution_bound
    (L : List (QuadraticTensorTerm J d Γ A D good))
    (q : (s : σ) → J s → R) (φ : R →ₐ[ℝ] ℝ) (hφ : good φ)
    (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hq : ∀ s n p, |φ (jetSection d (A s) Γ (q s) n p)| ≤ a n)
    {k : ℕ} (hL : ∀ T ∈ L, T.degree = k) (c : ν) :
    |φ (quadraticValue L q c)| ≤
      (L.map QuadraticTensorTerm.weight).sum * ∑ p ∈ antidiagonal k, a p.1 * a p.2 := by
  induction L with
  | nil => simp [quadraticValue]
  | cons T L ih =>
    have ht := T.value_convolution_bound q φ hφ a ha hq (hL T (by simp)) c
    have hi := ih (fun S hS => hL S (by simp [hS]))
    simp only [quadraticValue, List.map_cons, List.sum_cons, Pi.add_apply, map_add]
    calc
      _ ≤ |φ (T.value q c)| + |φ (quadraticValue L q c)| := abs_add_le _ _
      _ ≤ _ := by nlinarith

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
