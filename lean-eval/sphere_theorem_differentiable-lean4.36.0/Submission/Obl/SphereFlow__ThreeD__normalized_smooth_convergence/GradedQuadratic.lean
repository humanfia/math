import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.QuadraticTensors

/-! Quadratic expressions with intrinsic derivative offsets and source bounds. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

universe u

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {ι ν σ : Type u} [Fintype ι] [Fintype ν]
  {J : σ → Type u} [∀ s, Fintype (J s)]
  {d : ι → Derivation ℝ R R} {Γ : ι → ι → ι → R}
  {A : (s : σ) → ι → J s → J s → R}
  {D : ι → ν → ν → R} {good : (R →ₐ[ℝ] ℝ) → Prop}

def QuadraticTensorTerm.grade (T : QuadraticTensorTerm J d Γ A D good) (o : σ → ℕ) : ℕ :=
  (o T.left + T.leftOrder) + (o T.right + T.rightOrder)

noncomputable def QuadraticTensorTerm.weightedWeight
    (T : QuadraticTensorTerm J d Γ A D good) (w : σ → ℝ) : ℝ :=
  T.weight * w T.left * w T.right

theorem QuadraticTensorTerm.weightedWeight_nonneg
    (T : QuadraticTensorTerm J d Γ A D good) (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s) :
    0 ≤ T.weightedWeight w := mul_nonneg (mul_nonneg T.weight_nonneg (hw _)) (hw _)

theorem QuadraticTensorTerm.deriveLeft_grade
    (T : QuadraticTensorTerm J d Γ A D good) (o : σ → ℕ) :
    T.deriveLeft.grade o = T.grade o + 1 := by
  simp only [grade, deriveLeft]
  omega

theorem QuadraticTensorTerm.deriveRight_grade
    (T : QuadraticTensorTerm J d Γ A D good) (o : σ → ℕ) :
    T.deriveRight.grade o = T.grade o + 1 := by
  simp only [grade, deriveRight]
  omega

theorem QuadraticTensorTerm.deriveLeft_weightedWeight
    (T : QuadraticTensorTerm J d Γ A D good) (w : σ → ℝ) :
    T.deriveLeft.weightedWeight w = Fintype.card ι * T.weightedWeight w := by
  change (Fintype.card (ι × JetIndex ι (J T.left) T.leftOrder) : ℝ) *
    Fintype.card (JetIndex ι (J T.right) T.rightOrder) * T.operation.bound * w T.left * w T.right = _
  rw [Fintype.card_prod, Nat.cast_mul]
  simp only [weightedWeight, weight]
  ring

theorem QuadraticTensorTerm.deriveRight_weightedWeight
    (T : QuadraticTensorTerm J d Γ A D good) (w : σ → ℝ) :
    T.deriveRight.weightedWeight w = Fintype.card ι * T.weightedWeight w := by
  change (Fintype.card (JetIndex ι (J T.left) T.leftOrder) : ℝ) *
    Fintype.card (ι × JetIndex ι (J T.right) T.rightOrder) * T.operation.bound * w T.left * w T.right = _
  rw [Fintype.card_prod, Nat.cast_mul]
  simp only [weightedWeight, weight]
  ring

theorem QuadraticTensorTerm.graded_value_bound
    (T : QuadraticTensorTerm J d Γ A D good) (q : (s : σ) → J s → R)
    (φ : R →ₐ[ℝ] ℝ) (hφ : good φ) (o : σ → ℕ) (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hq : ∀ s n p, |φ (jetSection d (A s) Γ (q s) n p)| ≤ w s * a (o s+n)) (c : ν) :
    |φ (T.value q c)| ≤ T.weightedWeight w *
      a (o T.left + T.leftOrder) * a (o T.right + T.rightOrder) := by
  have h := abs_arrayBilinear_le φ T.operation.coeff _ _ T.operation.bound_nonneg
    (mul_nonneg (hw T.left) (ha _)) (T.operation.coeff_bound φ hφ)
    (hq T.left T.leftOrder) (hq T.right T.rightOrder) c
  change |φ (T.value q c)| ≤ _ at h
  convert h using 1
  simp only [weightedWeight, weight]
  ring

theorem QuadraticTensorTerm.graded_convolution_bound
    (T : QuadraticTensorTerm J d Γ A D good) (q : (s : σ) → J s → R)
    (φ : R →ₐ[ℝ] ℝ) (hφ : good φ) (o : σ → ℕ) (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hq : ∀ s n p, |φ (jetSection d (A s) Γ (q s) n p)| ≤ w s * a (o s+n))
    {k : ℕ} (hk : T.grade o = k) (c : ν) :
    |φ (T.value q c)| ≤ T.weightedWeight w * ∑ p ∈ antidiagonal k, a p.1 * a p.2 := by
  have hm : (o T.left+T.leftOrder,o T.right+T.rightOrder) ∈ antidiagonal k :=
    mem_antidiagonal.mpr hk
  have hs : a (o T.left+T.leftOrder) * a (o T.right+T.rightOrder) ≤
      ∑ p ∈ antidiagonal k, a p.1 * a p.2 :=
    single_le_sum (fun p _ => mul_nonneg (ha p.1) (ha p.2)) hm
  calc
    _ ≤ T.weightedWeight w * a (o T.left+T.leftOrder) * a (o T.right+T.rightOrder) :=
      T.graded_value_bound q φ hφ o w hw a ha hq c
    _ = T.weightedWeight w * (a (o T.left+T.leftOrder) * a (o T.right+T.rightOrder)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (T.weightedWeight_nonneg w hw)

noncomputable def quadraticWeight (w : σ → ℝ) (L : List (QuadraticTensorTerm J d Γ A D good)) : ℝ :=
  (L.map (fun T => T.weightedWeight w)).sum

theorem quadraticWeight_nonneg (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (L : List (QuadraticTensorTerm J d Γ A D good)) : 0 ≤ quadraticWeight w L := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨T,hT,rfl⟩ := List.mem_map.mp hx
  exact T.weightedWeight_nonneg w hw

theorem quadraticDerivative_weight (w : σ → ℝ)
    (L : List (QuadraticTensorTerm J d Γ A D good)) :
    quadraticWeight w (quadraticDerivative L) = 2 * Fintype.card ι * quadraticWeight w L := by
  induction L with
  | nil => simp [quadraticWeight, quadraticDerivative]
  | cons T L ih =>
    simp only [quadraticWeight, quadraticDerivative, List.flatMap_cons, List.map_append,
      List.sum_append, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
      List.cons_append, List.nil_append, add_zero, QuadraticTensorTerm.deriveLeft_weightedWeight,
      QuadraticTensorTerm.deriveRight_weightedWeight] at ih ⊢
    rw [ih]
    ring

theorem quadraticDerivative_grade (o : σ → ℕ)
    (L : List (QuadraticTensorTerm J d Γ A D good)) {k : ℕ}
    (hL : ∀ T ∈ L, T.grade o = k) :
    ∀ T ∈ quadraticDerivative L, T.grade o = k+1 := by
  intro T hT
  obtain ⟨S,hS,hT⟩ := List.mem_flatMap.mp hT
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl
  · rw [S.deriveLeft_grade, hL S hS]
  · rw [S.deriveRight_grade, hL S hS]

theorem quadraticValue_graded_bound
    (L : List (QuadraticTensorTerm J d Γ A D good))
    (q : (s : σ) → J s → R) (φ : R →ₐ[ℝ] ℝ) (hφ : good φ)
    (o : σ → ℕ) (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hq : ∀ s n p, |φ (jetSection d (A s) Γ (q s) n p)| ≤ w s * a (o s+n))
    {k : ℕ} (hL : ∀ T ∈ L, T.grade o = k) (c : ν) :
    |φ (quadraticValue L q c)| ≤ quadraticWeight w L * ∑ p ∈ antidiagonal k, a p.1 * a p.2 := by
  induction L with
  | nil => simp [quadraticValue, quadraticWeight]
  | cons T L ih =>
    have ht := T.graded_convolution_bound q φ hφ o w hw a ha hq (hL T (by simp)) c
    have hi := ih (fun S hS => hL S (by simp [hS]))
    dsimp only [quadraticWeight] at hi
    simp only [quadraticValue, quadraticWeight, List.map_cons, List.sum_cons, Pi.add_apply, map_add]
    calc
      _ ≤ |φ (T.value q c)| + |φ (quadraticValue L q c)| := abs_add_le _ _
      _ ≤ _ := by nlinarith

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
