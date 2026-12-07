import Mathlib

/-!
The second-order algebra of the Ricci-DeTurck equation. The entries `a i j`
represent the inverse metric at a point and `J p q i j` represents
`∂p ∂q gᵢⱼ`. These algebraic identities isolate the strictly parabolic
principal part; they do not assert existence of a parabolic solution.
-/

open scoped BigOperators

noncomputable section

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
namespace DeTurck

variable {ι : Type*} [Fintype ι]

/-- The part of `∂r Γᵏᵢⱼ` containing second derivatives of the metric. -/
def christoffelSecond (a : Matrix ι ι ℝ) (J : ι → ι → ι → ι → ℝ)
    (r k i j : ι) : ℝ :=
  (1 / 2 : ℝ) * ∑ l, a k l * (J r i j l + J r j i l - J r l i j)

/-- The second-order part of `Ricᵢⱼ = ∂k Γᵏᵢⱼ - ∂j Γᵏᵢₖ + lower order`. -/
def ricciSecond (a : Matrix ι ι ℝ) (J : ι → ι → ι → ι → ℝ)
    (i j : ι) : ℝ :=
  ∑ k, (christoffelSecond a J k k i j - christoffelSecond a J j k i k)

/-- The second-order part of the Lie derivative by the DeTurck field,
whose covector principal part is `aᵖᑫ (∂p g_qj - (∂j g_pq)/2)`. -/
def deTurckSecond (a : Matrix ι ι ℝ) (J : ι → ι → ι → ι → ℝ)
    (i j : ι) : ℝ :=
  ∑ p, ∑ q, a p q * (J i p q j + J j p q i - J i j p q)

/-- The inverse-metric Laplacian principal part on a symmetric two-tensor. -/
def laplaceSecond (a : Matrix ι ι ℝ) (J : ι → ι → ι → ι → ℝ)
    (i j : ι) : ℝ :=
  ∑ p, ∑ q, a p q * J p q i j

lemma christoffelSecond_trace (a : Matrix ι ι ℝ)
    (ha : ∀ p q, a p q = a q p) (J : ι → ι → ι → ι → ℝ) (r i : ι) :
    ∑ k, christoffelSecond a J r k i k =
      (1 / 2 : ℝ) * ∑ p, ∑ q, a p q * J r i p q := by
  have hswap : (∑ p, ∑ q, a p q * J r q i p) =
      ∑ p, ∑ q, a p q * J r p i q := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    rw [ha q p]
  simp only [christoffelSecond, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hswap]
  ring

lemma ricciSecond_eq (a : Matrix ι ι ℝ) (ha : ∀ p q, a p q = a q p)
    (J : ι → ι → ι → ι → ℝ) (i j : ι) :
    ricciSecond a J i j = (1 / 2 : ℝ) *
      ∑ p, ∑ q, a p q *
        (J p i j q + J p j i q - J p q i j - J j i p q) := by
  rw [ricciSecond, Finset.sum_sub_distrib, christoffelSecond_trace a ha]
  simp only [christoffelSecond, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]

/-- The DeTurck correction cancels the non-Laplacian second derivatives. -/
theorem second_order_cancellation (a : Matrix ι ι ℝ)
    (ha : ∀ p q, a p q = a q p) (J : ι → ι → ι → ι → ℝ)
    (hderiv : ∀ p q i j, J p q i j = J q p i j)
    (hmetric : ∀ p q i j, J p q i j = J p q j i) (i j : ι) :
    -2 * ricciSecond a J i j + deTurckSecond a J i j = laplaceSecond a J i j := by
  rw [ricciSecond_eq a ha]
  simp only [deTurckSecond, laplaceSecond, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  rw [hderiv p i j q, hmetric i p j q, hderiv p j i q, hmetric j p i q,
    hderiv j i p q]
  ring

/-- A rank-one derivative jet used to read off the principal symbol. -/
def symbolJet (ξ : ι → ℝ) (h : Matrix ι ι ℝ) (p q i j : ι) : ℝ :=
  ξ p * ξ q * h i j

omit [Fintype ι] in
lemma symbolJet_deriv (ξ : ι → ℝ) (h : Matrix ι ι ℝ) (p q i j : ι) :
    symbolJet ξ h p q i j = symbolJet ξ h q p i j := by
  unfold symbolJet
  ring

omit [Fintype ι] in
lemma symbolJet_metric (ξ : ι → ℝ) (h : Matrix ι ι ℝ)
    (hh : ∀ i j, h i j = h j i) (p q i j : ι) :
    symbolJet ξ h p q i j = symbolJet ξ h p q j i := by
  simp only [symbolJet, hh i j]

/-- The scalar elliptic symbol of the inverse metric. -/
def quadraticSymbol (a : Matrix ι ι ℝ) (ξ : ι → ℝ) : ℝ :=
  ∑ p, ∑ q, a p q * ξ p * ξ q

lemma laplaceSecond_symbolJet (a : Matrix ι ι ℝ) (ξ : ι → ℝ)
    (h : Matrix ι ι ℝ) (i j : ι) :
    laplaceSecond a (symbolJet ξ h) i j = quadraticSymbol a ξ * h i j := by
  simp only [laplaceSecond, symbolJet, quadraticSymbol, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- With derivatives replaced by a real covector, the Ricci-DeTurck principal
symbol is the scalar inverse-metric symbol times the identity on symmetric tensors. -/
theorem principal_symbol (a : Matrix ι ι ℝ) (ha : ∀ p q, a p q = a q p)
    (ξ : ι → ℝ) (h : Matrix ι ι ℝ) (hh : ∀ i j, h i j = h j i) (i j : ι) :
    -2 * ricciSecond a (symbolJet ξ h) i j + deTurckSecond a (symbolJet ξ h) i j =
      quadraticSymbol a ξ * h i j := by
  rw [second_order_cancellation a ha _ (symbolJet_deriv ξ h) (symbolJet_metric ξ h hh),
    laplaceSecond_symbolJet]

lemma quadraticSymbol_eq_dotProduct (a : Matrix ι ι ℝ) (ξ : ι → ℝ) :
    quadraticSymbol a ξ = dotProduct ξ (a.mulVec ξ) := by
  simp only [quadraticSymbol, dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

lemma quadraticSymbol_pos {a : Matrix ι ι ℝ} (ha : a.PosDef)
    {ξ : ι → ℝ} (hξ : ξ ≠ 0) : 0 < quadraticSymbol a ξ := by
  rw [quadraticSymbol_eq_dotProduct]
  simpa only [star_trivial] using ha.dotProduct_mulVec_pos hξ

/-- Inverting a positive-definite metric preserves the strict ellipticity
required in the principal-symbol calculation. -/
theorem inverse_metric_symbol_pos [DecidableEq ι] {g : Matrix ι ι ℝ} (hg : g.PosDef)
    {ξ : ι → ℝ} (hξ : ξ ≠ 0) : 0 < quadraticSymbol g⁻¹ ξ :=
  quadraticSymbol_pos hg.inv hξ


@[simp] lemma quadraticSymbol_zero (a : Matrix ι ι ℝ) :
    quadraticSymbol a 0 = 0 := by
  simp [quadraticSymbol]

lemma quadraticSymbol_smul (a : Matrix ι ι ℝ) (c : ℝ) (ξ : ι → ℝ) :
    quadraticSymbol a (c • ξ) = c ^ 2 * quadraticSymbol a ξ := by
  simp only [quadraticSymbol, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

lemma continuous_quadraticSymbol (a : Matrix ι ι ℝ) : Continuous (quadraticSymbol a) := by
  unfold quadraticSymbol
  fun_prop

/-- The positive scalar symbol has a uniform quadratic lower bound in each
coordinate vector space. The norm here is the standard finite-product norm. -/
theorem quadraticSymbol_coercive {a : Matrix ι ι ℝ} (ha : a.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ ξ : ι → ℝ, c * ‖ξ‖ ^ 2 ≤ quadraticSymbol a ξ := by
  obtain ⟨c, hc, hmin⟩ := (isCompact_sphere (0 : ι → ℝ) 1).exists_forall_le'
    (continuous_quadraticSymbol a).continuousOn (a := (0 : ℝ)) (by
      intro ξ hξ
      apply quadraticSymbol_pos ha
      intro hz
      simp [hz] at hξ)
  refine ⟨c, hc, fun ξ => ?_⟩
  by_cases hξ : ξ = 0
  · simp [hξ]
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let z : ι → ℝ := ‖ξ‖⁻¹ • ξ
  have hz : z ∈ Metric.sphere (0 : ι → ℝ) 1 := by
    simp [z, norm_smul, inv_mul_cancel₀ hn.ne']
  have hscale : ‖ξ‖ • z = ξ := by
    simp [z, smul_smul, mul_inv_cancel₀ hn.ne']
  calc
    c * ‖ξ‖ ^ 2 ≤ quadraticSymbol a z * ‖ξ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hmin z hz) (sq_nonneg _)
    _ = quadraticSymbol a (‖ξ‖ • z) := by rw [quadraticSymbol_smul a ‖ξ‖ z]; ring
    _ = quadraticSymbol a ξ := by rw [hscale]

/-- Pairing the symbol with a symmetric tensor yields a positive scalar times
the sum of squares of its components. -/
theorem principal_symbol_energy (a : Matrix ι ι ℝ) (ha : ∀ p q, a p q = a q p)
    (ξ : ι → ℝ) (h : Matrix ι ι ℝ) (hh : ∀ i j, h i j = h j i) :
    (∑ i, ∑ j, h i j *
      (-2 * ricciSecond a (symbolJet ξ h) i j + deTurckSecond a (symbolJet ξ h) i j)) =
      quadraticSymbol a ξ * ∑ i, ∑ j, (h i j) ^ 2 := by
  simp only [principal_symbol a ha ξ h hh, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A uniform coercivity constant for the DeTurck principal symbol at any
positive-definite metric, on all symmetric two-tensors. -/
theorem inverse_metric_uniform_parabolicity [DecidableEq ι]
    {g : Matrix ι ι ℝ} (hg : g.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ξ : ι → ℝ) (h : Matrix ι ι ℝ),
      (∀ i j, h i j = h j i) →
      c * ‖ξ‖ ^ 2 * (∑ i, ∑ j, (h i j) ^ 2) ≤
        ∑ i, ∑ j, h i j *
          (-2 * ricciSecond g⁻¹ (symbolJet ξ h) i j +
            deTurckSecond g⁻¹ (symbolJet ξ h) i j) := by
  have ha : ∀ p q, g⁻¹ p q = g⁻¹ q p := by
    intro p q
    simpa only [Matrix.conjTranspose_apply, star_trivial] using
      congrArg (fun A : Matrix ι ι ℝ => A q p) hg.inv.isHermitian
  obtain ⟨c, hc, hbound⟩ := quadraticSymbol_coercive hg.inv
  refine ⟨c, hc, fun ξ h hh => ?_⟩
  rw [principal_symbol_energy g⁻¹ ha ξ h hh]
  exact mul_le_mul_of_nonneg_right (hbound ξ)
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (h i j))

end DeTurck
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
