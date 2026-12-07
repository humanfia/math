import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Order.OrderClosed
import Submission.Helpers
import Submission.Lorentzian

namespace Submission.Mason

open Filter
open LeanEval.Combinatorics.StrongMason
open MvPolynomial
open LinearMap (BilinForm)
open WeightedIndependence

variable {α : Type*} [Fintype α]

/-- All element coordinates are one, while the homogenizing coordinate is
the parameter `t`. -/
def boundaryPoint (t : ℝ) : Option α → ℝ
  | none => t
  | some _ => 1

/-- A polynomial whose evaluation is a fixed contraction of a Hessian. -/
noncomputable def hessianPolynomial (f : MvPolynomial (Option α) ℝ)
    (x y : Option α → ℝ) : MvPolynomial (Option α) ℝ :=
  ∑ i, ∑ j, C (x i * y j) * pderiv i (pderiv j f)

@[simp] theorem eval_hessianPolynomial (f : MvPolynomial (Option α) ℝ)
    (p x y : Option α → ℝ) :
    eval p (hessianPolynomial f x y) = Polynomial.hessianForm f p x y := by
  classical
  simp only [hessianPolynomial, map_sum, map_mul, eval_C,
    Polynomial.hessianForm_apply, Polynomial.hessian]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [Fintype α] in
theorem continuous_boundaryPoint :
    Continuous (boundaryPoint (α := α)) := by
  apply continuous_pi
  intro i
  cases i with
  | none =>
      change Continuous (fun t : ℝ ↦ t)
      exact continuous_id
  | some e =>
      change Continuous (fun _ : ℝ ↦ (1 : ℝ))
      exact continuous_const

theorem continuous_hessianForm_boundary
    (f : MvPolynomial (Option α) ℝ) (x y : Option α → ℝ) :
    Continuous (fun t ↦ Polynomial.hessianForm f (boundaryPoint t) x y) := by
  simpa only [Function.comp_def, eval_hessianPolynomial] using
    (MvPolynomial.continuous_eval (hessianPolynomial f x y)).comp
      (continuous_boundaryPoint (α := α))

/-- On the zero boundary, the weighted polynomial retains exactly its
top-degree independent-set monomials. -/
theorem eval_boundaryPoint_zero (N d : ℕ) (M : Matroid α) :
    eval (boundaryPoint (α := α) 0) (independencePoly N d M) =
      (independentSetCount M d : ℝ) := by
  classical
  rw [eval_independencePoly]
  have hterm (I : Finset α) (hI : I ∈ indepUpTo M d) :
      ((N - I.card).choose (d - I.card) : ℝ) *
          boundaryPoint (α := α) 0 none ^ (d - I.card) *
            ∏ e ∈ I, boundaryPoint (α := α) 0 (some e) =
        if I.card = d then (1 : ℝ) else 0 := by
    have hcard : I.card ≤ d := (mem_indepUpTo M d I).mp hI |>.1
    by_cases heq : I.card = d
    · simp [boundaryPoint, heq]
    · have hlt : I.card < d := lt_of_le_of_ne hcard heq
      have hpow : d - I.card ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt hlt)
      simp [boundaryPoint, heq, hpow]
  have hfamily : (indepUpTo M d).filter (fun I ↦ I.card = d) =
      Helpers.independentFinsets M d := by
    ext I
    simp only [Finset.mem_filter, mem_indepUpTo, Helpers.mem_independentFinsets]
    constructor
    · rintro ⟨⟨_, hIndep⟩, hcard⟩
      exact ⟨hcard, hIndep⟩
    · rintro ⟨hcard, hIndep⟩
      exact ⟨⟨hcard.le, hIndep⟩, hcard⟩
  calc
    (∑ I ∈ indepUpTo M d,
        ((N - I.card).choose (d - I.card) : ℝ) *
          boundaryPoint (α := α) 0 none ^ (d - I.card) *
            ∏ e ∈ I, boundaryPoint (α := α) 0 (some e)) =
        ∑ I ∈ indepUpTo M d, if I.card = d then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro I hI
      exact hterm I hI
    _ = (((indepUpTo M d).filter fun I ↦ I.card = d).card : ℝ) := by
      simp
    _ = ((Helpers.independentFinsets M d).card : ℝ) := by
      rw [hfamily]
    _ = (independentSetCount M d : ℝ) := by
      rw [Helpers.independentSetCount_eq_card]

/-- Strong Mason's inequality for a matroid on a finite ambient type, with
the ambient cardinality in the normalization. -/
theorem finite_ambient_strongMason (M : Matroid α) (k : ℕ)
    (hk : 0 < k) (hkn : k < Fintype.card α) :
    independentSetCount M (k - 1) * independentSetCount M (k + 1) *
          (k + 1) * (Fintype.card α - k + 1) ≤
      independentSetCount M k ^ 2 * k * (Fintype.card α - k) := by
  classical
  let N := Fintype.card α
  let f := independencePoly N (k + 1) M
  let p : ℝ → Option α → ℝ := boundaryPoint
  let u : Option α → ℝ := Pi.basisFun ℝ (Option α) none
  let v : Option α → ℝ := p 0
  let B : ℝ → BilinForm ℝ (Option α → ℝ) :=
    fun t ↦ Polynomial.hessianForm f (p t)
  have hdN : k + 1 ≤ N := by omega
  have hsize : Fintype.card (Core.Nonloops M) ≤ N := by
    exact Fintype.card_le_of_injective (f := Core.nonloopsEmbedding M)
      (Core.nonloopsEmbedding M).injective
  have hpositive (t : ℝ) (ht : 0 < t) :
      B t u u * B t v v ≤ B t u v ^ 2 := by
    have hp : ∀ i, 0 < p t i := by
      intro i
      cases i <;> simp [p, boundaryPoint, ht]
    have hlor : Hyperbolic.IsHyperbolicAt (B t) (p t) := by
      simpa only [B, f] using
        Lorentzian.independencePoly_hyperbolic N (k + 1) M hsize
          (by omega) hdN (p t) hp
    have huu : 0 < B t u u := by
      simpa only [B, f, u, Polynomial.hessianForm_basis] using
        hessian_none_none_pos M (by omega) hdN (p t) hp
    have hu := hlor.of_pos (Polynomial.hessianForm_isSymm f (p t)) huu
    exact hu.reverse_cauchy_schwarz (Polynomial.hessianForm_isSymm f (p t)) v
  have hcont (x y : Option α → ℝ) : Continuous (fun t ↦ B t x y) := by
    simpa only [B, f, p] using continuous_hessianForm_boundary f x y
  have hlimit : B 0 u u * B 0 v v ≤ B 0 u v ^ 2 := by
    have hnhds : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhds 0 := inf_le_left
    have hleft : Tendsto (fun t ↦ B t u u * B t v v)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (B 0 u u * B 0 v v)) :=
      ((hcont u u).mul (hcont v v)).continuousAt.mono_left hnhds
    have hright : Tendsto (fun t ↦ B t u v ^ 2)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (B 0 u v ^ 2)) :=
      ((hcont u v).pow 2).continuousAt.mono_left hnhds
    refine le_of_tendsto_of_tendsto hleft hright ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hpositive t ht
  have hhom := independencePoly_isHomogeneous N (k + 1) M
  have hvv : B 0 v v =
      ((k + 1 : ℕ) : ℝ) * (k : ℝ) *
        (independentSetCount M (k + 1) : ℝ) := by
    change Polynomial.hessianForm f (p 0) (p 0) (p 0) = _
    rw [Polynomial.hessianForm_point_point hhom]
    simp only [p, eval_boundaryPoint_zero]
    norm_num
  have huv : B 0 u v =
      ((N - k : ℕ) : ℝ) * (k : ℝ) *
        (independentSetCount M k : ℝ) := by
    change Polynomial.hessianForm f (p 0) u (p 0) = _
    rw [(Polynomial.hessianForm_isSymm f (p 0)).eq,
      Polynomial.hessianForm_point_left hhom]
    simp only [u, Pi.basisFun_apply, Finset.mul_sum]
    simp
    rw [Polynomial.gradient, pderiv_none_independencePoly M (by omega) hdN]
    simp only [map_mul, eval_C, p, eval_boundaryPoint_zero]
    have hkN : k ≤ N := by omega
    have hdeg : k + 1 - 1 = k := by omega
    have hfac :
        (N : ℝ) - ((k + 1 : ℕ) : ℝ) + 1 = ((N - k : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hkN]
      ring
    simp only [hdeg]
    rw [hfac]
    ring
  have huu : B 0 u u =
      ((N - k : ℕ) : ℝ) * ((N - k + 1 : ℕ) : ℝ) *
        (independentSetCount M (k - 1) : ℝ) := by
    change Polynomial.hessianForm f (p 0) u u = _
    simp only [u, Polynomial.hessianForm_basis, f, Polynomial.hessian]
    rw [pderiv_none_independencePoly M (by omega) hdN,
      MvPolynomial.pderiv_C_mul]
    have hdeg : k + 1 - 1 = k := by omega
    simp only [hdeg]
    rw [pderiv_none_independencePoly M hk (by omega)]
    simp only [map_mul, eval_C, p, eval_boundaryPoint_zero]
    have hkN : k ≤ N := by omega
    have hfac₁ :
        (N : ℝ) - ((k + 1 : ℕ) : ℝ) + 1 = ((N - k : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hkN]
      ring
    have hfac₂ :
        (N : ℝ) - (k : ℝ) + 1 = ((N - k + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hkN]
    rw [hfac₁, hfac₂]
    ring
  rw [huu, huv, hvv] at hlimit
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hNkR : 0 < ((N - k : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hkn
  have hreal :
      (independentSetCount M (k - 1) : ℝ) *
            (independentSetCount M (k + 1) : ℝ) *
            ((k + 1 : ℕ) : ℝ) * ((N - k + 1 : ℕ) : ℝ) ≤
        (independentSetCount M k : ℝ) ^ 2 * (k : ℝ) *
          ((N - k : ℕ) : ℝ) := by
    refine le_of_mul_le_mul_left ?_ (mul_pos hkR hNkR)
    calc
      ((k : ℝ) * ((N - k : ℕ) : ℝ)) *
            ((independentSetCount M (k - 1) : ℝ) *
              (independentSetCount M (k + 1) : ℝ) *
              ((k + 1 : ℕ) : ℝ) * ((N - k + 1 : ℕ) : ℝ)) =
          (((N - k : ℕ) : ℝ) * ((N - k + 1 : ℕ) : ℝ) *
              (independentSetCount M (k - 1) : ℝ)) *
            (((k + 1 : ℕ) : ℝ) * (k : ℝ) *
              (independentSetCount M (k + 1) : ℝ)) := by ring
      _ ≤ (((N - k : ℕ) : ℝ) * (k : ℝ) *
            (independentSetCount M k : ℝ)) ^ 2 := hlimit
      _ = ((k : ℝ) * ((N - k : ℕ) : ℝ)) *
          ((independentSetCount M k : ℝ) ^ 2 * (k : ℝ) *
            ((N - k : ℕ) : ℝ)) := by ring
  exact_mod_cast hreal

end Submission.Mason
