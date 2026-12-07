import Submission.Obl.k4_algebraic_sheet_bound
import Submission.Obl.k4_quadratic_sheet_continuation.AffinePolynomial

/-!
# Local homogeneous norm comparison on scaled complex balls
-/

namespace Submission.Obl.k4_quadratic_sheet_continuation

open Set Metric MvPolynomial
open scoped Topology

/-- The accepted algebraic sheet bound gives a scale-invariant doubling
estimate on complex balls, with a coefficient-independent constant. -/
theorem exists_local_sheet_doubling (n D : ℕ) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (P : MvPolynomial (Fin (n + 1)) ℂ)
        (f : EuclideanSpace ℂ (Fin n) → ℂ) (a : EuclideanSpace ℂ (Fin n))
        (r : ℝ), 0 < r → P ≠ 0 → P.totalDegree ≤ D →
        DifferentiableOn ℂ f (ball a (8 * r)) →
        (∀ z ∈ ball a (8 * r),
          MvPolynomial.eval (Fin.snoc (fun j => z j) (f z)) P = 0) →
        ∀ K : ℝ, 0 ≤ K → (∀ z ∈ closedBall a r, ‖f z‖ ≤ K) →
          ∀ z ∈ closedBall a (2 * r), ‖f z‖ ≤ B * K := by
  obtain ⟨B, hB, hbound⟩ := Submission.k4_algebraic_sheet_bound n D
  refine ⟨B, hB, ?_⟩
  intro P f a r hr hP hdeg hf hroot
  have hpositive (K : ℝ) (hK : 0 < K)
      (hinner : ∀ z ∈ closedBall a r, ‖f z‖ ≤ K) :
      ∀ z ∈ closedBall a (2 * r), ‖f z‖ ≤ B * K := by
    let σ : ℂ := ((2 * r : ℝ) : ℂ)
    let α : Fin (n + 1) → ℂ := Fin.snoc (fun j => a j) 0
    let δ : Fin (n + 1) → ℂ := Fin.snoc (fun _ : Fin n => σ) (K : ℂ)
    let Q := affineChange α δ P
    let g : EuclideanSpace ℂ (Fin n) → ℂ := fun z => f (a + σ • z) / (K : ℂ)
    have hσ : σ ≠ 0 := by dsimp [σ]; exact_mod_cast (by positivity : 2 * r ≠ 0)
    have hσnorm : ‖σ‖ = 2 * r := by
      dsimp [σ]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
    have hKnorm : ‖(K : ℂ)‖ = K := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK]
    have hδ : ∀ i, δ i ≠ 0 := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [δ, hσ, hKc]
    have hQ : Q ≠ 0 := by
      intro hzero
      apply hP
      apply affineChange_injective α δ hδ
      simpa only [Q, map_zero] using hzero
    have hQdeg : Q.totalDegree ≤ D := (totalDegree_affineChange_le α δ P).trans hdeg
    have hmap : MapsTo (fun z => a + σ • z) (ball 0 4) (ball a (8 * r)) := by
      intro z hz
      simp only [mem_ball, dist_zero_right] at hz
      simp only [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hσnorm]
      nlinarith
    have hg : DifferentiableOn ℂ g (ball 0 4) := by
      have hcomp : DifferentiableOn ℂ (fun z => f (a + σ • z)) (ball 0 4) :=
        hf.comp (by fun_prop) hmap
      simpa only [g, div_eq_mul_inv] using hcomp.mul_const ((K : ℂ)⁻¹)
    have hgroot : ∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 4,
        MvPolynomial.eval (Fin.snoc (fun j => z j) (g z)) Q = 0 := by
      intro z hz
      dsimp only [Q]
      rw [eval_affineChange]
      have hvec : (fun i : Fin (n + 1) => α i + δ i *
          (Fin.snoc (fun j : Fin n => z j) (g z) : Fin (n + 1) → ℂ) i) =
          (Fin.snoc (fun j : Fin n => (a + σ • z) j) (f (a + σ • z)) : Fin (n + 1) → ℂ) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [α, δ, Fin.snoc_last, zero_add, g]
          field_simp [hKc]
        · simp [α, δ]
      rw [hvec]
      exact hroot _ (hmap hz)
    have hgbase : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ (1 : ℝ) / 2 →
        ‖g (WithLp.toLp 2 (fun j : Fin n => (x j : ℂ)))‖ ≤ 1 := by
      intro x hx
      let x' : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun j => (x j : ℂ))
      have hxnorm : ‖x'‖ = ‖x‖ :=
        Submission.Obl.k4_algebraic_sheet_bound.norm_complexify x
      have hpoint : a + σ • x' ∈ closedBall a r := by
        simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hσnorm, hxnorm]
        nlinarith
      dsimp [g]
      rw [norm_div, hKnorm]
      exact (div_le_one hK).mpr (hinner _ hpoint)
    intro z hz
    let u : EuclideanSpace ℂ (Fin n) := σ⁻¹ • (z - a)
    have hunorm : ‖u‖ ≤ 1 := by
      dsimp [u]
      rw [norm_smul, norm_inv, hσnorm, inv_mul_eq_div]
      apply (div_le_one (by positivity : 0 < 2 * r)).mpr
      simpa only [mem_closedBall, dist_eq_norm] using hz
    have hgu : ‖g u‖ ≤ B := hbound Q g hQ hQdeg hg hgroot hgbase u hunorm
    have hback : a + σ • u = z := by
      dsimp [u]
      rw [smul_smul, mul_inv_cancel₀ hσ, one_smul, add_sub_cancel]
    dsimp only [g] at hgu
    rw [hback, norm_div, hKnorm] at hgu
    exact (div_le_iff₀ hK).mp hgu
  intro K hK hinner z hz
  apply le_of_forall_pos_le_add
  intro ε hε
  have hK' : 0 < K + ε / B := add_pos_of_nonneg_of_pos hK (div_pos hε hB)
  have hinner' : ∀ w ∈ closedBall a r, ‖f w‖ ≤ K + ε / B := by
    intro w hw
    exact (hinner w hw).trans (le_add_of_nonneg_right (div_nonneg hε.le hB.le))
  have h := hpositive (K + ε / B) hK' hinner' z hz
  have heq : B * (K + ε / B) = B * K + ε := by field_simp
  rwa [heq] at h

end Submission.Obl.k4_quadratic_sheet_continuation
