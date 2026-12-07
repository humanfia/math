import Submission.Obl.SphereFlow__PoissonSurface__local_regularity.LocalBootstrap
import Submission.Obl.SphereFlow__PoissonSurface__local_regularity.Coordinates

open Set MeasureTheory

namespace Submission.Obl.SphereFlow__PoissonSurface__local_regularity

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time

noncomputable def operatorMatrix (A : R2 → (R2 →L[ℝ] ℝ) →L[ℝ] R2)
    (i j : Fin 2) (x : R2) : ℝ := (A x (EuclideanSpace.proj j)) i

theorem operatorMatrix_smooth {A : R2 → (R2 →L[ℝ] ℝ) →L[ℝ] R2}
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) (i j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (operatorMatrix A i j) :=
  (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).contDiff.comp (hA.clm_apply contDiff_const)

theorem covector_eq_coordinates (ℓ : R2 →L[ℝ] ℝ) :
    ℓ = coordinateCovector (fun j _ => ℓ (eb j)) 0 := by
  ext v
  rw [coordinateCovector_apply]
  have hv : v = ∑ j : Fin 2, v j • eb j := by
    ext j
    fin_cases j <;> simp [eb, Fin.sum_univ_two]
  conv_lhs => rw [hv]
  simp [map_sum, map_smul, mul_comm]

theorem operator_apply_coordinates (A : (R2 →L[ℝ] ℝ) →L[ℝ] R2)
    (ℓ : R2 →L[ℝ] ℝ) (i : Fin 2) :
    (A ℓ) i = ∑ j, (A (EuclideanSpace.proj j)) i * ℓ (eb j) := by
  conv_lhs => rw [covector_eq_coordinates ℓ]
  simp [coordinateCovector, map_sum, map_smul, Finset.sum_apply, mul_comm]

theorem operatorMatrix_elliptic {A : R2 → (R2 →L[ℝ] ℝ) →L[ℝ] R2} {c : ℝ}
    (hc : 0 < c) (hell : ∀ x (ℓ : R2 →L[ℝ] ℝ), c * ‖ℓ‖^2 ≤ ℓ (A x ℓ)) :
    ∀ x (v : Fin 2 → ℝ), (c/2) * (∑ i, v i^2) ≤
      ∑ i, ∑ j, operatorMatrix A i j x * v j * v i := by
  intro x v
  let ℓ := coordinateCovector (fun j _ => v j) 0
  have heval (j : Fin 2) : ℓ (eb j) = v j := coordinateCovector_eb _ _ j
  have hnorm (j : Fin 2) : |v j| ≤ ‖ℓ‖ := by
    have hh := ℓ.le_opNorm (eb j)
    simpa only [heval, B1.norm_eb, mul_one, Real.norm_eq_abs] using hh
  have hnormsq (j : Fin 2) : v j^2 ≤ ‖ℓ‖^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg (v j)) (hnorm j) 2
    simpa only [sq_abs] using hh
  have hsum : (∑ j, v j^2) ≤ 2 * ‖ℓ‖^2 := by
    simp only [Fin.sum_univ_two]
    linarith only [hnormsq 0, hnormsq 1]
  have heq : ℓ (A x ℓ) = ∑ i, ∑ j, operatorMatrix A i j x * v j * v i := by
    rw [coordinateCovector_apply]
    simp_rw [operator_apply_coordinates (A x) ℓ, heval, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [operatorMatrix]
    ring
  have hh := hell x ℓ
  rw [heq] at hh
  have hm := mul_le_mul_of_nonneg_left hsum hc.le
  linarith only [hh, hm]

theorem derivative_operator_coordinates (A : (R2 →L[ℝ] ℝ) →L[ℝ] R2)
    (G : R2 →L[ℝ] ℝ) (ψ : R2 → ℝ) (x : R2) :
    fderiv ℝ ψ x (A G) = ∑ i, ∑ j, (A (EuclideanSpace.proj j)) i * G (eb j) * pderiv i ψ x := by
  rw [fderiv_eq_sum_pderiv]
  simp_rw [operator_apply_coordinates A G, Finset.sum_mul]

theorem HasWeakDivergenceOn.to_weakEllipticOn
    {U : Set R2} {A : R2 → (R2 →L[ℝ] ℝ) →L[ℝ] R2}
    {G : R2 → R2 →L[ℝ] ℝ} {F : R2 → ℝ}
    (h : HasWeakDivergenceOn volume U (fun x => A x (G x)) F)
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) (hG : LocallyIntegrableOn G U volume) :
    WeakEllipticOn U (operatorMatrix A) (fun j x => G x (eb j)) F := by
  intro ψ hψ
  have hGL (j : Fin 2) : LocallyIntegrableOn (fun x => G x (eb j)) U volume :=
    (ContinuousLinearMap.apply ℝ ℝ (eb j)).locallyIntegrableOn_comp hG
  have hI (i j : Fin 2) : Integrable
      (fun x => operatorMatrix A i j x * G x (eb j) * pderiv i ψ x) := by
    convert ((hψ.partial i).mul_left (operatorMatrix_smooth hA i j)).integrable_mul (hGL j) using 1
    funext x
    ring
  have hh := h ψ hψ.smooth hψ.compact hψ.subset
  simp_rw [derivative_operator_coordinates] at hh
  change (∫ x, ∑ i, ∑ j, operatorMatrix A i j x * G x (eb j) * pderiv i ψ x) = _ at hh
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hI i j))] at hh
  simp_rw [integral_finsetSum _ (fun j _ => hI _ j)] at hh
  exact hh

end Submission.Obl.SphereFlow__PoissonSurface__local_regularity
