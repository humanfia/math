import Submission.Obl.SphereFlow__ThreeD__limit_curvature_convergence.Jets
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Bridge
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.LinAlg

open Set Filter
open scoped Topology ContDiff

namespace Submission.Obl.SphereFlow__ThreeD__limit_curvature_convergence

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {A E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : Filter A}

lemma tendsto_first {f : A → E → ℝ} {g : E → ℝ} {x : E}
    (h : Tendsto (fun a => iteratedFDeriv ℝ 1 (f a) x) L (𝓝 (iteratedFDeriv ℝ 1 g x)))
    (v : E) : Tendsto (fun a => fderiv ℝ (f a) x v) L (𝓝 (fderiv ℝ g x v)) := by
  have hc : Continuous (fun q : E [×1]→L[ℝ] ℝ => q (fun _ => v)) := by fun_prop
  simpa [Function.comp_def] using hc.continuousAt.tendsto.comp h

lemma tendsto_second {f : A → E → ℝ} {g : E → ℝ} {x : E}
    (h : Tendsto (fun a => iteratedFDeriv ℝ 2 (f a) x) L (𝓝 (iteratedFDeriv ℝ 2 g x)))
    (v w : E) : Tendsto (fun a => fderiv ℝ (fderiv ℝ (f a)) x v w) L
      (𝓝 (fderiv ℝ (fderiv ℝ g) x v w)) := by
  have hc : Continuous (fun q : E [×2]→L[ℝ] ℝ => q ![v, w]) := by fun_prop
  simpa [iteratedFDeriv_two_apply, Function.comp_def] using hc.continuousAt.tendsto.comp h

lemma derivative_chrisK {n : ℕ} (b : Fin n → E) (g : Fin n → Fin n → E → ℝ)
    (x : E) (hg : ∀ i j, ContDiffAt ℝ ∞ (g i j) x) (i j k l : Fin n) :
    fderiv ℝ (chrisK (fun a f y => fderiv ℝ f y (b a)) g j k l) x (b i) =
      (1 / 2 : ℝ) * (fderiv ℝ (fderiv ℝ (g k l)) x (b i) (b j) +
        fderiv ℝ (fderiv ℝ (g j l)) x (b i) (b k) -
        fderiv ℝ (fderiv ℝ (g j k)) x (b i) (b l)) := by
  have hd (a c d : Fin n) : DifferentiableAt ℝ (fun y => fderiv ℝ (g c d) y (b a)) x :=
    (((hg c d).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt
      (by simp)
  have hf (c d : Fin n) : DifferentiableAt ℝ (fderiv ℝ (g c d)) x :=
    ((hg c d).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  unfold chrisK
  rw [fderiv_const_smul ((hd j k l).add (hd k j l) |>.sub (hd l j k))]
  rw [fderiv_sub ((hd j k l).add (hd k j l)) (hd l j k), fderiv_add (hd j k l) (hd k j l)]
  simp only [smul_apply, sub_apply,
    add_apply, smul_eq_mul]
  simp only [fderiv_clm_apply (hf _ _) (differentiableAt_const _), fderiv_fun_const,
    Pi.zero_apply, zero_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, map_zero, zero_add]

/-- Curvature's coordinate formula is continuous in the metric and its first two jets. -/
theorem tendsto_riemLow {n : ℕ} (b : Fin n → E)
    (g : A → Fin n → Fin n → E → ℝ) (g₀ : Fin n → Fin n → E → ℝ) (x : E)
    (hs : ∀ᶠ a in L, ∀ i j, ContDiffAt ℝ ∞ (g a i j) x)
    (hs₀ : ∀ i j, ContDiffAt ℝ ∞ (g₀ i j) x)
    (h0 : ∀ i j, Tendsto (fun a => g a i j x) L (𝓝 (g₀ i j x)))
    (h1 : ∀ i j, Tendsto (fun a => iteratedFDeriv ℝ 1 (g a i j) x) L
      (𝓝 (iteratedFDeriv ℝ 1 (g₀ i j) x)))
    (h2 : ∀ i j, Tendsto (fun a => iteratedFDeriv ℝ 2 (g a i j) x) L
      (𝓝 (iteratedFDeriv ℝ 2 (g₀ i j) x)))
    (hdet : (Matrix.of fun i j => g₀ i j x).det ≠ 0) (i j k l : Fin n) :
    Tendsto (fun a => riemLow (fun k f y => fderiv ℝ f y (b k)) (g a) (invMat (g a)) i j k l x)
      L (𝓝 (riemLow (fun k f y => fderiv ℝ f y (b k)) g₀ (invMat g₀) i j k l x)) := by
  have hK (i j k : Fin n) :
      Tendsto (fun a => chrisK (fun k f y => fderiv ℝ f y (b k)) (g a) i j k x) L
        (𝓝 (chrisK (fun k f y => fderiv ℝ f y (b k)) g₀ i j k x)) := by
    have hh := ((tendsto_first (h1 j k) (b i)).add (tendsto_first (h1 i k) (b j))).sub
      (tendsto_first (h1 i j) (b k))
    exact hh.const_mul (1 / 2 : ℝ)
  have hDK (i j k l : Fin n) :
      Tendsto (fun a => fderiv ℝ (chrisK (fun k f y => fderiv ℝ f y (b k)) (g a) j k l) x (b i)) L
        (𝓝 (fderiv ℝ (chrisK (fun k f y => fderiv ℝ f y (b k)) g₀ j k l) x (b i))) := by
    rw [derivative_chrisK b g₀ x hs₀]
    apply Tendsto.congr' _ ((((tendsto_second (h2 k l) (b i) (b j)).add
      (tendsto_second (h2 j l) (b i) (b k))).sub
      (tendsto_second (h2 j k) (b i) (b l))) |>.const_mul (1 / 2 : ℝ))
    filter_upwards [hs] with a ha
    exact (derivative_chrisK b (g a) x ha i j k l).symm
  have hG : Tendsto (fun a => (Matrix.of fun i j => g a i j x)) L
      (𝓝 (Matrix.of fun i j => g₀ i j x)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => h0 i j
  have hInv := (continuousAt_matrix_inv (Matrix.of fun i j => g₀ i j x)
    (by simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet)).tendsto.comp hG
  have hP (i j : Fin n) : Tendsto (fun a => invMat (g a) i j x) L (𝓝 (invMat g₀ i j x)) :=
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hInv i) j)
  simpa only [riemLow, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Finset.sum_apply] using
    (((hDK i j k l).sub (hDK j i k l)).sub
    (tendsto_finsetSum Finset.univ fun a _ => tendsto_finsetSum Finset.univ fun b _ =>
      ((hP a b).mul (hK j k a)).mul (hK i l b))).add
    (tendsto_finsetSum Finset.univ fun a _ => tendsto_finsetSum Finset.univ fun b _ =>
      ((hP a b).mul (hK i k a)).mul (hK j l b))

end Submission.Obl.SphereFlow__ThreeD__limit_curvature_convergence
