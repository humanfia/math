import Submission.Obl.Root.WeakTransportEntropy
import Submission.Obl.Root.GaussianWeakPairing
import Submission.Obl.Root.LipschitzCovarianceVariational
import Submission.Obl.Root.MeasurableMatrixCalculus
import Submission.Obl.Entropy__transport_covariance_completion.Regularity

open MeasureTheory ProbabilityTheory
open scoped BigOperators ContDiff Matrix

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.WeakCovarianceCompletion

open Submission.Lib.EntropyTools
open Submission.Obl.Entropy__transport_covariance_completion

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ
local notation "γ" => stdGaussian E

set_option synthInstance.maxHeartbeats 200000 in
/-- Covariance completion for a Lipschitz transport and bounded measurable
matrix parameter. The multiplier derivative is entirely distributional. -/
theorem completion (F : E ≃ₜ E) {C : NNReal} (hF : LipschitzWith C F)
    {A : E → Mat} (hA : ∀ x, (A x).IsHermitian)
    (hAm : ∀ i j, Measurable (fun x => A x i j))
    {R : ℝ} (hAb : ∀ᵐ x ∂γ, ∀ i j, |A x i j| ≤ R)
    {f : E → ℝ} (hfm : Measurable f) (hf0 : ∀ x, 0 < f x)
    (hf : Integrable f volume) (hprob : (∫ x, f x) = 1)
    (hf2 : Integrable (fun x => f x * ‖x‖ ^ 2) volume)
    (hfent : Integrable (fun x => f x * Real.log (f x)) volume)
    (hlaw : Measure.map F γ = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (hJac : ∀ᵐ x ∂γ, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (cfc hazard (A x))) x)
    (K : Fin m → E → Mat) (hK : ∀ r i j, MemLp (fun x => K r x i j) 2 γ)
    (hKs : ∀ r x, (K r x).IsHermitian)
    (hkweak : ∀ i j, GaussianH1Duality.HasWeakGradient
      (fun x => cfc ratioK (A x) i j) (fun r x => K r x i j))
    (P : Mat) (hP : P.PosDef)
    (u : E → Mat) (v : Fin m → E → Mat)
    (hu : ∀ i j, MemLp (fun x => u x i j) 2 γ)
    (hv : ∀ r i j, MemLp (fun x => v r x i j) 2 γ)
    (hDiv : ∀ i j z, ContDiff ℝ ∞ z → HasCompactSupport z →
      (∫ x, (u x - (cfc hazard (A x) - cfc ratioK (A x))) i j * z x ∂γ) =
        ∑ r, ∫ x, (v r x - K r x) i j *
          fderiv ℝ z x (PiLp.single 2 r (1 : ℝ)) ∂γ) :
    2 * (m : ℝ) + Real.log (densityCovariance f (∫ x, f x • x)).det +
        2 * (∫ x, f x * Real.log (f x)) ≤
      (∫ x, ∑ i, ∑ j, (A x i j)^2 ∂γ) -
        (∫ x, ∑ i, ∑ j, (cfc ratioK (A x) i j)^2 ∂γ) -
        (∑ r, ∫ x, ∑ i, ∑ j, (K r x i j)^2 ∂γ) +
        (∫ x, ((P - 1) * (2 • cfc tailLog (A x) - cfc ratioK (A x) * cfc ratioK (A x) -
          ∑ r, K r x * K r x)).trace ∂γ) +
        (∫ x, ((u x).transpose * P * u x).trace ∂γ) +
        (∑ r, ∫ x, ((v r x).transpose * P * v r x).trace ∂γ) - Real.log P.det := by
  let J := fun x => cfc hazard (A x)
  let k := fun x => cfc ratioK (A x)
  let T := fun x => cfc tailLog (A x)
  let E₂ := fun x => 2 • T x - k x * k x - ∑ r, K r x * K r x
  have hA2 (i j) : MemLp (fun x => A x i j) 2 γ :=
    (MeasurableMatrixCalculus.memLp_top_entries hAm hAb i j).mono_exponent le_top
  have hJ2 (i j) : MemLp (fun x => J x i j) 2 γ :=
    (MeasurableMatrixCalculus.memLp_top_cfc hA hAm hAb contDiff_hazard.continuous i j).mono_exponent le_top
  have hkTop (i j) : MemLp (fun x => k x i j) ⊤ γ :=
    MeasurableMatrixCalculus.memLp_top_cfc hA hAm hAb contDiff_ratioK.continuous i j
  have hk2 (i j) : MemLp (fun x => k x i j) 2 γ := (hkTop i j).mono_exponent le_top
  have hT (i j) : Integrable (fun x => T x i j) γ :=
    (MeasurableMatrixCalculus.memLp_top_cfc hA hAm hAb contDiff_tailLog.continuous i j).integrable le_top
  have hJs : ∀ x, (J x).IsHermitian := fun x => cfc_predicate _ _
  have hks : ∀ x, (k x).IsHermitian := fun x => cfc_predicate _ _
  have hkJ : ∀ x, k x * J x = T x := fun x => cfc_ratioK_mul_hazard (hA x)
  have hH (i j) : MemLp (fun x => (u x - (J x - k x)) i j) 2 γ :=
    (hu i j).sub ((hJ2 i j).sub (hk2 i j))
  have hV (r i j) : MemLp (fun x => (v r x - K r x) i j) 2 γ :=
    (hv r i j).sub (hK r i j)
  have hku (i j) : MemLp (fun x => (k x + u x) i j) 2 γ := (hk2 i j).add (hu i j)
  have hc := GaussianH1Duality.pairing_weak_testing P hH hV hkTop hK hDiv hkweak
  have hcomplete := completed_energy hP.isHermitian hJ2 hk2 hu hK hv hT hJs hks hKs hkJ hc
  have hJF : ∀ᵐ x ∂γ, ∀ i j, J x i j = (fderiv ℝ F x (PiLp.single 2 j (1 : ℝ))) i := by
    filter_upwards [hJac] with x hx
    intro i j
    rw [hx.fderiv]
    simp [J, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hrepr : ∀ i j z, ContDiff ℝ ∞ z → HasCompactSupport z →
      (∫ x, ((k x + u x) i j - J x i j) * z x ∂γ) =
        ∑ r, ∫ x, (v r x - K r x) i j * fderiv ℝ z x (PiLp.single 2 r (1 : ℝ)) ∂γ := by
    intro i j z hz hzc
    have he : (fun x => ((k x + u x) i j - J x i j) * z x) =
        fun x => (u x - (J x - k x)) i j * z x := by
      funext x
      simp only [Matrix.add_apply, Matrix.sub_apply]
      ring
    rw [he]
    exact hDiv i j z hz hzc
  have hvar := LipschitzCovarianceVariational.covariance_bound (fun x => (hf0 x).le) hf hf2
    hF hlaw J (fun x => k x + u x) (fun r x => v r x - K r x)
    hJ2 hJF hku hV hrepr P hP
  have hcov : (P * densityCovariance f (∫ x, f x • x)).trace ≤
      (∫ x, (P * E₂ x).trace ∂γ) +
        ((∫ x, ((u x).transpose * P * u x).trace ∂γ) +
          ∑ r, ∫ x, ((v r x).transpose * P * v r x).trace ∂γ) := by
    dsimp only [E₂]
    linarith
  have hent := (WeakTransportEntropy.entropy_deficit_identity F hF
    (Filter.Eventually.of_forall hA) hA2 hfm hf0 hfent hlaw hJac).2
  have hC := densityCovariance_posDef (fun x => (hf0 x).le) hf hprob hf2 (∫ x, f x • x)
  have hfinal := completion_from_entropy_and_covariance hC hP (integrable_completion hT hk2 hK)
    (by simpa only [Fintype.card_fin] using hent)
    (integral_trace_completion hT hk2 hK hks hKs) hcov
  simpa only [Fintype.card_fin, add_assoc, E₂, k, T] using hfinal

end Submission.Obl.Root.WeakCovarianceCompletion
