import Submission.Obl.Root.WeakNormalizationExistence
import Submission.Obl.Root.WeakParameterField

/-! Normalized transport data in the regularity class needed by weak entropy
estimates. Existence uses the affine normalization homotopy. -/

open MeasureTheory ProbabilityTheory Set
open scoped Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root

open Submission.Lib.GaussianTransport
open Submission.Obl.Entropy__smooth_approximation
open Submission.Obl.Entropy__affine_exponential_moments

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ
local notation "γ" => stdGaussian E

/-- A normalized convex-gradient transport with bounded weak Jacobian parameter. -/
structure NormalizedWeakTransport (V : E → ℝ) where
  potential : E → ℝ
  transport : E ≃ₜ E
  parameter : E → Mat
  transport_eq : (transport : E → E) = gradient potential
  contDiff : ContDiff ℝ 1 potential
  convex : ConvexOn ℝ univ potential
  measurable : ∀ i j, Measurable (fun x => parameter x i j)
  hermitian : ∀ x, (parameter x).IsHermitian
  integrable : Integrable parameter γ
  bounded : ∃ R : ℝ, 0<R ∧ ∀ᵐ x ∂γ, ∀ i j, |parameter x i j| ≤ R
  bilipschitz : ∃ K L : NNReal, LipschitzWith K transport ∧ LipschitzWith L transport.symm
  derivative : ∀ᵐ x ∂γ, HasFDerivAt (gradient potential)
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (cfc gaussianHazard (parameter x))) x
  law : Measure.map (gradient potential) γ =
    volume.withDensity (fun x => ENNReal.ofReal (density V x))
  mean_zero : (∫ x, parameter x ∂γ) = 0
  spectral_bounds : ∃ a : ℝ, ∃ B : NNReal, 0<a ∧ ∀ᵐ x ∂γ,
    (coordinateJacobian (gradient potential) x).PosDef ∧
      spectrum ℝ (coordinateJacobian (gradient potential) x) ⊆ Icc a (B:ℝ)

lemma normalizedPotential_one {V : E → ℝ} (hV : Regular V) :
    HomotopyPotential.normalizedPotential V 1 = V := by
  have hmass : (∫ y, Real.exp (-V y))=1 := hV.2.2.1
  ext x
  simp [HomotopyPotential.normalizedPotential,HomotopyPotential.potential,hmass]

/-- Every regular density has an invertible linear image with a normalized weak
transport. The transformed potential remains regular. -/
theorem exists_normalized_weak_transport [Nonempty (Fin m)] {V : E → ℝ}
    (hV : Regular V) :
    ∃ L : E ≃L[ℝ] E, Nonempty (NormalizedWeakTransport (AffinePotential.transform V L 0)) := by
  obtain ⟨S,P,hP⟩ := exists_normalized_weakAffineTransportFamily hV
  let p : NormalizationParameters m := (⟨1,by simp⟩,P)
  obtain ⟨a,B,ha,hs⟩ := S.spectral_bounds p
  obtain ⟨A,hAm,hAH,hAi,hAb,hAe,hAD⟩ := WeakParameterField.exists_parameter (S.lipschitz p) ha hs
  obtain ⟨r,hr,hfloor⟩ := compact_positive_spectral_floor (isCompact_singleton (x := P))
  refine ⟨positiveMatrixEquiv P,⟨{
    potential := S.potential p
    transport := S.transport p
    parameter := A
    transport_eq := S.transport_eq p
    contDiff := S.contDiff p
    convex := S.convex p
    measurable := hAm
    hermitian := hAH
    integrable := hAi
    bounded := hAb
    bilipschitz := ?_
    derivative := hAD
    law := ?_
    mean_zero := ?_
    spectral_bounds := ⟨a,B,ha,hs⟩ }⟩⟩
  · refine ⟨Real.toNNReal (S.upperConstant*‖p.2.val‖),_,?_,
      S.inverse_lipschitz p hr (hfloor P (mem_singleton _))⟩
    rw [S.transport_eq p]
    exact S.lipschitz p
  · rw [AffinePotential.density_transform]
    have h := S.law p
    simpa only [p,normalizedPotential_one hV] using h
  · rw [integral_congr_ae hAe]
    exact (symmetricNormalization_eq_zero_iff _).mp hP

end Submission.Obl.Root
