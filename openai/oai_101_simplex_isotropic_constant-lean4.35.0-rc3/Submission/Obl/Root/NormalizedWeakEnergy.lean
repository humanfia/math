import Submission.Obl.Root.RegularWeakEquation
import Submission.Obl.Root.RegularWeakCalculus
import Submission.Obl.Root.WeakMultiplier
import Submission.Obl.Root.NormalizedWeakDerivatives
import Submission.Obl.Root.RegularWeakCurvature
import Submission.Obl.Root.WeakJacobianChainIdentification
import Submission.Obl.Root.WeakSpectralSurplus
import Submission.Obl.Root.WeakSurplusIntegration

/-! The weak Jacobian equation and energy estimate for normalized transports. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ContDiff MatrixOrder Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root

open Submission.Obl.Entropy__smooth_approximation (Regular density)
open Submission.Obl.Entropy__transport_integrated_multiplier
open Submission.Lib.EntropyRemainder

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ
local notation "Sym" => selfAdjoint Mat
local notation "γ" => stdGaussian E
local notation "e" => fun r : Fin m => (PiLp.single 2 r (1 : ℝ) : E)

/-- Construct compatible weak Jacobian calculus for the actual normalized map. -/
theorem normalized_weak_jacobian_calculus {V : E → ℝ} (hV : Regular V)
    (T : NormalizedWeakTransport V) :
    Nonempty (WeakJacobianCalculus (coordinateJacobian (gradient T.potential))) := by
  obtain ⟨hV1,hVc,B,hDV⟩ := RegularWeakCalculus.regular_score hV
  obtain ⟨C,D,hF,hFi⟩ := T.bilipschitz
  obtain ⟨c,L,hc,hL,hJm,hJ⟩ := RegularWeakCalculus.normalized_jacobian T
  have hlaw : Measure.map T.transport γ =
      volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-V x))) := by
    rw [T.transport_eq]
    exact T.law
  exact exists_weakJacobianCalculus T.transport hF hFi hV1 hVc hDV hlaw hJm hc hL hJ

/-- Test the actual normalized transport PDE with the square of its multiplier. -/
theorem normalized_weak_multiplier [Nonempty (Fin m)] {V : E → ℝ} (hV : Regular V)
    (T : NormalizedWeakTransport V)
    (C : WeakJacobianCalculus (coordinateJacobian (gradient T.potential)))
    (K : Fin m → E → Mat) (hK : ∀ r, EntryLp 2 (K r) γ)
    (hKw : ∀ i j, GaussianH1Duality.HasWeakGradient
      (fun x => cfc multiplier (T.parameter x) i j) (fun r x => K r x i j))
    (hW : EntryLp ⊤ (fun x => coordinateJacobian (gradient T.potential) x *
      Matrix.of (fun u v => fderiv ℝ (fderiv ℝ V) (T.transport x) (e u) (e v)) *
      coordinateJacobian (gradient T.potential) x) γ)
    (hWp : ∀ᵐ x ∂γ, (coordinateJacobian (gradient T.potential) x *
      Matrix.of (fun u v => fderiv ℝ (fderiv ℝ V) (T.transport x) (e u) (e v)) *
      coordinateJacobian (gradient T.potential) x).PosSemidef) :
    (∫ x, (∑ i, ∑ j,
      (cfc multiplier (T.parameter x)*cfc multiplier (T.parameter x)) i j *
      Matrix.trace ((coordinateJacobian (gradient T.potential) x)⁻¹*C.derivative i x*
        (coordinateJacobian (gradient T.potential) x)⁻¹*C.derivative j x)) +
      ∑ r, ∑ s, (coordinateJacobian (gradient T.potential) x)⁻¹ r s *
        Matrix.trace ((K s x*cfc multiplier (T.parameter x)+
          cfc multiplier (T.parameter x)*K s x)*C.derivative r x) ∂γ) ≤
      fieldEnergy (multiplierField T.parameter) := by
  let J := coordinateJacobian (gradient T.potential)
  let Q := fun x => cfc multiplier (T.parameter x)
  let W := fun x => J x *
    Matrix.of (fun u v => fderiv ℝ (fderiv ℝ V) (T.transport x) (e u) (e v))*J x
  let R := fun x i j => Matrix.trace ((J x)⁻¹*C.derivative i x*(J x)⁻¹*C.derivative j x)
  obtain ⟨c,L,hc,hL,hJm,hJ⟩ := RegularWeakCalculus.normalized_jacobian T
  have hac : γ ≪ volume :=
    Submission.Obl.Entropy__continuous_jacobian_of_l2_limit.gaussian_absolutelyContinuous_volume
  have hJγ : ∀ᵐ x ∂γ,
      HasFDerivAt T.transport (Matrix.toEuclideanCLM (𝕜 := ℝ) (J x)) x ∧
      (J x).PosDef ∧ c • (1:Mat)≤J x ∧ ‖J x‖≤L := hac.ae_le hJ
  have hpos : ∀ᵐ x ∂γ, (J x).PosDef ∧ c • (1:Mat)≤J x ∧ ‖J x‖≤L :=
    hJγ.mono fun _ hx => hx.2
  obtain ⟨hJL,hML⟩ := jacobian_inverse_memLp_top (hJm.mono_ac hac) hc hpos
  have hM : EntryLp ⊤ (fun x => (J x)⁻¹) γ := hML
  obtain ⟨B,hB,hAb⟩ := T.bounded
  have hQ : EntryLp ⊤ Q γ := MeasurableMatrixCalculus.memLp_top_cfc
    T.hermitian T.measurable hAb
    Submission.Obl.Entropy__gaussian_weak_remainder_witnesses.smooth_scalarK.continuous
  have hR : EntryLp 1 R γ := fun i j =>
    ((hM.mul (r := 2) (C.memLp i) |>.mul (r := 2) hM).mul (r := 1) (C.memLp j)).trace
  obtain ⟨CF,DF,hF,hFi⟩ := T.bilipschitz
  have hlaw : Measure.map T.transport γ =
      volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-V x))) := by
    rw [T.transport_eq]
    exact T.law
  have he := WeakMultiplier.abstract_multiplier_bound Q W R (fun x => (J x)⁻¹)
    C.derivative K (Eventually.of_forall fun x => cfc_predicate _ _)
    (hpos.mono fun _ hx => hx.1.inv.isHermitian)
    (fun r => Eventually.of_forall (C.symmetric r)) hWp hQ hM hW hR C.memLp hK hKw
    (fun i j z hz hzc => regular_weak_jacobian_equation T.contDiff T.convex hV hF
      T.transport_eq C (hJm.mono_ac hac) (hJγ.mono fun _ hx => hx.1) hc hpos hlaw i j hz hzc)
  exact he

/-- The exact spectral energy surplus for the actual normalized weak transport.
All Jacobian and parameter derivatives are matched by weak derivative uniqueness. -/
theorem normalized_weak_energy [Nonempty (Fin m)] {V : E → ℝ} (hV : Regular V)
    (T : NormalizedWeakTransport V) {S : Set Sym} {Z : Fin m → E → Sym}
    (hchain : ∀ r, WeakL2Derivative.HasSmoothWeakChain
      (fun x => (⟨T.parameter x,T.hermitian x⟩ : Sym)) (Z r) S (e r))
    {K Db Df : Fin m → E → Mat} (hr : WeakRemainder.Regularity T.parameter K Db Df)
    (hZ : ∀ r, SquareIntegrable (fun x => (Z r x : Mat)))
    (hSpectral : WeakRemainder.SpectralChain T.parameter T.hermitian
      (fun r x => (Z r x : Mat)) K Db Df) :
    (∑ r, fieldEnergy (fun x => (Z r x : Mat))) - (∑ r, fieldEnergy (K r)) +
      WeakRemainder.separationSurplus T.parameter T.hermitian (fun r x => (Z r x : Mat)) ≤
        fieldEnergy (multiplierField T.parameter) := by
  obtain ⟨C⟩ := normalized_weak_jacobian_calculus hV T
  let J := coordinateJacobian (gradient T.potential)
  let Q := fun x => cfc multiplier (T.parameter x)
  let R : E → ℝ := fun x =>
    (∑ i, ∑ j, (Q x*Q x) i j*Matrix.trace ((J x)⁻¹*C.derivative i x*(J x)⁻¹*C.derivative j x)) +
      ∑ r, ∑ s, (J x)⁻¹ r s*Matrix.trace ((K s x*Q x+Q x*K s x)*C.derivative r x)
  obtain ⟨c,L,hc,hL,hJm,hJ⟩ := RegularWeakCalculus.normalized_jacobian T
  have hac : γ ≪ volume :=
    Submission.Obl.Entropy__continuous_jacobian_of_l2_limit.gaussian_absolutelyContinuous_volume
  have hJγ : ∀ᵐ x ∂γ,
      HasFDerivAt T.transport (Matrix.toEuclideanCLM (𝕜 := ℝ) (J x)) x ∧
      (J x).PosDef ∧ c • (1:Mat)≤J x ∧ ‖J x‖≤L := hac.ae_le hJ
  have hpos : ∀ᵐ x ∂γ, (J x).PosDef ∧ c • (1:Mat)≤J x ∧ ‖J x‖≤L :=
    hJγ.mono fun _ hx => hx.2
  obtain ⟨hJL,hML⟩ := jacobian_inverse_memLp_top (hJm.mono_ac hac) hc hpos
  have hM : EntryLp ⊤ (fun x => (J x)⁻¹) γ := hML
  obtain ⟨B,hB,hAb⟩ := T.bounded
  have hQ : EntryLp ⊤ Q γ := MeasurableMatrixCalculus.memLp_top_cfc
    T.hermitian T.measurable hAb
    Submission.Obl.Entropy__gaussian_weak_remainder_witnesses.smooth_scalarK.continuous
  obtain ⟨hW,hWp⟩ := regular_transport_curvature hV T.transport.continuous hJL
    (hpos.mono fun _ hx => hx.1.isHermitian)
  have hm := normalized_weak_multiplier hV T C K hr.K_memLp hr.K_weak hW hWp
  have hR : Integrable R γ := integrable_multiplier hM hQ C.memLp hr.K_memLp
  obtain ⟨CF,DF,hF,hFi⟩ := T.bilipschitz
  have hs := GaussianH1Duality.weak_hessian_symmetries
    (hpos.mono fun _ hx => hx.1.isHermitian)
    (lipschitz_map_weak_jacobian hF (hJγ.mono fun _ hx => hx.1)) C.weak C.memLp
  have hHchain := jacobian_spectral_chain hchain C T.jacobian_ae_eq
  apply le_trans (WeakSurplusIntegration.integrate_surplus_ae
    T.hermitian T.measurable hAb hZ hr.K_memLp hR ?_) hm
  filter_upwards [hs,hHchain,hSpectral,T.jacobian_ae_eq] with x hx hH hK hj
  have hh := WeakSpectralSurplus.gaussian_pointwise (T.parameter x) (T.hermitian x)
    (fun r => C.derivative r x) (fun r => (Z r x : Mat)) (fun r => K r x)
    hx.2 hx.1 hH (fun r i j => (hK r).1 i j)
  have hk : multiplier = Submission.Lib.GaussianTransport.transportRatio := rfl
  simpa only [R,Q,J,hj,hk,
    Submission.Obl.Entropy__two_eigenvalue_matrix_bridge.rotate] using! hh

end Submission.Obl.Root
