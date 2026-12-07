import Submission.Obl.Root.RegularWeakCalculus
import Submission.Obl.Root.WeakCoefficientFields

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root

open Submission.Lib.EntropyRemainder
open Submission.Lib.GaussianTransport
open Submission.Obl.Entropy__smooth_approximation (Regular density)
open WeakL2Derivative GaussianMatrixSmooth

variable {m : ℕ}
local notation "Sym" => selfAdjoint (Mat m)
local notation "γ" => stdGaussian (E m)

/-- Actual normalized weak transports have one symmetric parameter derivative
in each direction, with simultaneous smooth chain rules for that derivative. -/
theorem normalized_parameter_chain {V : E m → ℝ} (hV : Regular V)
    (T : NormalizedWeakTransport V) :
    ∃ S : Set Sym, ∃ Z : Fin m → E m → Sym,
      IsCompact S ∧
      (∀ᵐ x ∂γ, (⟨T.parameter x, T.hermitian x⟩ : Sym) ∈ S) ∧
      ∀ r, HasSmoothWeakChain (fun x => (⟨T.parameter x, T.hermitian x⟩ : Sym))
        (Z r) S (PiLp.single 2 r (1 : ℝ)) := by
  obtain ⟨hV1, hVc, B, hDV⟩ := RegularWeakCalculus.regular_score hV
  obtain ⟨C, D, hF, hFi⟩ := T.bilipschitz
  obtain ⟨c, L, hc, hL, hJm, hJ⟩ := RegularWeakCalculus.normalized_jacobian T
  let J := coordinateJacobian (gradient T.potential)
  have hlaw : Measure.map T.transport γ =
      volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-V x))) := by
    rw [T.transport_eq]
    exact T.law
  choose Z hZ hchain using fun r : Fin m =>
    gaussian_parameter_derivative_and_chain T.transport hF hFi hV1 hVc hDV hlaw
      hJm hc hL hJ (PiLp.single 2 r (1 : ℝ))
  have he : hazardParameter J =ᵐ[γ]
      (fun x => (⟨T.parameter x, T.hermitian x⟩ : Sym)) := by
    filter_upwards [T.parameter_ae_eq, T.jacobian_ae_eq] with x hx hj
    apply Subtype.ext
    change cfc inverseGaussianHazard (symPart (J x) : Mat m) = T.parameter x
    have hs : (J x).IsHermitian := by
      dsimp only [J]
      rw [hj]
      exact cfc_predicate _ _
    rw [symPart_coe hs]
    exact hx.symm
  have hmem₀ := ae_mem_parameterInterval (J := J) (c := c) (L := L)
    (hJ.mono fun x hx => hx.2)
  have hac : γ ≪ volume :=
    Submission.Obl.Entropy__continuous_jacobian_of_l2_limit.gaussian_absolutelyContinuous_volume
  have hmem : ∀ᵐ x ∂γ, (⟨T.parameter x, T.hermitian x⟩ : Sym) ∈ parameterInterval c L := by
    filter_upwards [hac.ae_le hmem₀, he] with x hx he
    rwa [← he]
  refine ⟨parameterInterval c L, Z, isCompact_parameterInterval hc hL, hmem, ?_⟩
  intro r Φ hΦ
  obtain ⟨hLp, hw⟩ := hchain r Φ hΦ
  have hd : (fun x => fderiv ℝ Φ (hazardParameter J x) (Z r x)) =ᵐ[γ]
      (fun x => fderiv ℝ Φ (⟨T.parameter x, T.hermitian x⟩ : Sym) (Z r x)) :=
    he.mono fun x hx => congrArg (fun M => fderiv ℝ Φ M (Z r x)) hx
  exact ⟨hLp.ae_eq hd, hw.congr_ae (he.mono fun x hx => congrArg Φ hx) hd⟩

/-- Construct the entire weak remainder data from Regular V and the actual
normalized transport, while retaining the stronger shared chain calculus. -/
theorem normalized_derivative_fields {V : E m → ℝ} (hV : Regular V)
    (T : NormalizedWeakTransport V) :
    ∃ S : Set Sym, ∃ Z : Fin m → E m → Sym, ∃ K Db Df : Fin m → E m → Mat m,
      IsCompact S ∧
      (∀ᵐ x ∂γ, (⟨T.parameter x, T.hermitian x⟩ : Sym) ∈ S) ∧
      (∀ r, HasSmoothWeakChain (fun x => (⟨T.parameter x, T.hermitian x⟩ : Sym))
        (Z r) S (PiLp.single 2 r (1 : ℝ))) ∧
      WeakRemainder.Regularity T.parameter K Db Df ∧
      (∀ r, SquareIntegrable (fun x => (Z r x : Mat m))) ∧
      (∀ i j, GaussianH1Duality.HasWeakGradient (fun x => T.parameter x i j)
        (fun r x => (Z r x : Mat m) i j)) ∧
      WeakRemainder.SpectralChain T.parameter T.hermitian
        (fun r x => (Z r x : Mat m)) K Db Df := by
  obtain ⟨S, Z, hS, hmem, hchain⟩ := normalized_parameter_chain hV T
  let A : E m → Sym := fun x => ⟨T.parameter x, T.hermitian x⟩
  have hb : ∃ R : ℝ, ∀ᵐ x ∂γ, ∀ i j, |T.parameter x i j| ≤ R := by
    obtain ⟨R, _, hR⟩ := T.bounded
    exact ⟨R, hR⟩
  exact ⟨S, Z, WeakRemainder.cfcDerivative A Z multiplier,
    WeakRemainder.cfcDerivative A Z scalarB, WeakRemainder.cfcDerivative A Z scalarF,
    hS, hmem, hchain, WeakRemainder.fields_of_smooth_chain A Z hchain T.measurable hb⟩

end Submission.Obl.Root
