import Submission.Obl.Root.MatrixWeakChain
import Submission.Obl.Root.GaussianInverseSmooth

/-! Intrinsic weak calculus on a compact positive matrix interval. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators MatrixOrder Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.Root.WeakL2Derivative

open Submission.Lib.GaussianTransport
open GaussianMatrixSmooth

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ
local notation "Sym" => selfAdjoint Mat

local instance : FiniteDimensional ℝ Sym := finiteDimensional_selfAdjointMatrix
local instance : MeasurableSpace Sym := borel Sym
local instance : BorelSpace Sym := ⟨rfl⟩

/-- The continuous projection to symmetric matrices fixes a.e. positive Jacobians. -/
noncomputable def symPart : Mat →L[ℝ] Sym := (selfAdjointPart ℝ).toContinuousLinearMap

lemma symPart_coe {J : Mat} (hJ : J.IsHermitian) : (symPart J : Mat) = J :=
  hJ.isSelfAdjoint.coe_selfAdjointPart_apply ℝ

def spectralInterval (c L : ℝ) : Set Sym :=
  {A | c • (1 : Mat) ≤ (A : Mat) ∧ (A : Mat) ≤ L • (1 : Mat)}

lemma isCompact_spectralInterval {c L : ℝ} (hc : 0 < c) (hL : 0 ≤ L) :
    IsCompact (spectralInterval (m := m) c L) := by
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  refine ⟨isClosed_Icc.preimage (symInclusion (ι := Fin m)).continuous, ?_⟩
  apply (Metric.isBounded_iff_subset_closedBall (0 : Sym)).mpr
  refine ⟨L, fun A hA => ?_⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact NormalizationBounds.norm_le_of_spectral_interval A.property hc.le hL hA.1 hA.2

lemma convex_spectralInterval (c L : ℝ) : Convex ℝ (spectralInterval (m := m) c L) :=
  (convex_Icc (c • (1 : Mat)) (L • (1 : Mat))).linear_preimage
    (symInclusion (ι := Fin m)).toLinearMap

lemma le_scalar_of_norm_le {J : Mat} (hJ : J.IsHermitian) {L : ℝ} (hL : ‖J‖ ≤ L) :
    J ≤ L • (1 : Mat) := by
  cases isEmpty_or_nonempty (Fin m) with
  | inl h =>
    letI := h
    exact le_of_eq (Subsingleton.elim _ _)
  | inr h =>
    letI := h
    rw [← Algebra.algebraMap_eq_smul_one]
    apply (le_algebraMap_iff_spectrum_le hJ.isSelfAdjoint).mpr
    intro a ha
    exact (Real.le_norm_self a).trans ((spectrum.norm_le_norm_of_mem ha).trans hL)

/-- A measurable uniformly positive Jacobian with quadratic difference energy
has one symmetric L2 derivative that works for every smooth scalar observable. -/
theorem exists_spectral_derivative_and_chain {J : E → Mat}
    (hJm : AEStronglyMeasurable J volume) {c L M : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hJ : ∀ᵐ x ∂volume, (J x).PosDef ∧ c • (1 : Mat) ≤ J x ∧ ‖J x‖ ≤ L)
    (henergy : ∀ h : E, Integrable (fun x => frobSq (J (x+h)-J x)) γ ∧
      (∫ x, frobSq (J (x+h)-J x) ∂γ) ≤ M*‖h‖^2) (v : E) :
    ∃ G : E → Sym, MemLp G 2 γ ∧
      ∀ Φ : Sym → ℝ, (∀ A ∈ spectralInterval c L, ContDiffAt ℝ 2 Φ A) →
        MemLp (fun x => fderiv ℝ Φ (symPart (J x)) (G x)) 2 γ ∧
          HasWeakDeriv (fun x => Φ (symPart (J x)))
            (fun x => fderiv ℝ Φ (symPart (J x)) (G x)) v := by
  have hJS : ∀ᵐ x ∂volume, symPart (J x) ∈ spectralInterval c L := by
    filter_upwards [hJ] with x hx
    change c • (1 : Mat) ≤ (symPart (J x) : Mat) ∧ _
    rw [symPart_coe hx.1.isHermitian]
    exact ⟨hx.2.1, le_scalar_of_norm_le hx.1.isHermitian hx.2.2⟩
  obtain ⟨G,hG,_,hchain⟩ := exists_matrix_derivative_and_chain symPart
    (Module.finBasis ℝ Sym) hJm (isCompact_spectralInterval hc hL)
    (convex_spectralInterval c L) hJS hM henergy v
  exact ⟨G,hG,hchain⟩

/-- The exact bi-Lipschitz transport law supplies all of the weak spectral
calculus hypotheses. -/
theorem gaussian_spectral_derivative_and_chain (F : E ≃ₜ E) {K D B : NNReal}
    (hF : LipschitzWith K F) (hFi : LipschitzWith D F.symm)
    {V : E → ℝ} (hV : ContDiff ℝ 1 V) (hVc : ConvexOn ℝ univ V)
    (hDV : LipschitzWith B (fderiv ℝ V))
    (hlaw : Measure.map F γ = volume.withDensity (fun y => ENNReal.ofReal (Real.exp (-V y))))
    {J : E → Mat} (hJm : AEStronglyMeasurable J volume)
    {c L : ℝ} (hc : 0 < c) (hL : 0 ≤ L)
    (hJ : ∀ᵐ x ∂volume,
      HasFDerivAt F (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (J x)) x ∧
      (J x).PosDef ∧ c • (1 : Mat) ≤ J x ∧ ‖J x‖ ≤ L) (v : E) :
    ∃ G : E → Sym, MemLp G 2 γ ∧
      ∀ Φ : Sym → ℝ, (∀ A ∈ spectralInterval c L, ContDiffAt ℝ 2 Φ A) →
        MemLp (fun x => fderiv ℝ Φ (symPart (J x)) (G x)) 2 γ ∧
          HasWeakDeriv (fun x => Φ (symPart (J x)))
            (fun x => fderiv ℝ Φ (symPart (J x)) (G x)) v := by
  apply exists_spectral_derivative_and_chain hJm hc hL
    (M := 2*(1+(m:ℝ)*(c⁻¹*L))*((m:ℝ)*L)^2) (by positivity)
    (hJ.mono fun _ hx => hx.2)
  exact WeakJacobianEnergy.gaussian_finite_difference_energy_of_law F hF hFi hV hVc hDV
    hlaw hJm hc hL hJ

end Submission.Obl.Root.WeakL2Derivative
