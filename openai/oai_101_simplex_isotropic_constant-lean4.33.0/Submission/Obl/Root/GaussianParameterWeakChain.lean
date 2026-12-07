import Submission.Obl.Root.SpectralWeakChain
import Submission.Obl.Root.WeakChainComposition
import Submission.Obl.Root.GaussianEntropySmooth

/-! Weak derivatives of the Gaussian hazard parameter and entropy coefficients. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators MatrixOrder Matrix.Norms.L2Operator ContDiff

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.Root.WeakL2Derivative

open Submission.Lib.GaussianTransport GaussianMatrixSmooth
open Submission.Obl.Entropy__c1_bounded_matrix_calculus

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ
local notation "Sym" => selfAdjoint Mat

local instance : FiniteDimensional ℝ Sym := finiteDimensional_selfAdjointMatrix
local instance : MeasurableSpace Sym := borel Sym
local instance : BorelSpace Sym := ⟨rfl⟩

noncomputable def symEntry (i j : Fin m) : Sym →L[ℝ] ℝ :=
  ({ toFun := fun A => (A : Mat) i j
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Sym →ₗ[ℝ] ℝ).toContinuousLinearMap

@[simp] lemma symEntry_apply (i j : Fin m) (A : Sym) : symEntry i j A = (A : Mat) i j := rfl

noncomputable def hazardParameter (J : E → Mat) (x : E) : Sym :=
  selfAdjointCFC inverseGaussianHazard (symPart (J x))

def parameterInterval (c L : ℝ) : Set Sym :=
  selfAdjointCFC inverseGaussianHazard '' spectralInterval (m := m) c L

lemma hazard_image_parameterInterval_subset {c L : ℝ} (hc : 0 < c) :
    selfAdjointCFC gaussianHazard '' parameterInterval (m := m) c L ⊆ spectralInterval c L := by
  rintro _ ⟨_,⟨J,hJ,rfl⟩,rfl⟩
  have he : selfAdjointCFC gaussianHazard (selfAdjointCFC inverseGaussianHazard J) = J := by
    apply Subtype.ext
    exact cfc_gaussianHazard_inverseGaussianHazard (posDef_of_pos_scalar_le hc hJ.1)
  simpa only [he] using hJ

/-- The Jacobian chain calculus can use the derivative of the parameter already
chosen for entropy estimates, ensuring compatibility of all derivative fields. -/
theorem HasSmoothWeakChain.gaussianHazard {A Z : E → Sym} {c L : ℝ} {v : E}
    (h : HasSmoothWeakChain A Z (parameterInterval c L) v) (hc : 0 < c)
    (hA : ∀ᵐ x ∂γ, A x ∈ parameterInterval c L) :
    HasSmoothWeakChain (fun x => selfAdjointCFC gaussianHazard (A x))
      (fun x => fderiv ℝ (selfAdjointCFC gaussianHazard) (A x) (Z x)) (spectralInterval c L) v :=
  (h.comp hA (Ψ := selfAdjointCFC (ι := Fin m) Submission.Lib.GaussianTransport.gaussianHazard)
    (fun _ _ => (contDiff_selfAdjoint_gaussianHazard (ι := Fin m)).contDiffAt.of_le
    (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))).mono (hazard_image_parameterInterval_subset hc)

/-- The parameter takes values in a compact set whenever the Jacobian does. -/
lemma isCompact_parameterInterval {c L : ℝ} (hc : 0 < c) (hL : 0 ≤ L) :
    IsCompact (parameterInterval (m := m) c L) := by
  apply (isCompact_spectralInterval hc hL).image_of_continuousOn
  intro A hA
  exact (contDiffAt_selfAdjoint_inverseGaussianHazard A
    (posDef_of_pos_scalar_le hc hA.1)).continuousAt.continuousWithinAt

lemma ae_mem_parameterInterval {J : E → Mat} {c L : ℝ}
    (hJ : ∀ᵐ x ∂volume, (J x).PosDef ∧ c • (1 : Mat) ≤ J x ∧ ‖J x‖ ≤ L) :
    ∀ᵐ x ∂volume, hazardParameter J x ∈ parameterInterval c L := by
  filter_upwards [hJ] with x hx
  apply mem_image_of_mem
  change c • (1 : Mat) ≤ (symPart (J x) : Mat) ∧ _
  rw [symPart_coe hx.1.isHermitian]
  exact ⟨hx.2.1,le_scalar_of_norm_le hx.1.isHermitian hx.2.2⟩

/-- The inverse hazard carries intrinsic Jacobian weak calculus to the parameter. -/
theorem gaussian_parameter_derivative_and_chain (F : E ≃ₜ E) {K D B : NNReal}
    (hF : LipschitzWith K F) (hFi : LipschitzWith D F.symm)
    {V : E → ℝ} (hV : ContDiff ℝ 1 V) (hVc : ConvexOn ℝ univ V)
    (hDV : LipschitzWith B (fderiv ℝ V))
    (hlaw : Measure.map F γ = volume.withDensity (fun y => ENNReal.ofReal (Real.exp (-V y))))
    {J : E → Mat} (hJm : AEStronglyMeasurable J volume)
    {c L : ℝ} (hc : 0 < c) (hL : 0 ≤ L)
    (hJ : ∀ᵐ x ∂volume,
      HasFDerivAt F (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (J x)) x ∧
      (J x).PosDef ∧ c • (1 : Mat) ≤ J x ∧ ‖J x‖ ≤ L) (v : E) :
    ∃ Z : E → Sym, MemLp Z 2 γ ∧
      HasSmoothWeakChain (hazardParameter J) Z (parameterInterval c L) v := by
  obtain ⟨G,_,hG⟩ := gaussian_spectral_derivative_and_chain F hF hFi hV hVc hDV
    hlaw hJm hc hL hJ v
  have hG' : HasSmoothWeakChain (fun x => symPart (J x)) G (spectralInterval c L) v := hG
  have hJS : ∀ᵐ x ∂γ, symPart (J x) ∈ spectralInterval c L := by
    have hac : γ ≪ volume :=
      Submission.Obl.Entropy__continuous_jacobian_of_l2_limit.gaussian_absolutelyContinuous_volume
    filter_upwards [hac.ae_le hJ] with x hx
    change c • (1 : Mat) ≤ (symPart (J x) : Mat) ∧ _
    rw [symPart_coe hx.2.1.isHermitian]
    exact ⟨hx.2.2.1,le_scalar_of_norm_le hx.2.1.isHermitian hx.2.2.2⟩
  have hC := hG'.comp hJS (Ψ := selfAdjointCFC inverseGaussianHazard) (fun A hA =>
    (contDiffAt_selfAdjoint_inverseGaussianHazard A
      (posDef_of_pos_scalar_le hc hA.1)).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
  exact ⟨_,hC.memLp,hC⟩

/-- A smooth scalar matrix functional calculus has the exact spectral weak derivative. -/
theorem HasSmoothWeakChain.cfc_entry {A Z : E → Sym} {S : Set Sym} {v : E}
    (h : HasSmoothWeakChain A Z S v) {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hF : ContDiff ℝ ∞ (selfAdjointCFC (ι := Fin m) f))
    (i j : Fin m) :
    MemLp (fun x => spectralDerivative (A x).property f (Z x : Mat) i j) 2 γ ∧
      HasWeakDeriv (fun x => cfc f (A x : Mat) i j)
        (fun x => spectralDerivative (A x).property f (Z x : Mat) i j) v := by
  let Φ : Sym → ℝ := fun A => symEntry i j (selfAdjointCFC f A)
  have hc := h Φ (fun _ _ => ((symEntry i j).contDiff.comp hF).contDiffAt.of_le
    (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
  have he (x : E) : fderiv ℝ Φ (A x) (Z x) = spectralDerivative (A x).property f (Z x : Mat) i j := by
    have hd := (symEntry i j).hasFDerivAt.comp (A x)
      (hF.differentiable (by simp) (A x)).hasFDerivAt
    have hh := congrArg (fun D : Sym →L[ℝ] ℝ => D (Z x)) hd.fderiv
    change fderiv ℝ Φ (A x) (Z x) =
      (fderiv ℝ (selfAdjointCFC f) (A x) (Z x) : Mat) i j at hh
    rw [fderiv_selfAdjointCFC_coe hf (hF.of_le (by simp))] at hh
    exact hh
  change MemLp (fun x => fderiv ℝ Φ (A x) (Z x)) 2 γ ∧
    HasWeakDeriv (fun x => cfc f (A x : Mat) i j) (fun x => fderiv ℝ Φ (A x) (Z x)) v at hc
  simpa only [he] using hc

end Submission.Obl.Root.WeakL2Derivative
