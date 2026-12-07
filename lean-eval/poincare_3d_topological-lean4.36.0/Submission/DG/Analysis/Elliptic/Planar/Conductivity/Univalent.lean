-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Complex/Beltrami/AnalyticCoordinates.lean, DifferentialGeometry/Analysis/Elliptic/Planar/Conductivity/LocalDiffeomorphism.lean, DifferentialGeometry/Analysis/Elliptic/Euclidean/ScalarOperator/CoefficientBounds.lean, DifferentialGeometry/Analysis/Elliptic/Euclidean/Dirichlet/SmoothSolution.lean, DifferentialGeometry/Analysis/Elliptic/Planar/Conductivity/LocalCoordinates.lean, DifferentialGeometry/Analysis/Complex/Beltrami/CriticalCross.lean, DifferentialGeometry/Analysis/Elliptic/Planar/Conductivity/Noncritical.lean, DifferentialGeometry/Topology/LocalHomeomorph/Fiber.lean, DifferentialGeometry/Analysis/Elliptic/Planar/Conductivity/LevelSet.lean, DifferentialGeometry/Topology/LocalHomeomorph/Real.lean, DifferentialGeometry/Topology/LevelSet/Regular.lean, DifferentialGeometry/Topology/LevelSet/Connected.lean, DifferentialGeometry/Topology/LevelSet/Disk/Regular.lean, DifferentialGeometry/Topology/LevelSet/Disk/CoordinateRange.lean, DifferentialGeometry/Analysis/Elliptic/Planar/Conductivity/Univalent.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Submission.DG.Analysis.Complex.Beltrami.LinearParts
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Submission.DG.Analysis.Elliptic.Planar.Conductivity.StreamFunction
import Submission.DG.Analysis.Calculus.Inverse.LocalInverse
import Mathlib.Analysis.Normed.Group.Bounded
import Submission.DG.Analysis.Sobolev.Nirenberg.H2Regularity.Defs
import Submission.DG.Analysis.Elliptic.Euclidean.Regularity.SmoothRepresentative
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Classical
import Submission.DG.Analysis.Elliptic.Coefficients
import Submission.DG.External.DeGiorgi.WeakFormulation.ExistenceTheory
import Submission.DG.Analysis.Elliptic.Euclidean.ScalarOperator.Bernstein
import Submission.DG.Analysis.Elliptic.Planar.Conductivity.AlternatingCross
import Submission.DG.Analysis.Calculus.Inverse.Univalent
import Submission.DG.Analysis.Complex.AnalyticCoordinates
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Submission.DG.Topology.LevelSet.Disk.StrictLevels

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Complex/Beltrami/AnalyticCoordinates.lean ======
section


section

noncomputable section

namespace DifferentialGeometry.Analysis

theorem differentiableAt_comp_symm_of_same_beltrami
    {f : ℂ → ℂ} (e : OpenPartialHomeomorph ℂ ℂ) {z : ℂ} (hz : z ∈ e.target)
    {K : ℂ ≃L[ℝ] ℂ} (he : HasFDerivAt e K.toContinuousLinearMap (e.symm z))
    (hf : DifferentiableAt ℝ f (e.symm z)) {μ : ℂ}
    (hfBel : complexAntilinearPart (fderiv ℝ f (e.symm z)) =
      μ * complexLinearPart (fderiv ℝ f (e.symm z)))
    (heBel : complexAntilinearPart K.toContinuousLinearMap =
      μ * complexLinearPart K.toContinuousLinearMap) :
    DifferentiableAt ℂ (fun w => f (e.symm w)) z := by
  have hcomp := hf.hasFDerivAt.comp z (e.hasFDerivAt_symm hz he)
  apply differentiableAt_complex_iff_differentiableAt_real.mpr
  refine ⟨hcomp.differentiableAt, ?_⟩
  have hh := hcomp.fderiv
  change fderiv ℝ (fun w => f (e.symm w)) z = _ at hh
  rw [hh]
  simp only [ContinuousLinearMap.comp_apply]
  change fderiv ℝ f (e.symm z) (K.symm Complex.I) =
    Complex.I • fderiv ℝ f (e.symm z) (K.symm 1)
  rw [comp_inverse_apply_eq_mul_of_same_beltrami (fderiv ℝ f (e.symm z)) K hfBel heBel,
    comp_inverse_apply_eq_mul_of_same_beltrami (fderiv ℝ f (e.symm z)) K hfBel heBel]
  simp only [smul_eq_mul, mul_one]
  exact mul_comm _ _

end DifferentialGeometry.Analysis

end

end

section

noncomputable section
open Set

namespace DifferentialGeometry.Analysis

theorem analyticOnNhd_comp_symm_of_same_beltrami
    {Ω : Set ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℝ f Ω)
    {μ : ℂ → ℂ}
    (hfBel : ∀ z ∈ Ω, complexAntilinearPart (fderiv ℝ f z) =
      μ z * complexLinearPart (fderiv ℝ f z))
    (e : OpenPartialHomeomorph ℂ ℂ) (heΩ : e.source ⊆ Ω)
    (he : DifferentiableOn ℝ e e.source)
    (hedet : ∀ z ∈ e.source, (fderiv ℝ e z).toLinearMap.det ≠ 0)
    (heBel : ∀ z ∈ e.source, complexAntilinearPart (fderiv ℝ e z) =
      μ z * complexLinearPart (fderiv ℝ e z)) :
    AnalyticOnNhd ℂ (fun z => f (e.symm z)) e.target := by
  apply DifferentiableOn.analyticOnNhd _ e.open_target
  intro z hz
  have hx := e.map_target hz
  let K : ℂ ≃L[ℝ] ℂ :=
    ((fderiv ℝ e (e.symm z)).toLinearMap.equivOfIsUnitDet
      (isUnit_iff_ne_zero.mpr (hedet _ hx))).toContinuousLinearEquiv
  have hK : K.toContinuousLinearMap = fderiv ℝ e (e.symm z) := by
    ext v
    exact LinearMap.equivOfIsUnitDet_apply _ v
  have heD : HasFDerivAt e K.toContinuousLinearMap (e.symm z) := by
    rw [hK]
    exact (he.differentiableAt (e.open_source.mem_nhds hx)).hasFDerivAt
  apply (differentiableAt_comp_symm_of_same_beltrami e hz heD
    ((hf.mono heΩ).differentiableAt (e.open_source.mem_nhds hx))
    (hfBel _ (heΩ hx)) ?_).differentiableWithinAt
  rw [hK]
  exact heBel _ hx

end DifferentialGeometry.Analysis

end

end

section

noncomputable section

open scoped ContDiff

namespace DifferentialGeometry.Analysis

theorem exists_normalized_translate_beltrami
    (e : OpenPartialHomeomorph ℂ ℂ) (p : ℂ) {U : Set ℂ} {n : ℕ∞ω} {μ : ℂ → ℂ}
    (he0 : 0 ∈ e.source) (heU : e.source ⊆ (fun z => p + z) ⁻¹' U)
    (he : ContDiffOn ℝ n e e.source) (hei : ContDiffOn ℝ n e.symm e.target)
    (hbeltrami : ∀ z ∈ e.source,
      complexAntilinearPart (fderiv ℝ e z) = μ (p + z) * complexLinearPart (fderiv ℝ e z))
    (hdet : 0 < (fderiv ℝ e 0).toLinearMap.det) :
    ∃ f : OpenPartialHomeomorph ℂ ℂ,
      p ∈ f.source ∧ f.source ⊆ U ∧ f p = 0 ∧
      ContDiffOn ℝ n f f.source ∧ ContDiffOn ℝ n f.symm f.target ∧
      (∀ z, f z = e (z - p) - e 0) ∧
      (∀ y, f.symm y = e.symm (y + e 0) + p) ∧
      (∀ z ∈ f.source,
        complexAntilinearPart (fderiv ℝ f z) = μ z * complexLinearPart (fderiv ℝ f z)) ∧
      0 < (fderiv ℝ f p).toLinearMap.det := by
  let s := (Homeomorph.subRight p).toOpenPartialHomeomorph
  let t := (Homeomorph.subRight (e 0)).toOpenPartialHomeomorph
  let f := (s.trans e).trans t
  have hf (z : ℂ) : f z = e (z - p) - e 0 := rfl
  have hfi (y : ℂ) : f.symm y = e.symm (y + e 0) + p := rfl
  have hsource : f.source = (fun z : ℂ => z - p) ⁻¹' e.source := by
    simp [f, s, t]
  have htarget : f.target = (fun y : ℂ => y + e 0) ⁻¹' e.target := by
    simp only [f, s, t, OpenPartialHomeomorph.trans_target,
      Homeomorph.toOpenPartialHomeomorph_target, Set.preimage_univ, Set.inter_univ,
      Set.univ_inter]
    rfl
  have hp : p ∈ f.source := by rw [hsource]; simpa using he0
  have hsourceU : f.source ⊆ U := by
    intro z hz
    rw [hsource] at hz
    have hzU := heU hz
    change p + (z - p) ∈ U at hzU
    simpa only [show p + (z - p) = z by ring] using hzU
  have hforward : ContDiffOn ℝ n f f.source := by
    change ContDiffOn ℝ n (fun z => e (z - p) - e 0) f.source
    apply (he.comp (contDiff_id.sub contDiff_const).contDiffOn _).sub contDiffOn_const
    intro z hz
    simpa only [hsource, Set.mem_preimage, id_eq] using hz
  have hinverse : ContDiffOn ℝ n f.symm f.target := by
    change ContDiffOn ℝ n (fun y => e.symm (y + e 0) + p) f.target
    apply (hei.comp (contDiff_id.add contDiff_const).contDiffOn _).add contDiffOn_const
    intro y hy
    simpa only [htarget, Set.mem_preimage, id_eq] using hy
  have hder (z : ℂ) : fderiv ℝ f z = fderiv ℝ e (z - p) := by
    change fderiv ℝ (fun z => e (z - p) - e 0) z = _
    rw [fderiv_sub_const, fderiv_comp_sub]
  refine ⟨f, hp, hsourceU, ?_, hforward, hinverse, hf, hfi, ?_, ?_⟩
  · rw [hf, sub_self, sub_self]
  · intro z hz
    rw [hder]
    have hz' : z - p ∈ e.source := by simpa only [hsource, Set.mem_preimage] using hz
    have hb := hbeltrami (z - p) hz'
    simpa only [show p + (z - p) = z by ring] using hb
  · rw [hder, sub_self]
    exact hdet

end DifferentialGeometry.Analysis

end

end
end
-- ====== end DifferentialGeometry/Analysis/Complex/Beltrami/AnalyticCoordinates.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Planar/Conductivity/LocalDiffeomorphism.lean ======
section


section

noncomputable section

open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem planarConductivity_eq_of_isSymm_det_eq_one
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) (hdet : A.det = 1) :
    planarConductivity (A 1 1) (A 0 0) (-A 0 1) = A := by
  have hcross : A 1 0 = A 0 1 := hA.apply 0 1
  have hd : A 1 1 * A 0 0 - (-A 0 1) ^ 2 = 1 := by
    rw [Matrix.det_fin_two, hcross] at hdet
    nlinarith only [hdet]
  rw [planarConductivity, hd, Real.sqrt_one, inv_one, one_smul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hcross]

theorem det_fderiv_eq_gradient_dot_flux_of_stream
    {v s : V → ℝ} {F : V → V} {z : ℂ}
    (hv : DifferentiableAt ℝ v (Complex.orthonormalBasisOneI.repr z))
    (hs : HasFDerivAt s (planarFluxForm F (Complex.orthonormalBasisOneI.repr z))
      (Complex.orthonormalBasisOneI.repr z)) :
    (fderiv ℝ (fun w =>
      (v (Complex.orthonormalBasisOneI.repr w) : ℂ) +
        (s (Complex.orthonormalBasisOneI.repr w) : ℂ) * Complex.I) z).toLinearMap.det =
      dotProduct (DeGiorgi.smoothGradField v (Complex.orthonormalBasisOneI.repr z)).ofLp
        (F (Complex.orthonormalBasisOneI.repr z)).ofLp := by
  let e := Complex.orthonormalBasisOneI.repr
  have he := e.toContinuousLinearEquiv.hasFDerivAt (x := z)
  have hU := (Complex.ofRealCLM.hasFDerivAt.comp (e z) hv.hasFDerivAt).comp z he
  have hS := (Complex.ofRealCLM.hasFDerivAt.comp (e z) hs).comp z he
  have hW := (hU.add (hS.mul_const Complex.I)).fderiv
  change fderiv ℝ (fun w => (v (e w) : ℂ) + (s (e w) : ℂ) * Complex.I) z = _ at hW
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]
  rw [hW]
  have he0 : e 1 = EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i <;> simp [e]
  have he1 : e Complex.I = EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp [e]
  simp [planarFluxForm, e, DeGiorgi.smoothGradField,
    dotProduct, Fin.sum_univ_two, Complex.real_smul, ← he0, ← he1]

theorem det_fderiv_eq_gradient_dot_conductivity_mulVec_of_stream
    {A : V → Matrix (Fin 2) (Fin 2) ℝ} {v s : V → ℝ} {z : ℂ}
    (hv : DifferentiableAt ℝ v (Complex.orthonormalBasisOneI.repr z))
    (hs : HasFDerivAt s
      (planarFluxForm (fun x => DeGiorgi.matMulE (A x) (DeGiorgi.smoothGradField v x))
        (Complex.orthonormalBasisOneI.repr z)) (Complex.orthonormalBasisOneI.repr z)) :
    (fderiv ℝ (fun w =>
      (v (Complex.orthonormalBasisOneI.repr w) : ℂ) +
        (s (Complex.orthonormalBasisOneI.repr w) : ℂ) * Complex.I) z).toLinearMap.det =
      dotProduct (DeGiorgi.smoothGradField v (Complex.orthonormalBasisOneI.repr z)).ofLp
        ((A (Complex.orthonormalBasisOneI.repr z)).mulVec
          (DeGiorgi.smoothGradField v (Complex.orthonormalBasisOneI.repr z)).ofLp) := by
  rw [det_fderiv_eq_gradient_dot_flux_of_stream hv hs, DeGiorgi.matMulE_ofLp]

theorem det_fderiv_pos_of_conductivity_stream
    {A : V → Matrix (Fin 2) (Fin 2) ℝ} {v s : V → ℝ} {z : ℂ}
    (hA : (A (Complex.orthonormalBasisOneI.repr z)).PosDef)
    (hv : DifferentiableAt ℝ v (Complex.orthonormalBasisOneI.repr z))
    (hs : HasFDerivAt s
      (planarFluxForm (fun x => DeGiorgi.matMulE (A x) (DeGiorgi.smoothGradField v x))
        (Complex.orthonormalBasisOneI.repr z)) (Complex.orthonormalBasisOneI.repr z))
    (hgrad : DeGiorgi.smoothGradField v (Complex.orthonormalBasisOneI.repr z) ≠ 0) :
    0 < (fderiv ℝ (fun w =>
      (v (Complex.orthonormalBasisOneI.repr w) : ℂ) +
        (s (Complex.orthonormalBasisOneI.repr w) : ℂ) * Complex.I) z).toLinearMap.det := by
  rw [det_fderiv_eq_gradient_dot_conductivity_mulVec_of_stream hv hs]
  have hne : (DeGiorgi.smoothGradField v (Complex.orthonormalBasisOneI.repr z)).ofLp ≠ 0 := by
    intro he
    apply hgrad
    ext i
    exact congrFun he i
  simpa only [star_trivial] using hA.dotProduct_mulVec_pos hne

theorem beltrami_fderiv_of_unit_determinant_conductivity_stream
    {A : V → Matrix (Fin 2) (Fin 2) ℝ} {v s : V → ℝ} {z : ℂ}
    (hA : (A (Complex.orthonormalBasisOneI.repr z)).PosDef)
    (hdet : (A (Complex.orthonormalBasisOneI.repr z)).det = 1)
    (hv : DifferentiableAt ℝ v (Complex.orthonormalBasisOneI.repr z))
    (hs : HasFDerivAt s
      (planarFluxForm (fun x => DeGiorgi.matMulE (A x) (DeGiorgi.smoothGradField v x))
        (Complex.orthonormalBasisOneI.repr z)) (Complex.orthonormalBasisOneI.repr z)) :
    complexAntilinearPart (fderiv ℝ (fun w =>
      (v (Complex.orthonormalBasisOneI.repr w) : ℂ) +
        (s (Complex.orthonormalBasisOneI.repr w) : ℂ) * Complex.I) z) =
      beltramiCoefficient (A (Complex.orthonormalBasisOneI.repr z) 1 1)
        (A (Complex.orthonormalBasisOneI.repr z) 0 0)
        (-A (Complex.orthonormalBasisOneI.repr z) 0 1) *
          complexLinearPart (fderiv ℝ (fun w =>
            (v (Complex.orthonormalBasisOneI.repr w) : ℂ) +
              (s (Complex.orthonormalBasisOneI.repr w) : ℂ) * Complex.I) z) := by
  let P := A (Complex.orthonormalBasisOneI.repr z)
  have hsym : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hd : P 1 1 * P 0 0 - (-P 0 1) ^ 2 = 1 := by
    have hcross := hsym.apply 0 1
    change P.det = 1 at hdet
    rw [Matrix.det_fin_two, hcross] at hdet
    nlinarith only [hdet]
  apply beltrami_fderiv_of_conductivity_stream hA.diag_pos (by rw [hd]; norm_num) hv
  have hmat := planarConductivity_eq_of_isSymm_det_eq_one hsym hdet
  dsimp only [P] at hmat
  simpa only [planarFluxForm, hmat] using hs

theorem exists_localInverse_of_conductivity_stream
    {A : V → Matrix (Fin 2) (Fin 2) ℝ} {v s : V → ℝ}
    {Ω : Set V} {n : ℕ∞ω} (hn : n ≠ 0) (hΩ : IsOpen Ω)
    (hv : ContDiffOn ℝ n v Ω) (hs : ContDiffOn ℝ n s Ω)
    {z : ℂ} (hz : Complex.orthonormalBasisOneI.repr z ∈ Ω)
    (hA : (A (Complex.orthonormalBasisOneI.repr z)).PosDef)
    (hstream : HasFDerivAt s
      (planarFluxForm (fun x => DeGiorgi.matMulE (A x) (DeGiorgi.smoothGradField v x))
        (Complex.orthonormalBasisOneI.repr z)) (Complex.orthonormalBasisOneI.repr z))
    (hgrad : DeGiorgi.smoothGradField v (Complex.orthonormalBasisOneI.repr z) ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ,
      z ∈ e.source ∧ e.source ⊆ Complex.orthonormalBasisOneI.repr ⁻¹' Ω ∧
      ContDiffOn ℝ n e e.source ∧ ContDiffOn ℝ n e.symm e.target ∧
      ∀ w, e w = (v (Complex.orthonormalBasisOneI.repr w) : ℂ) +
        (s (Complex.orthonormalBasisOneI.repr w) : ℂ) * Complex.I := by
  let w : ℂ → ℂ := fun t => (v (Complex.orthonormalBasisOneI.repr t) : ℂ) +
    (s (Complex.orthonormalBasisOneI.repr t) : ℂ) * Complex.I
  let U : Set ℂ := Complex.orthonormalBasisOneI.repr ⁻¹' Ω
  have hU : IsOpen U := hΩ.preimage Complex.orthonormalBasisOneI.repr.continuous
  have he : ContDiffOn ℝ n Complex.orthonormalBasisOneI.repr U :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff.contDiffOn
  have hv' := hv.comp he (fun t ht => ht)
  have hs' := hs.comp he (fun t ht => ht)
  have hw : ContDiffOn ℝ n w U :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hv').add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn hs').mul contDiffOn_const)
  have hvz := (hv.differentiableOn hn).differentiableAt (hΩ.mem_nhds hz)
  have hdet : (fderiv ℝ w z).toLinearMap.det ≠ 0 :=
    ne_of_gt (det_fderiv_pos_of_conductivity_stream hA hvz hstream hgrad)
  let L := (fderiv ℝ w z).toContinuousLinearEquivOfDetNeZero hdet
  have hL : (L : ℂ →L[ℝ] ℂ) = fderiv ℝ w z := by
    simp only [L, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
  have hd : HasFDerivAt w (L : ℂ →L[ℝ] ℂ) z := by
    rw [hL]
    exact ((hw.differentiableOn hn).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  exact exists_localInverse_of_hasFDerivAt_equiv_of_ne_zero hn hw hU hz hd

end DifferentialGeometry.Analysis

end

end

section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem fderiv_complex_stream_eq_zero_of_fderiv_eq_zero
    {A : V → Matrix (Fin 2) (Fin 2) ℝ} {v s : V → ℝ} {z : ℂ}
    (hv : DifferentiableAt ℝ v (Complex.orthonormalBasisOneI.repr z))
    (hs : HasFDerivAt s (planarFluxForm
      (fun x => DeGiorgi.matMulE (A x) (DeGiorgi.smoothGradField v x))
        (Complex.orthonormalBasisOneI.repr z)) (Complex.orthonormalBasisOneI.repr z))
    (hcrit : fderiv ℝ v (Complex.orthonormalBasisOneI.repr z) = 0) :
    fderiv ℝ (fun w => (v (Complex.orthonormalBasisOneI.repr w) : ℂ) +
      (s (Complex.orthonormalBasisOneI.repr w) : ℂ) * Complex.I) z = 0 := by
  let e := Complex.orthonormalBasisOneI.repr
  have hG : DeGiorgi.smoothGradField v (e z) = 0 := by
    ext i
    change fderiv ℝ v (e z) (EuclideanSpace.single i 1) = 0
    rw [hcrit, zero_apply]
  have hF : planarFluxForm (fun x => DeGiorgi.matMulE (A x)
      (DeGiorgi.smoothGradField v x)) (e z) = 0 := by
    simp only [planarFluxForm, hG, DeGiorgi.matMulE]
    ext x
    simp
  have hs0 : HasFDerivAt s (0 : V →L[ℝ] ℝ) (e z) := hF ▸ hs
  have hv0 : HasFDerivAt v (0 : V →L[ℝ] ℝ) (e z) := hcrit ▸ hv.hasFDerivAt
  have he := e.toContinuousLinearEquiv.hasFDerivAt (x := z)
  have hvC := (Complex.ofRealCLM.hasFDerivAt.comp (e z) hv0).comp z he
  have hsC := (Complex.ofRealCLM.hasFDerivAt.comp (e z) hs0).comp z he
  have hh := (hvC.add (hsC.mul_const Complex.I)).fderiv
  change fderiv ℝ (fun w => (v (e w) : ℂ) + (s (e w) : ℂ) * Complex.I) z = _ at hh
  simpa only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp,
    smul_zero, add_zero] using hh

theorem not_constant_complex_stream_of_coordinate_boundary
    {R : ℝ} (hR : 0 < R) {v s : V → ℝ}
    (hc : ContinuousOn v (Metric.closedBall (0 : V) R))
    (hbd : ∀ x ∈ Metric.sphere (0 : V) R, v x = x 0) :
    ¬ ∃ c : ℂ, EqOn (fun z => (v (Complex.orthonormalBasisOneI.repr z) : ℂ) +
      (s (Complex.orthonormalBasisOneI.repr z) : ℂ) * Complex.I)
        (fun _ => c) (Metric.ball (0 : ℂ) R) := by
  rintro ⟨c, heq⟩
  let e := Complex.orthonormalBasisOneI.repr
  have hvconst : EqOn v (fun _ => c.re) (Metric.ball (0 : V) R) := by
    intro y hy
    have heym : e.symm y ∈ Metric.ball (0 : ℂ) R := by simpa using hy
    have hh := congrArg Complex.re (heq heym)
    simpa only [← show e = Complex.orthonormalBasisOneI.repr from rfl,
      LinearIsometryEquiv.apply_symm_apply, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      zero_mul, sub_self, add_zero] using hh
  have hvclosed : EqOn v (fun _ => c.re) (Metric.closedBall (0 : V) R) :=
    hvconst.of_subset_closure hc continuousOn_const Metric.ball_subset_closedBall
      (by rw [closure_ball (0 : V) hR.ne'])
  have hp : EuclideanSpace.single (0 : Fin 2) R ∈ Metric.sphere (0 : V) R := by
    simp [Real.norm_eq_abs, abs_of_pos hR]
  have hn : EuclideanSpace.single (0 : Fin 2) (-R) ∈ Metric.sphere (0 : V) R := by
    simp [Real.norm_eq_abs, abs_of_pos hR]
  have hp' := (hvclosed (Metric.sphere_subset_closedBall hp)).symm.trans (hbd _ hp)
  have hn' := (hvclosed (Metric.sphere_subset_closedBall hn)).symm.trans (hbd _ hn)
  simp only [PiLp.single_apply, ite_true] at hp' hn'
  linarith

end DifferentialGeometry.Analysis

end

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Planar/Conductivity/LocalDiffeomorphism.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Euclidean/ScalarOperator/CoefficientBounds.lean ======
section


section

noncomputable section

open Set
open scoped ContDiff

namespace DifferentialGeometry.Analysis

private theorem exists_bound_of_finite_continuous_family
    {X I : Type*} [TopologicalSpace X] [Finite I]
    {K : Set X} (hK : IsCompact K) (f : I → X → ℝ)
    (hf : ∀ i, ContinuousOn (f i) K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i x, x ∈ K → |f i x| ≤ C := by
  classical
  let _ := Fintype.ofFinite I
  have hfc : ContinuousOn (fun x => fun i => f i x) K := continuousOn_pi.mpr hf
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hfc
  refine ⟨max C 1, le_max_right _ _, ?_⟩
  intro i x hx
  exact (norm_le_pi_norm (fun i => f i x) i).trans
    ((hC x hx).trans (le_max_left _ _))

theorem exists_scalar_elliptic_coefficient_bounds_on_compact
    {d : ℕ} {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {K U : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U)
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun x => a x i j) U)
    (hb : ∀ j, ContDiffOn ℝ 1 (fun x => b x j) U) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ K,
      (∀ i j, |a x i j| ≤ C) ∧
      (∀ k i j, |fderiv ℝ (fun y => a y i j) x (EuclideanSpace.single k 1)| ≤ C) ∧
      (∀ j, |b x j| ≤ C) ∧
      (∀ k j, |fderiv ℝ (fun y => b y j) x (EuclideanSpace.single k 1)| ≤ C) := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_bound_of_finite_continuous_family hK
    (fun ij : Fin d × Fin d => fun x => a x ij.1 ij.2)
    (fun ij => (ha ij.1 ij.2).continuousOn.mono hKU)
  obtain ⟨C₁, hC₁, h₁⟩ := exists_bound_of_finite_continuous_family hK
    (fun kij : Fin d × Fin d × Fin d => fun x =>
      fderiv ℝ (fun y => a y kij.2.1 kij.2.2) x (EuclideanSpace.single kij.1 1))
    (fun kij => (((ha kij.2.1 kij.2.2).continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply
      continuousOn_const).mono hKU)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_bound_of_finite_continuous_family hK
    (fun j : Fin d => fun x => b x j)
    (fun j => (hb j).continuousOn.mono hKU)
  obtain ⟨C₃, hC₃, h₃⟩ := exists_bound_of_finite_continuous_family hK
    (fun kj : Fin d × Fin d => fun x =>
      fderiv ℝ (fun y => b y kj.2) x (EuclideanSpace.single kj.1 1))
    (fun kj => (((hb kj.2).continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply
      continuousOn_const).mono hKU)
  refine ⟨C₀ + C₁ + C₂ + C₃, by linarith, ?_⟩
  intro x hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    exact (h₀ (i, j) x hx).trans (by linarith)
  · intro k i j
    exact (h₁ (k, i, j) x hx).trans (by linarith)
  · intro j
    exact (h₂ j x hx).trans (by linarith)
  · intro k j
    exact (h₃ (k, j) x hx).trans (by linarith)

theorem contDiff_divergence_coefficient
    {d : ℕ} {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {n : ℕ∞ω} (ha : ∀ i j, ContDiff ℝ (n + 1) (fun x => a x i j)) (j : Fin d) :
    ContDiff ℝ n (fun x => ∑ i,
      fderiv ℝ (fun y => a y i j) x (EuclideanSpace.single i 1)) := by
  exact ContDiff.sum fun i _ => ((ha i j).fderiv_right le_rfl).clm_apply contDiff_const

theorem exists_smooth_elliptic_coefficient_drift_bounds_on_compact
    {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (B : Sobolev.NirenbergEuclidean.SmoothEllipticBilinearForm d Ω)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    (∀ j : Fin d, ContDiff ℝ ∞ (fun x => ∑ i,
      fderiv ℝ (fun y => B.a y i j) x (EuclideanSpace.single i 1))) ∧
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ K,
      (∀ i j, |B.a x i j| ≤ C) ∧
      (∀ k i j, |fderiv ℝ (fun y => B.a y i j) x (EuclideanSpace.single k 1)| ≤ C) ∧
      (∀ j, |∑ i, fderiv ℝ (fun y => B.a y i j) x (EuclideanSpace.single i 1)| ≤ C) ∧
      (∀ k j, |fderiv ℝ (fun z => ∑ i,
        fderiv ℝ (fun y => B.a y i j) z (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single k 1)| ≤ C) := by
  have hb : ∀ j : Fin d, ContDiff ℝ ∞ (fun x => ∑ i,
      fderiv ℝ (fun y => B.a y i j) x (EuclideanSpace.single i 1)) := by
    intro j
    apply contDiff_divergence_coefficient (n := ∞) _ j
    intro i l
    simpa using B.smooth_a i l
  refine ⟨hb, ?_⟩
  exact exists_scalar_elliptic_coefficient_bounds_on_compact hK isOpen_univ (subset_univ _)
    (fun i j => ((B.smooth_a i j).of_le (by norm_cast)).contDiffOn)
    (fun j => ((hb j).of_le (by norm_cast)).contDiffOn)

end DifferentialGeometry.Analysis

end

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Euclidean/ScalarOperator/CoefficientBounds.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Euclidean/Dirichlet/SmoothSolution.lean ======
section


section

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace DeGiorgi

open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean

variable {d : ℕ} [NeZero d]
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem exists_smooth_dirichlet_solution_of_posDef
    (hd : 2 ≤ d) (B : SmoothEllipticBilinearForm d (univ : Set V))
    (hpos : ∀ x, (B.a x).PosDef) (p : V) (R : ℝ) (v₀ : V) (b : ℝ) :
    ∃ (A : EllipticCoeff d (Metric.ball p R)) (u v : V → ℝ),
      A.a = B.a ∧ A.lam = B.lam ∧ IsHomogeneousWeakSolution A u ∧
      MemW01p 2 (fun x => u x - (inner ℝ v₀ x + b)) (Metric.ball p R) ∧
      ContDiffOn ℝ ∞ v (Metric.ball p R) ∧
      u =ᵐ[volume.restrict (Metric.ball p R)] v ∧
      HasWeakDiv 0 (fun x => matMulE (B.a x) (smoothGradField v x)) (Metric.ball p R) ∧
      ∀ x ∈ Metric.ball p R, (∑ i : Fin d,
        fderiv ℝ (fun y => (matMulE (B.a y) (smoothGradField v y)) i) x
          (EuclideanSpace.single i 1)) = 0 := by
  obtain ⟨A₀, hA₀⟩ := ellipticCoeff_of_continuous_posDef_on_compact
    Metric.isOpen_ball.measurableSet Metric.ball_subset_closedBall (isCompact_closedBall p R)
    B.a (fun i j => (B.smooth_a i j).continuous.measurable)
    (fun i j => (B.smooth_a i j).continuous.continuousOn) (fun x _ => hpos x)
  let A : EllipticCoeff d (Metric.ball p R) :=
    { a := B.a
      lam := B.lam
      Λ := max B.lam A₀.Λ
      measurable_comp := fun i j => (B.smooth_a i j).continuous.measurable
      hlam := B.ellipticity_pos
      hΛ := le_max_left _ _
      coercive := Eventually.of_forall fun x ξ => B.coercive x (mem_univ _) ξ
      coercive_inv := by
        filter_upwards [A₀.coercive_inv] with x hx
        intro ξ
        have hle : (max B.lam A₀.Λ)⁻¹ ≤ A₀.Λ⁻¹ :=
          (inv_le_inv₀ (lt_of_lt_of_le A₀.Λ_pos (le_max_right _ _)) A₀.Λ_pos).mpr
            (le_max_right _ _)
        have h := (mul_le_mul_of_nonneg_right hle (sq_nonneg ‖ξ‖)).trans (hx ξ)
        simpa only [hA₀] using h }
  have hA : A.a = B.a := rfl
  have hℓ : ContDiff ℝ 1 (fun x : V => inner ℝ v₀ x + b) :=
    (innerSL ℝ v₀).contDiff.add contDiff_const
  obtain ⟨hℓw, _⟩ := exists_memW1pWitness_of_contDiffOn_closedBall isOpen_univ
    hℓ.contDiffOn (subset_univ (Metric.closedBall p R)) 2
  obtain ⟨u, hu, htrace⟩ := aHarmonic_replacement_exists hd Metric.isOpen_ball
    Metric.isBounded_ball A hℓw.memW1p
  obtain ⟨v, hv, huv⟩ := (isHomogeneousWeakSolution_isSolution hu).exists_contDiffOn_ae_eq
    Metric.isOpen_ball B (fun x _ => congrFun hA x)
  let hw := hu.1.someWitness
  let hwv : MemW1pWitness 2 v (Metric.ball p R) :=
    { memLp := hw.memLp.ae_eq huv
      weakGrad := hw.weakGrad
      weakGrad_component_memLp := hw.weakGrad_component_memLp
      isWeakGrad := fun i => (hw.isWeakGrad i).congr_ae huv EventuallyEq.rfl }
  have hgrad := hwv.weakGrad_ae_eq_smoothGradField (by norm_num)
    Metric.isOpen_ball (hv.of_le (by norm_cast))
  have hdiv := (bilinFormOfCoeff_eq_integral_iff_hasWeakDiv Metric.isOpen_ball hw
    (MemLp.zero : MemLp (0 : V → ℝ) 2 (volume.restrict (Metric.ball p R)))).mp
    (fun φ hφ hφw => by
      simpa only [Pi.zero_apply, zero_mul, integral_zero] using hu.2 hw φ hφ hφw)
  have hdivv : HasWeakDiv 0 (fun x => matMulE (B.a x) (smoothGradField v x))
      (Metric.ball p R) := by
    apply hdiv.congr_ae (Eventually.of_forall fun _ => neg_zero)
    filter_upwards [hgrad] with x hx
    change matMulE (A.a x) (hwv.weakGrad x) = _
    rw [hA, hx]
  have hflux : ContDiffOn ℝ ∞ (fun x => matMulE (B.a x) (smoothGradField v x))
      (Metric.ball p R) := by
    apply (contDiffOn_piLp 2).mpr
    intro i
    change ContDiffOn ℝ ∞ (fun x => ∑ j, B.a x i j *
      fderiv ℝ v x (EuclideanSpace.single j 1)) (Metric.ball p R)
    apply ContDiffOn.sum
    intro j _
    exact (B.smooth_a i j).contDiffOn.mul
      ((hv.fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply contDiffOn_const)
  exact ⟨A, u, v, hA, rfl, hu, htrace, hv, huv, hdivv,
    hdivv.sum_fderiv_eq_zero Metric.isOpen_ball (hflux.of_le (by norm_cast))⟩

end DeGiorgi

end

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Euclidean/Dirichlet/SmoothSolution.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Planar/Conductivity/LocalCoordinates.lean ======
section


section

noncomputable section

open Set Filter MeasureTheory
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
open scoped Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "e" => fun i : Fin 2 => EuclideanSpace.single i (1 : ℝ)

theorem exists_smooth_conductivity_harmonic_function_fderiv_ne_zero
    (B : SmoothEllipticBilinearForm 2 (univ : Set V))
    (hpos : ∀ x, (B.a x).PosDef) :
    ∃ R : ℝ, 0 < R ∧ ∃ v : V → ℝ, ContDiffOn ℝ ∞ v (Metric.ball (0 : V) R) ∧
      DeGiorgi.HasWeakDiv 0 (fun x => DeGiorgi.matMulE (B.a x)
        (DeGiorgi.smoothGradField v x)) (Metric.ball (0 : V) R) ∧
      DeGiorgi.smoothGradField v 0 ≠ 0 := by
  let b : V → Fin 2 → ℝ := fun x j => ∑ i,
    fderiv ℝ (fun y => B.a y i j) x (e i)
  obtain ⟨hb, C, hC, hbounds⟩ := exists_smooth_elliptic_coefficient_drift_bounds_on_compact
    B (isCompact_closedBall (0 : V) 1)
  change (∀ j, ContDiff ℝ ∞ (fun x => b x j)) at hb
  have hC0 : 0 ≤ C := (by norm_num : (0 : ℝ) ≤ 1).trans hC
  let lam := B.lam
  let K := ((16 * C ^ 2 / lam + 4 * C + 1) + 8 * C + 8 * C +
    1024 * C ^ 2 / lam + 1) / (2 * lam)
  have hlam : 0 < lam := B.ellipticity_pos
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨k, Cb, hk, hCb, hbar⟩ := DeGiorgi.exists_affine_dirichlet_barrier_bound_on_subballs
    (by norm_num : 2 ≤ 2) B 1 (0 : Fin 2)
  let M₀ := 4 * Cb * k * Real.exp k
  let H := K * M₀ ^ 2 + 2 * K * M₀ * C + (2 * C) ^ 2
  have hM₀ : 0 ≤ M₀ := by dsimp [M₀]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  let R := min (1 / 4) (1 / (4 * (H + 1)))
  have hR : 0 < R := lt_min (by norm_num) (by positivity)
  have hRquarter : R ≤ 1 / 4 := min_le_left _ _
  have hsmall : H * R ^ 2 < 1 / 4 := by
    have hden : 0 < 4 * (H + 1) := by positivity
    have hprod : R * (4 * (H + 1)) ≤ 1 :=
      (le_div_iff₀ hden).mp (min_le_right _ _)
    nlinarith [mul_nonneg hH hR.le]
  obtain ⟨A, u, v, hAB, hlamEq, hu, hzero, hv, huv, hdiv, hdivClassical⟩ :=
    DeGiorgi.exists_smooth_dirichlet_solution_of_posDef (by norm_num : 2 ≤ 2) B hpos
      (0 : V) (2 * R) (e 0) 0
  have hz : DeGiorgi.MemH01 (fun x => u x - x 0) (Metric.ball (0 : V) (2 * R)) := by
    simpa [PiLp.inner_apply, PiLp.single_apply] using hzero
  have hbar' := hbar (2 * R) (by positivity) (by linarith) A u v
    (DeGiorgi.isHomogeneousWeakSolution_isSolution hu) (fun x _ => congrFun hAB x)
    hz hv.continuousOn huv
  let w : V → ℝ := fun x => v x - x 0
  have hw : ContDiffOn ℝ ∞ w (Metric.ball (0 : V) (2 * R)) :=
    hv.sub ((contDiff_piLp_apply (p := 2) (i := (0 : Fin 2))).contDiffOn)
  have hball : Metric.closedBall (0 : V) R ⊆ Metric.ball 0 (2 * R) :=
    Metric.closedBall_subset_ball (by linarith)
  have hOne : Metric.closedBall (0 : V) R ⊆ Metric.closedBall 0 1 :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hum : ∀ x ∈ Metric.closedBall (0 : V) R, |w x| ≤ M₀ * R ^ 2 := by
    intro x hx
    have h := (hbar' x (hball hx)).1.trans (hbar' x (hball hx)).2
    change |v x - x 0| ≤ _
    calc
      _ ≤ Cb * k * Real.exp (k * 1 ^ 2) * (2 * R) ^ 2 := h
      _ = _ := by dsimp only [M₀]; norm_num; ring
  have hLv (x : V) (hx : x ∈ Metric.ball (0 : V) (2 * R)) :
      scalarEllipticOperator B.a b v x = 0 := by
    rw [← divergence_matMulE_smoothGradField_eq_scalarEllipticOperator B.a
      (fun i j => (B.smooth_a i j).differentiable (by simp) x)
      ((hv.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).of_le (by decide))]
    exact hdivClassical x hx
  have hLw (x : V) (hx : x ∈ Metric.ball (0 : V) (2 * R)) :
      scalarEllipticOperator B.a b w x = -b x 0 := by
    have hv2 := (hv.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).of_le
      (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by decide)
    have hi2 : ContDiffAt ℝ 2 (fun y : V => y 0) x := contDiffAt_piLp_apply 2
    have he : scalarEllipticOperator B.a b (fun y : V => y 0) x = b x 0 := by
      have hdi : fderiv ℝ (fun y : V => y 0) = fun _ => (EuclideanSpace.proj 0 : V →L[ℝ] ℝ) := by
        funext y
        exact (EuclideanSpace.proj 0 : V →L[ℝ] ℝ).fderiv
      simp only [scalarEllipticOperator, hdi]
      simp
    have hweq : w = fun y => v y + (-1 : ℝ) * y 0 := by funext y; dsimp only [w]; ring
    rw [hweq]
    rw [scalarEllipticOperator_add B.a b hv2 (contDiffAt_const.mul hi2),
      scalarEllipticOperator_const_mul B.a b hi2, hLv x hx, he]
    ring
  have hforce (x : V) (hx : x ∈ Metric.ball (0 : V) R) :
      ∑ j, (fderiv ℝ (scalarEllipticOperator B.a b w) x (e j)) ^ 2 ≤ (2 * C) ^ 2 := by
    have hxe := hball (Metric.ball_subset_closedBall hx)
    have heq : scalarEllipticOperator B.a b w =ᶠ[𝓝 x] fun y => -b y 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hxe] with y hy
      exact hLw y hy
    rw [heq.fderiv_eq]
    simp only [fderiv_fun_neg, neg_apply, neg_sq]
    have hb0 := (hb 0).differentiable (by simp) x
    have hdata := hbounds x (hOne (Metric.ball_subset_closedBall hx))
    have h0 := (sq_le_sq₀ (abs_nonneg _) hC0).mpr (hdata.2.2.2 0 0)
    have h1 := (sq_le_sq₀ (abs_nonneg _) hC0).mpr (hdata.2.2.2 1 0)
    simp only [Fin.sum_univ_two]
    simp only [sq_abs] at h0 h1
    nlinarith
  have hcoer (x : V) (hx : x ∈ Metric.ball (0 : V) R) (ξ : Fin 2 → ℝ) :
      lam * (∑ i, ξ i ^ 2) ≤ ∑ i, ∑ j, B.a x i j * ξ i * ξ j := by
    have h := B.coercive x (mem_univ _) (WithLp.toLp 2 ξ)
    simp only [lam, EuclideanSpace.norm_sq_eq, PiLp.inner_apply, DeGiorgi.matMulE_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, RCLike.inner_apply,
      conj_trivial, Real.norm_eq_abs, sq_abs] at h ⊢
    nlinarith only [h]
  have hbound := sum_sq_fderiv_le_of_scalar_elliptic_bounds B.a b Metric.isOpen_ball
    (hw.of_le (by decide))
    hR (show R ≤ 1 by linarith) hlam hC0 hC0 hC0 (mul_nonneg hM₀ (sq_nonneg R)) hC0 hball
    (fun x _ => hpos x) (fun x _ i j => (B.smooth_a i j).differentiable (by simp) x)
    (fun x _ j => (hb j).differentiable (by simp) x) hcoer
    (fun x hx => (hbounds x (hOne (Metric.ball_subset_closedBall hx))).1)
    (fun x hx => (hbounds x (hOne (Metric.ball_subset_closedBall hx))).2.1)
    (fun x hx => (hbounds x (hOne (Metric.ball_subset_closedBall hx))).2.2.2)
    (fun x hx => (hbounds x (hOne (Metric.ball_subset_closedBall hx))).2.2.1)
    hforce hum (fun x hx => by
      rw [hLw x (hball (Metric.ball_subset_closedBall hx)), abs_neg]
      exact (hbounds x (hOne (Metric.ball_subset_closedBall hx))).2.2.1 0)
  have hgradBound : (∑ j, (fderiv ℝ w 0 (e j)) ^ 2) < 1 / 4 := by
    have he : K * (M₀ * R ^ 2) ^ 2 / R ^ 2 +
        2 * K * (M₀ * R ^ 2) * C + R ^ 2 * (2 * C) ^ 2 = H * R ^ 2 := by
      dsimp only [H]
      field_simp [hR.ne']
    change (∑ j, (fderiv ℝ w 0 (e j)) ^ 2) ≤ _ at hbound
    have hbound' : (∑ j, (fderiv ℝ w 0 (e j)) ^ 2) ≤
        K * (M₀ * R ^ 2) ^ 2 / R ^ 2 + 2 * K * (M₀ * R ^ 2) * C + R ^ 2 * (2 * C) ^ 2 := by
      simpa only [one_pow, mul_one, K, lam] using hbound
    rw [he] at hbound'
    exact hbound'.trans_lt hsmall
  refine ⟨2 * R, by positivity, v, hv, hdiv, ?_⟩
  intro hvzero
  have hd0 : fderiv ℝ v 0 (e 0) = 0 := by
    have h := congrArg (fun z : V => z 0) hvzero
    exact h
  have hw0 : fderiv ℝ w 0 (e 0) = -1 := by
    rw [show w = fun y => v y - (EuclideanSpace.proj 0 : V →L[ℝ] ℝ) y from rfl,
      fderiv_fun_sub ((hv.contDiffAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))).differentiableAt
          (by simp))
        (EuclideanSpace.proj 0).differentiableAt]
    simp only [sub_apply, hd0, zero_sub]
    congr 1
    rw [(EuclideanSpace.proj 0 : V →L[ℝ] ℝ).fderiv]
    simp
  have hsingle := Finset.single_le_sum
    (f := fun j : Fin 2 => (fderiv ℝ w 0 (e j)) ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ (0 : Fin 2))
  rw [hw0] at hsingle
  nlinarith

end DifferentialGeometry.Analysis

end

end

section

noncomputable section

open Set Filter MeasureTheory
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
open scoped Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis

local notation "V" => EuclideanSpace ℝ (Fin 2)

private theorem exists_local_beltrami_coordinate_at_zero
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hzero : (0 : ℂ) ∈ Ω)
    (A : ℂ → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω)
    (hpos : ∀ z ∈ Ω, (A z).PosDef) (hdet : ∀ z ∈ Ω, (A z).det = 1) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, 0 ∈ e.source ∧ e.source ⊆ Ω ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      0 < (fderiv ℝ e 0).toLinearMap.det ∧
      ∀ z ∈ e.source, complexAntilinearPart (fderiv ℝ e z) =
        beltramiCoefficient (A z 1 1) (A z 0 0) (-A z 0 1) *
          complexLinearPart (fderiv ℝ e z) := by
  let L := Complex.orthonormalBasisOneI.repr
  let U := L.symm ⁻¹' Ω
  have hU : IsOpen U := hΩ.preimage L.symm.continuous
  have h0U : (0 : V) ∈ U := by simpa [U] using hzero
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.mp hU 0 h0U
  have hsmall : Metric.closedBall (0 : V) (ρ / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hρsub
  obtain ⟨B, hB, hBp, hBc⟩ := exists_smoothEllipticBilinearForm_extension hU
    (isCompact_closedBall (0 : V) (ρ / 2)) hsmall (fun x => A (L.symm x))
    (fun i j => (hA i j).comp L.symm.contDiff.contDiffOn (fun x hx => hx))
    (fun x hx => hpos (L.symm x) hx)
  obtain ⟨R, hR, v, hv, hdiv, hgrad⟩ :=
    exists_smooth_conductivity_harmonic_function_fderiv_ne_zero B hBp
  let r := min R (ρ / 2)
  have hr : 0 < r := lt_min hR (half_pos hρ)
  have hrR : r ≤ R := min_le_left _ _
  have hrρ : r ≤ ρ / 2 := min_le_right _ _
  let D := Metric.ball (0 : V) r
  have hDR : D ⊆ Metric.ball (0 : V) R := Metric.ball_subset_ball hrR
  have hDU : D ⊆ U := (Metric.ball_subset_closedBall.trans
    (Metric.closedBall_subset_closedBall hrρ)).trans hsmall
  have hBsame (x : V) (hx : x ∈ D) : B.a x = A (L.symm x) :=
    hB x (Metric.closedBall_subset_closedBall hrρ (Metric.ball_subset_closedBall hx))
  have hflux : ContDiffOn ℝ ∞ (fun x => DeGiorgi.matMulE (B.a x)
      (DeGiorgi.smoothGradField v x)) (Metric.ball (0 : V) R) := by
    apply (contDiffOn_piLp 2).mpr
    intro i
    change ContDiffOn ℝ ∞ (fun x => ∑ j, B.a x i j *
      fderiv ℝ v x (EuclideanSpace.single j 1)) (Metric.ball (0 : V) R)
    apply ContDiffOn.sum
    intro j _
    exact (B.smooth_a i j).contDiffOn.mul
      ((hv.fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply contDiffOn_const)
  obtain ⟨s, hs, hds⟩ := exists_stream_function_of_hasWeakDiv_zero
    Metric.isOpen_ball (convex_ball (0 : V) R) hflux hdiv
  have hvD := hv.mono hDR
  have hsD := hs.mono hDR
  have h0D : L (0 : ℂ) ∈ D := by
    simpa [D] using (Metric.mem_ball_self hr : (0 : V) ∈ Metric.ball (0 : V) r)
  obtain ⟨e, he0, heD, he, hei, heq⟩ := exists_localInverse_of_conductivity_stream
    (by simp : (∞ : ℕ∞ω) ≠ 0) Metric.isOpen_ball hvD hsD h0D
    (hBp _) (hds _ (hDR h0D)) (by simpa using hgrad)
  have heΩ : e.source ⊆ Ω := by
    intro z hz
    have hh := hDU (heD hz)
    simpa only [U, L, mem_preimage, LinearIsometryEquiv.symm_apply_apply] using hh
  have hmap : (e : ℂ → ℂ) = fun z => (v (L z) : ℂ) + (s (L z) : ℂ) * Complex.I :=
    funext heq
  refine ⟨e, he0, heΩ, he, hei, ?_, ?_⟩
  · rw [hmap]
    exact det_fderiv_pos_of_conductivity_stream (hBp _)
      ((hv.differentiableOn (by simp)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (hDR h0D)))
      (hds _ (hDR h0D)) (by simpa using hgrad)
  · intro z hz
    rw [hmap]
    have hzD := heD hz
    have hzR := hDR hzD
    have hd := hds (L z) hzR
    have hBA := hBsame (L z) hzD
    rw [LinearIsometryEquiv.symm_apply_apply] at hBA
    have hdsA : HasFDerivAt s
        (planarFluxForm (fun x => DeGiorgi.matMulE (A z) (DeGiorgi.smoothGradField v x)) (L z))
        (L z) := by simpa only [planarFluxForm, hBA] using hd
    exact beltrami_fderiv_of_unit_determinant_conductivity_stream (A := fun _ => A z)
      (hpos z (heΩ hz)) (hdet z (heΩ hz))
      ((hv.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds hzR)) hdsA

private theorem exists_local_isothermal_coordinates_at_point
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (A : ℂ → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω)
    (hpos : ∀ z ∈ Ω, (A z).PosDef) (hdet : ∀ z ∈ Ω, (A z).det = 1)
    {p : ℂ} (hp : p ∈ Ω) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, p ∈ e.source ∧ e.source ⊆ Ω ∧ e p = 0 ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      0 < (fderiv ℝ e p).toLinearMap.det ∧
      ∀ z ∈ e.source, complexAntilinearPart (fderiv ℝ e z) =
        beltramiCoefficient (A z 1 1) (A z 0 0) (-A z 0 1) *
          complexLinearPart (fderiv ℝ e z) := by
  let U := (fun z : ℂ => p + z) ⁻¹' Ω
  have hU : IsOpen U := hΩ.preimage (continuous_const.add continuous_id)
  have h0 : (0 : ℂ) ∈ U := by simpa only [U, mem_preimage, add_zero] using hp
  have hshift (i j : Fin 2) : ContDiffOn ℝ ∞ (fun z => A (p + z) i j) U :=
    (hA i j).comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hz => hz)
  obtain ⟨e, he0, heU, he, hei, hedet, heB⟩ := exists_local_beltrami_coordinate_at_zero
    hU h0 (fun z => A (p + z)) hshift (fun z hz => hpos (p + z) hz)
    (fun z hz => hdet (p + z) hz)
  obtain ⟨f, hfp, hfΩ, hf0, hf, hfi, _, _, hfB, hfdet⟩ :=
    exists_normalized_translate_beltrami (μ := fun z =>
      beltramiCoefficient (A z 1 1) (A z 0 0) (-A z 0 1)) e p he0 heU he hei heB hedet
  exact ⟨f, hfp, hfΩ, hf0, hf, hfi, hfdet, hfB⟩

theorem exists_local_isothermal_coordinates
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (A : ℂ → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω)
    (hpos : ∀ z ∈ Ω, (A z).PosDef) (hdet : ∀ z ∈ Ω, (A z).det = 1)
    {p : ℂ} (hp : p ∈ Ω) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, p ∈ e.source ∧ e.source ⊆ Ω ∧ e p = 0 ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ z ∈ e.source, 0 < (fderiv ℝ e z).toLinearMap.det) ∧
      ∀ z ∈ e.source, complexAntilinearPart (fderiv ℝ e z) =
        beltramiCoefficient (A z 1 1) (A z 0 0) (-A z 0 1) *
          complexLinearPart (fderiv ℝ e z) := by
  obtain ⟨e, hep, heΩ, he0, he, hei, hedet, heB⟩ :=
    exists_local_isothermal_coordinates_at_point hΩ A hA hpos hdet hp
  obtain ⟨U, hU, hpU, hUe, hUdet⟩ := exists_open_det_fderiv_pos
    ((he.contDiffAt (e.open_source.mem_nhds hep)).of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by decide))
    (e.open_source.mem_nhds hep) hedet
  let f := e.restrOpen U hU
  have hfsource : f.source = e.source ∩ U := rfl
  have hftarget : f.target ⊆ e.target := fun _ hy => hy.1
  refine ⟨f, ⟨hep, hpU⟩, fun z hz => heΩ hz.1, he0,
    he.mono (fun z hz => hz.1), hei.mono hftarget, ?_, ?_⟩
  · intro z hz
    exact hUdet z hz.2
  · intro z hz
    exact heB z hz.1

end DifferentialGeometry.Analysis

end

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Planar/Conductivity/LocalCoordinates.lean ======

-- ====== begin DifferentialGeometry/Analysis/Complex/Beltrami/CriticalCross.lean ======
section


section

noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis

theorem exists_alternating_cross_of_beltrami_critical
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : IsPreconnected Ω)
    (A : ℂ → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω)
    (hpos : ∀ z ∈ Ω, (A z).PosDef) (hdet : ∀ z ∈ Ω, (A z).det = 1)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℝ f Ω)
    (hBel : ∀ z ∈ Ω, complexAntilinearPart (fderiv ℝ f z) =
      beltramiCoefficient (A z 1 1) (A z 0 0) (-A z 0 1) *
        complexLinearPart (fderiv ℝ f z))
    (hnon : ¬ ∃ c : ℂ, EqOn f (fun _ => c) Ω)
    {p : ℂ} (hp : p ∈ Ω) (hcrit : fderiv ℝ f p = 0) :
    ∃ E : OpenPartialHomeomorph (ℝ × ℝ) ℂ,
      (0 : ℝ × ℝ) ∈ E.source ∧ E (0, 0) = p ∧
      ∃ η : ℝ, 0 < η ∧
        (∀ t : ℝ, 0 < |t| → |t| < η → (f p).re < (f (E (t, 0))).re) ∧
        ∀ t : ℝ, 0 < |t| → |t| < η → (f (E (0, t))).re < (f p).re := by
  have hcoords (q : ℂ) (hq : q ∈ Ω) : ∃ e : OpenPartialHomeomorph ℂ ℂ,
      q ∈ e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      AnalyticOnNhd ℂ (fun z => f (e.symm z)) e.target := by
    obtain ⟨e, heq, heΩ, _, he, hei, hedet, heB⟩ :=
      exists_local_isothermal_coordinates hΩ A hA hpos hdet hq
    exact ⟨e, heq, hei, analyticOnNhd_comp_symm_of_same_beltrami hf hBel e heΩ
      (he.differentiableOn (by simp)) (fun z hz => (hedet z hz).ne') heB⟩
  have hatlas : ∀ q ∈ Ω, ∃ e : OpenPartialHomeomorph ℂ ℂ,
      q ∈ e.source ∧ AnalyticOnNhd ℂ (fun z => f (e.symm z)) e.target := by
    intro q hq
    obtain ⟨e, heq, _, heA⟩ := hcoords q hq
    exact ⟨e, heq, heA⟩
  obtain ⟨e, hep, hei, heA⟩ := hcoords p hp
  exact exists_alternating_cross_in_analytic_coordinates hc hatlas hnon hp
    (hf.differentiableAt (hΩ.mem_nhds hp)) hcrit e hep (heA _ (e.map_source hep))
    ((hei.differentiableOn (by simp)).differentiableAt (e.open_target.mem_nhds (e.map_source hep)))

end DifferentialGeometry.Analysis

end

end
end
-- ====== end DifferentialGeometry/Analysis/Complex/Beltrami/CriticalCross.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Planar/Conductivity/Noncritical.lean ======
section


section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace DeGiorgi
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean

local notation "V" => EuclideanSpace ℝ (Fin 2)

private theorem IsSolution.fderiv_ne_zero_of_coordinate_boundary_of_stream
    {R : ℝ} (hR : 0 < R) {A : EllipticCoeff 2 (Metric.ball (0 : V) R)} {u v s : V → ℝ}
    (hu : IsSolution A u) (B : SmoothEllipticBilinearForm 2 (univ : Set V))
    (hAB : EqOn A.a B.a (Metric.ball (0 : V) R))
    (hdet : ∀ x ∈ Metric.ball (0 : V) R, (A.a x).det = 1)
    (hv : ContDiffOn ℝ ∞ v (Metric.ball (0 : V) R))
    (hs : ContDiffOn ℝ ∞ s (Metric.ball (0 : V) R))
    (hc : ContinuousOn v (Metric.closedBall (0 : V) R))
    (huv : u =ᵐ[volume.restrict (Metric.ball (0 : V) R)] v)
    (hbd : ∀ x ∈ Metric.sphere (0 : V) R, v x = x 0)
    (hstream : ∀ x ∈ Metric.ball (0 : V) R,
      HasFDerivAt s (planarFluxForm (fun y => matMulE (A.a y) (smoothGradField v y)) x) x) :
    ∀ x ∈ Metric.ball (0 : V) R, fderiv ℝ v x ≠ 0 := by
  let L := Complex.orthonormalBasisOneI.repr
  let W := fun z : ℂ => (v (L z) : ℂ) + (s (L z) : ℂ) * Complex.I
  let D := Metric.ball (0 : ℂ) R
  let P := fun z : ℂ => A.a (L z)
  let μ := fun z => beltramiCoefficient (P z 1 1) (P z 0 0) (-P z 0 1)
  have hLD {z : ℂ} (hz : z ∈ D) : L z ∈ Metric.ball (0 : V) R := by simpa [D] using hz
  have hPs (i j : Fin 2) : ContDiffOn ℝ ∞ (fun z => P z i j) D := by
    have hA : ContDiffOn ℝ ∞ (fun x => A.a x i j) (Metric.ball (0 : V) R) :=
      (B.smooth_a i j).contDiffOn.congr (fun x hx => congrFun (congrFun (hAB hx) i) j)
    exact hA.comp L.contDiff.contDiffOn (fun z hz => hLD hz)
  have hPpos (z : ℂ) (hz : z ∈ D) : (P z).PosDef := by
    change (A.a (L z)).PosDef
    rw [hAB (hLD hz)]
    exact B.posDef (mem_univ _)
  have hPdet (z : ℂ) (hz : z ∈ D) : (P z).det = 1 := hdet _ (hLD hz)
  have hW : ContDiffOn ℝ ∞ W D :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (hv.comp L.contDiff.contDiffOn (fun z hz => hLD hz))).add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn
        (hs.comp L.contDiff.contDiffOn (fun z hz => hLD hz))).mul contDiffOn_const)
  have hWB : ∀ z ∈ D, complexAntilinearPart (fderiv ℝ W z) =
      μ z * complexLinearPart (fderiv ℝ W z) := by
    intro z hz
    exact beltrami_fderiv_of_unit_determinant_conductivity_stream (hPpos z hz) (hPdet z hz)
      ((hv.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds (hLD hz)))
      (hstream _ (hLD hz))
  have hnon : ¬ ∃ c : ℂ, EqOn W (fun _ => c) D :=
    not_constant_complex_stream_of_coordinate_boundary hR hc hbd
  intro x hx hzero
  let p := L.symm x
  have hp : p ∈ D := by simpa [p, D] using hx
  have hLp : L p = x := L.apply_symm_apply x
  have hcrit : fderiv ℝ W p = 0 :=
    fderiv_complex_stream_eq_zero_of_fderiv_eq_zero (A := A.a) (v := v) (s := s) (z := p)
    (by
      rw [hLp]
      exact (hv.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds hx))
    (by
      change HasFDerivAt s (planarFluxForm (fun y => matMulE (A.a y)
        (smoothGradField v y)) (L p)) (L p)
      rw [hLp]
      exact hstream x hx)
    (by change fderiv ℝ v (L p) = 0; rw [hLp]; exact hzero)
  obtain ⟨E, hE0, hEp, η, hη, hpos, hneg⟩ := exists_alternating_cross_of_beltrami_critical
    Metric.isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected P hPs hPpos hPdet
    (hW.differentiableOn (by simp)) hWB hnon hp hcrit
  let F := E.trans L.toHomeomorph.toOpenPartialHomeomorph
  have hF0 : (0 : ℝ × ℝ) ∈ F.source := ⟨hE0, mem_univ _⟩
  have hFp : F (0, 0) = x := by change L (E (0, 0)) = x; rw [hEp, hLp]
  apply hu.not_local_alternating_cross_of_coordinate_boundary hR B hAB
    (hv.of_le (by norm_cast)) hc huv hbd F hF0 (by rwa [hFp]) hη
  · intro t ht htr
    have hh := hpos t ht htr
    change v (F (0, 0)) < v (F (t, 0))
    rw [hFp]
    change v x < v (L (E (t, 0)))
    simpa only [W, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero, hLp] using hh
  · intro t ht htr
    have hh := hneg t ht htr
    change v (F (0, t)) < v (F (0, 0))
    rw [hFp]
    change v (L (E (0, t))) < v x
    simpa only [W, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero, hLp] using hh


theorem IsSolution.fderiv_ne_zero_of_coordinate_boundary
    {R : ℝ} (hR : 0 < R) {A : EllipticCoeff 2 (Metric.ball (0 : V) R)} {u v : V → ℝ}
    (hu : IsSolution A u) (B : SmoothEllipticBilinearForm 2 (univ : Set V))
    (hAB : EqOn A.a B.a (Metric.ball (0 : V) R))
    (hdet : ∀ x ∈ Metric.ball (0 : V) R, (A.a x).det = 1)
    (hc : ContinuousOn v (Metric.closedBall (0 : V) R))
    (huv : u =ᵐ[volume.restrict (Metric.ball (0 : V) R)] v)
    (hbd : ∀ x ∈ Metric.sphere (0 : V) R, v x = x 0) :
    ∀ x ∈ Metric.ball (0 : V) R, fderiv ℝ v x ≠ 0 := by
  obtain ⟨w, hw, huw⟩ := hu.exists_contDiffOn_ae_eq Metric.isOpen_ball B hAB
  have heq : EqOn v w (Metric.ball (0 : V) R) := Measure.eqOn_open_of_ae_eq
    (huv.symm.trans huw) Metric.isOpen_ball (hc.mono Metric.ball_subset_closedBall) hw.continuousOn
  have hv : ContDiffOn ℝ ∞ v (Metric.ball (0 : V) R) := hw.congr heq
  obtain ⟨s, hs, hds⟩ := exists_smooth_stream_of_smooth_representative
    Metric.isOpen_ball (convex_ball (0 : V) R) hu B hAB hv huv
  exact hu.fderiv_ne_zero_of_coordinate_boundary_of_stream hR B hAB hdet hv hs hc huv hbd hds

theorem IsSolution.exists_continuous_noncritical_coordinate_representative
    {R : ℝ} (hR : 0 < R) {A : EllipticCoeff 2 (Metric.ball (0 : V) R)} {u : V → ℝ}
    (hu : IsSolution A u) (B : SmoothEllipticBilinearForm 2 (univ : Set V))
    (hAB : EqOn A.a B.a (Metric.ball (0 : V) R))
    (hdet : ∀ x ∈ Metric.ball (0 : V) R, (A.a x).det = 1)
    (ht : MemH01 (fun x => u x - x 0) (Metric.ball (0 : V) R)) :
    ∃ v : V → ℝ, ContDiffOn ℝ ∞ v (Metric.ball (0 : V) R) ∧
      ContinuousOn v (Metric.closedBall (0 : V) R) ∧
      u =ᵐ[volume.restrict (Metric.ball (0 : V) R)] v ∧
      (∀ x ∈ Metric.sphere (0 : V) R, v x = x 0) ∧
      ∀ x ∈ Metric.ball (0 : V) R, fderiv ℝ v x ≠ 0 := by
  obtain ⟨v, hv, hc, huv, hbd⟩ :=
    hu.exists_continuous_closedBall_representative_of_coordinate_trace (by norm_num) hR B hAB 0 ht
  exact ⟨v, hv, hc, huv, hbd,
    hu.fderiv_ne_zero_of_coordinate_boundary hR B hAB hdet hc huv hbd⟩

end DeGiorgi

end

end

section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace DeGiorgi

variable {d : ℕ}
local notation "Vd" => EuclideanSpace ℝ (Fin d)

theorem smoothGradField_eq_zero_iff {u : Vd → ℝ} {x : Vd} :
    smoothGradField u x = 0 ↔ fderiv ℝ u x = 0 := by
  constructor
  · intro hg
    apply ContinuousLinearMap.ext
    intro v
    have hv : v = ∑ i : Fin d, v i • EuclideanSpace.single i 1 := by
      ext j
      simp [Pi.single_apply, Finset.sum_ite_eq]
    rw [hv, map_sum]
    simp only [map_smul, smul_eq_mul, zero_apply]
    apply Finset.sum_eq_zero
    intro i _
    have hi := congrArg (fun w : Vd => w i) hg
    change fderiv ℝ u x (EuclideanSpace.single i 1) = 0 at hi
    rw [hi, mul_zero]
  · intro hd
    ext i
    change fderiv ℝ u x (EuclideanSpace.single i 1) = 0
    rw [hd, zero_apply]

end DeGiorgi

namespace DeGiorgi
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem IsSolution.det_fderiv_pos_of_coordinate_boundary_stream
    {R : ℝ} (hR : 0 < R) {A : EllipticCoeff 2 (Metric.ball (0 : V) R)} {u v s : V → ℝ}
    (hu : IsSolution A u) (B : SmoothEllipticBilinearForm 2 (univ : Set V))
    (hAB : EqOn A.a B.a (Metric.ball (0 : V) R))
    (hdet : ∀ x ∈ Metric.ball (0 : V) R, (A.a x).det = 1)
    (hc : ContinuousOn v (Metric.closedBall (0 : V) R))
    (huv : u =ᵐ[volume.restrict (Metric.ball (0 : V) R)] v)
    (hbd : ∀ x ∈ Metric.sphere (0 : V) R, v x = x 0)
    (hstream : ∀ x ∈ Metric.ball (0 : V) R,
      HasFDerivAt s (planarFluxForm (fun y => matMulE (A.a y) (smoothGradField v y)) x) x) :
    ∀ z ∈ Metric.ball (0 : ℂ) R,
      0 < (fderiv ℝ (fun w => (v (Complex.orthonormalBasisOneI.repr w) : ℂ) +
        (s (Complex.orthonormalBasisOneI.repr w) : ℂ) * Complex.I) z).toLinearMap.det := by
  intro z hz
  have hzm : Complex.orthonormalBasisOneI.repr z ∈ Metric.ball (0 : V) R := by simpa using hz
  have hpos : (A.a (Complex.orthonormalBasisOneI.repr z)).PosDef := by
    rw [hAB hzm]
    exact B.posDef (mem_univ _)
  have hnon := hu.fderiv_ne_zero_of_coordinate_boundary hR B hAB hdet hc huv hbd _ hzm
  have hdiff : DifferentiableAt ℝ v (Complex.orthonormalBasisOneI.repr z) := by
    by_contra h
    exact hnon (fderiv_zero_of_not_differentiableAt h)
  exact det_fderiv_pos_of_conductivity_stream hpos hdiff (hstream _ hzm)
    (fun hg => hnon (smoothGradField_eq_zero_iff.mp hg))

theorem IsSolution.exists_noncritical_dirichlet_stream_boundary_extension
    {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    {A : EllipticCoeff 2 (Metric.ball (0 : V) R)} {u v s : V → ℝ} (hu : IsSolution A u)
    (B : SmoothEllipticBilinearForm 2 (univ : Set V))
    (hAB : EqOn A.a B.a (Metric.ball (0 : V) R))
    (hdet : ∀ x ∈ Metric.ball (0 : V) R, (A.a x).det = 1)
    (ht : MemH01 (fun x => u x - x 0) (Metric.ball (0 : V) R))
    (hv : ContinuousOn v (Metric.ball (0 : V) r))
    (huv : u =ᵐ[volume.restrict (Metric.ball (0 : V) r)] v)
    (hs : ∀ x ∈ Metric.ball (0 : V) r,
      HasFDerivAt s (planarFluxForm (fun y => matMulE (A.a y) (smoothGradField v y)) x) x) :
    ∃ v₁ s₁ : V → ℝ, ContDiffOn ℝ ∞ v₁ (Metric.ball (0 : V) R) ∧
      ContDiffOn ℝ ∞ s₁ (Metric.ball (0 : V) R) ∧
      ContinuousOn v₁ (Metric.closedBall (0 : V) R) ∧
      u =ᵐ[volume.restrict (Metric.ball (0 : V) R)] v₁ ∧
      EqOn v₁ v (Metric.ball (0 : V) r) ∧ EqOn s₁ s (Metric.ball (0 : V) r) ∧
      (∀ x ∈ Metric.sphere (0 : V) R, v₁ x = x 0) ∧
      (∀ x ∈ Metric.ball (0 : V) R,
        HasFDerivAt s₁ (planarFluxForm (fun y => matMulE (A.a y) (smoothGradField v₁ y)) x) x) ∧
      (∀ x ∈ Metric.ball (0 : V) R, fderiv ℝ v₁ x ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R,
        0 < (fderiv ℝ (fun w => (v₁ (Complex.orthonormalBasisOneI.repr w) : ℂ) +
          (s₁ (Complex.orthonormalBasisOneI.repr w) : ℂ) * Complex.I) z).toLinearMap.det := by
  obtain ⟨v₁, s₁, hv₁, hs₁, hvc, huv₁, hveq, hseq, hbd, hds⟩ :=
    hu.exists_dirichlet_stream_boundary_extension hr hrR B hAB 0 ht hv huv hs
  have hR := hr.trans_le hrR
  exact ⟨v₁, s₁, hv₁, hs₁, hvc, huv₁, hveq, hseq, hbd, hds,
    hu.fderiv_ne_zero_of_coordinate_boundary hR B hAB hdet hvc huv₁ hbd,
    hu.det_fderiv_pos_of_coordinate_boundary_stream hR B hAB hdet hvc huv₁ hbd hds⟩


theorem IsSolution.det_fderiv_pos_of_coordinate_trace_stream
    {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    {A : EllipticCoeff 2 (Metric.ball (0 : V) R)} {u v s : V → ℝ} (hu : IsSolution A u)
    (B : SmoothEllipticBilinearForm 2 (univ : Set V))
    (hAB : EqOn A.a B.a (Metric.ball (0 : V) R))
    (hdet : ∀ x ∈ Metric.ball (0 : V) R, (A.a x).det = 1)
    (ht : MemH01 (fun x => u x - x 0) (Metric.ball (0 : V) R))
    (hv : ContinuousOn v (Metric.ball (0 : V) r))
    (huv : u =ᵐ[volume.restrict (Metric.ball (0 : V) r)] v)
    (hs : ∀ x ∈ Metric.ball (0 : V) r,
      HasFDerivAt s (planarFluxForm (fun y => matMulE (A.a y) (smoothGradField v y)) x) x) :
    ∀ z ∈ Metric.ball (0 : ℂ) r,
      0 < (fderiv ℝ (fun w => (v (Complex.orthonormalBasisOneI.repr w) : ℂ) +
        (s (Complex.orthonormalBasisOneI.repr w) : ℂ) * Complex.I) z).toLinearMap.det := by
  obtain ⟨v₁, s₁, _, _, _, _, hveq, hseq, _, _, _, hJ⟩ :=
    hu.exists_noncritical_dirichlet_stream_boundary_extension hr hrR B hAB hdet ht hv huv hs
  intro z hz
  have heq : (fun w => (v₁ (Complex.orthonormalBasisOneI.repr w) : ℂ) +
      (s₁ (Complex.orthonormalBasisOneI.repr w) : ℂ) * Complex.I) =ᶠ[𝓝 z]
      (fun w => (v (Complex.orthonormalBasisOneI.repr w) : ℂ) +
        (s (Complex.orthonormalBasisOneI.repr w) : ℂ) * Complex.I) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    have hwm : Complex.orthonormalBasisOneI.repr w ∈ Metric.ball (0 : V) r := by simpa using hw
    rw [hveq hwm, hseq hwm]
  rw [← heq.fderiv_eq]
  exact hJ z (Metric.ball_subset_ball hrR hz)

end DeGiorgi

end

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Planar/Conductivity/Noncritical.lean ======

-- ====== begin DifferentialGeometry/Topology/LocalHomeomorph/Fiber.lean ======
section


section

noncomputable section
open Set Filter Topology
open scoped Topology


theorem IsLocalHomeomorphOn.snd_fiber
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {Ω : Set X} (hΩ : IsOpen Ω) {f : X → Y} {g : X → Z}
    (h : IsLocalHomeomorphOn (fun x => (f x, g x)) Ω) (c : Y) :
    IsLocalHomeomorph (fun x : {x : X // x ∈ Ω ∧ f x = c} => g x) := by
  classical
  let L := {x : X // x ∈ Ω ∧ f x = c}
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro p
  obtain ⟨e₀, hp₀, he₀⟩ := h p.val p.property.1
  let e := e₀.restrOpen Ω hΩ
  have he (x : X) : e x = (f x, g x) := congrFun he₀.symm x
  have heΩ : e.source ⊆ Ω := fun x hx => hx.2
  have hp : p.val ∈ e.source := ⟨hp₀, p.property.1⟩
  let S : Set L := Subtype.val ⁻¹' e.source
  let T : Set Z := (fun z => (c, z)) ⁻¹' e.target
  have hS : IsOpen S := e.open_source.preimage continuous_subtype_val
  have hT : IsOpen T := e.open_target.preimage (continuous_const.prodMk continuous_id)
  have hinv (z : T) : f (e.symm (c, z.val)) = c := by
    have hh := e.right_inv z.property
    rw [he] at hh
    exact congrArg Prod.fst hh
  let H : S ≃ₜ T :=
    { toFun := fun x => ⟨g x.val.val, by
        have hh := e.map_source x.property
        rw [he, x.val.property.2] at hh
        exact hh⟩
      invFun := fun z => ⟨⟨e.symm (c, z.val), heΩ (e.map_target z.property), hinv z⟩,
        e.map_target z.property⟩
      left_inv := by
        intro x
        apply Subtype.ext
        apply Subtype.ext
        change e.symm (c, g x.val.val) = x.val.val
        have hx : (c, g x.val.val) = e x.val.val := by rw [he, x.val.property.2]
        rw [hx, e.left_inv x.property]
      right_inv := by
        intro z
        apply Subtype.ext
        change g (e.symm (c, z.val)) = z.val
        have hh := e.right_inv z.property
        rw [he] at hh
        exact congrArg Prod.snd hh
      continuous_toFun := by
        apply Continuous.subtype_mk
        have hco : Continuous (fun x : S => e x.val.val) :=
          e.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
            (fun x => x.property)
        have hg : (fun x : S => (e x.val.val).2) = fun x => g x.val.val := by
          funext x
          rw [he]
        exact hg ▸ hco.snd
      continuous_invFun := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        exact e.symm.continuousOn.comp_continuous
          (continuous_const.prodMk continuous_subtype_val) (fun z => z.property) }
  have hEmbedding : IsOpenEmbedding (fun x : S => g x.val.val) :=
    hT.isOpenEmbedding_subtypeVal.comp H.isOpenEmbedding
  exact ⟨S, hS.mem_nhds hp, hEmbedding⟩

end

end
end
-- ====== end DifferentialGeometry/Topology/LocalHomeomorph/Fiber.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Planar/Conductivity/LevelSet.lean ======
section


section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace DifferentialGeometry.Analysis

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem isLocalHomeomorphOn_pair_of_conductivity_stream
    {Ω : Set V} (hΩ : IsOpen Ω) {A : V → Matrix (Fin 2) (Fin 2) ℝ} {v s : V → ℝ}
    (hv : ContDiffOn ℝ 1 v Ω) (hs : ContDiffOn ℝ 1 s Ω)
    (hpos : ∀ x ∈ Ω, (A x).PosDef)
    (hstream : ∀ x ∈ Ω, HasFDerivAt s
      (planarFluxForm (fun y => DeGiorgi.matMulE (A y) (DeGiorgi.smoothGradField v y)) x) x)
    (hn : ∀ x ∈ Ω, fderiv ℝ v x ≠ 0) :
    IsLocalHomeomorphOn (fun x => (v x, s x)) Ω := by
  intro x hx
  let L := Complex.orthonormalBasisOneI.repr
  let z := L.symm x
  have hLz : L z = x := L.apply_symm_apply x
  have hzx : Complex.orthonormalBasisOneI.repr z ∈ Ω := by change L z ∈ Ω; rwa [hLz]
  obtain ⟨e, hez, _, _, _, heq⟩ := exists_localInverse_of_conductivity_stream one_ne_zero hΩ
    hv hs hzx (hpos _ hzx) (hstream _ hzx)
    (fun hg => hn _ hzx (DeGiorgi.smoothGradField_eq_zero_iff.mp hg))
  let F := L.symm.toHomeomorph.toOpenPartialHomeomorph.trans
    (e.trans Complex.equivRealProdCLM.toHomeomorph.toOpenPartialHomeomorph)
  have hxF : x ∈ F.source := ⟨mem_univ _, hez, mem_univ _⟩
  refine ⟨F, hxF, ?_⟩
  funext y
  change (v y, s y) = Complex.equivRealProdCLM (e (L.symm y))
  rw [heq]
  change (v y, s y) = Complex.equivRealProdCLM
    ((v (L (L.symm y)) : ℂ) + (s (L (L.symm y)) : ℂ) * Complex.I)
  rw [L.apply_symm_apply]
  apply Prod.ext <;> simp

end DifferentialGeometry.Analysis

namespace DeGiorgi
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean

local notation "V" => EuclideanSpace ℝ (Fin 2)


section General

variable {d : ℕ} [NeZero d]
local notation "Vd" => EuclideanSpace ℝ (Fin d)

theorem IsSolution.contDiffOn_of_continuousOn_ae_eq
    {Ω : Set Vd} (hΩ : IsOpen Ω) {A : EllipticCoeff d Ω} {u v : Vd → ℝ}
    (hu : IsSolution A u) (B : SmoothEllipticBilinearForm d (univ : Set Vd))
    (hAB : EqOn A.a B.a Ω) (hv : ContinuousOn v Ω) (huv : u =ᵐ[volume.restrict Ω] v) :
    ContDiffOn ℝ ∞ v Ω := by
  obtain ⟨w, hw, huw⟩ := hu.exists_contDiffOn_ae_eq hΩ B hAB
  exact hw.congr (Measure.eqOn_open_of_ae_eq (huv.symm.trans huw) hΩ hv hw.continuousOn)

end General

private theorem smooth_stream_of_continuous_representative
    {Ω : Set V} (hΩ : IsOpen Ω) {A : EllipticCoeff 2 Ω} {u v s : V → ℝ}
    (hu : IsSolution A u) (B : SmoothEllipticBilinearForm 2 (univ : Set V))
    (hAB : EqOn A.a B.a Ω) (hv : ContinuousOn v Ω) (huv : u =ᵐ[volume.restrict Ω] v)
    (hstream : ∀ x ∈ Ω, HasFDerivAt s (planarFluxForm
      (fun y => matMulE (A.a y) (smoothGradField v y)) x) x) : ContDiffOn ℝ ∞ s Ω := by
  have hvs := hu.contDiffOn_of_continuousOn_ae_eq hΩ B hAB hv huv
  have hflux := contDiffOn_matMulE_smoothGradField (n := ∞) hΩ
    (fun i j => (B.smooth_a i j).contDiffOn.congr
      (fun x hx => congrFun (congrFun (hAB hx) i) j))
    (by simpa only [ENat.coe_top_add_one] using hvs)
  have hω : ContDiffOn ℝ ∞ (planarFluxForm
      (fun y => matMulE (A.a y) (smoothGradField v y))) Ω :=
    (((contDiff_piLp_apply (p := 2) (i := (1 : Fin 2))).comp_contDiffOn hflux).neg.smul_const
      (EuclideanSpace.proj 0 : V →L[ℝ] ℝ)).add
      (((contDiff_piLp_apply (p := 2) (i := (0 : Fin 2))).comp_contDiffOn hflux).smul_const
        (EuclideanSpace.proj 1 : V →L[ℝ] ℝ))
  apply (contDiffOn_infty_iff_fderiv_of_isOpen hΩ).mpr
  exact ⟨fun x hx => (hstream x hx).differentiableAt.differentiableWithinAt,
    hω.congr (fun x hx => (hstream x hx).fderiv)⟩

theorem IsSolution.isLocalHomeomorph_stream_on_level
    {R : ℝ} (hR : 0 < R) {A : EllipticCoeff 2 (Metric.ball (0 : V) R)} {u v s : V → ℝ}
    (hu : IsSolution A u) (B : SmoothEllipticBilinearForm 2 (univ : Set V))
    (hAB : EqOn A.a B.a (Metric.ball (0 : V) R))
    (hdet : ∀ x ∈ Metric.ball (0 : V) R, (A.a x).det = 1)
    (hc : ContinuousOn v (Metric.closedBall (0 : V) R))
    (huv : u =ᵐ[volume.restrict (Metric.ball (0 : V) R)] v)
    (hbd : ∀ x ∈ Metric.sphere (0 : V) R, v x = x 0)
    (hstream : ∀ x ∈ Metric.ball (0 : V) R,
      HasFDerivAt s (planarFluxForm (fun y => matMulE (A.a y) (smoothGradField v y)) x) x)
    (c : ℝ) :
    IsLocalHomeomorph (fun x : {x : V // x ∈ Metric.ball (0 : V) R ∧ v x = c} => s x) := by
  have hv := hu.contDiffOn_of_continuousOn_ae_eq Metric.isOpen_ball B hAB
    (hc.mono Metric.ball_subset_closedBall) huv
  have hs := smooth_stream_of_continuous_representative Metric.isOpen_ball hu B hAB
    (hc.mono Metric.ball_subset_closedBall) huv hstream
  apply IsLocalHomeomorphOn.snd_fiber Metric.isOpen_ball
    (isLocalHomeomorphOn_pair_of_conductivity_stream Metric.isOpen_ball
      (hv.of_le (by norm_cast)) (hs.of_le (by norm_cast)) ?_ hstream
      (hu.fderiv_ne_zero_of_coordinate_boundary hR B hAB hdet hc huv hbd)) c
  intro x hx
  rw [hAB hx]
  exact B.posDef (mem_univ x)

end DeGiorgi

end

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Planar/Conductivity/LevelSet.lean ======

-- ====== begin DifferentialGeometry/Topology/LocalHomeomorph/Real.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Topology

namespace IsLocalHomeomorph

variable {X : Type*} [TopologicalSpace X] {f : X → ℝ}

private theorem isOpen_image_of_continuousOn_section
    (hf : IsLocalHomeomorph f) {I : Set ℝ} (hI : IsOpen I) {g : ℝ → X}
    (hg : ContinuousOn g I) (hfg : ∀ t ∈ I, f (g t) = t) : IsOpen (g '' I) := by
  let G : I → X := fun t => g t
  have hG : Continuous G := hg.domRestrict
  have hcomp : f ∘ G = (Subtype.val : I → ℝ) := funext fun t => hfg t t.property
  have hemb : IsOpenEmbedding (f ∘ G) := by
    rw [hcomp]
    exact hI.isOpenEmbedding_subtypeVal
  have hopen := (hf.isOpenEmbedding_of_comp hemb hG).isOpen_range
  have heq : range G = g '' I := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.property, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
  rwa [heq] at hopen

private theorem eqOn_interval_sections [T2Space X]
    (hf : IsLocalHomeomorph f) {I J : Set ℝ}
    (hI : IsPreconnected I) (hJ : IsPreconnected J) {g h : ℝ → X}
    (hg : ContinuousOn g I) (hh : ContinuousOn h J)
    (hfg : ∀ t ∈ I, f (g t) = t) (hfh : ∀ t ∈ J, f (h t) = t)
    {a : ℝ} (haI : a ∈ I) (haJ : a ∈ J) (ha : g a = h a) : EqOn g h (I ∩ J) := by
  have hc : IsPreconnected (I ∩ J) := (hI.ordConnected.inter hJ.ordConnected).isPreconnected
  exact (T2Space.isSeparatedMap f).eqOn_of_comp_eqOn hf.isLocallyInjective hc
    (hg.mono inter_subset_left) (hh.mono inter_subset_right)
    (fun t ht => (hfg t ht.1).trans (hfh t ht.2).symm) ⟨haI, haJ⟩ ha

private theorem exists_section_union [T2Space X]
    (hf : IsLocalHomeomorph f) {I J : Set ℝ} (hIo : IsOpen I) (hJo : IsOpen J)
    (hIc : IsPreconnected I) (hJc : IsPreconnected J) {g h : ℝ → X}
    (hg : ContinuousOn g I) (hh : ContinuousOn h J)
    (hfg : ∀ t ∈ I, f (g t) = t) (hfh : ∀ t ∈ J, f (h t) = t)
    {a : ℝ} (haI : a ∈ I) (haJ : a ∈ J) (ha : g a = h a) :
    ∃ k : ℝ → X, ContinuousOn k (I ∪ J) ∧
      (∀ t ∈ I ∪ J, f (k t) = t) ∧ EqOn k g I ∧ EqOn k h J := by
  classical
  have heq := hf.eqOn_interval_sections hIc hJc hg hh hfg hfh haI haJ ha
  let k := I.piecewise g h
  have hkI : EqOn k g I := fun t ht => piecewise_eq_of_mem I g h ht
  have hkJ : EqOn k h J := by
    intro t ht
    by_cases htI : t ∈ I
    · exact (hkI htI).trans (heq ⟨htI, ht⟩)
    · exact piecewise_eq_of_notMem I g h htI
  have hkc : ContinuousOn k (I ∪ J) := by
    apply (continuousOn_union_iff_of_isOpen hIo hJo).mpr
    exact ⟨hg.congr hkI, hh.congr hkJ⟩
  refine ⟨k, hkc, ?_, hkI, hkJ⟩
  intro t ht
  rcases ht with ht | ht
  · rw [hkI ht]
    exact hfg t ht
  · rw [hkJ ht]
    exact hfh t ht

private theorem exists_open_interval_section (hf : IsLocalHomeomorph f) (x : X) :
    ∃ (I : Set ℝ) (g : ℝ → X), IsOpen I ∧ IsPreconnected I ∧ f x ∈ I ∧
      ContinuousOn g I ∧ (∀ t ∈ I, f (g t) = t) ∧ g (f x) = x := by
  let e := hf.localInverseAt x
  have hfx : f x ∈ e.source := hf.apply_self_mem_localInverseAt_source
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds hfx)
  refine ⟨ball (f x) r, e, isOpen_ball,
    (by rw [Real.ball_eq_Ioo]; exact isPreconnected_Ioo), mem_ball_self hr,
    e.continuousOn.mono hsub, ?_, hf.localInverseAt_apply_self⟩
  exact fun t ht => hf.apply_localInverseAt_of_mem (hsub ht)

private def sectionReachable (f : X → ℝ) (x y : X) : Prop :=
  ∃ (I : Set ℝ) (g : ℝ → X), IsOpen I ∧ IsPreconnected I ∧ f x ∈ I ∧ f y ∈ I ∧
    ContinuousOn g I ∧ (∀ t ∈ I, f (g t) = t) ∧ g (f x) = x ∧ g (f y) = y

private theorem sectionReachable_self (hf : IsLocalHomeomorph f) (x : X) :
    sectionReachable f x x := by
  obtain ⟨I, g, hIo, hIc, hxI, hg, hfg, hgx⟩ := hf.exists_open_interval_section x
  exact ⟨I, g, hIo, hIc, hxI, hxI, hg, hfg, hgx, hgx⟩

private theorem isOpen_sectionReachable (hf : IsLocalHomeomorph f) (x : X) :
    IsOpen {y | sectionReachable f x y} := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨I, g, hIo, hIc, hxI, hyI, hg, hfg, hgx, hgy⟩ := hy
  have hopen := hf.isOpen_image_of_continuousOn_section hIo hg hfg
  have hyim : y ∈ g '' I := ⟨f y, hyI, hgy⟩
  apply mem_of_superset (hopen.mem_nhds hyim)
  rintro z ⟨t, ht, rfl⟩
  have hft := hfg t ht
  exact ⟨I, g, hIo, hIc, hxI, hft.symm ▸ ht, hg, hfg, hgx, congrArg g hft⟩

variable [T2Space X]

private theorem isClosed_sectionReachable (hf : IsLocalHomeomorph f) (x : X) :
    IsClosed {y | sectionReachable f x y} := by
  apply isClosed_of_closure_subset
  intro z hz
  obtain ⟨J, h, hJo, hJc, hzJ, hh, hfh, hhz⟩ := hf.exists_open_interval_section z
  have hW : IsOpen (h '' J) := hf.isOpen_image_of_continuousOn_section hJo hh hfh
  have hzW : z ∈ h '' J := ⟨f z, hzJ, hhz⟩
  obtain ⟨y, hyW, hyR⟩ := mem_closure_iff.mp hz (h '' J) hW hzW
  obtain ⟨I, g, hIo, hIc, hxI, hyI, hg, hfg, hgx, hgy⟩ := hyR
  obtain ⟨t, htJ, hty⟩ := hyW
  have hfy : f y = t := hty ▸ hfh t htJ
  have hyJ : f y ∈ J := hfy.symm ▸ htJ
  have hhy : h (f y) = y := (congrArg h hfy).trans hty
  obtain ⟨k, hkc, hfk, hkI, hkJ⟩ := hf.exists_section_union hIo hJo hIc hJc hg hh hfg hfh
    hyI hyJ (hgy.trans hhy.symm)
  refine ⟨I ∪ J, k, hIo.union hJo, hIc.union (f y) hyI hyJ hJc,
    Or.inl hxI, Or.inr hzJ, hkc, hfk, ?_, ?_⟩
  · exact (hkI hxI).trans hgx
  · exact (hkJ hzJ).trans hhz

private theorem sectionReachable_of_preconnected [PreconnectedSpace X]
    (hf : IsLocalHomeomorph f) (x y : X) : sectionReachable f x y := by
  have hclopen : IsClopen {y | sectionReachable f x y} :=
    ⟨isClosed_sectionReachable hf x, isOpen_sectionReachable hf x⟩
  have heq := hclopen.eq_univ ⟨x, sectionReachable_self hf x⟩
  change y ∈ {y | sectionReachable f x y}
  rw [heq]
  exact mem_univ y

theorem injective_of_preconnected_real [PreconnectedSpace X]
    (hf : IsLocalHomeomorph f) : Function.Injective f := by
  intro x y hxy
  obtain ⟨_, g, _, _, _, _, _, _, hgx, hgy⟩ := sectionReachable_of_preconnected hf x y
  exact hgx.symm.trans ((congrArg g hxy).trans hgy)

theorem isOpenEmbedding_of_preconnected_real [PreconnectedSpace X]
    (hf : IsLocalHomeomorph f) : IsOpenEmbedding f :=
  hf.isOpenEmbedding_of_injective hf.injective_of_preconnected_real

end IsLocalHomeomorph

end

end
end
-- ====== end DifferentialGeometry/Topology/LocalHomeomorph/Real.lean ======

-- ====== begin DifferentialGeometry/Topology/LevelSet/Regular.lean ======
section


section

noncomputable section

open Set
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_local_coordinates_of_fderiv_ne_zero
    (hdim : Module.finrank ℝ E = 2) {f : E → ℝ} {p : E}
    (hf : ContDiffAt ℝ 1 f p) (hdf : fderiv ℝ f p ≠ 0)
    {D : Set E} (hD : IsOpen D) (hp : p ∈ D) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) E,
      (0 : ℝ × ℝ) ∈ e.source ∧ e 0 = p ∧ e.target ⊆ D ∧
      ∀ z ∈ e.source, f (e z) = f p + z.2 := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let L := fderiv ℝ f p
  have hLn : L.toLinearMap ≠ 0 := by
    intro h
    apply hdf
    exact ContinuousLinearMap.coe_injective h
  have hLr : L.range = ⊤ := Module.Dual.range_eq_top_of_ne_zero hLn
  have hLk : L.ker.ClosedComplemented := L.ker_closedComplemented_of_finiteDimensional_range
  have hkdim : Module.finrank ℝ L.ker = Module.finrank ℝ ℝ := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hLn
    rw [hdim] at h
    rw [Module.finrank_self]
    omega
  let k : L.ker ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq hkdim
  have hstrict : HasStrictFDerivAt f L p := hf.hasStrictFDerivAt_fderiv (by norm_num)
  let φ₀ := hstrict.implicitToOpenPartialHomeomorphOfComplemented f L hLr hLk
  let φ := φ₀.restrOpen D hD
  have hpφ : p ∈ φ.source :=
    ⟨hstrict.mem_implicitToOpenPartialHomeomorphOfComplemented_source hLr hLk, hp⟩
  have hφp : φ p = (f p, 0) :=
    hstrict.implicitToOpenPartialHomeomorphOfComplemented_self hLr hLk
  let ψ : (ℝ × ℝ) ≃ₜ (ℝ × L.ker) := {
    toFun := fun z => (f p + z.2, k.symm z.1)
    invFun := fun z => (k z.2, z.1 - f p)
    left_inv := by intro z; simp
    right_inv := by intro z; simp
    continuous_toFun :=
      (continuous_const.add continuous_snd).prodMk (k.symm.continuous.comp continuous_fst)
    continuous_invFun :=
      (k.continuous.comp continuous_snd).prodMk (continuous_fst.sub continuous_const) }
  let e := ψ.toOpenPartialHomeomorph.trans φ.symm
  have hψ0 : ψ 0 = φ p := by rw [hφp]; simp [ψ]
  have hsource : (0 : ℝ × ℝ) ∈ e.source := by
    refine ⟨mem_univ _, ?_⟩
    change ψ 0 ∈ φ.target
    rw [hψ0]
    exact φ.map_source hpφ
  refine ⟨e, hsource, ?_, ?_, ?_⟩
  · change φ.symm (ψ 0) = p
    rw [hψ0]
    exact φ.left_inv hpφ
  · intro x hx
    exact hx.1.2
  · intro z hz
    have hzt : ψ z ∈ φ.target := hz.2
    have hval := congrArg Prod.fst (φ.right_inv hzt)
    change f (φ.symm (ψ z)) = f p + z.2 at hval
    exact hval

end DifferentialGeometry.Analysis

end

end

section

noncomputable section

open Set Metric Filter
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem mem_closure_strict_levels_of_fderiv_ne_zero
    (hdim : Module.finrank ℝ E = 2) {f : E → ℝ} {p : E}
    (hf : ContDiffAt ℝ 1 f p) (hdf : fderiv ℝ f p ≠ 0)
    {D : Set E} (hD : IsOpen D) (hp : p ∈ D) :
    p ∈ closure {x | x ∈ D ∧ f p < f x} ∧
      p ∈ closure {x | x ∈ D ∧ f x < f p} := by
  obtain ⟨e, he0, hep, heD, heval⟩ := exists_local_coordinates_of_fderiv_ne_zero hdim hf hdf hD hp
  change e (0, 0) = p at hep
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds he0)
  have hsource (t : ℝ) (ht : |t| < r) : ((0 : ℝ), t) ∈ e.source := by
    apply hrsub
    rw [mem_ball, Prod.dist_eq]
    change max (dist (0 : ℝ) 0) (dist t 0) < r
    simpa only [dist_self, dist_zero_right, Real.norm_eq_abs, max_lt_iff] using And.intro hr ht
  have hcont : ContinuousAt (fun t : ℝ => e (0, t)) 0 :=
    (e.continuousOn.continuousAt (e.open_source.mem_nhds he0)).comp_of_eq
      (show ContinuousAt (fun t : ℝ => ((0 : ℝ), t)) 0 from
        (continuous_const.prodMk continuous_id).continuousAt) rfl
  have hpos : e (0, 0) ∈ closure {x | x ∈ D ∧ f p < f x} := by
    apply hcont.continuousWithinAt.mem_closure
      (show (0 : ℝ) ∈ closure (Ioo 0 r) by
        rw [closure_Ioo (by linarith : (0 : ℝ) ≠ r)]
        exact ⟨le_rfl, hr.le⟩)
    intro t ht
    have htS := hsource t (by rw [abs_of_pos ht.1]; exact ht.2)
    refine ⟨heD (e.map_source htS), ?_⟩
    rw [heval _ htS]
    exact lt_add_of_pos_right _ ht.1
  have hneg : e (0, 0) ∈ closure {x | x ∈ D ∧ f x < f p} := by
    apply hcont.continuousWithinAt.mem_closure
      (show (0 : ℝ) ∈ closure (Ioo (-r) 0) by
        rw [closure_Ioo (neg_lt_zero.mpr hr).ne]; exact ⟨by linarith, le_rfl⟩)
    intro t ht
    have htS := hsource t (by rw [abs_of_neg ht.2]; linarith [ht.1])
    refine ⟨heD (e.map_source htS), ?_⟩
    rw [heval _ htS]
    exact add_lt_of_neg_right _ ht.2
  simpa only [hep] using And.intro hpos hneg

end DifferentialGeometry.Analysis

end

end

section

noncomputable section

open Set Metric Filter
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_open_isPathConnected_level_inter
    (hdim : Module.finrank ℝ E = 2) {f : E → ℝ} {p : E}
    (hf : ContDiffAt ℝ 1 f p) (hdf : fderiv ℝ f p ≠ 0)
    {D : Set E} (hD : IsOpen D) (hp : p ∈ D) :
    ∃ W : Set E, IsOpen W ∧ p ∈ W ∧ W ⊆ D ∧
      IsPathConnected (W ∩ {x | f x = f p}) := by
  obtain ⟨e, he0, hep, heD, heval⟩ := exists_local_coordinates_of_fderiv_ne_zero hdim hf hdf hD hp
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds he0)
  let W := e '' ball (0 : ℝ × ℝ) r
  have hline (t : ℝ) (ht : t ∈ Ioo (-r) r) : (t, (0 : ℝ)) ∈ ball (0 : ℝ × ℝ) r := by
    rw [mem_ball, Prod.dist_eq]
    change max (dist t 0) (dist (0 : ℝ) 0) < r
    simpa only [dist_self, dist_zero_right, Real.norm_eq_abs, max_lt_iff] using
      And.intro (abs_lt.mpr ht) hr
  have heq : W ∩ {x | f x = f p} = (fun t : ℝ => e (t, 0)) '' Ioo (-r) r := by
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hzlevel⟩
      have hz0 : z.2 = 0 := by
        have h := heval z (hrsub hz)
        change f (e z) = f p at hzlevel
        linarith
      have hz1 : z.1 ∈ Ioo (-r) r := by
        rw [mem_ball, Prod.dist_eq] at hz
        have h := (max_lt_iff.mp hz).1
        change dist z.1 0 < r at h
        simpa only [dist_zero_right, Real.norm_eq_abs, abs_lt, mem_Ioo] using h
      exact ⟨z.1, hz1, congrArg e (Prod.ext rfl hz0.symm)⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨(t, 0), hline t ht, rfl⟩, by simpa using heval (t, 0) (hrsub (hline t ht))⟩
  refine ⟨W, e.isOpen_image_of_subset_source isOpen_ball hrsub,
    hep ▸ mem_image_of_mem e (mem_ball_self hr), ?_, ?_⟩
  · rintro x ⟨z, hz, rfl⟩
    exact heD (e.map_source (hrsub hz))
  · rw [heq]
    apply ((convex_Ioo (-r) r).isPathConnected ⟨0, by constructor <;> linarith⟩).image'
    exact e.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => hrsub (hline t ht))

theorem locallyPathConnectedSpace_level_of_fderiv_ne_zero
    (hdim : Module.finrank ℝ E = 2) {f : E → ℝ} {D : Set E} (hD : IsOpen D) (a : ℝ)
    (hf : ∀ p ∈ D, f p = a → ContDiffAt ℝ 1 f p)
    (hdf : ∀ p ∈ D, f p = a → fderiv ℝ f p ≠ 0) :
    LocallyPathConnectedSpace {x : E // x ∈ D ∧ f x = a} := by
  let L := {x : E | x ∈ D ∧ f x = a}
  refine ⟨fun p => ?_⟩
  rw [Filter.hasBasis_self]
  intro s hs
  obtain ⟨T, hTs, hT, hpT⟩ := _root_.mem_nhds_iff.mp hs
  obtain ⟨U, hU, hUT⟩ := _root_.Topology.IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp hT
  have hpU : (p : E) ∈ U := by
    have h := Set.ext_iff.mp hUT p
    exact h.mpr hpT
  obtain ⟨W, hW, hpW, hWD, hc⟩ := exists_open_isPathConnected_level_inter hdim
    (hf p p.property.1 p.property.2) (hdf p p.property.1 p.property.2)
    (hD.inter hU) ⟨p.property.1, hpU⟩
  let A := W ∩ {x : E | f x = a}
  have hAc : IsPathConnected A := by simpa only [p.property.2] using hc
  have hAL : A ⊆ L := fun x hx => ⟨(hWD hx.1).1, hx.2⟩
  have hpre : ((↑) : L → E) ⁻¹' A = ((↑) : L → E) ⁻¹' W := by
    ext x
    exact and_iff_left x.property.2
  refine ⟨((↑) : L → E) ⁻¹' A, ?_, hAc.preimage_coe hAL, ?_⟩
  · rw [hpre]
    exact (hW.preimage continuous_subtype_val).mem_nhds hpW
  · intro x hx
    apply hTs
    exact (Set.ext_iff.mp hUT x).mp (hWD hx.1).2

end DifferentialGeometry.Analysis

end

end
end
-- ====== end DifferentialGeometry/Topology/LevelSet/Regular.lean ======

-- ====== begin DifferentialGeometry/Topology/LevelSet/Connected.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Topology

namespace DifferentialGeometry.Topology

private theorem eq_const_of_continuousAt_of_mem_closure
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} {S : Set X} {x : X} {c : Y} (hf : ContinuousAt f x)
    (hx : x ∈ closure S) (hconst : ∀ y ∈ S, f y = c) : f x = c := by
  have hmem : f x ∈ closure (f '' S) := hf.continuousWithinAt.mem_closure_image hx
  have hsub : f '' S ⊆ {c} := by rintro _ ⟨y, hy, rfl⟩; exact hconst y hy
  have h := closure_mono hsub hmem
  simpa only [closure_singleton, mem_singleton_iff] using h

theorem not_disconnected_zero_level_of_continuous_logarithms
    {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hp : IsPreconnected {x | 0 < f x}) (hn : IsPreconnected {x | f x < 0})
    {a b : X} (hfa : f a = 0) (hfb : f b = 0) (hga : g a = 0) (hgb : g b = 1)
    (haP : a ∈ closure {x | 0 < f x}) (hbP : b ∈ closure {x | 0 < f x})
    (haN : a ∈ closure {x | f x < 0}) (hbN : b ∈ closure {x | f x < 0})
    (hlog : ∃ L : C(X, ℂ), ∀ x, Complex.exp (L x) =
      (⟨f x, 2 * g x - 1⟩ : ℂ)) : False := by
  obtain ⟨L, hL⟩ := hlog
  let h : X → ℂ := fun x => ⟨f x, 2 * g x - 1⟩
  have hc : Continuous h := by
    have h' : Continuous (fun x => (f x : ℂ) + ((2 * g x - 1 : ℝ) : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp hf).add
        ((Complex.continuous_ofReal.comp ((continuous_const.mul hg).sub continuous_const)).mul
          continuous_const)
    convert h' using 1
    funext x
    exact (Complex.re_add_im (h x)).symm
  have ha : h a = -Complex.I := by apply Complex.ext <;> simp [h, hfa, hga]
  have hb : h b = Complex.I := by apply Complex.ext <;> norm_num [h, hfb, hgb]
  let dp : X → ℂ := fun x => L x - Complex.log (h x)
  let dn : X → ℂ := fun x => L x - (Complex.log (-h x) + (Real.pi : ℂ) * Complex.I)
  have hpslit (x) (hx : 0 < f x) : h x ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hx)
  have hnslit (x) (hx : f x < 0) : -h x ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by change 0 < -(f x); linarith))
  have hdp : ContinuousOn dp {x | 0 < f x} :=
    L.continuous.continuousOn.sub (hc.continuousOn.clog hpslit)
  have hdn : ContinuousOn dn {x | f x < 0} :=
    L.continuous.continuousOn.sub ((hc.neg.continuousOn.clog hnslit).add continuousOn_const)
  have hexpP (x) (hx : 0 < f x) : Complex.exp (dp x) = 1 := by
    change Complex.exp (L x - Complex.log (h x)) = 1
    rw [Complex.exp_sub, hL, Complex.exp_log (Complex.slitPlane_ne_zero (hpslit x hx))]
    exact div_self (Complex.slitPlane_ne_zero (hpslit x hx))
  have hexpN (x) (hx : f x < 0) : Complex.exp (dn x) = 1 := by
    have hh : Complex.exp (Complex.log (-h x) + (Real.pi : ℂ) * Complex.I) = h x := by
      rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hnslit x hx)),
        Complex.exp_pi_mul_I, neg_mul_neg, mul_one]
    change Complex.exp (L x - (Complex.log (-h x) + (Real.pi : ℂ) * Complex.I)) = 1
    rw [Complex.exp_sub, hh, hL]
    have hn0 : h x ≠ 0 := fun hz => Complex.slitPlane_ne_zero (hnslit x hx) (by rw [hz, neg_zero])
    exact div_self hn0
  obtain ⟨xP, hxP⟩ : ({x | 0 < f x} : Set X).Nonempty := by
    by_contra hnone
    rw [not_nonempty_iff_eq_empty.mp hnone, closure_empty] at haP
    exact haP
  obtain ⟨xN, hxN⟩ : ({x | f x < 0} : Set X).Nonempty := by
    by_contra hnone
    rw [not_nonempty_iff_eq_empty.mp hnone, closure_empty] at haN
    exact haN
  have hdpconst : ∀ x ∈ {x | 0 < f x}, dp x = dp xP := by
    intro x hx
    exact Complex.isCoveringMap_exp.constOn_of_comp hp hdp
      (fun y hy z hz => Subtype.ext ((hexpP y hy).trans (hexpP z hz).symm)) hx hxP
  have hdnconst : ∀ x ∈ {x | f x < 0}, dn x = dn xN := by
    intro x hx
    exact Complex.isCoveringMap_exp.constOn_of_comp hn hdn
      (fun y hy z hz => Subtype.ext ((hexpN y hy).trans (hexpN z hz).symm)) hx hxN
  have hIa : h a ∈ Complex.slitPlane := by rw [ha]; simp [Complex.mem_slitPlane_iff]
  have hIb : h b ∈ Complex.slitPlane := by rw [hb]; simp [Complex.mem_slitPlane_iff]
  have hnIa : -h a ∈ Complex.slitPlane := by rw [ha, neg_neg]; simp [Complex.mem_slitPlane_iff]
  have hnIb : -h b ∈ Complex.slitPlane := by rw [hb]; simp [Complex.mem_slitPlane_iff]
  have hpa : dp a = dp xP := eq_const_of_continuousAt_of_mem_closure
    (L.continuous.continuousAt.sub (hc.continuousAt.clog hIa)) haP hdpconst
  have hpb : dp b = dp xP := eq_const_of_continuousAt_of_mem_closure
    (L.continuous.continuousAt.sub (hc.continuousAt.clog hIb)) hbP hdpconst
  have hna : dn a = dn xN := eq_const_of_continuousAt_of_mem_closure
    (L.continuous.continuousAt.sub ((hc.neg.continuousAt.clog hnIa).add continuousAt_const))
    haN hdnconst
  have hnb : dn b = dn xN := eq_const_of_continuousAt_of_mem_closure
    (L.continuous.continuousAt.sub ((hc.neg.continuousAt.clog hnIb).add continuousAt_const))
    hbN hdnconst
  have hpab := hpa.trans hpb.symm
  have hnab := hna.trans hnb.symm
  have heq : Complex.log (h a) - (Complex.log (-h a) + (Real.pi : ℂ) * Complex.I) =
      Complex.log (h b) - (Complex.log (-h b) + (Real.pi : ℂ) * Complex.I) := by
    dsimp only [dp, dn] at hpab hnab
    linear_combination hnab - hpab
  rw [ha, hb, neg_neg, Complex.log_neg_I, Complex.log_I] at heq
  have him := congrArg Complex.im heq
  simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero,
    Complex.neg_im, Complex.div_im, Complex.div_re] at him
  norm_num at him
  linarith [Real.pi_pos]

end DifferentialGeometry.Topology

end

end

section

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Topology

namespace DifferentialGeometry.Topology

theorem Continuous.isPreconnected_zero_level_of_sign_connectedness
    {X : Type*} [TopologicalSpace X] [NormalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {f : X → ℝ} (hf : Continuous f)
    (hp : IsPreconnected {x | 0 < f x}) (hn : IsPreconnected {x | f x < 0})
    (hclosure : {x | f x = 0} ⊆ closure {x | 0 < f x} ∩ closure {x | f x < 0}) :
    IsPreconnected {x | f x = 0} := by
  have hZ : IsClosed {x | f x = 0} := isClosed_eq hf continuous_const
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed hZ).mpr
  intro A B hA hB hcover hdisj
  by_contra hnot
  have hnot' := not_or.mp hnot
  obtain ⟨a, hfa, haA⟩ := Set.not_subset.mp hnot'.1
  obtain ⟨b, hfb, hbB⟩ := Set.not_subset.mp hnot'.2
  have haB : a ∈ B := (hcover hfa).resolve_left haA
  have hbA : b ∈ A := (hcover hfb).resolve_right hbB
  obtain ⟨g, hgA, hgB, _⟩ := exists_continuous_zero_one_of_isClosed hA hB hdisj
  let h : X → ℂ := fun x => ⟨f x, 2 * g x - 1⟩
  have hh : Continuous h := by
    have h' : Continuous
        (fun x => (f x : ℂ) + ((2 * g x - 1 : ℝ) : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp hf).add
        ((Complex.continuous_ofReal.comp
          ((continuous_const.mul g.continuous).sub continuous_const)).mul
          continuous_const)
    convert h' using 1
    funext x
    exact (Complex.re_add_im (h x)).symm
  have hne (x : X) : h x ≠ 0 := by
    intro hx
    have hfx : f x = 0 := congrArg Complex.re hx
    have hgx : 2 * g x - 1 = 0 := congrArg Complex.im hx
    rcases hcover hfx with hxA | hxB
    · have hg0 : g x = 0 := hgA hxA
      rw [hg0] at hgx
      norm_num at hgx
    · have hg1 : g x = 1 := hgB hxB
      rw [hg1] at hgx
      norm_num at hgx
  let H : C(X, {z : ℂ // z ≠ 0}) := ⟨fun x => ⟨h x, hne x⟩, hh.subtype_mk _⟩
  obtain ⟨L, ⟨_, hL⟩, _⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    H a (Complex.log (h a)) (Subtype.ext (Complex.exp_log (hne a)))
  have hlog : ∃ L : C(X, ℂ), ∀ x, Complex.exp (L x) = (⟨f x, 2 * g x - 1⟩ : ℂ) := by
    refine ⟨L, ?_⟩
    intro x
    exact congrArg Subtype.val (congrFun hL x)
  have hcA := hclosure hfb
  have hcB := hclosure hfa
  exact not_disconnected_zero_level_of_continuous_logarithms hf g.continuous hp hn hfb hfa
    (hgA hbA) (hgB haB) hcA.1 hcB.1 hcA.2 hcB.2 hlog

theorem Continuous.isPreconnected_level_of_sign_connectedness
    {X : Type*} [TopologicalSpace X] [NormalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {f : X → ℝ} (hf : Continuous f) (c : ℝ)
    (hp : IsPreconnected {x | c < f x}) (hn : IsPreconnected {x | f x < c})
    (hclosure : {x | f x = c} ⊆ closure {x | c < f x} ∩ closure {x | f x < c}) :
    IsPreconnected {x | f x = c} := by
  have h := Continuous.isPreconnected_zero_level_of_sign_connectedness
    (hf.sub (continuous_const (y := c)))
    (by simpa only [Pi.sub_apply, sub_pos] using hp)
    (by simpa only [Pi.sub_apply, sub_neg] using hn)
    (by simpa only [Pi.sub_apply, sub_eq_zero, sub_pos, sub_neg] using hclosure)
  simpa only [Pi.sub_apply, sub_eq_zero] using h

end DifferentialGeometry.Topology

end

end
end
-- ====== end DifferentialGeometry/Topology/LevelSet/Connected.lean ======

-- ====== begin DifferentialGeometry/Topology/LevelSet/Disk/Regular.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology
open scoped Topology ContDiff

namespace DifferentialGeometry.Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem isPreconnected_regular_level_on_ball_of_strict_levels
    {R : ℝ} (hR : 0 < R) {f : Plane → ℝ} (c : ℝ)
    (hf : ContinuousOn f (ball (0 : Plane) R))
    (hreg : ∀ p ∈ ball (0 : Plane) R, f p = c → ContDiffAt ℝ 1 f p)
    (hdf : ∀ p ∈ ball (0 : Plane) R, f p = c → fderiv ℝ f p ≠ 0)
    (hp : IsPreconnected (ball (0 : Plane) R ∩ {x | c < f x}))
    (hn : IsPreconnected (ball (0 : Plane) R ∩ {x | f x < c})) :
    IsPreconnected (ball (0 : Plane) R ∩ {x | f x = c}) := by
  let D := ball (0 : Plane) R
  let : LocallyPathConnectedSpace D := (convex_ball (0 : Plane) R).locallyPathConnectedSpace
  let : ContractibleSpace D := (convex_ball (0 : Plane) R).contractibleSpace
    ⟨0, mem_ball_self hR⟩
  let F : D → ℝ := fun x => f x
  have hF : Continuous F := hf.domRestrict
  have himage (S : Set Plane) : Subtype.val '' (Subtype.val ⁻¹' S : Set D) = D ∩ S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hxD, hxS⟩
      exact ⟨⟨x, hxD⟩, hxS, rfl⟩
  have hp' : IsPreconnected {x : D | c < F x} := by
    apply _root_.Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    change IsPreconnected (Subtype.val '' (Subtype.val ⁻¹' {x | c < f x} : Set D))
    rw [himage]
    exact hp
  have hn' : IsPreconnected {x : D | F x < c} := by
    apply _root_.Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    change IsPreconnected (Subtype.val '' (Subtype.val ⁻¹' {x | f x < c} : Set D))
    rw [himage]
    exact hn
  have hclosure : {x : D | F x = c} ⊆ closure {x | c < F x} ∩ closure {x | F x < c} := by
    intro x hx
    have hfx : f x = c := hx
    obtain ⟨hplus, hminus⟩ :=
      DifferentialGeometry.Analysis.mem_closure_strict_levels_of_fderiv_ne_zero
      (by simp : Module.finrank ℝ Plane = 2) (hreg x x.property hx) (hdf x x.property hx)
      isOpen_ball x.property
    have hpcl : (x : Plane) ∈ closure (D ∩ {y | c < f y}) := by
      change (x : Plane) ∈ closure {y | y ∈ ball (0 : Plane) R ∧ c < f y}
      simpa only [hfx] using hplus
    have hncl : (x : Plane) ∈ closure (D ∩ {y | f y < c}) := by
      change (x : Plane) ∈ closure {y | y ∈ ball (0 : Plane) R ∧ f y < c}
      simpa only [hfx] using hminus
    constructor
    · rw [_root_.Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
      change (x : Plane) ∈ closure (Subtype.val '' {y : D | c < F y})
      have heq : Subtype.val '' {y : D | c < F y} = D ∩ {y | c < f y} := by
        exact himage {y | c < f y}
      rwa [heq]
    · rw [_root_.Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
      change (x : Plane) ∈ closure (Subtype.val '' {y : D | F y < c})
      have heq : Subtype.val '' {y : D | F y < c} = D ∩ {y | f y < c} := by
        exact himage {y | f y < c}
      rwa [heq]
  have hlevel := Continuous.isPreconnected_level_of_sign_connectedness hF c hp' hn' hclosure
  have heq : Subtype.val '' {x : D | F x = c} = D ∩ {x | f x = c} := by
    exact himage {y | f y = c}
  rw [← heq]
  exact hlevel.image Subtype.val continuous_subtype_val.continuousOn

theorem joinedIn_regular_level_on_ball_of_strict_levels
    {R : ℝ} (hR : 0 < R) {f : Plane → ℝ} (c : ℝ)
    (hf : ContinuousOn f (ball (0 : Plane) R))
    (hreg : ∀ p ∈ ball (0 : Plane) R, f p = c → ContDiffAt ℝ 1 f p)
    (hdf : ∀ p ∈ ball (0 : Plane) R, f p = c → fderiv ℝ f p ≠ 0)
    (hp : IsPreconnected (ball (0 : Plane) R ∩ {x | c < f x}))
    (hn : IsPreconnected (ball (0 : Plane) R ∩ {x | f x < c}))
    {x y : Plane} (hx : x ∈ ball (0 : Plane) R ∩ {x | f x = c})
    (hy : y ∈ ball (0 : Plane) R ∩ {x | f x = c}) :
    JoinedIn (ball (0 : Plane) R ∩ {x | f x = c}) x y := by
  let S := ball (0 : Plane) R ∩ {x | f x = c}
  have hS : IsPreconnected S :=
    isPreconnected_regular_level_on_ball_of_strict_levels hR c hf hreg hdf hp hn
  let : LocallyPathConnectedSpace S :=
    DifferentialGeometry.Analysis.locallyPathConnectedSpace_level_of_fderiv_ne_zero
      (by simp : Module.finrank ℝ Plane = 2) isOpen_ball c hreg hdf
  let : ConnectedSpace S := isConnected_iff_connectedSpace.mp ⟨⟨x, hx⟩, hS⟩
  let : PathConnectedSpace S := PathConnectedSpace.of_locallyPathConnectedSpace
  have hpS : IsPathConnected S := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  exact hpS.joinedIn x hx y hy

end DifferentialGeometry.Topology

end

end

section

set_option autoImplicit false
noncomputable section

open Set Metric

namespace DifferentialGeometry.Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem sphere_inter_coordinate_level_eq_pair {R c : ℝ} (hR : 0 ≤ R) (hc : |c| ≤ R) :
    sphere (0 : Plane) R ∩ {x | x 0 = c} =
      {(!₂[c, Real.sqrt (R ^ 2 - c ^ 2)] : Plane), !₂[c, -Real.sqrt (R ^ 2 - c ^ 2)]} := by
  have hnon : 0 ≤ R ^ 2 - c ^ 2 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg c) hc 2
    rw [sq_abs] at hsq
    linarith
  ext x
  constructor
  · rintro ⟨hx, hxc⟩
    change x 0 = c at hxc
    have hnorm : ‖x‖ = R := mem_sphere_zero_iff_norm.mp hx
    have hsq : x 0 ^ 2 + x 1 ^ 2 = R ^ 2 := by
      have h := EuclideanSpace.real_norm_sq_eq x
      simpa only [Fin.sum_univ_two, hnorm] using h.symm
    have hsqrt : Real.sqrt (R ^ 2 - c ^ 2) = |x 1| := by
      rw [show R ^ 2 - c ^ 2 = x 1 ^ 2 by rw [hxc] at hsq; linarith,
        Real.sqrt_sq_eq_abs]
    by_cases h1 : 0 ≤ x 1
    · left
      ext i
      fin_cases i <;> simp [hxc, hsqrt, abs_of_nonneg h1]
    · right
      apply mem_singleton_iff.mpr
      ext i
      fin_cases i <;> simp [hxc, hsqrt, abs_of_neg (lt_of_not_ge h1)]
  · rintro (rfl | hx)
    · constructor
      · rw [mem_sphere_zero_iff_norm]
        apply (sq_eq_sq₀ (norm_nonneg _) hR).mp
        simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Real.sq_sqrt hnon]
      · simp
    · rw [mem_singleton_iff] at hx
      subst x
      constructor
      · rw [mem_sphere_zero_iff_norm]
        apply (sq_eq_sq₀ (norm_nonneg _) hR).mp
        simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Real.sq_sqrt hnon]
      · simp

theorem sphere_inter_level_eq_pair_of_boundary_coordinate
    {R : ℝ} (hR : 0 ≤ R) {f : Plane → ℝ}
    (hboundary : ∀ x ∈ sphere (0 : Plane) R, f x = x 0) {c : ℝ} (hc : |c| ≤ R) :
    sphere (0 : Plane) R ∩ {x | f x = c} =
      {(!₂[c, Real.sqrt (R ^ 2 - c ^ 2)] : Plane), !₂[c, -Real.sqrt (R ^ 2 - c ^ 2)]} := by
  rw [← sphere_inter_coordinate_level_eq_pair hR hc]
  ext x
  constructor
  · rintro ⟨hx, hf⟩
    exact ⟨hx, (hboundary x hx).symm.trans hf⟩
  · rintro ⟨hx, hf⟩
    exact ⟨hx, (hboundary x hx).trans hf⟩

theorem exists_mem_ball_level_of_boundary_coordinate
    {R c : ℝ} (hc : -R < c ∧ c < R) {f : Plane → ℝ}
    (hf : ContinuousOn f (closedBall (0 : Plane) R))
    (hboundary : ∀ x ∈ sphere (0 : Plane) R, f x = x 0) :
    ∃ x ∈ ball (0 : Plane) R, f x = c := by
  have hR : 0 < R := by linarith [hc.1, hc.2]
  let γ : ℝ → Plane := fun t => !₂[t, 0]
  have hγ : Continuous γ := by fun_prop
  have hγnorm (t : ℝ) : ‖γ t‖ = |t| := by
    have heq : γ t = EuclideanSpace.single 0 t := by ext i; fin_cases i <;> simp [γ]
    rw [heq, PiLp.norm_single, Real.norm_eq_abs]
  have hmap : MapsTo γ (Icc (-R) R) (closedBall (0 : Plane) R) := by
    intro t ht
    rw [mem_closedBall_zero_iff, hγnorm]
    exact abs_le.mpr ht
  have hfc : ContinuousOn (f ∘ γ) (Icc (-R) R) := hf.comp hγ.continuousOn hmap
  have hends (t : ℝ) (ht : |t| = R) : f (γ t) = t := by
    have hs : γ t ∈ sphere (0 : Plane) R := by rw [mem_sphere_zero_iff_norm, hγnorm, ht]
    simpa only [γ, PiLp.toLp_apply, Matrix.cons_val_zero] using hboundary (γ t) hs
  have hl : f (γ (-R)) = -R := hends _ (by rw [abs_neg, abs_of_pos hR])
  have hr : f (γ R) = R := hends _ (abs_of_pos hR)
  obtain ⟨t, ht, htc⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hfc
    (show c ∈ Icc ((f ∘ γ) (-R)) ((f ∘ γ) R) by
      simpa only [Function.comp_apply, hl, hr, mem_Icc] using And.intro hc.1.le hc.2.le)
  have htL : -R < t := lt_of_le_of_ne ht.1 (by
    intro heq
    have h := htc
    rw [heq.symm, Function.comp_apply, hl] at h
    linarith [hc.1])
  have htR : t < R := lt_of_le_of_ne ht.2 (by
    intro heq
    have h := htc
    rw [heq, Function.comp_apply, hr] at h
    linarith [hc.2])
  exact ⟨γ t, mem_ball_zero_iff.mpr (hγnorm t ▸ abs_lt.mpr ⟨htL, htR⟩), htc⟩

end DifferentialGeometry.Topology

end

end

section

set_option autoImplicit false
noncomputable section

open Set Metric
open scoped Topology ContDiff

namespace DifferentialGeometry.Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem isConnected_regular_level_on_ball_of_maximum_minimum_principle
    {R : ℝ} (hR : 0 < R) {f : Plane → ℝ}
    (hf : ContinuousOn f (closedBall (0 : Plane) R))
    (hboundary : ∀ x ∈ sphere (0 : Plane) R, f x = x 0)
    (hreg : ContDiffOn ℝ 1 f (ball (0 : Plane) R))
    (hdf : ∀ p ∈ ball (0 : Plane) R, fderiv ℝ f p ≠ 0)
    (hmax : ∀ Ω : Set (closedBall (0 : Plane) R), IsOpen Ω → IsCompact (closure Ω) →
      Ω ⊆ {x | ‖(x : Plane)‖ = R}ᶜ → ∀ c : ℝ,
        (∀ x ∈ frontier Ω, f x ≤ c) → ∀ x ∈ Ω, f x ≤ c)
    (hmin : ∀ Ω : Set (closedBall (0 : Plane) R), IsOpen Ω → IsCompact (closure Ω) →
      Ω ⊆ {x | ‖(x : Plane)‖ = R}ᶜ → ∀ c : ℝ,
        (∀ x ∈ frontier Ω, c ≤ f x) → ∀ x ∈ Ω, c ≤ f x)
    {c : ℝ} (hc : -R < c ∧ c < R) :
    IsConnected (ball (0 : Plane) R ∩ {x | f x = c}) := by
  obtain ⟨x, hx, hfx⟩ := exists_mem_ball_level_of_boundary_coordinate hc hf hboundary
  exact ⟨⟨x, hx, hfx⟩, isPreconnected_regular_level_on_ball_of_strict_levels hR c
    (hf.mono ball_subset_closedBall) (fun p hp _ => hreg.contDiffAt (isOpen_ball.mem_nhds hp))
    (fun p hp _ => hdf p hp)
    (isPreconnected_ball_superlevel_of_maximum_principle hR hf hboundary hmax c)
    (isPreconnected_ball_sublevel_of_minimum_principle hR hf hboundary hmin c)⟩

theorem isPathConnected_regular_level_on_ball_of_maximum_minimum_principle
    {R : ℝ} (hR : 0 < R) {f : Plane → ℝ}
    (hf : ContinuousOn f (closedBall (0 : Plane) R))
    (hboundary : ∀ x ∈ sphere (0 : Plane) R, f x = x 0)
    (hreg : ContDiffOn ℝ 1 f (ball (0 : Plane) R))
    (hdf : ∀ p ∈ ball (0 : Plane) R, fderiv ℝ f p ≠ 0)
    (hmax : ∀ Ω : Set (closedBall (0 : Plane) R), IsOpen Ω → IsCompact (closure Ω) →
      Ω ⊆ {x | ‖(x : Plane)‖ = R}ᶜ → ∀ c : ℝ,
        (∀ x ∈ frontier Ω, f x ≤ c) → ∀ x ∈ Ω, f x ≤ c)
    (hmin : ∀ Ω : Set (closedBall (0 : Plane) R), IsOpen Ω → IsCompact (closure Ω) →
      Ω ⊆ {x | ‖(x : Plane)‖ = R}ᶜ → ∀ c : ℝ,
        (∀ x ∈ frontier Ω, c ≤ f x) → ∀ x ∈ Ω, c ≤ f x)
    {c : ℝ} (hc : -R < c ∧ c < R) :
    IsPathConnected (ball (0 : Plane) R ∩ {x | f x = c}) := by
  have hconn := isConnected_regular_level_on_ball_of_maximum_minimum_principle
    hR hf hboundary hreg hdf hmax hmin hc
  let S := ball (0 : Plane) R ∩ {x | f x = c}
  let : LocallyPathConnectedSpace S :=
    DifferentialGeometry.Analysis.locallyPathConnectedSpace_level_of_fderiv_ne_zero
      (by simp : Module.finrank ℝ Plane = 2) isOpen_ball c
      (fun p hp _ => hreg.contDiffAt (isOpen_ball.mem_nhds hp)) (fun p hp _ => hdf p hp)
  let : ConnectedSpace S := isConnected_iff_connectedSpace.mp hconn
  let : PathConnectedSpace S := PathConnectedSpace.of_locallyPathConnectedSpace
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

end DifferentialGeometry.Topology

end

end

section

set_option autoImplicit false
noncomputable section

open Set Metric Filter
open scoped Topology

namespace DifferentialGeometry.Topology

theorem le_of_le_frontier_of_no_localMax
    {X : Type*} [TopologicalSpace X] {f : X → ℝ} {Ω : Set X}
    (hf : ContinuousOn f (closure Ω)) (hΩ : IsOpen Ω) (hc : IsCompact (closure Ω))
    (hmax : ∀ x ∈ Ω, ¬ IsLocalMax f x) {a : ℝ}
    (hbd : ∀ x ∈ frontier Ω, f x ≤ a) : ∀ x ∈ Ω, f x ≤ a := by
  intro x hx
  by_contra hxa
  have hax : a < f x := lt_of_not_ge hxa
  obtain ⟨p, hp, hpmax⟩ := hc.exists_isMaxOn ⟨x, subset_closure hx⟩ hf
  have hxp : f x ≤ f p := hpmax (subset_closure hx)
  have hpΩ : p ∈ Ω := by
    by_contra hpnot
    have hpfr : p ∈ frontier Ω := ⟨hp, by simpa only [hΩ.interior_eq] using hpnot⟩
    exact (not_le_of_gt (hax.trans_le hxp)) (hbd p hpfr)
  exact hmax p hpΩ (hpmax.isLocalMax (mem_of_superset (hΩ.mem_nhds hpΩ) subset_closure))

theorem le_of_frontier_le_of_no_localMin
    {X : Type*} [TopologicalSpace X] {f : X → ℝ} {Ω : Set X}
    (hf : ContinuousOn f (closure Ω)) (hΩ : IsOpen Ω) (hc : IsCompact (closure Ω))
    (hmin : ∀ x ∈ Ω, ¬ IsLocalMin f x) {a : ℝ}
    (hbd : ∀ x ∈ frontier Ω, a ≤ f x) : ∀ x ∈ Ω, a ≤ f x := by
  have h := le_of_le_frontier_of_no_localMax hf.neg hΩ hc
    (fun x hx hmax => hmin x hx (by simpa only [Pi.neg_apply, neg_neg] using hmax.neg))
    (fun x hx => neg_le_neg (hbd x hx))
  intro x hx
  exact neg_le_neg_iff.mp (h x hx)

theorem fderiv_eq_zero_of_localMax_restrict_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {R : ℝ} {p : closedBall (0 : E) R}
    (hp : (p : E) ∈ ball (0 : E) R)
    (hmax : IsLocalMax (fun x : closedBall (0 : E) R => f x) p) : fderiv ℝ f p = 0 := by
  have hlocal : IsLocalMax f (p : E) := by
    have hmap : Filter.map (Subtype.val : closedBall (0 : E) R → E) (𝓝 p) = 𝓝 (p : E) := by
      rw [map_nhds_subtype_val, nhdsWithin_eq_nhds]
      exact mem_of_superset (isOpen_ball.mem_nhds hp) ball_subset_closedBall
    change ∀ᶠ x in 𝓝 (p : E), f x ≤ f p
    rw [← hmap]
    exact hmax
  exact hlocal.fderiv_eq_zero

theorem maximum_principle_closedBall_of_fderiv_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {R : ℝ} (hf : ContinuousOn f (closedBall (0 : E) R))
    (hdf : ∀ p ∈ ball (0 : E) R, fderiv ℝ f p ≠ 0)
    {Ω : Set (closedBall (0 : E) R)} (hΩ : IsOpen Ω) (hc : IsCompact (closure Ω))
    (hsub : Ω ⊆ {x | ‖(x : E)‖ = R}ᶜ) {a : ℝ}
    (hbd : ∀ x ∈ frontier Ω, f x ≤ a) : ∀ x ∈ Ω, f x ≤ a := by
  have hfc : Continuous (fun x : closedBall (0 : E) R => f x) := hf.domRestrict
  apply le_of_le_frontier_of_no_localMax hfc.continuousOn hΩ hc _ hbd
  intro p hp hmax
  have hpball : (p : E) ∈ ball (0 : E) R := mem_ball_zero_iff.mpr
    (lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.property) (hsub hp))
  exact hdf p hpball (fderiv_eq_zero_of_localMax_restrict_closedBall hpball hmax)

theorem minimum_principle_closedBall_of_fderiv_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {R : ℝ} (hf : ContinuousOn f (closedBall (0 : E) R))
    (hdf : ∀ p ∈ ball (0 : E) R, fderiv ℝ f p ≠ 0)
    {Ω : Set (closedBall (0 : E) R)} (hΩ : IsOpen Ω) (hc : IsCompact (closure Ω))
    (hsub : Ω ⊆ {x | ‖(x : E)‖ = R}ᶜ) {a : ℝ}
    (hbd : ∀ x ∈ frontier Ω, a ≤ f x) : ∀ x ∈ Ω, a ≤ f x := by
  have hdfneg : ∀ p ∈ ball (0 : E) R, fderiv ℝ (fun x => -f x) p ≠ 0 := by
    intro p hp
    change fderiv ℝ (-f) p ≠ 0
    rw [fderiv_neg]
    exact neg_ne_zero.mpr (hdf p hp)
  have h := maximum_principle_closedBall_of_fderiv_ne_zero hf.neg hdfneg hΩ hc hsub
    (a := -a) (fun x hx => neg_le_neg (hbd x hx))
  intro x hx
  exact neg_le_neg_iff.mp (h x hx)

end DifferentialGeometry.Topology

end

end

section

set_option autoImplicit false
noncomputable section

open Set Metric
open scoped ContDiff

namespace DifferentialGeometry.Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem isPathConnected_level_of_noncritical_disk_coordinate
    {R : ℝ} (hR : 0 < R) {f : Plane → ℝ}
    (hf : ContinuousOn f (closedBall (0 : Plane) R))
    (hboundary : ∀ x ∈ sphere (0 : Plane) R, f x = x 0)
    (hreg : ContDiffOn ℝ 1 f (ball (0 : Plane) R))
    (hdf : ∀ p ∈ ball (0 : Plane) R, fderiv ℝ f p ≠ 0)
    {c : ℝ} (hc : -R < c ∧ c < R) :
    IsPathConnected (ball (0 : Plane) R ∩ {x | f x = c}) := by
  exact isPathConnected_regular_level_on_ball_of_maximum_minimum_principle hR hf hboundary hreg hdf
    (fun Ω hΩ hcompact hsub a hbd => maximum_principle_closedBall_of_fderiv_ne_zero
      hf hdf hΩ hcompact hsub hbd)
    (fun Ω hΩ hcompact hsub a hbd => minimum_principle_closedBall_of_fderiv_ne_zero
      hf hdf hΩ hcompact hsub hbd) hc

theorem isConnected_level_of_noncritical_disk_coordinate
    {R : ℝ} (hR : 0 < R) {f : Plane → ℝ}
    (hf : ContinuousOn f (closedBall (0 : Plane) R))
    (hboundary : ∀ x ∈ sphere (0 : Plane) R, f x = x 0)
    (hreg : ContDiffOn ℝ 1 f (ball (0 : Plane) R))
    (hdf : ∀ p ∈ ball (0 : Plane) R, fderiv ℝ f p ≠ 0)
    {c : ℝ} (hc : -R < c ∧ c < R) :
    IsConnected (ball (0 : Plane) R ∩ {x | f x = c}) :=
  (isPathConnected_level_of_noncritical_disk_coordinate hR hf hboundary hreg hdf hc).isConnected

end DifferentialGeometry.Topology

end

end
end
-- ====== end DifferentialGeometry/Topology/LevelSet/Disk/Regular.lean ======

-- ====== begin DifferentialGeometry/Topology/LevelSet/Disk/CoordinateRange.lean ======
section


section

noncomputable section
open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem mapsTo_Ioo_of_noncritical_coordinate_boundary
    {R : ℝ} {v : V → ℝ} (hc : ContinuousOn v (Metric.closedBall (0 : V) R)) (j : Fin d)
    (hbd : ∀ x ∈ Metric.sphere (0 : V) R, v x = x j)
    (hn : ∀ x ∈ Metric.ball (0 : V) R, fderiv ℝ v x ≠ 0) :
    MapsTo v (Metric.ball (0 : V) R) (Ioo (-R) R) := by
  have hupper {f : V → ℝ} (hfc : ContinuousOn f (Metric.closedBall (0 : V) R))
      (hfb : ∀ x ∈ Metric.sphere (0 : V) R, f x ≤ R)
      (hfn : ∀ x ∈ Metric.ball (0 : V) R, fderiv ℝ f x ≠ 0) :
      ∀ x ∈ Metric.ball (0 : V) R, f x < R := by
    intro x hx
    obtain ⟨y, hy, hm⟩ := (isCompact_closedBall (0 : V) R).exists_isMaxOn
      ⟨x, Metric.ball_subset_closedBall hx⟩ hfc
    have hyn : y ∉ Metric.ball (0 : V) R := by
      intro hyb
      apply hfn y hyb
      exact (hm.isLocalMax (mem_of_superset (Metric.isOpen_ball.mem_nhds hyb)
        Metric.ball_subset_closedBall)).fderiv_eq_zero
    have hys : y ∈ Metric.sphere (0 : V) R := by
      rw [Metric.mem_sphere]
      exact le_antisymm hy (not_lt.mp hyn)
    have hle : f x ≤ R := (hm (Metric.ball_subset_closedBall hx)).trans (hfb y hys)
    apply lt_of_le_of_ne hle
    intro heq
    apply hfn x hx
    have hlocal : IsLocalMax f x := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
      have hmax := (hm (Metric.ball_subset_closedBall hz)).trans (hfb y hys)
      rwa [← heq] at hmax
    exact hlocal.fderiv_eq_zero
  have hu := hupper hc (fun x hx => by
    rw [hbd x hx]
    have he : ‖x‖ = R := by simpa only [Metric.mem_sphere, dist_zero_right] using hx
    exact (le_abs_self _).trans ((PiLp.norm_apply_le x j).trans_eq he)) hn
  have hl := hupper hc.neg (fun x hx => by
    change -v x ≤ R
    rw [hbd x hx]
    have he : ‖x‖ = R := by simpa only [Metric.mem_sphere, dist_zero_right] using hx
    exact (neg_le_abs _).trans ((PiLp.norm_apply_le x j).trans_eq he))
    (fun x hx => by rw [fderiv_neg]; exact neg_ne_zero.mpr (hn x hx))
  exact fun x hx => ⟨by have hh := hl x hx; change -v x < R at hh; linarith, hu x hx⟩

end DifferentialGeometry.Analysis

end

end
end
-- ====== end DifferentialGeometry/Topology/LevelSet/Disk/CoordinateRange.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Planar/Conductivity/Univalent.lean ======
section


section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace DeGiorgi
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
open DifferentialGeometry.Topology

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem IsSolution.injOn_pair_of_coordinate_boundary_stream
    {R : ℝ} (hR : 0 < R) {A : EllipticCoeff 2 (Metric.ball (0 : V) R)} {u v s : V → ℝ}
    (hu : IsSolution A u) (B : SmoothEllipticBilinearForm 2 (univ : Set V))
    (hAB : EqOn A.a B.a (Metric.ball (0 : V) R))
    (hdet : ∀ x ∈ Metric.ball (0 : V) R, (A.a x).det = 1)
    (hc : ContinuousOn v (Metric.closedBall (0 : V) R))
    (huv : u =ᵐ[volume.restrict (Metric.ball (0 : V) R)] v)
    (hbd : ∀ x ∈ Metric.sphere (0 : V) R, v x = x 0)
    (hstream : ∀ x ∈ Metric.ball (0 : V) R,
      HasFDerivAt s (planarFluxForm (fun y => matMulE (A.a y) (smoothGradField v y)) x) x) :
    InjOn (fun x => (v x, s x)) (Metric.ball (0 : V) R) := by
  have hv := hu.contDiffOn_of_continuousOn_ae_eq Metric.isOpen_ball B hAB
    (hc.mono Metric.ball_subset_closedBall) huv
  have hn := hu.fderiv_ne_zero_of_coordinate_boundary hR B hAB hdet hc huv hbd
  have hrange := mapsTo_Ioo_of_noncritical_coordinate_boundary hc 0 hbd hn
  intro x hx y hy hxy
  have hvxy : v x = v y := congrArg Prod.fst hxy
  have hsxy : s x = s y := congrArg Prod.snd hxy
  let L := {z : V // z ∈ Metric.ball (0 : V) R ∧ v z = v x}
  have hconn := isConnected_level_of_noncritical_disk_coordinate hR hc hbd
    (hv.of_le (by norm_cast)) hn (hrange hx)
  let : PreconnectedSpace L := isPreconnected_iff_preconnectedSpace.mp hconn.isPreconnected
  have hlocal : IsLocalHomeomorph (fun z : L => s z) :=
    hu.isLocalHomeomorph_stream_on_level hR B hAB hdet hc huv hbd hstream (v x)
  have heq : (⟨x, hx, rfl⟩ : L) = ⟨y, hy, hvxy.symm⟩ :=
    hlocal.injective_of_preconnected_real hsxy
  exact congrArg Subtype.val heq

theorem IsSolution.injOn_complex_stream_of_coordinate_boundary
    {R : ℝ} (hR : 0 < R) {A : EllipticCoeff 2 (Metric.ball (0 : V) R)} {u v s : V → ℝ}
    (hu : IsSolution A u) (B : SmoothEllipticBilinearForm 2 (univ : Set V))
    (hAB : EqOn A.a B.a (Metric.ball (0 : V) R))
    (hdet : ∀ x ∈ Metric.ball (0 : V) R, (A.a x).det = 1)
    (hc : ContinuousOn v (Metric.closedBall (0 : V) R))
    (huv : u =ᵐ[volume.restrict (Metric.ball (0 : V) R)] v)
    (hbd : ∀ x ∈ Metric.sphere (0 : V) R, v x = x 0)
    (hstream : ∀ x ∈ Metric.ball (0 : V) R,
      HasFDerivAt s (planarFluxForm (fun y => matMulE (A.a y) (smoothGradField v y)) x) x) :
    InjOn (fun z => (v (Complex.orthonormalBasisOneI.repr z) : ℂ) +
      (s (Complex.orthonormalBasisOneI.repr z) : ℂ) * Complex.I) (Metric.ball (0 : ℂ) R) := by
  have hinj := hu.injOn_pair_of_coordinate_boundary_stream hR B hAB hdet hc huv hbd hstream
  intro z hz w hw hzw
  apply Complex.orthonormalBasisOneI.repr.injective
  apply hinj (by simpa using hz) (by simpa using hw)
  apply Prod.ext
  · have hh := congrArg Complex.re hzw
    simpa using hh
  · have hh := congrArg Complex.im hzw
    simpa using hh


theorem IsSolution.injOn_complex_stream_of_coordinate_trace
    {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    {A : EllipticCoeff 2 (Metric.ball (0 : V) R)} {u v s : V → ℝ} (hu : IsSolution A u)
    (B : SmoothEllipticBilinearForm 2 (univ : Set V))
    (hAB : EqOn A.a B.a (Metric.ball (0 : V) R))
    (hdet : ∀ x ∈ Metric.ball (0 : V) R, (A.a x).det = 1)
    (ht : MemH01 (fun x => u x - x 0) (Metric.ball (0 : V) R))
    (hv : ContinuousOn v (Metric.ball (0 : V) r))
    (huv : u =ᵐ[volume.restrict (Metric.ball (0 : V) r)] v)
    (hs : ∀ x ∈ Metric.ball (0 : V) r,
      HasFDerivAt s (planarFluxForm (fun y => matMulE (A.a y) (smoothGradField v y)) x) x) :
    InjOn (fun z => (v (Complex.orthonormalBasisOneI.repr z) : ℂ) +
      (s (Complex.orthonormalBasisOneI.repr z) : ℂ) * Complex.I) (Metric.ball (0 : ℂ) r) := by
  obtain ⟨v₁, s₁, _, _, hc, huv₁, hveq, hseq, hbd, hds⟩ :=
    hu.exists_dirichlet_stream_boundary_extension hr hrR B hAB 0 ht hv huv hs
  have hinj := hu.injOn_complex_stream_of_coordinate_boundary (hr.trans_le hrR) B hAB hdet
    hc huv₁ hbd hds
  intro x hx y hy hxy
  have hxV : Complex.orthonormalBasisOneI.repr x ∈ Metric.ball (0 : V) r := by simpa using hx
  have hyV : Complex.orthonormalBasisOneI.repr y ∈ Metric.ball (0 : V) r := by simpa using hy
  apply hinj (Metric.ball_subset_ball hrR hx) (Metric.ball_subset_ball hrR hy)
  change (v₁ (Complex.orthonormalBasisOneI.repr x) : ℂ) +
    (s₁ (Complex.orthonormalBasisOneI.repr x) : ℂ) * Complex.I =
      (v₁ (Complex.orthonormalBasisOneI.repr y) : ℂ) +
        (s₁ (Complex.orthonormalBasisOneI.repr y) : ℂ) * Complex.I
  rw [hveq hxV, hseq hxV, hveq hyV, hseq hyV]
  exact hxy

end DeGiorgi

end

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Planar/Conductivity/Univalent.lean ======
