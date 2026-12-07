-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/Smoothness.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/NormalCoordinates/ChartEquation.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/DiagonalInverse/BranchScale.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/NormalCoordinates/InverseDistance.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/NormalCoordinates/Hessian.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.Implicit
import Submission.DG.Geometry.Compactness.CheegerGromov.CenterOfMass.Existence
import Submission.DG.Geometry.Exponential.DiagonalExponential.LocalInverse
import Submission.DG.Geometry.Exponential.DiagonalExponential.InverseCoordinates
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.DiagonalInverse.Branch
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.Bounds
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.ChartFamily
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.Endpoint
import Submission.DG.Geometry.Comparison.HalfSquaredDistance.Basic
import Submission.DG.Geometry.Comparison.HalfSquaredDistance.Gradient
import Submission.DG.Geometry.Connection.ChartBridge.Scalar.Hessian
import Submission.DG.Topology.Manifold.InverseFunctionTheorem.Basic
import Submission.DG.Bundle.Frame

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/Smoothness.lean ======
section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry

attribute [local instance] Fintype.ofFinite Classical.propDecidable
namespace CheegerGromovCompactness

open scoped Topology

theorem implicitFunction_firstComponent_hasStrictFDerivAt
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {Ey : Type*} [NormedAddCommGroup Ey] [NormedSpace 𝕜 Ey] [CompleteSpace Ey]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P] [CompleteSpace P]
    (φ : ImplicitFunctionData 𝕜 (Ey × P) F P) :
    HasStrictFDerivAt
      (fun params : P => (φ.implicitFunction (φ.leftFun φ.pt) params).1)
      ((ContinuousLinearMap.fst 𝕜 Ey P).comp
        (fderiv 𝕜 (φ.implicitFunction (φ.leftFun φ.pt)) (φ.rightFun φ.pt)))
      (φ.rightFun φ.pt) :=
  (ContinuousLinearMap.fst 𝕜 Ey P).hasStrictFDerivAt.comp (φ.rightFun φ.pt)
    φ.hasStrictFDerivAt_implicitFunction_fderiv

section ChartEquation

open Set Bundle Manifold
open scoped Manifold ContDiff ENNReal
open DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  [ConnectedSpace M] [T3Space M]

noncomputable def normalChartCenterOfMassEquation (g : SmoothRiemannianMetric I M) {ι : Type} [Fintype ι]
    (p : M) (z : E) (params : (ι → ℝ) × (ι → E)) : E :=
  ∑ i : ι, params.1 i •
    (NormalCoordinates.normalChartAt (I := I) g
      ((NormalCoordinates.normalChartAt (I := I) g p).symm z)
      ((NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i)) : E)

theorem normalChartCenterOfMassEquation_center (g : SmoothRiemannianMetric I M) {ι : Type} [Fintype ι]
    (μ : ι → ℝ) (points : ι → M) (join : M → M → ℝ → M) (p : M) (r : ℝ)
    (h : CenterOfMassConditions (I := I) g μ points join p r)
    (hcm : (centerOfMass (I := I) g μ points join p r h) ∈
      (NormalCoordinates.normalChartAt (I := I) g p).source)
    (hpts : ∀ i : ι, points i ∈ (NormalCoordinates.normalChartAt (I := I) g p).source) :
    normalChartCenterOfMassEquation (I := I) g p
        (NormalCoordinates.normalChartAt (I := I) g p (centerOfMass (I := I) g μ points join p r h))
        (μ, fun i => NormalCoordinates.normalChartAt (I := I) g p (points i))
      = ∑ i : ι, μ i •
          (NormalCoordinates.normalChartAt (I := I) g
            (centerOfMass (I := I) g μ points join p r h) (points i) : E) := by
  unfold normalChartCenterOfMassEquation
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [NormalCoordinates.normalChartAt_left_inv (I := I) g p hcm,
    NormalCoordinates.normalChartAt_left_inv (I := I) g p (hpts i)]

def CenterOfMassEquationHasInvertibleDerivative (g : SmoothRiemannianMetric I M) {ι : Type} [Fintype ι]
    (p : M) (z₀ : E) (params : (ι → ℝ) × (ι → E)) : Prop :=
  ∃ L : E ≃L[ℝ] E,
    HasFDerivAt (fun z : E => normalChartCenterOfMassEquation (I := I) g p z params) (L : E →L[ℝ] E) z₀

omit [NeZero (Module.finrank ℝ E)] in
theorem implicitSolution_hasStrictFDerivAt
    {ι : Type} [Finite ι]
    (G : E → ((ι → ℝ) × (ι → E)) → E) (z₀ : E) (params₀ : (ι → ℝ) × (ι → E))
    (D : (E × ((ι → ℝ) × (ι → E))) →L[ℝ] E)
    (hjoint : HasStrictFDerivAt
      (fun w : E × ((ι → ℝ) × (ι → E)) => G w.1 w.2) D (z₀, params₀))
    (hinv : ∃ L : E ≃L[ℝ] E, HasFDerivAt (fun z : E => G z params₀) (L : E →L[ℝ] E) z₀)
    (hz₀ : G z₀ params₀ = 0) :
    ∃ (f : ((ι → ℝ) × (ι → E)) → E) (Df : ((ι → ℝ) × (ι → E)) →L[ℝ] E),
      f params₀ = z₀ ∧ HasStrictFDerivAt f Df params₀ ∧
        (∀ᶠ params in nhds params₀, G (f params) params = 0) ∧
        (∀ᶠ zp in nhds (z₀, params₀),
          G zp.1 zp.2 = 0 → zp.1 = f zp.2) := by
  classical
  obtain ⟨L, hL⟩ := hinv
  have hk : HasFDerivAt (fun z : E => (z, params₀))
      (ContinuousLinearMap.inl ℝ E ((ι → ℝ) × (ι → E))) z₀ :=
    (hasFDerivAt_id z₀).prodMk (hasFDerivAt_const params₀ z₀)
  have hDL : D.comp (ContinuousLinearMap.inl ℝ E ((ι → ℝ) × (ι → E))) = (L : E →L[ℝ] E) := by
    have h1 : HasFDerivAt
        ((fun w : E × ((ι → ℝ) × (ι → E)) => G w.1 w.2) ∘
          (fun z : E => (z, params₀)))
        (D.comp (ContinuousLinearMap.inl ℝ E ((ι → ℝ) × (ι → E)))) z₀ :=
      hjoint.hasFDerivAt.comp z₀ hk
    exact h1.unique hL
  have hDv : ∀ v : E, D (v, (0 : (ι → ℝ) × (ι → E))) = L v := by
    intro v
    have h := DFunLike.congr_fun hDL v
    simpa [ContinuousLinearMap.inl_apply] using h
  have hDsurj : Function.Surjective ⇑D := fun w =>
    ⟨(L.symm w, 0), by rw [hDv]; exact L.apply_symm_apply w⟩
  let φ : ImplicitFunctionData ℝ (E × ((ι → ℝ) × (ι → E))) E ((ι → ℝ) × (ι → E)) :=
    { leftFun := fun w => G w.1 w.2
      leftDeriv := D
      rightFun := Prod.snd
      rightDeriv := ContinuousLinearMap.snd ℝ E ((ι → ℝ) × (ι → E))
      pt := (z₀, params₀)
      hasStrictFDerivAt_leftFun := hjoint
      hasStrictFDerivAt_rightFun := hasStrictFDerivAt_snd
      range_leftDeriv := LinearMap.range_eq_top.mpr hDsurj
      range_rightDeriv := LinearMap.range_eq_top.mpr Prod.snd_surjective
      isCompl_ker := by
        constructor
        · rw [disjoint_iff, Submodule.eq_bot_iff]
          rintro ⟨z, q⟩ hmem
          rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker] at hmem
          obtain ⟨hzD, hzS⟩ := hmem
          have hq : q = 0 := hzS
          subst hq
          have hLz : L z = 0 := by rw [← hDv]; exact hzD
          have hz : z = 0 := by have := congrArg L.symm hLz; simpa using this
          simp [hz]
        · rw [codisjoint_iff, Submodule.eq_top_iff']
          rintro ⟨z, q⟩
          rw [Submodule.mem_sup]
          refine ⟨(-(L.symm (D (0, q))), q), ?_, (z + L.symm (D (0, q)), 0), ?_, ?_⟩
          · rw [LinearMap.mem_ker]
            change D (-(L.symm (D ((0 : E), q))), q) = 0
            have hsplit : D (-(L.symm (D ((0 : E), q))), q)
                = D (-(L.symm (D ((0 : E), q))), (0 : (ι → ℝ) × (ι → E))) + D ((0 : E), q) := by
              rw [← ContinuousLinearMap.map_add]; congr 1; simp
            rw [hsplit, hDv]
            simp [map_neg, ContinuousLinearEquiv.apply_symm_apply]
          · rw [LinearMap.mem_ker]; rfl
          · simp }
  have hf0 : (φ.implicitFunction (φ.leftFun φ.pt) params₀).1 = z₀ := by
    have hpt : φ.implicitFunction (φ.leftFun φ.pt) (φ.rightFun φ.pt) = φ.pt := by
      rw [ImplicitFunctionData.implicitFunction_apply, ←
        ImplicitFunctionData.toOpenPartialHomeomorph_apply]
      exact φ.toOpenPartialHomeomorph.left_inv φ.pt_mem_toOpenPartialHomeomorph_source
    have hr : φ.rightFun φ.pt = params₀ := rfl
    rw [← hr, hpt]
  refine ⟨fun params => (φ.implicitFunction (φ.leftFun φ.pt) params).1,
    (ContinuousLinearMap.fst ℝ E ((ι → ℝ) × (ι → E))).comp
      (fderiv ℝ (φ.implicitFunction (φ.leftFun φ.pt)) (φ.rightFun φ.pt)),
    hf0, implicitFunction_firstComponent_hasStrictFDerivAt φ, ?_, ?_⟩
  · have htend : Filter.Tendsto
        (fun params : (ι → ℝ) × (ι → E) => (φ.leftFun φ.pt, params))
        (nhds params₀) (nhds (φ.prodFun φ.pt)) :=
      tendsto_const_nhds.prodMk_nhds Filter.tendsto_id
    have hleft := htend.eventually φ.leftFun_implicitFunction
    have hright := htend.eventually φ.rightFun_implicitFunction
    filter_upwards [hleft, hright] with params hl hr
    set x := φ.implicitFunction (φ.leftFun φ.pt) params with hx
    have hr' : x.2 = params := hr
    calc G x.1 params
        = φ.leftFun (x.1, params) := rfl
      _ = φ.leftFun x := by rw [← hr']
      _ = φ.leftFun φ.pt := hl
      _ = 0 := hz₀
  · filter_upwards [φ.leftFun_eq_iff_implicitFunction] with zp hzp hGzp
    have hle : φ.leftFun zp = φ.leftFun φ.pt := hGzp.trans hz₀.symm
    exact congrArg Prod.fst (hzp.mp hle).symm

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem existsPinnedDeriv
    {ι : Type} [Fintype ι]
    (G : E → ((ι → ℝ) × (ι → E)) → E) (z₀ : E)
    (params₀ : (ι → ℝ) × (ι → E)) {n : WithTop ℕ∞} (hn : n ≠ 0)
    (hjoint : ContDiffAt ℝ n
      (fun w : E × ((ι → ℝ) × (ι → E)) => G w.1 w.2) (z₀, params₀))
    (hinv : ∃ L : E ≃L[ℝ] E,
      HasFDerivAt (fun z : E => G z params₀) (L : E →L[ℝ] E) z₀) :
    ∃ Deq : (E × ((ι → ℝ) × (ι → E))) ≃L[ℝ]
        (E × ((ι → ℝ) × (ι → E))),
      HasStrictFDerivAt
        (fun w : E × ((ι → ℝ) × (ι → E)) => (G w.1 w.2, w.2))
        (Deq : (E × ((ι → ℝ) × (ι → E))) →L[ℝ]
          (E × ((ι → ℝ) × (ι → E)))) (z₀, params₀) := by
  classical
  obtain ⟨L, hL⟩ := hinv
  have hjoint_strict : HasStrictFDerivAt
      (fun w : E × ((ι → ℝ) × (ι → E)) => G w.1 w.2)
      (fderiv ℝ (fun w : E × ((ι → ℝ) × (ι → E)) => G w.1 w.2) (z₀, params₀))
      (z₀, params₀) := hjoint.hasStrictFDerivAt_fderiv hn
  set D := fderiv ℝ (fun w : E × ((ι → ℝ) × (ι → E)) => G w.1 w.2)
    (z₀, params₀)
  have hjoint_hd : HasFDerivAt
      (fun w : E × ((ι → ℝ) × (ι → E)) => G w.1 w.2) D (z₀, params₀) :=
    hjoint_strict.hasFDerivAt
  have hk : HasFDerivAt (fun z : E => (z, params₀))
      (ContinuousLinearMap.inl ℝ E ((ι → ℝ) × (ι → E))) z₀ :=
    (hasFDerivAt_id z₀).prodMk (hasFDerivAt_const params₀ z₀)
  have hDL : D.comp (ContinuousLinearMap.inl ℝ E ((ι → ℝ) × (ι → E))) =
      (L : E →L[ℝ] E) := by
    have h1 : HasFDerivAt
        ((fun w : E × ((ι → ℝ) × (ι → E)) => G w.1 w.2) ∘
          (fun z : E => (z, params₀)))
        (D.comp (ContinuousLinearMap.inl ℝ E ((ι → ℝ) × (ι → E)))) z₀ :=
      hjoint_hd.comp z₀ hk
    exact h1.unique hL
  have hDv : ∀ v : E, D (v, (0 : (ι → ℝ) × (ι → E))) = L v := by
    intro v
    have h := DFunLike.congr_fun hDL v
    simpa [ContinuousLinearMap.inl_apply] using h
  have hDsplit : ∀ (v : E) (u : (ι → ℝ) × (ι → E)),
      D (v, u) = L v + D ((0 : E), u) := by
    intro v u
    have hsum : ((v, u) : E × ((ι → ℝ) × (ι → E))) =
        (v, (0 : (ι → ℝ) × (ι → E))) + ((0 : E), u) := by
      ext <;> simp
    rw [hsum, map_add, hDv]
  let Deq : (E × ((ι → ℝ) × (ι → E))) ≃L[ℝ]
      (E × ((ι → ℝ) × (ι → E))) :=
    ContinuousLinearEquiv.equivOfInverse
      (D.prod (ContinuousLinearMap.snd ℝ E ((ι → ℝ) × (ι → E))))
      (((L.symm : E →L[ℝ] E).comp
          (ContinuousLinearMap.fst ℝ E ((ι → ℝ) × (ι → E)) -
            (D.comp (ContinuousLinearMap.inr ℝ E ((ι → ℝ) × (ι → E)))).comp
              (ContinuousLinearMap.snd ℝ E ((ι → ℝ) × (ι → E))))).prod
        (ContinuousLinearMap.snd ℝ E ((ι → ℝ) × (ι → E))))
      (by
        rintro ⟨v, u⟩
        have hk2 : D (v, u) - D ((0 : E), u) = L v := by
          rw [hDsplit v u]
          abel
        simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
          sub_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', ContinuousLinearMap.inr_apply,
          ContinuousLinearEquiv.coe_coe, Prod.mk.injEq, and_true]
        rw [hk2]
        exact L.symm_apply_apply v)
      (by
        rintro ⟨a, b⟩
        simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
          sub_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', ContinuousLinearMap.inr_apply,
          ContinuousLinearEquiv.coe_coe, Prod.mk.injEq, and_true]
        rw [hDsplit (L.symm (a - D ((0 : E), b))) b, L.apply_symm_apply]
        abel)
  have hΦ_hd : HasFDerivAt
      (fun w : E × ((ι → ℝ) × (ι → E)) => (G w.1 w.2, w.2))
      (Deq : (E × ((ι → ℝ) × (ι → E))) →L[ℝ]
        (E × ((ι → ℝ) × (ι → E)))) (z₀, params₀) := by
    change HasFDerivAt
      (fun w : E × ((ι → ℝ) × (ι → E)) => (G w.1 w.2, w.2))
      (D.prod (ContinuousLinearMap.snd ℝ E ((ι → ℝ) × (ι → E)))) (z₀, params₀)
    exact hjoint_hd.prodMk hasFDerivAt_snd
  have hΦcd : ContDiffAt ℝ n
      (fun w : E × ((ι → ℝ) × (ι → E)) => (G w.1 w.2, w.2)) (z₀, params₀) :=
    hjoint.prodMk contDiffAt_snd
  exact ⟨Deq, hΦcd.hasStrictFDerivAt' hΦ_hd hn⟩

omit [NeZero (Module.finrank ℝ E)] in
theorem existsPinnedLocal
    {ι : Type} [Fintype ι]
    (G : E → ((ι → ℝ) × (ι → E)) → E) (z₀ : E)
    (params₀ : (ι → ℝ) × (ι → E)) {n : WithTop ℕ∞} (hn : n ≠ 0)
    (hjoint : ContDiffAt ℝ n
      (fun w : E × ((ι → ℝ) × (ι → E)) => G w.1 w.2) (z₀, params₀))
    (hinv : ∃ L : E ≃L[ℝ] E,
      HasFDerivAt (fun z : E => G z params₀) (L : E →L[ℝ] E) z₀) :
    ∃ e : OpenPartialHomeomorph
        (E × ((ι → ℝ) × (ι → E))) (E × ((ι → ℝ) × (ι → E))),
      (z₀, params₀) ∈ e.source ∧
        (e : (E × ((ι → ℝ) × (ι → E))) →
          (E × ((ι → ℝ) × (ι → E)))) =
          fun w => (G w.1 w.2, w.2) := by
  obtain ⟨Deq, hΦ⟩ := existsPinnedDeriv G z₀ params₀ hn hjoint hinv
  exact ⟨hΦ.toOpenPartialHomeomorph _, hΦ.mem_toOpenPartialHomeomorph_source, rfl⟩

omit [NeZero (Module.finrank ℝ E)] in
theorem implicitSolution_contDiffAt
    {ι : Type} [Fintype ι]
    (G : E → ((ι → ℝ) × (ι → E)) → E) (z₀ : E) (params₀ : (ι → ℝ) × (ι → E))
    (n : ℕ) (hn : 1 ≤ n)
    (hjoint : ContDiffAt ℝ (n : ℕ∞)
      (fun w : E × ((ι → ℝ) × (ι → E)) => G w.1 w.2) (z₀, params₀))
    (hinv : ∃ L : E ≃L[ℝ] E, HasFDerivAt (fun z : E => G z params₀) (L : E →L[ℝ] E) z₀)
    (hz₀ : G z₀ params₀ = 0) :
    ∃ f : ((ι → ℝ) × (ι → E)) → E,
      f params₀ = z₀ ∧ ContDiffAt ℝ (n : ℕ∞) f params₀ ∧
        (∀ᶠ params in nhds params₀, G (f params) params = 0) ∧
        (∀ᶠ zp in nhds (z₀, params₀),
          G zp.1 zp.2 = 0 → zp.1 = f zp.2) := by
  classical
  have hn0 : ((n : ℕ∞) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  obtain ⟨Deq, hΦstrict⟩ := existsPinnedDeriv G z₀ params₀ hn0 hjoint hinv
  have hΦ_hd := hΦstrict.hasFDerivAt
  have hΦcd : ContDiffAt ℝ (n : ℕ∞) (fun w : E × ((ι → ℝ) × (ι → E)) => (G w.1 w.2, w.2))
      (z₀, params₀) := hjoint.prodMk contDiffAt_snd
  set invF := hΦstrict.localInverse
    (fun w : E × ((ι → ℝ) × (ι → E)) => (G w.1 w.2, w.2)) Deq (z₀, params₀) with hinvF
  have hinvF_cd : ContDiffAt ℝ (n : ℕ∞) invF
      ((G z₀ params₀, params₀) : E × ((ι → ℝ) × (ι → E))) :=
    hΦcd.to_localInverse hΦ_hd hn0
  rw [hz₀] at hinvF_cd
  refine ⟨fun params => (invF ((0 : E), params)).1, ?_, ?_, ?_, ?_⟩
  · change (invF ((0 : E), params₀)).1 = z₀
    have him : invF ((G z₀ params₀, params₀) : E × ((ι → ℝ) × (ι → E))) = (z₀, params₀) :=
      hΦstrict.localInverse_apply_image
    rw [hz₀] at him
    rw [him]
  · have hg1 : ContDiffAt ℝ (n : ℕ∞)
        (fun params : (ι → ℝ) × (ι → E) => ((0 : E), params)) params₀ :=
      contDiffAt_const.prodMk contDiffAt_id
    exact (hinvF_cd.comp params₀ hg1).fst
  · have htend : Filter.Tendsto (fun params : (ι → ℝ) × (ι → E) => ((0 : E), params))
        (nhds params₀) (nhds ((0 : E), params₀)) :=
      tendsto_const_nhds.prodMk_nhds Filter.tendsto_id
    have hri : ∀ᶠ y in nhds ((G z₀ params₀, params₀) : E × ((ι → ℝ) × (ι → E))),
        (G (invF y).1 (invF y).2, (invF y).2) = y := hΦstrict.eventually_right_inverse
    rw [hz₀] at hri
    have hpb := htend.eventually hri
    filter_upwards [hpb] with params hq
    have hq2 : (invF ((0 : E), params)).2 = params := congrArg Prod.snd hq
    have hq1 : G (invF ((0 : E), params)).1 (invF ((0 : E), params)).2 = 0 :=
      congrArg Prod.fst hq
    change G (invF ((0 : E), params)).1 params = 0
    rw [hq2] at hq1; exact hq1
  · have hli : ∀ᶠ x in nhds ((z₀, params₀) : E × ((ι → ℝ) × (ι → E))),
        invF (G x.1 x.2, x.2) = x := hΦstrict.eventually_left_inverse
    filter_upwards [hli] with zp hzp
    intro hG
    have hΦzp : ((G zp.1 zp.2, zp.2) : E × ((ι → ℝ) × (ι → E))) = ((0 : E), zp.2) := by rw [hG]
    rw [hΦzp] at hzp
    change zp.1 = (invF ((0 : E), zp.2)).1
    rw [hzp]

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    [T3Space M] in
theorem normalChartCenterOfMass_hasStrictFDerivAt
    (g : SmoothRiemannianMetric I M) {ι : Type} [Fintype ι]
    (p : M) (z₀ : E) (params₀ : (ι → ℝ) × (ι → E))
    (D : (E × ((ι → ℝ) × (ι → E))) →L[ℝ] E)
    (hjoint : HasStrictFDerivAt
      (fun w : E × ((ι → ℝ) × (ι → E)) => normalChartCenterOfMassEquation (I := I) g p w.1 w.2) D (z₀, params₀))
    (hinv : CenterOfMassEquationHasInvertibleDerivative (I := I) g p z₀ params₀)
    (hz₀ : normalChartCenterOfMassEquation (I := I) g p z₀ params₀ = 0) :
    ∃ (f : ((ι → ℝ) × (ι → E)) → E) (Df : ((ι → ℝ) × (ι → E)) →L[ℝ] E),
      f params₀ = z₀ ∧ HasStrictFDerivAt f Df params₀ ∧
        (∀ᶠ params in nhds params₀, normalChartCenterOfMassEquation (I := I) g p (f params) params = 0) ∧
        (∀ᶠ zp in nhds (z₀, params₀),
          normalChartCenterOfMassEquation (I := I) g p zp.1 zp.2 = 0 → zp.1 = f zp.2) :=
  implicitSolution_hasStrictFDerivAt (fun z params => normalChartCenterOfMassEquation (I := I) g p z params)
    z₀ params₀ D hjoint hinv hz₀

end ChartEquation

section DiagExpIdentification

open Set Bundle Manifold
open scoped Manifold ContDiff ENNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  [ConnectedSpace M] [T3Space M]
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem normalChart_eq_diagExpInv_snd
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p y q : M)
    (hsrc : (diagExpInv (I := I) g hEnorm p (y, q)).snd ∈
      (NormalCoordinates.expMapDiffeo (I := I) g y).source)
    (hexp : NormalCoordinates.expMapDiffeo (I := I) g y
        (show TangentSpace I y from (diagExpInv (I := I) g hEnorm p (y, q)).snd) = q) :
    (NormalCoordinates.normalChartAt (I := I) g y q : E)
      = (diagExpInv (I := I) g hEnorm p (y, q)).snd := by
  have h := (NormalCoordinates.expMapDiffeo (I := I) g y).left_inv hsrc
  rw [hexp] at h
  exact h

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem diagExpInv_eq_normal
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p y q : M)
    (hproj : (diagExpInv (I := I) g hEnorm p (y, q)).proj = y)
    (hsrc : (diagExpInv (I := I) g hEnorm p (y, q)).snd ∈
      (NormalCoordinates.expMapDiffeo (I := I) g y).source)
    (hexp : NormalCoordinates.expMapDiffeo (I := I) g y
        (show TangentSpace I y from
          (diagExpInv (I := I) g hEnorm p (y, q)).snd) = q) :
    diagExpInv (I := I) g hEnorm p (y, q) =
      (⟨y, (show TangentSpace I y from
        NormalCoordinates.normalChartAt (I := I) g y q)⟩ : TangentBundle I M) := by
  refine TotalSpace.ext hproj ?_
  exact heq_of_eq
    (normalChart_eq_diagExpInv_snd (I := I) g hEnorm p y q hsrc hexp).symm

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem diagInv_eq_normal_lt
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p y q : M)
    (hproj : (diagExpInv (I := I) g hEnorm p (y, q)).proj = y)
    (hintr : expMapIntrinsic (I := I) g hEnorm y
      (diagExpInv (I := I) g hEnorm p (y, q)).snd = q)
    (hsmall : Real.sqrt
      (g.inner y
        (diagExpInv (I := I) g hEnorm p (y, q)).snd
        (diagExpInv (I := I) g hEnorm p (y, q)).snd) <
      expDiffeoRadius (I := I) g hEnorm y) :
    diagExpInv (I := I) g hEnorm p (y, q) =
      (⟨y, (show TangentSpace I y from
        NormalCoordinates.normalChartAt (I := I) g y q)⟩ : TangentBundle I M) := by
  have hsrc := expDiffeo_mem_of_lt (I := I) g hEnorm y hsmall
  have hcompat := expDiffeo_eq_intr (I := I) g hEnorm y hsmall
  exact diagExpInv_eq_normal (I := I) g hEnorm p y q
    hproj hsrc (hcompat.trans hintr)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem trivialized_diagExpInv_contMDiffAt
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) :
    ContMDiffAt (I.prod I) 𝓘(ℝ, E) 1
      (fun yq : M × M =>
        (trivializationAt E (TangentSpace I) p (diagExpInv (I := I) g hEnorm p yq)).2) (p, p) := by
  have h := diagExpInv_contMDiffAt (I := I) g hEnorm p
  rw [contMDiffAt_totalSpace] at h
  have hproj : (diagExpInv (I := I) g hEnorm p (p, p)).proj = p := by
    rw [diagExpInv_center]
  rw [hproj] at h
  exact h.2

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem trivialized_diagExpInv_contMDiffAt_order
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (n : ℕ) (hn : 1 ≤ n) :
    ContMDiffAt (I.prod I) 𝓘(ℝ, E) (n : ℕ∞)
      (fun yq : M × M =>
        (trivializationAt E (TangentSpace I) p (diagExpInv (I := I) g hEnorm p yq)).2) (p, p) := by
  have h := diagExpInv_contMDiffAt_order (I := I) g hEnorm p n hn
  rw [contMDiffAt_totalSpace] at h
  have hproj : (diagExpInv (I := I) g hEnorm p (p, p)).proj = p := by
    rw [diagExpInv_center]
  rw [hproj] at h
  exact h.2

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem diagonalInverseCoordinates_of_md
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (yq : M × M) (n : ℕ)
    (hsm : ContMDiffAt (I.prod I) I.tangent (n : ℕ∞)
      (diagExpInv (I := I) g hEnorm p) yq)
    (hbase : (diagExpInv (I := I) g hEnorm p yq).proj ∈
      (trivializationAt E (TangentSpace I) p).baseSet) :
    ContMDiffAt (I.prod I) 𝓘(ℝ, E) (n : ℕ∞)
      (fun w : M × M =>
        (trivializationAt E (TangentSpace I) p
          (diagExpInv (I := I) g hEnorm p w)).2) yq := by
  exact (((trivializationAt E (TangentSpace I) p).contMDiffAt_iff
    ((trivializationAt E (TangentSpace I) p).mem_source.2 hbase)).mp hsm).2

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem exists_trivialized_diagExpInv_contMDiffAt_neighborhood
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (n : ℕ) (hn : 1 ≤ n) :
    ∃ U : Set (M × M), IsOpen U ∧ (p, p) ∈ U ∧
      ∀ y ∈ U,
        ContMDiffAt (I.prod I) 𝓘(ℝ, E) (n : ℕ∞)
          (fun w : M × M =>
            (trivializationAt E (TangentSpace I) p
              (diagExpInv (I := I) g hEnorm p w)).2) y ∧
        diagExp (I := I) g hEnorm (diagExpInv (I := I) g hEnorm p y) = y ∧
        (diagExpInv (I := I) g hEnorm p y).proj = y.1 ∧
        expMapIntrinsic (I := I) g hEnorm y.1
          (diagExpInv (I := I) g hEnorm p y).snd = y.2 := by
  obtain ⟨U, hUopen, hpU, hU⟩ := exists_diagInvDom (I := I) g hEnorm p n hn
  let e := trivializationAt E (TangentSpace I) p
  let V := U ∩ Prod.fst ⁻¹' e.baseSet
  have hVopen : IsOpen V := hUopen.inter (e.open_baseSet.preimage continuous_fst)
  have hpV : (p, p) ∈ V :=
    ⟨hpU, mem_baseSet_trivializationAt E (TangentSpace I) p⟩
  refine ⟨V, hVopen, hpV, ?_⟩
  intro y hy
  have hbranch := hU y hy.1
  have hbase : (diagExpInv (I := I) g hEnorm p y).proj ∈ e.baseSet := by
    rw [hbranch.2.2.1]
    exact hy.2
  exact ⟨diagonalInverseCoordinates_of_md (I := I) g hEnorm p y n hbranch.1 hbase,
    hbranch.2⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem exists_trivialized_diagExpInv_contMDiffOn_neighborhood
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) :
    ∃ U : Set (M × M), IsOpen U ∧ (p, p) ∈ U ∧
      ContMDiffOn (I.prod I) 𝓘(ℝ, E) ∞
        (fun y : M × M =>
          (trivializationAt E (TangentSpace I) p
            (diagExpInv (I := I) g hEnorm p y)).2) U ∧
      ∀ y ∈ U,
        diagExp (I := I) g hEnorm (diagExpInv (I := I) g hEnorm p y) = y ∧
        (diagExpInv (I := I) g hEnorm p y).proj = y.1 ∧
        expMapIntrinsic (I := I) g hEnorm y.1
          (diagExpInv (I := I) g hEnorm p y).snd = y.2 := by
  obtain ⟨U, hUopen, hpU, hUsmooth, hU⟩ :=
    exists_diagonalInverse_smooth_domain (I := I) g hEnorm p
  let e := trivializationAt E (TangentSpace I) p
  let V := U ∩ Prod.fst ⁻¹' e.baseSet
  have hVopen : IsOpen V := hUopen.inter (e.open_baseSet.preimage continuous_fst)
  have hpV : (p, p) ∈ V :=
    ⟨hpU, mem_baseSet_trivializationAt E (TangentSpace I) p⟩
  have hVsmooth : ContMDiffOn (I.prod I) 𝓘(ℝ, E) ∞
      (fun y : M × M =>
        (trivializationAt E (TangentSpace I) p
          (diagExpInv (I := I) g hEnorm p y)).2) V := by
    intro y hy
    have hbranchAt : ContMDiffAt (I.prod I) I.tangent ∞
        (diagExpInv (I := I) g hEnorm p) y :=
      (hUsmooth y hy.1).contMDiffAt (hUopen.mem_nhds hy.1)
    have hbase : (diagExpInv (I := I) g hEnorm p y).proj ∈ e.baseSet := by
      rw [(hU y hy.1).2.1]
      exact hy.2
    have hreadAt : ContMDiffAt (I.prod I) 𝓘(ℝ, E) ∞
        (fun w : M × M =>
          (trivializationAt E (TangentSpace I) p
            (diagExpInv (I := I) g hEnorm p w)).2) y :=
      (((trivializationAt E (TangentSpace I) p).contMDiffAt_iff
        ((trivializationAt E (TangentSpace I) p).mem_source.2 hbase)).mp hbranchAt).2
    exact hreadAt.contMDiffWithinAt
  refine ⟨V, hVopen, hpV, hVsmooth, ?_⟩
  intro y hy
  exact hU y hy.1

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [ConnectedSpace M] in
theorem exists_trivialized_diagExpInv_smooth_eball
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ δ < ⊤ ∧
      ContMDiffOn (I.prod I) 𝓘(ℝ, E) ∞
        (fun y : M × M =>
          (trivializationAt E (TangentSpace I) p
            (diagExpInv (I := I) g hEnorm p y)).2)
        {y : M × M |
          max (riemannianEDist I y.1 p) (riemannianEDist I y.2 p) < δ} ∧
      ∀ y : M × M,
        max (riemannianEDist I y.1 p) (riemannianEDist I y.2 p) < δ →
        diagExp (I := I) g hEnorm (diagExpInv (I := I) g hEnorm p y) = y ∧
        (diagExpInv (I := I) g hEnorm p y).proj = y.1 ∧
        expMapIntrinsic (I := I) g hEnorm y.1
          (diagExpInv (I := I) g hEnorm p y).snd = y.2 := by
  obtain ⟨U, hUopen, hpU, hUsmooth, hU⟩ :=
    exists_trivialized_diagExpInv_contMDiffOn_neighborhood (I := I) g hEnorm p
  have hextract : ∃ δ : ℝ≥0∞, 0 < δ ∧ δ < ⊤ ∧
      {y : M × M |
        max (riemannianEDist I y.1 p) (riemannianEDist I y.2 p) < δ} ⊆ U := by
    have : LocallyCompactSpace M :=
      Manifold.locallyCompact_of_finiteDimensional (M := M) I
    have : RegularSpace M := inferInstance
    let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
    obtain ⟨ε, hεpos, hεball⟩ := EMetric.isOpen_iff.mp hUopen (p, p) hpU
    let δ : ℝ≥0∞ := min ε 1
    have hδpos : 0 < δ := lt_min hεpos (by norm_num)
    have hδtop : δ < (⊤ : ℝ≥0∞) :=
      lt_of_le_of_lt (min_le_right ε 1) (by simp)
    have hball : Metric.eball (p, p) δ ⊆ U :=
      (Metric.eball_subset_eball (min_le_left ε 1)).trans hεball
    refine ⟨δ, hδpos, hδtop, ?_⟩
    intro y hy
    apply hball
    rw [Metric.mem_eball, Prod.edist_eq]
    exact hy
  obtain ⟨δ, hδpos, hδtop, hball⟩ := hextract
  refine ⟨δ, hδpos, hδtop, hUsmooth.mono hball, ?_⟩
  intro y hy
  exact hU y (hball hy)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [RiemannianBundle (fun x : M => TangentSpace I x)] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M] in
theorem centerPairs_lt_of
    (g : SmoothRiemannianMetric I M) {ι : Type} [Fintype ι]
    (μ : ι → ℝ) (points : ι → M) (join : M → M → ℝ → M) (p : M) (r : ℝ)
    (h : CenterOfMassConditions (I := I) g μ points join p r) (q : M) {δ : ℝ≥0∞}
    (hδ :
      letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
        ⟨g.toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
        ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
      letI : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
      ENNReal.ofReal (dist p q + 2 * r) < δ) :
    letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
    ∀ i : ι,
      max
        (riemannianEDist I (centerOfMass (I := I) g μ points join p r h) q)
        (riemannianEDist I (points i) q) < δ := by
  let : RiemannianBundle (fun x : M => TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  have hriem (x y : M) :
      riemannianEDist I x y = ENNReal.ofReal (dist x y) := by
    rw [HopfRinow.riemMetric_dist_eq (I := I) x y]
    exact (ENNReal.ofReal_toReal (riemannianEDist_ne_top (I := I) x y)).symm
  have hcm :
      dist (centerOfMass (I := I) g μ points join p r h) p ≤ 2 * r := by
    simpa [Metric.mem_closedBall, dist_comm] using
      (centerOfMass.mem (I := I) (g := g) (μ := μ) (points := points)
        (join := join) (p := p) (r := r) h)
  intro i
  apply max_lt
  · rw [hriem]
    apply lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hδ
    calc
      dist (centerOfMass (I := I) g μ points join p r h) q
          ≤ dist (centerOfMass (I := I) g μ points join p r h) p + dist p q :=
        dist_triangle _ _ _
      _ ≤ 2 * r + dist p q := add_le_add_left hcm _
      _ = dist p q + 2 * r := add_comm _ _
  · rw [hriem]
    apply lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hδ
    calc
      dist (points i) q ≤ dist (points i) p + dist p q := dist_triangle _ _ _
      _ ≤ r + dist p q := by
        apply add_le_add_left
        simpa [dist_comm] using (h.points_mem i).le
      _ ≤ 2 * r + dist p q := by linarith [h.r_pos]
      _ = dist p q + 2 * r := add_comm _ _

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [RiemannianBundle (fun x : M => TangentSpace I x)] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M] in
theorem centerPairs_lt_le
    (g : SmoothRiemannianMetric I M) {ι : Type} [Fintype ι]
    (μ : ι → ℝ) (points : ι → M) (join : M → M → ℝ → M) (p : M) (r : ℝ)
    (h : CenterOfMassConditions (I := I) g μ points join p r) (q : M) (R : ℝ) {δ : ℝ≥0∞}
    (hpq :
      letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
        ⟨g.toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
        ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
      letI : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
      dist p q ≤ R)
    (hδ : ENNReal.ofReal (R + 2 * r) < δ) :
    letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
    ∀ i : ι,
      max
        (riemannianEDist I (centerOfMass (I := I) g μ points join p r h) q)
        (riemannianEDist I (points i) q) < δ := by
  apply centerPairs_lt_of (I := I) g μ points join p r h q
  exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (add_le_add_left hpq _)) hδ

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [RiemannianBundle (fun x : M => TangentSpace I x)] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M] in
theorem centerPairs_lt
    (g : SmoothRiemannianMetric I M) {ι : Type} [Fintype ι]
    (μ : ι → ℝ) (points : ι → M) (join : M → M → ℝ → M) (p : M) (r : ℝ)
    (h : CenterOfMassConditions (I := I) g μ points join p r) {δ : ℝ≥0∞}
    (hδ : ENNReal.ofReal (2 * r) < δ) :
    letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
    ∀ i : ι,
      max
        (riemannianEDist I (centerOfMass (I := I) g μ points join p r h) p)
        (riemannianEDist I (points i) p) < δ := by
  simpa using
    (centerPairs_lt_of (I := I) g μ points join p r h p (by simpa using hδ))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
noncomputable def normalChartCenterOfMassEquationWithBranch
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (B : DiagonalInverseBranch (I := I) g hEnorm p)
    {ι : Type} [Fintype ι] (z : E) (params : (ι → ℝ) × (ι → E)) : E :=
  ∑ i : ι, params.1 i •
    B.diagonalInverseCoordinates
      ((NormalCoordinates.normalChartAt (I := I) g p).symm z,
        (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
noncomputable def normalChartCenterOfMassEquationStandard
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) {ι : Type} [Fintype ι] (z : E) (params : (ι → ℝ) × (ι → E)) : E :=
  ∑ i : ι, params.1 i •
    (trivializationAt E (TangentSpace I) p
      (diagExpInv (I := I) g hEnorm p
        ((NormalCoordinates.normalChartAt (I := I) g p).symm z,
          (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i)))).2

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem normalChartCenterOfMassEquationWithBranch_standard
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) {ι : Type} [Fintype ι] (z : E) (params : (ι → ℝ) × (ι → E)) :
    normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p (standardDiagonalInverseBranch (I := I) g hEnorm p) z params =
      normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z params := by
  unfold normalChartCenterOfMassEquationWithBranch normalChartCenterOfMassEquationStandard DiagonalInverseBranch.diagonalInverseCoordinates
  rw [standardDiagonalInverseBranch_inv (I := I) g hEnorm p]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem normalChartCenterOfMassEquationWithBranch_cdAt
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (B : DiagonalInverseBranch (I := I) g hEnorm p)
    {ι : Type} [Fintype ι] (z₀ : E) (params₀ : (ι → ℝ) × (ι → E))
    (n : ℕ∞)
    (hchz : ContMDiffAt 𝓘(ℝ, E) I n
      (fun z : E => (NormalCoordinates.normalChartAt (I := I) g p).symm z) z₀)
    (hchξ : ∀ i, ContMDiffAt 𝓘(ℝ, E) I n
      (fun ξ : E => (NormalCoordinates.normalChartAt (I := I) g p).symm ξ) (params₀.2 i))
    (hsm : ∀ i, ContMDiffAt (I.prod I) 𝓘(ℝ, E) n
      (fun yq : M × M => B.diagonalInverseCoordinates yq)
      ((NormalCoordinates.normalChartAt (I := I) g p).symm z₀,
        (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i))) :
    ContDiffAt ℝ n
      (fun w : E × ((ι → ℝ) × (ι → E)) =>
        normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B w.1 w.2) (z₀, params₀) := by
  unfold normalChartCenterOfMassEquationWithBranch
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.fun_smul
  · fun_prop
  · rw [← contMDiffAt_iff_contDiffAt]
    have hfst : ContMDiffAt 𝓘(ℝ, E × ((ι → ℝ) × (ι → E))) 𝓘(ℝ, E) n
        (fun w : E × ((ι → ℝ) × (ι → E)) => w.1) (z₀, params₀) := by
      rw [contMDiffAt_iff_contDiffAt]
      fun_prop
    have hproj : ContMDiffAt 𝓘(ℝ, E × ((ι → ℝ) × (ι → E))) 𝓘(ℝ, E) n
        (fun w : E × ((ι → ℝ) × (ι → E)) => w.2.2 i) (z₀, params₀) := by
      rw [contMDiffAt_iff_contDiffAt]
      fun_prop
    have hinner : ContMDiffAt
        𝓘(ℝ, E × ((ι → ℝ) × (ι → E))) (I.prod I) n
        (fun w : E × ((ι → ℝ) × (ι → E)) =>
          ((NormalCoordinates.normalChartAt (I := I) g p).symm w.1,
            (NormalCoordinates.normalChartAt (I := I) g p).symm (w.2.2 i))) (z₀, params₀) :=
      ContMDiffAt.prodMk (ContMDiffAt.comp (z₀, params₀) hchz hfst)
        (ContMDiffAt.comp (z₀, params₀) (hchξ i) hproj)
    have hcomp : ContMDiffAt
        𝓘(ℝ, E × ((ι → ℝ) × (ι → E))) 𝓘(ℝ, E) n
        (fun w : E × ((ι → ℝ) × (ι → E)) =>
          B.diagonalInverseCoordinates
            ((NormalCoordinates.normalChartAt (I := I) g p).symm w.1,
              (NormalCoordinates.normalChartAt (I := I) g p).symm (w.2.2 i)))
        (z₀, params₀) :=
      ContMDiffAt.comp
        (I := 𝓘(ℝ, E × ((ι → ℝ) × (ι → E))))
        (I' := I.prod I) (I'' := 𝓘(ℝ, E))
        (f := fun w : E × ((ι → ℝ) × (ι → E)) =>
          ((NormalCoordinates.normalChartAt (I := I) g p).symm w.1,
            (NormalCoordinates.normalChartAt (I := I) g p).symm (w.2.2 i)))
        (g := fun yq : M × M => B.diagonalInverseCoordinates yq)
        (z₀, params₀) (hsm i) hinner
    exact hcomp

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem weighted_diagonalInverseCoordinates_sum_eq
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (B : DiagonalInverseBranch (I := I) g hEnorm p)
    {ι : Type} [Fintype ι] (μ : ι → ℝ) (y : M) (qs : ι → M)
    (hy : y ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (hpt : ∀ i, B.inv (y, qs i) =
      (⟨y, (tangentSpaceModelContinuousLinearEquiv (I := I) y).symm
        (NormalCoordinates.normalChartAt (I := I) g y (qs i) : E)⟩ : TangentBundle I M)) :
    (∑ i, μ i • B.diagonalInverseCoordinates (y, qs i)) =
      (trivializationAt E (TangentSpace I) p).continuousLinearEquivAt ℝ y hy
        ((tangentSpaceModelContinuousLinearEquiv (I := I) y).symm
          (∑ i, μ i • (NormalCoordinates.normalChartAt (I := I) g y (qs i) : E))) := by
  have hterm : ∀ i, B.diagonalInverseCoordinates (y, qs i) =
      (trivializationAt E (TangentSpace I) p).continuousLinearEquivAt ℝ y hy
        ((tangentSpaceModelContinuousLinearEquiv (I := I) y).symm
          (NormalCoordinates.normalChartAt (I := I) g y (qs i) : E)) := by
    intro i
    unfold DiagonalInverseBranch.diagonalInverseCoordinates
    rw [hpt i]
    exact congrArg Prod.snd
      ((trivializationAt E (TangentSpace I) p).apply_eq_prod_continuousLinearEquivAt ℝ y hy _)
  simp_rw [hterm]
  rw [map_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => by
    rw [map_smul, map_smul])

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem weighted_diagonalInverseCoordinates_sum_eq_zero_iff
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (B : DiagonalInverseBranch (I := I) g hEnorm p)
    {ι : Type} [Fintype ι] (μ : ι → ℝ) (y : M) (qs : ι → M)
    (hy : y ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (hpt : ∀ i, B.inv (y, qs i) =
      (⟨y, (tangentSpaceModelContinuousLinearEquiv (I := I) y).symm
        (NormalCoordinates.normalChartAt (I := I) g y (qs i) : E)⟩ : TangentBundle I M)) :
    (∑ i, μ i • B.diagonalInverseCoordinates (y, qs i)) = 0 ↔
      (∑ i, μ i • (NormalCoordinates.normalChartAt (I := I) g y (qs i) : E)) = 0 := by
  rw [weighted_diagonalInverseCoordinates_sum_eq (I := I) g hEnorm p B μ y qs hy hpt]
  rw [(trivializationAt E (TangentSpace I) p).continuousLinearEquivAt ℝ y hy |>.map_eq_zero_iff]
  exact (tangentSpaceModelContinuousLinearEquiv (I := I) y).symm.map_eq_zero_iff

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem normalChartCenterOfMassEquationWithBranch_implicitFunction_hasStrictFDerivAt
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (B : DiagonalInverseBranch (I := I) g hEnorm p)
    {ι : Type} [Fintype ι] (z₀ : E) (params₀ : (ι → ℝ) × (ι → E))
    (hchz : ContMDiffAt 𝓘(ℝ, E) I 1
      (fun z : E => (NormalCoordinates.normalChartAt (I := I) g p).symm z) z₀)
    (hchξ : ∀ i, ContMDiffAt 𝓘(ℝ, E) I 1
      (fun ξ : E => (NormalCoordinates.normalChartAt (I := I) g p).symm ξ) (params₀.2 i))
    (hsm : ∀ i, ContMDiffAt (I.prod I) 𝓘(ℝ, E) 1
      (fun yq : M × M => B.diagonalInverseCoordinates yq)
      ((NormalCoordinates.normalChartAt (I := I) g p).symm z₀,
        (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i)))
    (hinv : ∃ L : E ≃L[ℝ] E,
      HasFDerivAt (fun z : E => normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B z params₀)
        (L : E →L[ℝ] E) z₀)
    (hzero : normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B z₀ params₀ = 0) :
    ∃ (f : ((ι → ℝ) × (ι → E)) → E)
      (Df : ((ι → ℝ) × (ι → E)) →L[ℝ] E),
      f params₀ = z₀ ∧ HasStrictFDerivAt f Df params₀ ∧
        (∀ᶠ params in nhds params₀,
          normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B (f params) params = 0) ∧
        (∀ᶠ zp in nhds (z₀, params₀),
          normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B zp.1 zp.2 = 0 → zp.1 = f zp.2) := by
  have hjoint : HasStrictFDerivAt
      (fun w : E × ((ι → ℝ) × (ι → E)) =>
        normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B w.1 w.2)
      (fderiv ℝ (fun w : E × ((ι → ℝ) × (ι → E)) =>
        normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B w.1 w.2) (z₀, params₀))
      (z₀, params₀) :=
    (normalChartCenterOfMassEquationWithBranch_cdAt (I := I) g hEnorm p B z₀ params₀ 1 hchz hchξ hsm).hasStrictFDerivAt_fderiv
      one_ne_zero
  exact implicitSolution_hasStrictFDerivAt
    (fun z params => normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B z params)
    z₀ params₀ _ hjoint hinv hzero

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem normalChartCenterOfMassEquationWithBranch_implicitFunction_contDiffAt
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (B : DiagonalInverseBranch (I := I) g hEnorm p)
    {ι : Type} [Fintype ι] (z₀ : E) (params₀ : (ι → ℝ) × (ι → E))
    (n : ℕ) (hn : 1 ≤ n)
    (hchz : ContMDiffAt 𝓘(ℝ, E) I (n : ℕ∞)
      (fun z : E => (NormalCoordinates.normalChartAt (I := I) g p).symm z) z₀)
    (hchξ : ∀ i, ContMDiffAt 𝓘(ℝ, E) I (n : ℕ∞)
      (fun ξ : E => (NormalCoordinates.normalChartAt (I := I) g p).symm ξ) (params₀.2 i))
    (hsm : ∀ i, ContMDiffAt (I.prod I) 𝓘(ℝ, E) (n : ℕ∞)
      (fun yq : M × M => B.diagonalInverseCoordinates yq)
      ((NormalCoordinates.normalChartAt (I := I) g p).symm z₀,
        (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i)))
    (hinv : ∃ L : E ≃L[ℝ] E,
      HasFDerivAt (fun z : E => normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B z params₀)
        (L : E →L[ℝ] E) z₀)
    (hzero : normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B z₀ params₀ = 0) :
    ∃ f : ((ι → ℝ) × (ι → E)) → E,
      f params₀ = z₀ ∧ ContDiffAt ℝ (n : ℕ∞) f params₀ ∧
        (∀ᶠ params in nhds params₀,
          normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B (f params) params = 0) ∧
        (∀ᶠ zp in nhds (z₀, params₀),
          normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B zp.1 zp.2 = 0 → zp.1 = f zp.2) := by
  have hjoint : ContDiffAt ℝ (n : ℕ∞)
      (fun w : E × ((ι → ℝ) × (ι → E)) =>
        normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B w.1 w.2) (z₀, params₀) :=
    normalChartCenterOfMassEquationWithBranch_cdAt (I := I) g hEnorm p B z₀ params₀ n hchz hchξ hsm
  exact implicitSolution_contDiffAt
    (fun z params => normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B z params)
    z₀ params₀ n hn hjoint hinv hzero

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem weighted_trivialized_diagExpInv_sum_eq
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) {ι : Type} [Fintype ι] (μ : ι → ℝ) (y : M) (qs : ι → M)
    (hy : y ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (hpt : ∀ i, diagExpInv (I := I) g hEnorm p (y, qs i)
      = (⟨y, (tangentSpaceModelContinuousLinearEquiv (I := I) y).symm
          (NormalCoordinates.normalChartAt (I := I) g y (qs i) : E)⟩ : TangentBundle I M)) :
    (∑ i, μ i • (trivializationAt E (TangentSpace I) p
        (diagExpInv (I := I) g hEnorm p (y, qs i))).2)
      = (trivializationAt E (TangentSpace I) p).continuousLinearEquivAt ℝ y hy
          ((tangentSpaceModelContinuousLinearEquiv (I := I) y).symm
            (∑ i, μ i • (NormalCoordinates.normalChartAt (I := I) g y (qs i) : E))) := by
  have hterm : ∀ i, (trivializationAt E (TangentSpace I) p
      (diagExpInv (I := I) g hEnorm p (y, qs i))).2
      = (trivializationAt E (TangentSpace I) p).continuousLinearEquivAt ℝ y hy
          ((tangentSpaceModelContinuousLinearEquiv (I := I) y).symm
            (NormalCoordinates.normalChartAt (I := I) g y (qs i) : E)) := by
    intro i
    rw [hpt i]
    exact congrArg Prod.snd
      ((trivializationAt E (TangentSpace I) p).apply_eq_prod_continuousLinearEquivAt ℝ y hy _)
  simp_rw [hterm]
  rw [map_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => by
    rw [map_smul, map_smul])

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem weighted_trivialized_diagExpInv_sum_eq_zero_iff
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) {ι : Type} [Fintype ι] (μ : ι → ℝ) (y : M) (qs : ι → M)
    (hy : y ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (hpt : ∀ i, diagExpInv (I := I) g hEnorm p (y, qs i)
      = (⟨y, (tangentSpaceModelContinuousLinearEquiv (I := I) y).symm
          (NormalCoordinates.normalChartAt (I := I) g y (qs i) : E)⟩ : TangentBundle I M)) :
    (∑ i, μ i • (trivializationAt E (TangentSpace I) p
        (diagExpInv (I := I) g hEnorm p (y, qs i))).2) = 0
      ↔ (∑ i, μ i • (NormalCoordinates.normalChartAt (I := I) g y (qs i) : E)) = 0 := by
  rw [weighted_trivialized_diagExpInv_sum_eq (I := I) g hEnorm p μ y qs hy hpt]
  rw [(trivializationAt E (TangentSpace I) p).continuousLinearEquivAt ℝ y hy |>.map_eq_zero_iff]
  exact (tangentSpaceModelContinuousLinearEquiv (I := I) y).symm.map_eq_zero_iff

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem normalChartCenterOfMassEquationStandard_contDiffAt
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) {ι : Type} [Fintype ι] (z₀ : E) (params₀ : (ι → ℝ) × (ι → E))
    (hchz : ContMDiffAt 𝓘(ℝ, E) I 1
      (fun z : E => (NormalCoordinates.normalChartAt (I := I) g p).symm z) z₀)
    (hchξ : ∀ i, ContMDiffAt 𝓘(ℝ, E) I 1
      (fun ξ : E => (NormalCoordinates.normalChartAt (I := I) g p).symm ξ) (params₀.2 i))
    (hsm : ∀ i, ContMDiffAt (I.prod I) 𝓘(ℝ, E) 1
      (fun yq : M × M => (trivializationAt E (TangentSpace I) p
        (diagExpInv (I := I) g hEnorm p yq)).2)
      ((NormalCoordinates.normalChartAt (I := I) g p).symm z₀,
        (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i))) :
    ContDiffAt ℝ 1
      (fun w : E × ((ι → ℝ) × (ι → E)) => normalChartCenterOfMassEquationStandard (I := I) g hEnorm p w.1 w.2)
        (z₀, params₀) := by
  unfold normalChartCenterOfMassEquationStandard
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.fun_smul
  · fun_prop
  · rw [← contMDiffAt_iff_contDiffAt]
    have hfst : ContMDiffAt 𝓘(ℝ, E × ((ι → ℝ) × (ι → E))) 𝓘(ℝ, E) 1
        (fun w : E × ((ι → ℝ) × (ι → E)) => w.1) (z₀, params₀) := by
      rw [contMDiffAt_iff_contDiffAt]; fun_prop
    have hproj : ContMDiffAt 𝓘(ℝ, E × ((ι → ℝ) × (ι → E))) 𝓘(ℝ, E) 1
        (fun w : E × ((ι → ℝ) × (ι → E)) => w.2.2 i) (z₀, params₀) := by
      rw [contMDiffAt_iff_contDiffAt]; fun_prop
    have hinner : ContMDiffAt 𝓘(ℝ, E × ((ι → ℝ) × (ι → E))) (I.prod I) 1
        (fun w : E × ((ι → ℝ) × (ι → E)) =>
          ((NormalCoordinates.normalChartAt (I := I) g p).symm w.1,
            (NormalCoordinates.normalChartAt (I := I) g p).symm (w.2.2 i))) (z₀, params₀) :=
      ContMDiffAt.prodMk (ContMDiffAt.comp (z₀, params₀) hchz hfst)
        (ContMDiffAt.comp (z₀, params₀) (hchξ i) hproj)
    have hcomp := (hsm i).comp (z₀, params₀) hinner
    exact hcomp

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem normalChartCenterOfMassEquationStandard_contDiffAt_order
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) {ι : Type} [Fintype ι] (z₀ : E) (params₀ : (ι → ℝ) × (ι → E)) (n : ℕ)
    (hchz : ContMDiffAt 𝓘(ℝ, E) I (n : ℕ∞)
      (fun z : E => (NormalCoordinates.normalChartAt (I := I) g p).symm z) z₀)
    (hchξ : ∀ i, ContMDiffAt 𝓘(ℝ, E) I (n : ℕ∞)
      (fun ξ : E => (NormalCoordinates.normalChartAt (I := I) g p).symm ξ) (params₀.2 i))
    (hsm : ∀ i, ContMDiffAt (I.prod I) 𝓘(ℝ, E) (n : ℕ∞)
      (fun yq : M × M => (trivializationAt E (TangentSpace I) p
        (diagExpInv (I := I) g hEnorm p yq)).2)
      ((NormalCoordinates.normalChartAt (I := I) g p).symm z₀,
        (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i))) :
    ContDiffAt ℝ (n : ℕ∞)
      (fun w : E × ((ι → ℝ) × (ι → E)) => normalChartCenterOfMassEquationStandard (I := I) g hEnorm p w.1 w.2)
      (z₀, params₀) := by
  unfold normalChartCenterOfMassEquationStandard
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.fun_smul
  · fun_prop
  · rw [← contMDiffAt_iff_contDiffAt]
    have hfst : ContMDiffAt 𝓘(ℝ, E × ((ι → ℝ) × (ι → E))) 𝓘(ℝ, E) (n : ℕ∞)
        (fun w : E × ((ι → ℝ) × (ι → E)) => w.1) (z₀, params₀) := by
      rw [contMDiffAt_iff_contDiffAt]; fun_prop
    have hproj : ContMDiffAt 𝓘(ℝ, E × ((ι → ℝ) × (ι → E))) 𝓘(ℝ, E) (n : ℕ∞)
        (fun w : E × ((ι → ℝ) × (ι → E)) => w.2.2 i) (z₀, params₀) := by
      rw [contMDiffAt_iff_contDiffAt]; fun_prop
    have hinner : ContMDiffAt 𝓘(ℝ, E × ((ι → ℝ) × (ι → E))) (I.prod I) (n : ℕ∞)
        (fun w : E × ((ι → ℝ) × (ι → E)) =>
          ((NormalCoordinates.normalChartAt (I := I) g p).symm w.1,
            (NormalCoordinates.normalChartAt (I := I) g p).symm (w.2.2 i))) (z₀, params₀) :=
      ContMDiffAt.prodMk (ContMDiffAt.comp (z₀, params₀) hchz hfst)
        (ContMDiffAt.comp (z₀, params₀) (hchξ i) hproj)
    have hcomp := (hsm i).comp (z₀, params₀) hinner
    exact hcomp

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem normalChartCenterOfMassEquationStandard_implicitFunction_hasStrictFDerivAt
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) {ι : Type} [Fintype ι] (z₀ : E) (params₀ : (ι → ℝ) × (ι → E))
    (hchz : ContMDiffAt 𝓘(ℝ, E) I 1
      (fun z : E => (NormalCoordinates.normalChartAt (I := I) g p).symm z) z₀)
    (hchξ : ∀ i, ContMDiffAt 𝓘(ℝ, E) I 1
      (fun ξ : E => (NormalCoordinates.normalChartAt (I := I) g p).symm ξ) (params₀.2 i))
    (hsm : ∀ i, ContMDiffAt (I.prod I) 𝓘(ℝ, E) 1
      (fun yq : M × M => (trivializationAt E (TangentSpace I) p
        (diagExpInv (I := I) g hEnorm p yq)).2)
      ((NormalCoordinates.normalChartAt (I := I) g p).symm z₀,
        (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i)))
    (hinv' : ∃ L : E ≃L[ℝ] E,
      HasFDerivAt (fun z : E => normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z params₀) (L : E →L[ℝ] E) z₀)
    (hz₀' : normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z₀ params₀ = 0) :
    ∃ (f : ((ι → ℝ) × (ι → E)) → E) (Df : ((ι → ℝ) × (ι → E)) →L[ℝ] E),
      f params₀ = z₀ ∧ HasStrictFDerivAt f Df params₀ ∧
        (∀ᶠ params in nhds params₀, normalChartCenterOfMassEquationStandard (I := I) g hEnorm p (f params) params = 0) ∧
        (∀ᶠ zp in nhds (z₀, params₀),
          normalChartCenterOfMassEquationStandard (I := I) g hEnorm p zp.1 zp.2 = 0 → zp.1 = f zp.2) := by
  have hjoint' : HasStrictFDerivAt
      (fun w : E × ((ι → ℝ) × (ι → E)) => normalChartCenterOfMassEquationStandard (I := I) g hEnorm p w.1 w.2)
      (fderiv ℝ (fun w : E × ((ι → ℝ) × (ι → E)) => normalChartCenterOfMassEquationStandard (I := I) g hEnorm p w.1 w.2)
        (z₀, params₀)) (z₀, params₀) :=
    (normalChartCenterOfMassEquationStandard_contDiffAt (I := I) g hEnorm p z₀ params₀ hchz hchξ hsm).hasStrictFDerivAt_fderiv
      one_ne_zero
  exact implicitSolution_hasStrictFDerivAt
    (fun z params => normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z params) z₀ params₀ _ hjoint' hinv' hz₀'

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem normalChartCenterOfMassEquationStandard_implicitFunction_contDiffAt
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) {ι : Type} [Fintype ι] (z₀ : E) (params₀ : (ι → ℝ) × (ι → E)) (n : ℕ) (hn : 1 ≤ n)
    (hchz : ContMDiffAt 𝓘(ℝ, E) I (n : ℕ∞)
      (fun z : E => (NormalCoordinates.normalChartAt (I := I) g p).symm z) z₀)
    (hchξ : ∀ i, ContMDiffAt 𝓘(ℝ, E) I (n : ℕ∞)
      (fun ξ : E => (NormalCoordinates.normalChartAt (I := I) g p).symm ξ) (params₀.2 i))
    (hsm : ∀ i, ContMDiffAt (I.prod I) 𝓘(ℝ, E) (n : ℕ∞)
      (fun yq : M × M => (trivializationAt E (TangentSpace I) p
        (diagExpInv (I := I) g hEnorm p yq)).2)
      ((NormalCoordinates.normalChartAt (I := I) g p).symm z₀,
        (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i)))
    (hinv' : ∃ L : E ≃L[ℝ] E,
      HasFDerivAt (fun z : E => normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z params₀) (L : E →L[ℝ] E) z₀)
    (hz₀' : normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z₀ params₀ = 0) :
    ∃ f : ((ι → ℝ) × (ι → E)) → E,
      f params₀ = z₀ ∧ ContDiffAt ℝ (n : ℕ∞) f params₀ ∧
        (∀ᶠ params in nhds params₀, normalChartCenterOfMassEquationStandard (I := I) g hEnorm p (f params) params = 0) ∧
        (∀ᶠ zp in nhds (z₀, params₀),
          normalChartCenterOfMassEquationStandard (I := I) g hEnorm p zp.1 zp.2 = 0 → zp.1 = f zp.2) := by
  have hjoint_cd : ContDiffAt ℝ (n : ℕ∞)
      (fun w : E × ((ι → ℝ) × (ι → E)) => normalChartCenterOfMassEquationStandard (I := I) g hEnorm p w.1 w.2) (z₀, params₀) :=
    normalChartCenterOfMassEquationStandard_contDiffAt_order (I := I) g hEnorm p z₀ params₀ n hchz hchξ hsm
  exact implicitSolution_contDiffAt
    (fun z params => normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z params) z₀ params₀ n hn hjoint_cd hinv' hz₀'

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem centerB_hasStrict
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (B : DiagonalInverseBranch (I := I) g hEnorm p)
    {ι : Type} [Fintype ι] (z₀ : E) (params₀ : (ι → ℝ) × (ι → E))
    (hchz : ContMDiffAt 𝓘(ℝ, E) I 1
      (fun z : E => (NormalCoordinates.normalChartAt (I := I) g p).symm z) z₀)
    (hchξ : ∀ i, ContMDiffAt 𝓘(ℝ, E) I 1
      (fun ξ : E => (NormalCoordinates.normalChartAt (I := I) g p).symm ξ) (params₀.2 i))
    (hsm : ∀ i, ContMDiffAt (I.prod I) 𝓘(ℝ, E) 1
      (fun yq : M × M => B.diagonalInverseCoordinates yq)
      ((NormalCoordinates.normalChartAt (I := I) g p).symm z₀,
        (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i)))
    (hinv : ∃ L : E ≃L[ℝ] E,
      HasFDerivAt (fun z : E => normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B z params₀)
        (L : E →L[ℝ] E) z₀)
    (hzero : normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B z₀ params₀ = 0)
    (c : ((ι → ℝ) × (ι → E)) → M)
    (hc_solves : ∀ᶠ params in nhds params₀,
      normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B
        (NormalCoordinates.normalChartAt (I := I) g p (c params)) params = 0)
    (hc_cont : Filter.Tendsto
      (fun params => (NormalCoordinates.normalChartAt (I := I) g p (c params) : E))
      (nhds params₀) (nhds z₀)) :
    ∃ Df : ((ι → ℝ) × (ι → E)) →L[ℝ] E,
      HasStrictFDerivAt
        (fun params => (NormalCoordinates.normalChartAt (I := I) g p
          (c params) : E)) Df params₀ := by
  obtain ⟨f, Df, hf0, hfderiv, hsolves, huniq⟩ :=
    normalChartCenterOfMassEquationWithBranch_implicitFunction_hasStrictFDerivAt (I := I) g hEnorm p B z₀ params₀ hchz hchξ hsm hinv hzero
  refine ⟨Df, ?_⟩
  have huniq' := (hc_cont.prodMk_nhds Filter.tendsto_id).eventually huniq
  have hid : (fun params => (NormalCoordinates.normalChartAt (I := I) g p (c params) : E))
      =ᶠ[nhds params₀] f := by
    filter_upwards [huniq', hc_solves] with params hu hs
    exact hu hs
  exact hfderiv.congr_of_eventuallyEq hid.symm

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem centerB_contDiff
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (B : DiagonalInverseBranch (I := I) g hEnorm p)
    {ι : Type} [Fintype ι] (z₀ : E) (params₀ : (ι → ℝ) × (ι → E))
    (n : ℕ) (hn : 1 ≤ n)
    (hchz : ContMDiffAt 𝓘(ℝ, E) I (n : ℕ∞)
      (fun z : E => (NormalCoordinates.normalChartAt (I := I) g p).symm z) z₀)
    (hchξ : ∀ i, ContMDiffAt 𝓘(ℝ, E) I (n : ℕ∞)
      (fun ξ : E => (NormalCoordinates.normalChartAt (I := I) g p).symm ξ) (params₀.2 i))
    (hsm : ∀ i, ContMDiffAt (I.prod I) 𝓘(ℝ, E) (n : ℕ∞)
      (fun yq : M × M => B.diagonalInverseCoordinates yq)
      ((NormalCoordinates.normalChartAt (I := I) g p).symm z₀,
        (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i)))
    (hinv : ∃ L : E ≃L[ℝ] E,
      HasFDerivAt (fun z : E => normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B z params₀)
        (L : E →L[ℝ] E) z₀)
    (hzero : normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B z₀ params₀ = 0)
    (c : ((ι → ℝ) × (ι → E)) → M)
    (hc_solves : ∀ᶠ params in nhds params₀,
      normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B
        (NormalCoordinates.normalChartAt (I := I) g p (c params)) params = 0)
    (hc_cont : Filter.Tendsto
      (fun params => (NormalCoordinates.normalChartAt (I := I) g p (c params) : E))
      (nhds params₀) (nhds z₀)) :
    ContDiffAt ℝ (n : ℕ∞)
      (fun params => (NormalCoordinates.normalChartAt (I := I) g p (c params) : E)) params₀ := by
  obtain ⟨f, hf0, hfcd, hsolves, huniq⟩ :=
    normalChartCenterOfMassEquationWithBranch_implicitFunction_contDiffAt (I := I) g hEnorm p B z₀ params₀ n hn hchz hchξ hsm hinv hzero
  have huniq' := (hc_cont.prodMk_nhds Filter.tendsto_id).eventually huniq
  have hid : (fun params => (NormalCoordinates.normalChartAt (I := I) g p (c params) : E))
      =ᶠ[nhds params₀] f := by
    filter_upwards [huniq', hc_solves] with params hu hs
    exact hu hs
  exact hfcd.congr_of_eventuallyEq hid

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem center_hasStrictFDerivAt
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) {ι : Type} [Fintype ι] (z₀ : E) (params₀ : (ι → ℝ) × (ι → E))
    (hchz : ContMDiffAt 𝓘(ℝ, E) I 1
      (fun z : E => (NormalCoordinates.normalChartAt (I := I) g p).symm z) z₀)
    (hchξ : ∀ i, ContMDiffAt 𝓘(ℝ, E) I 1
      (fun ξ : E => (NormalCoordinates.normalChartAt (I := I) g p).symm ξ) (params₀.2 i))
    (hsm : ∀ i, ContMDiffAt (I.prod I) 𝓘(ℝ, E) 1
      (fun yq : M × M => (trivializationAt E (TangentSpace I) p
        (diagExpInv (I := I) g hEnorm p yq)).2)
      ((NormalCoordinates.normalChartAt (I := I) g p).symm z₀,
        (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i)))
    (hinv' : ∃ L : E ≃L[ℝ] E,
      HasFDerivAt (fun z : E => normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z params₀) (L : E →L[ℝ] E) z₀)
    (hz₀' : normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z₀ params₀ = 0)
    (c : ((ι → ℝ) × (ι → E)) → M)
    (hc_solves : ∀ᶠ params in nhds params₀,
      normalChartCenterOfMassEquationStandard (I := I) g hEnorm p
        (NormalCoordinates.normalChartAt (I := I) g p (c params)) params = 0)
    (hc_cont : Filter.Tendsto
      (fun params => (NormalCoordinates.normalChartAt (I := I) g p (c params) : E))
      (nhds params₀) (nhds z₀)) :
    ∃ Df : ((ι → ℝ) × (ι → E)) →L[ℝ] E,
      HasStrictFDerivAt
        (fun params => (NormalCoordinates.normalChartAt (I := I) g p
          (c params) : E)) Df params₀ := by
  obtain ⟨f, Df, hf0, hfderiv, hsolves, huniq⟩ :=
    normalChartCenterOfMassEquationStandard_implicitFunction_hasStrictFDerivAt (I := I) g hEnorm p z₀ params₀ hchz hchξ hsm hinv' hz₀'
  refine ⟨Df, ?_⟩
  have huniq' := (hc_cont.prodMk_nhds Filter.tendsto_id).eventually huniq
  have hid : (fun params => (NormalCoordinates.normalChartAt (I := I) g p (c params) : E))
      =ᶠ[nhds params₀] f := by
    filter_upwards [huniq', hc_solves] with params hu hs
    exact hu hs
  exact hfderiv.congr_of_eventuallyEq hid.symm

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem center_contDiffAt
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) {ι : Type} [Fintype ι] (z₀ : E) (params₀ : (ι → ℝ) × (ι → E)) (n : ℕ) (hn : 1 ≤ n)
    (hchz : ContMDiffAt 𝓘(ℝ, E) I (n : ℕ∞)
      (fun z : E => (NormalCoordinates.normalChartAt (I := I) g p).symm z) z₀)
    (hchξ : ∀ i, ContMDiffAt 𝓘(ℝ, E) I (n : ℕ∞)
      (fun ξ : E => (NormalCoordinates.normalChartAt (I := I) g p).symm ξ) (params₀.2 i))
    (hsm : ∀ i, ContMDiffAt (I.prod I) 𝓘(ℝ, E) (n : ℕ∞)
      (fun yq : M × M => (trivializationAt E (TangentSpace I) p
        (diagExpInv (I := I) g hEnorm p yq)).2)
      ((NormalCoordinates.normalChartAt (I := I) g p).symm z₀,
        (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i)))
    (hinv' : ∃ L : E ≃L[ℝ] E,
      HasFDerivAt (fun z : E => normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z params₀) (L : E →L[ℝ] E) z₀)
    (hz₀' : normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z₀ params₀ = 0)
    (c : ((ι → ℝ) × (ι → E)) → M)
    (hc_solves : ∀ᶠ params in nhds params₀,
      normalChartCenterOfMassEquationStandard (I := I) g hEnorm p
        (NormalCoordinates.normalChartAt (I := I) g p (c params)) params = 0)
    (hc_cont : Filter.Tendsto
      (fun params => (NormalCoordinates.normalChartAt (I := I) g p (c params) : E))
      (nhds params₀) (nhds z₀)) :
    ContDiffAt ℝ (n : ℕ∞)
      (fun params => (NormalCoordinates.normalChartAt (I := I) g p (c params) : E)) params₀ := by
  obtain ⟨f, hf0, hfcd, hsolves, huniq⟩ :=
    normalChartCenterOfMassEquationStandard_implicitFunction_contDiffAt (I := I) g hEnorm p z₀ params₀ n hn hchz hchξ hsm hinv' hz₀'
  have huniq' := (hc_cont.prodMk_nhds Filter.tendsto_id).eventually huniq
  have hid : (fun params => (NormalCoordinates.normalChartAt (I := I) g p (c params) : E))
      =ᶠ[nhds params₀] f := by
    filter_upwards [huniq', hc_solves] with params hu hs
    exact hu hs
  exact hfcd.congr_of_eventuallyEq hid

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem centerOfMass_hasStrictFDerivAt
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) {ι : Type} [Fintype ι] (z₀ : E) (params₀ : (ι → ℝ) × (ι → E))
    (join : M → M → ℝ → M) (r : ℝ)
    (H : ∀ params : (ι → ℝ) × (ι → E),
      CenterOfMassConditions (I := I) g params.1
        (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i)) join p r)
    (hchz : ContMDiffAt 𝓘(ℝ, E) I 1
      (fun z : E => (NormalCoordinates.normalChartAt (I := I) g p).symm z) z₀)
    (hchξ : ∀ i, ContMDiffAt 𝓘(ℝ, E) I 1
      (fun ξ : E => (NormalCoordinates.normalChartAt (I := I) g p).symm ξ) (params₀.2 i))
    (hsm : ∀ i, ContMDiffAt (I.prod I) 𝓘(ℝ, E) 1
      (fun yq : M × M => (trivializationAt E (TangentSpace I) p
        (diagExpInv (I := I) g hEnorm p yq)).2)
      ((NormalCoordinates.normalChartAt (I := I) g p).symm z₀,
        (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i)))
    (hinv' : ∃ L : E ≃L[ℝ] E,
      HasFDerivAt (fun z : E => normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z params₀) (L : E →L[ℝ] E) z₀)
    (hz₀' : normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z₀ params₀ = 0)
    (hc_solves : ∀ᶠ params in nhds params₀,
      normalChartCenterOfMassEquationStandard (I := I) g hEnorm p
        (NormalCoordinates.normalChartAt (I := I) g p
          (centerOfMass (I := I) g params.1
            (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i))
            join p r (H params))) params = 0)
    (hc_cont : Filter.Tendsto
      (fun params => (NormalCoordinates.normalChartAt (I := I) g p
        (centerOfMass (I := I) g params.1
          (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i))
          join p r (H params)) : E))
      (nhds params₀) (nhds z₀)) :
    ∃ Df : ((ι → ℝ) × (ι → E)) →L[ℝ] E,
      HasStrictFDerivAt
        (fun params => (NormalCoordinates.normalChartAt (I := I) g p
          (centerOfMass (I := I) g params.1
            (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i))
            join p r (H params)) : E)) Df params₀ :=
  center_hasStrictFDerivAt (I := I) g hEnorm p z₀ params₀ hchz hchξ hsm hinv' hz₀'
    (fun params => centerOfMass (I := I) g params.1
      (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i)) join p r
        (H params))
    hc_solves hc_cont

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem centerOfMass_contDiffAt
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) {ι : Type} [Fintype ι] (z₀ : E) (params₀ : (ι → ℝ) × (ι → E)) (n : ℕ) (hn : 1 ≤ n)
    (join : M → M → ℝ → M) (r : ℝ)
    (H : ∀ params : (ι → ℝ) × (ι → E),
      CenterOfMassConditions (I := I) g params.1
        (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i)) join p r)
    (hchz : ContMDiffAt 𝓘(ℝ, E) I (n : ℕ∞)
      (fun z : E => (NormalCoordinates.normalChartAt (I := I) g p).symm z) z₀)
    (hchξ : ∀ i, ContMDiffAt 𝓘(ℝ, E) I (n : ℕ∞)
      (fun ξ : E => (NormalCoordinates.normalChartAt (I := I) g p).symm ξ) (params₀.2 i))
    (hsm : ∀ i, ContMDiffAt (I.prod I) 𝓘(ℝ, E) (n : ℕ∞)
      (fun yq : M × M => (trivializationAt E (TangentSpace I) p
        (diagExpInv (I := I) g hEnorm p yq)).2)
      ((NormalCoordinates.normalChartAt (I := I) g p).symm z₀,
        (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i)))
    (hinv' : ∃ L : E ≃L[ℝ] E,
      HasFDerivAt (fun z : E => normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z params₀) (L : E →L[ℝ] E) z₀)
    (hz₀' : normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z₀ params₀ = 0)
    (hc_solves : ∀ᶠ params in nhds params₀,
      normalChartCenterOfMassEquationStandard (I := I) g hEnorm p
        (NormalCoordinates.normalChartAt (I := I) g p
          (centerOfMass (I := I) g params.1
            (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i))
            join p r (H params))) params = 0)
    (hc_cont : Filter.Tendsto
      (fun params => (NormalCoordinates.normalChartAt (I := I) g p
        (centerOfMass (I := I) g params.1
          (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i))
          join p r (H params)) : E))
      (nhds params₀) (nhds z₀)) :
    ContDiffAt ℝ (n : ℕ∞)
      (fun params => (NormalCoordinates.normalChartAt (I := I) g p
        (centerOfMass (I := I) g params.1
          (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i))
          join p r (H params)) : E)) params₀ :=
  center_contDiffAt (I := I) g hEnorm p z₀ params₀ n hn hchz hchξ hsm hinv' hz₀'
    (fun params => centerOfMass (I := I) g params.1
      (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i)) join p r
        (H params))
    hc_solves hc_cont

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M] in
omit [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem centerOfMassChart_cont
    (g : SmoothRiemannianMetric I M)
    (p : M) {ι : Type} [Fintype ι] (params₀ : (ι → ℝ) × (ι → E))
    (join : M → M → ℝ → M) (r : ℝ)
    (H : ∀ params : (ι → ℝ) × (ι → E),
      CenterOfMassConditions (I := I) g params.1
        (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i)) join p r)
    (hpts : Continuous (fun params : (ι → ℝ) × (ι → E) =>
      fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i)))
    (hsrc : centerOfMass (I := I) g params₀.1
        (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i)) join p r
        (H params₀) ∈ (NormalCoordinates.normalChartAt (I := I) g p).source) :
    Filter.Tendsto
      (fun params => (NormalCoordinates.normalChartAt (I := I) g p
        (centerOfMass (I := I) g params.1
          (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i)) join p r
          (H params)) : E))
      (nhds params₀)
      (nhds (NormalCoordinates.normalChartAt (I := I) g p
        (centerOfMass (I := I) g params₀.1
          (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i)) join p r
          (H params₀)))) := by
  have hcm := centerOfMass_cont (I := I) g (fun params : (ι → ℝ) × (ι → E) => params.1)
    (fun params => fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i))
    join p r params₀ H continuous_fst hpts
  have hchart : ContinuousAt (fun q : M => (NormalCoordinates.normalChartAt (I := I) g p q : E))
      (centerOfMass (I := I) g params₀.1
        (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i)) join p r
        (H params₀)) :=
    (NormalCoordinates.normalChartAt_contMDiffOn (I := I) g p).continuousOn.continuousAt
      ((NormalCoordinates.normalChartAt (I := I) g p).open_source.mem_nhds hsrc)
  exact hchart.tendsto.comp hcm

end DiagExpIdentification

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/Smoothness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/NormalCoordinates/ChartEquation.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Bundle Manifold Set
open scoped BigOperators ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [CompleteSpace E]
  [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M] [ConnectedSpace M] [T3Space M]
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

noncomputable def chartCenterOfMassEquation
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (w : TangentSpace I x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (p : M) (c : NormalBallChart (I := I) p)
    (B : DiagonalInverseBranch (I := I) g hEnorm p)
    {ι : Type} [Fintype ι] (z : E) (params : (ι → Real) × (ι → E)) : E :=
  ∑ i, params.1 i •
    B.chartDiagonalInverseCoordinates c (c.hom z, c.hom (params.2 i))

def HasCenterOfMassChartSolution
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (w : TangentSpace I x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (p : M) (c : NormalBallChart (I := I) p)
    (B : DiagonalInverseBranch (I := I) g hEnorm p)
    {ι : Type} [Fintype ι] (z : E)
    (params : (ι → Real) × (ι → E)) : Prop :=
  z ∈ Metric.ball (0 : E) c.radius ∧
    (∀ i, params.2 i ∈ Metric.ball (0 : E) c.radius) ∧
    (∀ i, (c.hom z, c.hom (params.2 i)) ∈ B.chartCoordinateDomain c) ∧
    chartCenterOfMassEquation (I := I) g hEnorm p c B z params = 0 ∧
    ∃ L : E ≃L[Real] E,
      HasFDerivAt
          (fun u : E => chartCenterOfMassEquation (I := I) g hEnorm p c B u params)
          (L : E →L[Real] E) z ∧
        ∃ (f : ((ι → Real) × (ι → E)) → E)
            (Df : ((ι → Real) × (ι → E)) →L[Real] E),
          f params = z ∧ HasStrictFDerivAt f Df params ∧
            (∀ᶠ params' in nhds params,
              chartCenterOfMassEquation (I := I) g hEnorm p c B
                (f params') params' = 0) ∧
            (∀ᶠ zp in nhds (z, params),
              chartCenterOfMassEquation (I := I) g hEnorm p c B zp.1 zp.2 = 0 →
                zp.1 = f zp.2)

omit [T2Space (TangentBundle I M)] [CompleteSpace E] [ConnectedSpace M]
    [T3Space M] in
theorem chartCenterOfMassEquation_zero_of_sum
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (w : TangentSpace I x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (p : M) (c : NormalBallChart (I := I) p)
    (B : DiagonalInverseBranch (I := I) g hEnorm p)
    {ι : Type} [Fintype ι] (z : E) (mu : ι → Real) (xi : ι → E)
    (hz : z ∈ Metric.ball (0 : E) c.radius)
    (hdom : ∀ i,
      (c.hom z, c.hom (xi i)) ∈ B.chartCoordinateDomain c)
    (hsum : ∑ i, mu i •
      (show TangentSpace I (c.hom z) from
        (B.inv (c.hom z, c.hom (xi i))).snd) = 0) :
    chartCenterOfMassEquation (I := I) g hEnorm p c B z (mu, xi) = 0 := by
  classical
  have hzTarget : c.hom z ∈ c.restrictBall.target := by
    have hmap := c.restrictBall.map_source hz
    simpa only [NormalBallChart.restrict_ball_apply] using hmap
  have hinvBase (i : ι) :
      B.inv (c.hom z, c.hom (xi i)) =
        (⟨c.hom z,
          (show TangentSpace I (c.hom z) from
            (B.inv (c.hom z, c.hom (xi i))).snd)⟩ :
          TangentBundle I M) := by
    refine Bundle.TotalSpace.ext (B.proj_eq (hdom i).1) ?_
    exact heq_of_eq rfl
  have hterm (i : ι) :
      B.chartDiagonalInverseCoordinates c (c.hom z, c.hom (xi i)) =
        mfderiv I (modelWithCornersSelf Real E) c.inv (c.hom z)
          (show TangentSpace I (c.hom z) from
            (B.inv (c.hom z, c.hom (xi i))).snd) := by
    unfold DiagonalInverseBranch.chartDiagonalInverseCoordinates
    rw [hinvBase i, c.tangentHome_symm_apply hzTarget]
  unfold chartCenterOfMassEquation
  have hlinear :
      ∑ i, mu i • B.chartDiagonalInverseCoordinates c (c.hom z, c.hom (xi i)) =
        mfderiv I (modelWithCornersSelf Real E) c.inv (c.hom z)
          (∑ i, mu i •
            (show TangentSpace I (c.hom z) from
              (B.inv (c.hom z, c.hom (xi i))).snd)) := by
    simp_rw [hterm]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact (map_smul _ (mu i) _).symm
  rw [hlinear, hsum, map_zero]
  rfl

omit [CompleteSpace E] [ConnectedSpace M] [T3Space M] in
omit [T2Space (TangentBundle I M)] in
theorem chartCenterOfMassEquation_cdAt
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (w : TangentSpace I x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (p : M) (c : NormalBallChart (I := I) p)
    (B : DiagonalInverseBranch (I := I) g hEnorm p)
    {ι : Type} [Fintype ι] (z₀ : E) (params₀ : (ι → Real) × (ι → E))
    (n : ℕ∞)
    (hz : z₀ ∈ Metric.ball (0 : E) c.radius)
    (hξ : ∀ i, params₀.2 i ∈ Metric.ball (0 : E) c.radius)
    (hdom : ∀ i,
      (c.hom z₀, c.hom (params₀.2 i)) ∈ B.chartCoordinateDomain c) :
    ContDiffAt Real n
      (fun w : E × ((ι → Real) × (ι → E)) =>
        chartCenterOfMassEquation (I := I) g hEnorm p c B w.1 w.2)
      (z₀, params₀) := by
  unfold chartCenterOfMassEquation
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.fun_smul
  · fun_prop
  · rw [← contMDiffAt_iff_contDiffAt]
    have hcenter : ContMDiffAt 𝓘(Real, E) I n c.hom z₀ :=
      (c.smooth_to z₀ hz).contMDiffAt
        (Metric.isOpen_ball.mem_nhds hz) |>.of_le (by simp)
    have hpoint : ContMDiffAt 𝓘(Real, E) I n c.hom (params₀.2 i) :=
      (c.smooth_to (params₀.2 i) (hξ i)).contMDiffAt
        (Metric.isOpen_ball.mem_nhds (hξ i)) |>.of_le (by simp)
    have hfst : ContMDiffAt
        𝓘(Real, E × ((ι → Real) × (ι → E))) 𝓘(Real, E) n
        (fun w : E × ((ι → Real) × (ι → E)) => w.1) (z₀, params₀) := by
      rw [contMDiffAt_iff_contDiffAt]
      fun_prop
    have hproj : ContMDiffAt
        𝓘(Real, E × ((ι → Real) × (ι → E))) 𝓘(Real, E) n
        (fun w : E × ((ι → Real) × (ι → E)) => w.2.2 i) (z₀, params₀) := by
      rw [contMDiffAt_iff_contDiffAt]
      fun_prop
    have hinner : ContMDiffAt
        𝓘(Real, E × ((ι → Real) × (ι → E))) (I.prod I) n
        (fun w : E × ((ι → Real) × (ι → E)) =>
          (c.hom w.1, c.hom (w.2.2 i))) (z₀, params₀) :=
      ContMDiffAt.prodMk (hcenter.comp (z₀, params₀) hfst)
        (hpoint.comp (z₀, params₀) hproj)
    have hread : ContMDiffAt (I.prod I) 𝓘(Real, E) n
        (B.chartDiagonalInverseCoordinates c) (c.hom z₀, c.hom (params₀.2 i)) :=
      ((B.chartDiagonalInverseCoordinates_properties c).2.2.1
        (c.hom z₀, c.hom (params₀.2 i)) (hdom i)).contMDiffAt
          ((B.chartDiagonalInverseCoordinates_properties c).1.mem_nhds (hdom i)) |>.of_le (by simp)
    have hcomp : ContMDiffAt
        𝓘(Real, E × ((ι → Real) × (ι → E))) 𝓘(Real, E) n
        (fun w : E × ((ι → Real) × (ι → E)) =>
          B.chartDiagonalInverseCoordinates c (c.hom w.1, c.hom (w.2.2 i))) (z₀, params₀) :=
      ContMDiffAt.comp
        (I := 𝓘(Real, E × ((ι → Real) × (ι → E))))
        (I' := I.prod I) (I'' := 𝓘(Real, E))
        (f := fun w : E × ((ι → Real) × (ι → E)) =>
          (c.hom w.1, c.hom (w.2.2 i)))
        (g := B.chartDiagonalInverseCoordinates c)
        (z₀, params₀) hread hinner
    exact hcomp

omit [CompleteSpace E] [ConnectedSpace M] [T3Space M]
  [T2Space (TangentBundle I M)] in
theorem chartCenterOfMassEquation_implicitFunction_hasStrictFDerivAt
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (w : TangentSpace I x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (p : M) (c : NormalBallChart (I := I) p)
    (B : DiagonalInverseBranch (I := I) g hEnorm p)
    {ι : Type} [Fintype ι] (z₀ : E) (params₀ : (ι → Real) × (ι → E))
    (hz : z₀ ∈ Metric.ball (0 : E) c.radius)
    (hξ : ∀ i, params₀.2 i ∈ Metric.ball (0 : E) c.radius)
    (hdom : ∀ i,
      (c.hom z₀, c.hom (params₀.2 i)) ∈ B.chartCoordinateDomain c)
    (hinv : ∃ L : E ≃L[Real] E,
      HasFDerivAt
        (fun z : E => chartCenterOfMassEquation (I := I) g hEnorm p c B z params₀)
        (L : E →L[Real] E) z₀)
    (hzero : chartCenterOfMassEquation (I := I) g hEnorm p c B z₀ params₀ = 0) :
    ∃ (f : ((ι → Real) × (ι → E)) → E)
      (Df : ((ι → Real) × (ι → E)) →L[Real] E),
      f params₀ = z₀ ∧ HasStrictFDerivAt f Df params₀ ∧
        (∀ᶠ params in nhds params₀,
          chartCenterOfMassEquation (I := I) g hEnorm p c B (f params) params = 0) ∧
        (∀ᶠ zp in nhds (z₀, params₀),
          chartCenterOfMassEquation (I := I) g hEnorm p c B zp.1 zp.2 = 0 →
            zp.1 = f zp.2) := by
  have hsmooth : ContDiffAt Real 1
      (fun w : E × ((ι → Real) × (ι → E)) =>
        chartCenterOfMassEquation (I := I) g hEnorm p c B w.1 w.2)
      (z₀, params₀) :=
    chartCenterOfMassEquation_cdAt (I := I) g hEnorm p c B z₀ params₀ 1 hz hξ hdom
  have hjoint : HasStrictFDerivAt
      (fun w : E × ((ι → Real) × (ι → E)) =>
        chartCenterOfMassEquation (I := I) g hEnorm p c B w.1 w.2)
      (fderiv Real (fun w : E × ((ι → Real) × (ι → E)) =>
        chartCenterOfMassEquation (I := I) g hEnorm p c B w.1 w.2) (z₀, params₀))
      (z₀, params₀) :=
    hsmooth.hasStrictFDerivAt_fderiv one_ne_zero
  exact implicitSolution_hasStrictFDerivAt
    (fun z params => chartCenterOfMassEquation (I := I) g hEnorm p c B z params)
    z₀ params₀ _ hjoint hinv hzero

omit [CompleteSpace E] [ConnectedSpace M] [T3Space M]
  [T2Space (TangentBundle I M)] in
theorem chartCenterOfMassEquation_implicitFunction_contDiffAt
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (w : TangentSpace I x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (p : M) (c : NormalBallChart (I := I) p)
    (B : DiagonalInverseBranch (I := I) g hEnorm p)
    {ι : Type} [Fintype ι] (z₀ : E) (params₀ : (ι → Real) × (ι → E))
    (n : Nat) (hn : 1 ≤ n)
    (hz : z₀ ∈ Metric.ball (0 : E) c.radius)
    (hξ : ∀ i, params₀.2 i ∈ Metric.ball (0 : E) c.radius)
    (hdom : ∀ i,
      (c.hom z₀, c.hom (params₀.2 i)) ∈ B.chartCoordinateDomain c)
    (hinv : ∃ L : E ≃L[Real] E,
      HasFDerivAt
        (fun z : E => chartCenterOfMassEquation (I := I) g hEnorm p c B z params₀)
        (L : E →L[Real] E) z₀)
    (hzero : chartCenterOfMassEquation (I := I) g hEnorm p c B z₀ params₀ = 0) :
    ∃ f : ((ι → Real) × (ι → E)) → E,
      f params₀ = z₀ ∧ ContDiffAt Real (n : ℕ∞) f params₀ ∧
        (∀ᶠ params in nhds params₀,
          chartCenterOfMassEquation (I := I) g hEnorm p c B (f params) params = 0) ∧
        (∀ᶠ zp in nhds (z₀, params₀),
          chartCenterOfMassEquation (I := I) g hEnorm p c B zp.1 zp.2 = 0 →
            zp.1 = f zp.2) := by
  have hjoint : ContDiffAt Real (n : ℕ∞)
      (fun w : E × ((ι → Real) × (ι → E)) =>
        chartCenterOfMassEquation (I := I) g hEnorm p c B w.1 w.2) (z₀, params₀) :=
    chartCenterOfMassEquation_cdAt (I := I) g hEnorm p c B z₀ params₀ n hz hξ hdom
  exact implicitSolution_contDiffAt
    (fun z params => chartCenterOfMassEquation (I := I) g hEnorm p c B z params)
    z₀ params₀ n hn hjoint hinv hzero

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/NormalCoordinates/ChartEquation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/DiagonalInverse/BranchScale.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Bundle Manifold Set TopologicalSpace
open scoped ContDiff Manifold NNReal Topology
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

omit [CompleteSpace E] in
theorem normal_branch_scale_lt
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    {a D c R : Real} (hD : 0 < D) (hc : c < a * D) :
    c * hd.lambda D R < a * hd.mu R := by
  rw [InjectivityRadiusDecay.lambda]
  calc
    c * (hd.mu R / D) = (c / D) * hd.mu R := by ring
    _ < a * hd.mu R :=
      mul_lt_mul_of_pos_right ((div_lt_iff₀ hD).2 hc) (hd.mu_pos R)

def HasControlledNormalBranch
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) (q : NNReal) (δ ρ : Real) : Prop := by
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  letI : SigmaCompactSpace Y.M := Y.sigmaCompact
  letI : T2Space Y.M := Y.t2
  letI : ConnectedSpace Y.M := hconn
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  letI : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  letI : T3Space Y.M := inferInstance
  letI : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
    Y.riemBundle (I := I)
  letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  letI : IsContinuousRiemannianBundle E
      (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle_cont (I := I)
  letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
  letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  exact ∃ hq : 0 < q,
    ∃ e : OpenPartialHomeomorph (E × E) (E × E),
      ∃ he : IsNormalDiag (I := I) Y hcomplete hconn x q δ e
          (c := c2RadiusNormalBallChart (I := I) Y x),
        NormalDiagFence (I := I) Y x q e
          (c := c2RadiusNormalBallChart (I := I) Y x) ∧
        (∀ w ∈ Metric.closedBall (0 : E × E) ρ,
          normalPair (I := I) Y x w ∈
            (IsNormalDiag.toBranch (I := I) Y hcomplete hconn x hq he).dom) ∧
        (∀ w ∈ Metric.closedBall (0 : E × E) δ,
          normalPair (I := I) Y x w ∈
            (IsNormalDiag.toBranch (I := I) Y hcomplete hconn x hq he).dom) ∧
        normalTanHome (I := I) Y x '' Metric.ball (0 : E × E) q =
          (IsNormalDiag.toBranch (I := I) Y hcomplete hconn x hq he).hom.source ∧
        normalPairHome (I := I) Y x '' e.target =
          (IsNormalDiag.toBranch (I := I) Y hcomplete hconn x hq he).dom ∧
        (∀ w ∈ e.target,
          (IsNormalDiag.toBranch (I := I) Y hcomplete hconn x hq he).inv
              (normalPair (I := I) Y x w) =
            normalTangent (I := I) Y x (e.symm w)) ∧
        (∀ w ∈ Metric.closedBall (0 : E × E) δ,
          (IsNormalDiag.toBranch (I := I) Y hcomplete hconn x hq he).inv
              (normalPair (I := I) Y x w) =
            normalTangent (I := I) Y x (e.symm w)) ∧
        ∃ η : NNReal, η < 1 / 24 ∧
          ApproximatesLinearOn
            (e.symm : E × E → E × E)
            ((PhaseFlow.freeDiagCLE (E := E)).symm :
              (E × E) →L[Real] (E × E)) e.target η

namespace HasControlledNormalBranch

theorem mono
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {q : NNReal} {δ ρ ρ' : Real}
    (h : HasControlledNormalBranch (I := I) Y hcomplete hconn x q δ ρ)
    (hρ : ρ' ≤ ρ) :
    HasControlledNormalBranch (I := I) Y hcomplete hconn x q δ ρ' := by
  dsimp only [HasControlledNormalBranch] at h ⊢
  rcases h with ⟨hq, e, he, hfence, hclosed, hδdom, htransport⟩
  refine ⟨hq, e, he, hfence, ?_, hδdom, htransport⟩
  intro w hw
  exact hclosed w (Metric.closedBall_subset_closedBall hρ hw)

theorem toDom
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {q : NNReal} {δ ρ : Real}
    (h : HasControlledNormalBranch (I := I) Y hcomplete hconn x q δ ρ) :
    HasNormalBranchDom (I := I) Y hcomplete hconn x q δ ρ := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  change ∃ hq : 0 < q,
    ∃ e : OpenPartialHomeomorph (E × E) (E × E),
      ∃ he : IsNormalDiag (I := I) Y hcomplete hconn x q δ e
          (c := c2RadiusNormalBallChart (I := I) Y x),
        NormalDiagFence (I := I) Y x q e
          (c := c2RadiusNormalBallChart (I := I) Y x) ∧
        (∀ w ∈ Metric.closedBall (0 : E × E) ρ,
          normalPair (I := I) Y x w ∈
            (IsNormalDiag.toBranch (I := I) Y hcomplete hconn x hq he).dom) ∧
        (∀ w ∈ Metric.closedBall (0 : E × E) δ,
          normalPair (I := I) Y x w ∈
            (IsNormalDiag.toBranch (I := I) Y hcomplete hconn x hq he).dom) ∧
        normalTanHome (I := I) Y x '' Metric.ball (0 : E × E) q =
            (IsNormalDiag.toBranch (I := I) Y hcomplete hconn x hq he).hom.source ∧
        normalPairHome (I := I) Y x '' e.target =
            (IsNormalDiag.toBranch (I := I) Y hcomplete hconn x hq he).dom ∧
        (∀ w ∈ e.target,
          (IsNormalDiag.toBranch (I := I) Y hcomplete hconn x hq he).inv
              (normalPair (I := I) Y x w) =
            normalTangent (I := I) Y x (e.symm w)) ∧
        (∀ w ∈ Metric.closedBall (0 : E × E) δ,
          (IsNormalDiag.toBranch (I := I) Y hcomplete hconn x hq he).inv
              (normalPair (I := I) Y x w) =
            normalTangent (I := I) Y x (e.symm w)) ∧
        ∃ η : NNReal, η < 1 / 24 ∧
          ApproximatesLinearOn
            (e.symm : E × E → E × E)
            ((PhaseFlow.freeDiagCLE (E := E)).symm :
              (E × E) →L[Real] (E × E)) e.target η at h
  rcases h with ⟨hq, e, he, _hfence, hclosed, _hδdom, _⟩
  exact ⟨hq, e, he, hclosed⟩

end HasControlledNormalBranch

theorem exists_normal_branch_control_scales
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    {hb : NormalCoordMetricBounds (I := I) X}
    (h : NormalRadiusProfile hd hb)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M) :
    let N : NNReal :=
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊
    let T : NNReal := N⁻¹
    ∃ aq aδ aρ : Real,
      0 < aq ∧ 0 < aδ ∧ 0 < aρ ∧
      ∀ R, 0 ≤ R →
        ∃ (q : NNReal) (δ : Real),
          0 < q ∧ 0 < δ ∧
          (q : Real) = aq * hd.mu R ∧
          aδ * hd.mu R ≤ δ ∧
          6 * (q : Real) < h.phaseRadius R ∧
          3 * hb.metricC 1 * (2 * (q : Real)) ^ 2 ≤
            (2 / 3 : Real) * (q : Real) ∧
          PhaseFlow.phaseErr (normalPhaseK hb (2 * q)) < T ∧
          N * (T - PhaseFlow.phaseErr (normalPhaseK hb (2 * q)))⁻¹ *
              PhaseFlow.phaseErr (normalPhaseK hb (2 * q)) < 1 / 24 ∧
          ∀ k (x : (X.obj k).M),
            hd.dist k x (X.obj k).basepoint ≤ R →
            HasControlledNormalBranch (I := I) (X.obj k) (hcomplete.complete k)
              (hconn k) x q δ (aρ * hd.mu R) := by
  obtain ⟨aq, aδ, haq, haδ, hscale⟩ := h.exists_phase_scale
  let aρ : Real := min aδ (aq / 2)
  have haρ : 0 < aρ := by
    dsimp only [aρ]
    exact lt_min haδ (div_pos haq (by norm_num))
  refine ⟨aq, aδ, aρ, haq, haδ, haρ, ?_⟩
  intro R hR
  obtain ⟨q, hqeq, hqWide, hqAcc, herr, hinvErr, hδlower⟩ := hscale R hR
  have hqReal : (0 : Real) < q := by
    rw [hqeq]
    exact mul_pos haq (hd.mu_pos R)
  have hq : 0 < q := by exact_mod_cast hqReal
  let δ : Real :=
    ((‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊⁻¹ -
      PhaseFlow.phaseErr (normalPhaseK hb (2 * q)) : NNReal) : Real) *
      ((q : Real) / 2)
  change aδ * hd.mu R ≤ δ at hδlower
  have hδ : 0 < δ :=
    (mul_pos haδ (hd.mu_pos R)).trans_le hδlower
  have hρ : 0 < aρ * hd.mu R := mul_pos haρ (hd.mu_pos R)
  have hρδ : aρ * hd.mu R ≤ δ := by
    exact (mul_le_mul_of_nonneg_right (min_le_left aδ (aq / 2))
      (hd.mu_nonneg R)).trans hδlower
  have hρq : aρ * hd.mu R < (q : Real) := by
    calc
      aρ * hd.mu R ≤ (aq / 2) * hd.mu R :=
        mul_le_mul_of_nonneg_right (min_le_right aδ (aq / 2)) (hd.mu_nonneg R)
      _ = (q : Real) / 2 := by rw [hqeq]; ring
      _ < (q : Real) := half_lt_self hqReal
  refine ⟨q, δ, hq, hδ, hqeq, hδlower, hqWide, hqAcc, herr, hinvErr, ?_⟩
  intro k x hx
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn k
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun y : (X.obj k).M => TangentSpace I y) :=
    (X.obj k).riemBundle (I := I)
  let : (y : (X.obj k).M) → InnerProductSpace Real (TangentSpace I y) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : (X.obj k).M => TangentSpace I y) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) (hcomplete.complete k)
  have hrMetric := h.phaseRadius_metric hx
  have hrQuarter := h.phaseRadius_exp hx
  obtain ⟨δ', e, hδ', hδ'eq, he, hfence, hinvApprox⟩ :=
    exists_normalDiagonal (I := I) hb k x (hcomplete.complete k) (hconn k)
      hrMetric hrQuarter q hq hqWide hqAcc herr
  have hδ'eq' : δ' = δ := by simpa only [δ] using hδ'eq
  subst δ'
  have hqPhase : (q : Real) < h.phaseRadius R := by
    nlinarith
  have hphaseFloor : h.phaseRadius R ≤ h.ratio * hd.mu R := by
    dsimp only [NormalRadiusProfile.phaseRadius]
    nlinarith [h.floor_pos R]
  have hqExp : (q : Real) <
      Geometry.Riemannian.expMapC2Radius (I := I) (X.obj k).metric x :=
    (hqPhase.trans_le hphaseFloor).trans_le (h.floor_le_exp hx)
  have hρExp : aρ * hd.mu R <
      Geometry.Riemannian.expMapC2Radius (I := I) (X.obj k).metric x :=
    hρq.trans hqExp
  have hclosed : ∀ w ∈ Metric.closedBall (0 : E × E) (aρ * hd.mu R),
      normalPair (I := I) (X.obj k) x w ∈
        (IsNormalDiag.toBranch (I := I) (X.obj k) (hcomplete.complete k)
          (hconn k) x hq he).dom := by
    intro w hw
    exact IsNormalDiag.pair_mem_of_closed (I := I) (X.obj k)
      (hcomplete.complete k) (hconn k) x hq he hw hqExp hρδ hρExp
  have htransport := IsNormalDiag.branch_coordinate_transport (I := I) (X.obj k)
    (hcomplete.complete k) (hconn k) x hq he hfence
  have heData := he
  change e.source = Metric.ball (0 : E × E) q ∧
    e 0 = 0 ∧
    ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
    Metric.closedBall (0 : E × E) δ ⊆ e.target ∧
    ContDiffOn Real ∞ e.symm e.target ∧
    ∀ z ∈ Metric.closedBall (0 : E × E) q,
      normalPair (I := I) (X.obj k) x (e z) =
        diagExp (I := I) (X.obj k).metric (normal_enorm (I := I) (X.obj k))
          (normalTangent (I := I) (X.obj k) x z) at heData
  have hδtarget : Metric.closedBall (0 : E × E) δ ⊆ e.target :=
    heData.2.2.2.1
  have hδdom : ∀ w ∈ Metric.closedBall (0 : E × E) δ,
      normalPair (I := I) (X.obj k) x w ∈
        (IsNormalDiag.toBranch (I := I) (X.obj k) (hcomplete.complete k)
          (hconn k) x hq he).dom := by
    intro w hw
    rw [← htransport.2.1]
    exact ⟨w, hδtarget hw, normalPairHome_apply (I := I) (X.obj k) x w⟩
  have hδinv : ∀ w ∈ Metric.closedBall (0 : E × E) δ,
      (IsNormalDiag.toBranch (I := I) (X.obj k) (hcomplete.complete k)
          (hconn k) x hq he).inv (normalPair (I := I) (X.obj k) x w) =
        normalTangent (I := I) (X.obj k) x (e.symm w) := by
    intro w hw
    exact htransport.2.2 w (hδtarget hw)
  change ∃ hq' : 0 < q,
    ∃ e : OpenPartialHomeomorph (E × E) (E × E),
      ∃ he : IsNormalDiag (I := I) (X.obj k) (hcomplete.complete k) (hconn k)
          x q δ e (c := c2RadiusNormalBallChart (I := I) (X.obj k) x),
        NormalDiagFence (I := I) (X.obj k) x q e
          (c := c2RadiusNormalBallChart (I := I) (X.obj k) x) ∧
        (∀ w ∈ Metric.closedBall (0 : E × E) (aρ * hd.mu R),
          normalPair (I := I) (X.obj k) x w ∈
            (IsNormalDiag.toBranch (I := I) (X.obj k) (hcomplete.complete k)
              (hconn k) x hq' he).dom) ∧
        (∀ w ∈ Metric.closedBall (0 : E × E) δ,
          normalPair (I := I) (X.obj k) x w ∈
            (IsNormalDiag.toBranch (I := I) (X.obj k) (hcomplete.complete k)
              (hconn k) x hq' he).dom) ∧
        normalTanHome (I := I) (X.obj k) x '' Metric.ball (0 : E × E) q =
            (IsNormalDiag.toBranch (I := I) (X.obj k) (hcomplete.complete k)
              (hconn k) x hq' he).hom.source ∧
        normalPairHome (I := I) (X.obj k) x '' e.target =
            (IsNormalDiag.toBranch (I := I) (X.obj k) (hcomplete.complete k)
              (hconn k) x hq' he).dom ∧
        (∀ w ∈ e.target,
          (IsNormalDiag.toBranch (I := I) (X.obj k) (hcomplete.complete k)
              (hconn k) x hq' he).inv (normalPair (I := I) (X.obj k) x w) =
            normalTangent (I := I) (X.obj k) x (e.symm w)) ∧
        (∀ w ∈ Metric.closedBall (0 : E × E) δ,
          (IsNormalDiag.toBranch (I := I) (X.obj k) (hcomplete.complete k)
              (hconn k) x hq' he).inv (normalPair (I := I) (X.obj k) x w) =
            normalTangent (I := I) (X.obj k) x (e.symm w)) ∧
        ∃ η : NNReal, η < 1 / 24 ∧
          ApproximatesLinearOn
            (e.symm : E × E → E × E)
            ((PhaseFlow.freeDiagCLE (E := E)).symm :
              (E × E) →L[Real] (E × E)) e.target η
  exact ⟨hq, e, he, hfence, hclosed, hδdom, htransport.1,
    htransport.2.1, htransport.2.2, hδinv, _, hinvErr, hinvApprox⟩

theorem normalMinScale
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    {hb : NormalCoordMetricBounds (I := I) X}
    (h : NormalRadiusProfile hd hb)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M) :
    let N : NNReal :=
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊
    let T : NNReal := N⁻¹
    ∃ aq aδ aMin : Real,
      0 < aq ∧ 0 < aδ ∧ 0 < aMin ∧
      ∀ R, 0 ≤ R →
        ∃ (q : NNReal) (δ : Real),
          0 < q ∧ 0 < δ ∧
          (q : Real) = aq * hd.mu R ∧
          aδ * hd.mu R ≤ δ ∧
          6 * (q : Real) < h.phaseRadius R ∧
          3 * hb.metricC 1 * (2 * (q : Real)) ^ 2 ≤
            (2 / 3 : Real) * (q : Real) ∧
          PhaseFlow.phaseErr (normalPhaseK hb (2 * q)) < T ∧
          N * (T - PhaseFlow.phaseErr (normalPhaseK hb (2 * q)))⁻¹ *
              PhaseFlow.phaseErr (normalPhaseK hb (2 * q)) < 1 / 24 ∧
          2 * (aMin * hd.mu R) < (q : Real) ∧
          ∀ k (x : (X.obj k).M),
            hd.dist k x (X.obj k).basepoint ≤ R →
            letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
            letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
            letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
            letI : T2Space (TangentBundle I (X.obj k).M) :=
              (X.obj k).t2TangentBundle
            HasControlledNormalBranch (I := I) (X.obj k) (hcomplete.complete k)
                (hconn k) x q δ (aMin * hd.mu R) ∧
              aMin * hd.mu R ≤ hb.radius k x ∧
              (aMin * hd.mu R) / 2 ≤
                Geometry.Riemannian.metricCoerciveExpRadius (I := I) (X.obj k).metric x := by
  obtain ⟨aq, aδ, aρ, haq, haδ, haρ, hall⟩ :=
    exists_normal_branch_control_scales (I := I) h hcomplete hconn
  let aMin : Real := min aρ (min (aq / 4) h.metricCoerciveRatio)
  have haMin : 0 < aMin := by
    dsimp only [aMin]
    exact lt_min haρ (lt_min (div_pos haq (by norm_num)) h.metricCoerciveRatio_pos)
  have haMinρ : aMin ≤ aρ := by
    dsimp only [aMin]
    exact min_le_left _ _
  have haMinq : aMin ≤ aq / 4 := by
    dsimp only [aMin]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have haMinGp : aMin ≤ h.metricCoerciveRatio := by
    dsimp only [aMin]
    exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨aq, aδ, aMin, haq, haδ, haMin, ?_⟩
  intro R hR
  obtain ⟨q, δ, hq, hδ, hqeq, hδlower, hqWide, hqAcc, herr, hinvErr,
      hfull⟩ := hall R hR
  have hqReal : (0 : Real) < q := by exact_mod_cast hq
  have hMinq : 2 * (aMin * hd.mu R) < (q : Real) := by
    calc
      2 * (aMin * hd.mu R) ≤ 2 * ((aq / 4) * hd.mu R) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right haMinq (hd.mu_nonneg R)) (by norm_num)
      _ = (q : Real) / 2 := by rw [hqeq]; ring
      _ < (q : Real) := half_lt_self hqReal
  refine ⟨q, δ, hq, hδ, hqeq, hδlower, hqWide, hqAcc, herr, hinvErr,
    hMinq, ?_⟩
  intro k x hx
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  have hρsmall : aMin * hd.mu R ≤ aρ * hd.mu R :=
    mul_le_mul_of_nonneg_right haMinρ (hd.mu_nonneg R)
  have hbranch : HasControlledNormalBranch (I := I) (X.obj k) (hcomplete.complete k)
      (hconn k) x q δ (aMin * hd.mu R) :=
    HasControlledNormalBranch.mono (I := I) (X.obj k) (hcomplete.complete k)
      (hconn k) x (hfull k x hx) hρsmall
  have hMinRatio : aMin ≤ h.ratio := haMinGp.trans h.metricCoerciveRatio_le_ratio
  have hradius : aMin * hd.mu R ≤ hb.radius k x :=
    (mul_le_mul_of_nonneg_right hMinRatio (hd.mu_nonneg R)).trans
      (h.floor_le_radius hx)
  have hMinFloor : aMin * hd.mu R ≤ h.metricCoerciveRatio * hd.mu R :=
    mul_le_mul_of_nonneg_right haMinGp (hd.mu_nonneg R)
  have hhalfFloor : (aMin * hd.mu R) / 2 ≤ h.metricCoerciveRatio * hd.mu R := by
    calc
      (aMin * hd.mu R) / 2 ≤ aMin * hd.mu R := by
        nlinarith [mul_nonneg haMin.le (hd.mu_nonneg R)]
      _ ≤ h.metricCoerciveRatio * hd.mu R := hMinFloor
  exact ⟨hbranch, hradius, hhalfFloor.trans (h.floor_le_metricCoerciveExpRadius hx)⟩

theorem exists_normal_branch_domain_scales
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    {hb : NormalCoordMetricBounds (I := I) X}
    (h : NormalRadiusProfile hd hb)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M) :
    ∃ aq aδ aρ : Real,
      0 < aq ∧ 0 < aδ ∧ 0 < aρ ∧
      ∀ R, 0 ≤ R →
        ∃ (q : NNReal) (δ : Real),
          0 < q ∧ 0 < δ ∧
          (q : Real) = aq * hd.mu R ∧
          aδ * hd.mu R ≤ δ ∧
          6 * (q : Real) < h.phaseRadius R ∧
          ∀ k (x : (X.obj k).M),
            hd.dist k x (X.obj k).basepoint ≤ R →
            HasNormalBranchDom (I := I) (X.obj k) (hcomplete.complete k)
              (hconn k) x q δ (aρ * hd.mu R) := by
  obtain ⟨aq, aδ, aρ, haq, haδ, haρ, hall⟩ :=
    exists_normal_branch_control_scales (I := I) h hcomplete hconn
  refine ⟨aq, aδ, aρ, haq, haδ, haρ, ?_⟩
  intro R hR
  obtain ⟨q, δ, hq, hδ, hqeq, hδlower, hqWide, _hqAcc, _herr, _hinvErr,
      hfull⟩ := hall R hR
  refine ⟨q, δ, hq, hδ, hqeq, hδlower, hqWide, ?_⟩
  intro k x hx
  exact HasControlledNormalBranch.toDom (I := I) (X.obj k) (hcomplete.complete k)
    (hconn k) x (hfull k x hx)

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/DiagonalInverse/BranchScale.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/NormalCoordinates/InverseDistance.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Bundle Manifold Set TopologicalSpace
open scoped ContDiff Manifold NNReal Topology
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

open DifferentialGeometry.Integral.DivergenceTheorem

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

omit [NeZero (Module.finrank ℝ E)] in
theorem normalTan_metric
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M)
    (z : E × E) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    normalCoordMetric (I := I) Y x z.1 z.2 z.2 =
      Y.metric.inner (normalTangent (I := I) Y x z).proj
        (normalTangent (I := I) Y x z).snd
        (normalTangent (I := I) Y x z).snd := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  rw [normal_coord_metric_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem normalTanHome_target
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    (normalTanHome (I := I) Y x).target =
      Bundle.TotalSpace.proj ⁻¹' (normalExpPD (I := I) Y x).target := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  rw [normalTanHome,
    Geometry.Riemannian.NormalCoordinates.NormalBallChart.tangentHome_target]
  rfl

namespace IsNormalDiag

omit [CompleteSpace E] in
theorem tan_mem_of_ctrl
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology
      ConnectedSpace Y.M)
    (x : Y.M) {c : NormalChartAt (I := I) Y x}
    (mb :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : SigmaCompactSpace Y.M := Y.sigmaCompact
      letI : T2Space Y.M := Y.t2
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      c.MetricBounds Y.metric)
    {q : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) Y hcomplete hconn x q δ e (c := c))
    (hf : NormalDiagFence (I := I) Y x q e (c := c))
    {y : Y.M} :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun z : Y.M ↦ TangentSpace I z) :=
      Y.riemBundle (I := I)
    letI : (z : Y.M) → InnerProductSpace Real (TangentSpace I z) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : Y.M ↦ TangentSpace I z) :=
      Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M :=
      MetricComplete.complete (I := I) Y hcomplete
    ∀ {v : TangentSpace I y},
    0 < ρ →
    2 * ρ < (q : Real) →
    ρ ≤ mb.radius →
    y ∈ c.restrictBall.target →
    ‖c.inv y‖ < ρ →
    Real.sqrt (Y.metric.inner y v v) < ρ →
    (⟨y, v⟩ : TangentBundle I Y.M) ∈
      (IsNormalDiag.toBranch (I := I) Y hcomplete hconn
        x hq he).hom.source := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun z : Y.M ↦ TangentSpace I z) :=
    Y.riemBundle (I := I)
  let : (z : Y.M) → InnerProductSpace Real (TangentSpace I z) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : Y.M ↦ TangentSpace I z) :=
    Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M :=
    MetricComplete.complete (I := I) Y hcomplete
  intro v hρ hρq hρmetric hyTarget hyCoord hv
  let A := c.tangentHome
  let u : TangentBundle I Y.M := ⟨y, v⟩
  have huTarget : u ∈ A.target := by
    change u ∈ c.tangentHome.target
    rw [c.tangentHome_target]
    exact hyTarget
  let z : E × E := A.symm u
  have hzSource : z ∈ A.source := A.map_target huTarget
  have hAz : A z = u := A.right_inv huTarget
  have hzChart : z.1 ∈ Metric.ball (0 : E) c.radius := by
    have hzSource' : z ∈ c.tangentHome.source := hzSource
    rw [c.tangentHome_source] at hzSource'
    exact hzSource'
  have hcz : c.tangent z = u := by
    calc
      c.tangent z = A z := (c.tangentHome_apply z hzChart).symm
      _ = u := hAz
  have hbase : c.hom z.1 = y := by
    have hproj := congrArg
      (Bundle.TotalSpace.proj : TangentBundle I Y.M → Y.M) hcz
    exact hproj
  have hzLeft := c.restrictBall.left_inv hzChart
  have hz1 : z.1 = c.inv y := by
    calc
      z.1 = c.restrictBall.symm (c.restrictBall z.1) := hzLeft.symm
      _ = c.restrictBall.symm y := by
        exact congrArg (fun w : Y.M ↦ c.restrictBall.symm w)
          (by simpa only [c.restrict_ball_apply] using hbase)
      _ = c.inv y := rfl
  have hzMetric : z.1 ∈ Metric.ball (0 : E) mb.radius := by
    rw [Metric.mem_ball, dist_zero_right, hz1]
    exact hyCoord.trans_le hρmetric
  have hcoerc := (mb.equiv z.1 hzMetric z.2).1
  have hmetric : c.metric Y.metric z.1 z.2 z.2 =
      Y.metric.inner y v v := by
    calc
      c.metric Y.metric z.1 z.2 z.2 =
          Y.metric.inner (c.tangent z).proj
            (c.tangent z).snd (c.tangent z).snd := by
        rw [c.metric_apply]
        rfl
      _ = Y.metric.inner u.proj u.snd u.snd :=
        congrArg (fun w : TangentBundle I Y.M ↦
          Y.metric.inner w.proj w.snd w.snd) hcz
      _ = Y.metric.inner y v v := rfl
  rw [hmetric] at hcoerc
  have hinnerNonneg : 0 ≤ Y.metric.inner y v v := by
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    · exact (Y.metric.pos y v hv0).le
  have hinnerLt : Y.metric.inner y v v < ρ ^ 2 := by
    nlinarith [Real.sq_sqrt hinnerNonneg,
      Real.sqrt_nonneg (Y.metric.inner y v v)]
  have hz2 : ‖z.2‖ < 2 * ρ := by
    by_contra hnot
    have hge : 2 * ρ ≤ ‖z.2‖ := le_of_not_gt hnot
    have hsq : (2 * ρ) ^ 2 ≤ ‖z.2‖ ^ 2 :=
      (sq_le_sq₀ (mul_nonneg (by norm_num) hρ.le)
        (norm_nonneg z.2)).2 hge
    nlinarith
  have hzBall : z ∈ Metric.ball (0 : E × E) q := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
    constructor
    · rw [hz1]
      exact hyCoord.trans (by nlinarith)
    · exact hz2.trans hρq
  have htransport := IsNormalDiag.branch_coordinate_transport (I := I) Y
    hcomplete hconn x hq he hf (c := c)
  rw [← htransport.1]
  exact ⟨z, hzBall, hAz⟩

omit [CompleteSpace E] in
theorem inv_is_min_ctrl
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology
      ConnectedSpace Y.M)
    (x : Y.M) {c : NormalChartAt (I := I) Y x}
    (mb :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : SigmaCompactSpace Y.M := Y.sigmaCompact
      letI : T2Space Y.M := Y.t2
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      c.MetricBounds Y.metric)
    {q : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) Y hcomplete hconn x q δ e (c := c))
    (hf : NormalDiagFence (I := I) Y x q e (c := c))
    {y pt : Y.M} :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun z : Y.M ↦ TangentSpace I z) :=
      Y.riemBundle (I := I)
    letI : (z : Y.M) → InnerProductSpace Real (TangentSpace I z) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : Y.M ↦ TangentSpace I z) :=
      Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M :=
      MetricComplete.complete (I := I) Y hcomplete
    0 < ρ →
    2 * ρ < (q : Real) →
    ρ ≤ mb.radius →
    y ∈ c.restrictBall.target →
    ‖c.inv y‖ < ρ →
    riemannianEDist I y pt < ENNReal.ofReal ρ →
    let B := IsNormalDiag.toBranch (I := I) Y hcomplete hconn
      x hq he
    ∃ v : TangentSpace I y,
      (y, pt) ∈ B.dom ∧
      B.inv (y, pt) = (⟨y, v⟩ : TangentBundle I Y.M) ∧
      expMapIntrinsic (I := I) Y.metric
        (normal_enorm (I := I) Y) y v = pt ∧
      Real.sqrt (Y.metric.inner y v v) =
        (riemannianEDist I y pt).toReal := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun z : Y.M ↦ TangentSpace I z) :=
    Y.riemBundle (I := I)
  let : (z : Y.M) → InnerProductSpace Real (TangentSpace I z) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : Y.M ↦ TangentSpace I z) :=
    Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M :=
    MetricComplete.complete (I := I) Y hcomplete
  intro hρ hρq hρmetric hyTarget hyCoord hyperbolic
  have hyperbolicReal : (riemannianEDist I y pt).toReal < ρ :=
    (ENNReal.lt_ofReal_iff_toReal_lt
      (riemannianEDist_ne_top (I := I) y pt)).mp hyperbolic
  obtain ⟨v, hexp, hlen⟩ :=
    hopf_rinow_expMapIntrinsic_surjective_minimizing
      (I := I) Y.metric (normal_enorm (I := I) Y) y pt
  have hvSmall : Real.sqrt (Y.metric.inner y v v) < ρ := by
    rw [hlen]
    exact hyperbolicReal
  have hvsrc := tan_mem_of_ctrl (I := I) Y hcomplete hconn x mb
    hq he hf hρ hρq hρmetric hyTarget hyCoord hvSmall
  let B := IsNormalDiag.toBranch (I := I) Y hcomplete hconn x hq he
  have hinv : B.inv (y, pt) =
      (⟨y, v⟩ : TangentBundle I Y.M) :=
    B.inv_eq_of_exp hvsrc hexp
  have hdom : (y, pt) ∈ B.dom := by
    have hmap := B.hom.map_source hvsrc
    have hhom : B.hom (⟨y, v⟩ : TangentBundle I Y.M) = (y, pt) := by
      calc
        B.hom (⟨y, v⟩ : TangentBundle I Y.M) =
            diagExp (I := I) Y.metric (normal_enorm (I := I) Y)
              (⟨y, v⟩ : TangentBundle I Y.M) := B.hom_eq hvsrc
        _ = (y, pt) := by simp only [diagExp_apply, hexp]
    rw [hhom] at hmap
    exact hmap
  exact ⟨v, hdom, hinv, hexp, hlen⟩

omit [CompleteSpace E] in
theorem halfSq_eq_ctrl
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology
      ConnectedSpace Y.M)
    (x : Y.M) {c : NormalChartAt (I := I) Y x}
    (mb :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : SigmaCompactSpace Y.M := Y.sigmaCompact
      letI : T2Space Y.M := Y.t2
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      c.MetricBounds Y.metric)
    {q : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) Y hcomplete hconn x q δ e (c := c))
    (hf : NormalDiagFence (I := I) Y x q e (c := c))
    {y pt : Y.M} :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun z : Y.M ↦ TangentSpace I z) :=
      Y.riemBundle (I := I)
    letI : (z : Y.M) → InnerProductSpace Real (TangentSpace I z) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : Y.M ↦ TangentSpace I z) :=
      Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M :=
      MetricComplete.complete (I := I) Y hcomplete
    letI : MetricSpace Y.M :=
      HopfRinow.riemMetricSpace (I := I) (M := Y.M)
    0 < ρ →
    2 * ρ < (q : Real) →
    ρ ≤ mb.radius →
    y ∈ c.restrictBall.target →
    ‖c.inv y‖ < ρ →
    riemannianEDist I y pt < ENNReal.ofReal ρ →
    let B := IsNormalDiag.toBranch (I := I) Y hcomplete hconn
      x hq he
    CenterOfMass.halfSqDist pt y =
      (1 / 2 : Real) * Y.metric.inner
        (B.inv (y, pt)).proj (B.inv (y, pt)).snd (B.inv (y, pt)).snd := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun z : Y.M ↦ TangentSpace I z) :=
    Y.riemBundle (I := I)
  let : (z : Y.M) → InnerProductSpace Real (TangentSpace I z) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : Y.M ↦ TangentSpace I z) :=
    Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M :=
    MetricComplete.complete (I := I) Y hcomplete
  let : MetricSpace Y.M :=
    HopfRinow.riemMetricSpace (I := I) (M := Y.M)
  intro hρ hρq hρmetric hyTarget hyCoord hyperbolic
  obtain ⟨v, _hdom, hinv, _hexp, hlen⟩ :=
    inv_is_min_ctrl (I := I) Y hcomplete hconn x mb hq he hf
      hρ hρq hρmetric hyTarget hyCoord hyperbolic
  have hinnerNonneg : 0 ≤ Y.metric.inner y v v := by
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    · exact (Y.metric.pos y v hv0).le
  unfold CenterOfMass.halfSqDist
  rw [HopfRinow.riemMetric_dist_eq (I := I) (M := Y.M) y pt]
  dsimp only
  rw [hinv, ← hlen, Real.sq_sqrt hinnerNonneg]

omit [CompleteSpace E] in
theorem halfSqDist_contMDiffOn_of_normalDiagFence
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology
      ConnectedSpace Y.M)
    (x : Y.M) {c : NormalChartAt (I := I) Y x}
    (mb :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : SigmaCompactSpace Y.M := Y.sigmaCompact
      letI : T2Space Y.M := Y.t2
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      c.MetricBounds Y.metric)
    {q : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) Y hcomplete hconn x q δ e (c := c))
    (hf : NormalDiagFence (I := I) Y x q e (c := c))
    {pt : Y.M} {S : Set Y.M} :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun z : Y.M ↦ TangentSpace I z) :=
      Y.riemBundle (I := I)
    letI : (z : Y.M) → InnerProductSpace Real (TangentSpace I z) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : Y.M ↦ TangentSpace I z) :=
      Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M :=
      MetricComplete.complete (I := I) Y hcomplete
    letI : MetricSpace Y.M :=
      HopfRinow.riemMetricSpace (I := I) (M := Y.M)
    0 < ρ →
    2 * ρ < (q : Real) →
    ρ ≤ mb.radius →
    (∀ y ∈ S,
      y ∈ c.restrictBall.target ∧
      ‖c.inv y‖ < ρ ∧
      riemannianEDist I y pt < ENNReal.ofReal ρ) →
    ContMDiffOn I 𝓘(Real) ∞ (CenterOfMass.halfSqDist pt) S := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun z : Y.M ↦ TangentSpace I z) :=
    Y.riemBundle (I := I)
  let : (z : Y.M) → InnerProductSpace Real (TangentSpace I z) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : Y.M ↦ TangentSpace I z) :=
    Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M :=
    MetricComplete.complete (I := I) Y hcomplete
  let : MetricSpace Y.M :=
    HopfRinow.riemMetricSpace (I := I) (M := Y.M)
  intro hρ hρq hρmetric hctrl
  let B := IsNormalDiag.toBranch (I := I) Y hcomplete hconn x hq he
  have hdom : ∀ y ∈ S, (y, pt) ∈ B.dom := by
    intro y hy
    exact (inv_is_min_ctrl (I := I) Y hcomplete hconn x mb hq he hf
      hρ hρq hρmetric (hctrl y hy).1 (hctrl y hy).2.1
      (hctrl y hy).2.2).choose_spec.1
  have hpair : ContMDiffOn I (I.prod I) ∞ (fun y : Y.M ↦ (y, pt)) S :=
    (contMDiff_id.prodMk contMDiff_const).contMDiffOn
  have hu : ContMDiffOn I I.tangent ∞
      (fun y : Y.M ↦ B.inv (y, pt)) S := by
    with_unfolding_all exact B.inv_contMDiffOn.comp hpair hdom
  have hbase : ContMDiffOn I I ∞
      (fun y : Y.M ↦ (B.inv (y, pt)).proj) S := by
    intro y hy
    have h_at := hu y hy
    rw [contMDiffWithinAt_totalSpace] at h_at
    exact h_at.1
  have hg : ContMDiffOn I
      (I.prod 𝓘(Real, E →L[Real] E →L[Real] Real)) ∞
      (fun y : Y.M ↦
        TotalSpace.mk' (E →L[Real] E →L[Real] Real)
          (E := fun z : Y.M ↦
            TangentSpace I z →L[Real] TangentSpace I z →L[Real] Real)
          (B.inv (y, pt)).proj (Y.metric.inner (B.inv (y, pt)).proj))
      S :=
    Y.metric.contMDiff.comp_contMDiffOn hbase
  have htotal : ContMDiffOn I (I.prod 𝓘(Real, Real)) ∞
      (fun y : Y.M ↦
        TotalSpace.mk' Real (E := Bundle.Trivial Y.M Real)
          (B.inv (y, pt)).proj
          (Y.metric.inner (B.inv (y, pt)).proj
            (B.inv (y, pt)).snd (B.inv (y, pt)).snd)) S :=
    ContMDiffOn.clm_bundle_apply₂
      (F₁ := E) (F₂ := E) (F₃ := Real)
      (E₁ := fun z : Y.M ↦ TangentSpace I z)
      (E₂ := fun z : Y.M ↦ TangentSpace I z)
      (E₃ := Bundle.Trivial Y.M Real)
      (b := fun y ↦ (B.inv (y, pt)).proj)
      (ψ := fun y ↦ Y.metric.inner (B.inv (y, pt)).proj)
      (v := fun y ↦ (B.inv (y, pt)).snd)
      (w := fun y ↦ (B.inv (y, pt)).snd)
      hg hu hu
  have hinner : ContMDiffOn I 𝓘(Real) ∞
      (fun y : Y.M ↦
        Y.metric.inner (B.inv (y, pt)).proj
          (B.inv (y, pt)).snd (B.inv (y, pt)).snd) S := by
    intro y hy
    have h_at := htotal y hy
    rw [contMDiffWithinAt_totalSpace] at h_at
    exact h_at.2
  have henergy : ContMDiffOn I 𝓘(Real) ∞
      (fun y : Y.M ↦ (1 / 2 : Real) *
        Y.metric.inner (B.inv (y, pt)).proj
          (B.inv (y, pt)).snd (B.inv (y, pt)).snd) S :=
    (contMDiffOn_const (c := (1 / 2 : Real))).mul hinner
  refine henergy.congr ?_
  intro y hy
  exact halfSq_eq_ctrl (I := I) Y hcomplete hconn x mb hq he hf
    hρ hρq hρmetric (hctrl y hy).1 (hctrl y hy).2.1
    (hctrl y hy).2.2

omit [CompleteSpace E] in
theorem grad_half_ctrl
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology
      ConnectedSpace Y.M)
    (x : Y.M) {c : NormalChartAt (I := I) Y x}
    (mb :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : SigmaCompactSpace Y.M := Y.sigmaCompact
      letI : T2Space Y.M := Y.t2
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      c.MetricBounds Y.metric)
    {q : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) Y hcomplete hconn x q δ e (c := c))
    (hf : NormalDiagFence (I := I) Y x q e (c := c))
    {y pt : Y.M} {S : Set Y.M} :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun z : Y.M ↦ TangentSpace I z) :=
      Y.riemBundle (I := I)
    letI : (z : Y.M) → InnerProductSpace Real (TangentSpace I z) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : Y.M ↦ TangentSpace I z) :=
      Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M :=
      MetricComplete.complete (I := I) Y hcomplete
    letI : MetricSpace Y.M :=
      HopfRinow.riemMetricSpace (I := I) (M := Y.M)
    0 < ρ →
    2 * ρ < (q : Real) →
    ρ ≤ mb.radius →
    IsOpen S →
    y ∈ S →
    (∀ z ∈ S,
      z ∈ c.restrictBall.target ∧
      ‖c.inv z‖ < ρ ∧
      riemannianEDist I z pt < ENNReal.ofReal ρ) →
    let B := IsNormalDiag.toBranch (I := I) Y hcomplete hconn
      x hq he
    gradientFun (I := I) Y.metric
      (CenterOfMass.halfSqDist pt) y =
        -(show TangentSpace I y from (B.inv (y, pt)).snd) := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun z : Y.M ↦ TangentSpace I z) :=
    Y.riemBundle (I := I)
  let : (z : Y.M) → InnerProductSpace Real (TangentSpace I z) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : Y.M ↦ TangentSpace I z) :=
    Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M :=
    MetricComplete.complete (I := I) Y hcomplete
  let : MetricSpace Y.M :=
    HopfRinow.riemMetricSpace (I := I) (M := Y.M)
  intro hρ hρq hρmetric hSopen hyS hctrl
  let B := IsNormalDiag.toBranch (I := I) Y hcomplete hconn x hq he
  have hsmooth : ContMDiffOn I 𝓘(Real) ∞
      (CenterOfMass.halfSqDist pt) S :=
    halfSqDist_contMDiffOn_of_normalDiagFence (I := I) Y hcomplete hconn x mb hq he hf
      hρ hρq hρmetric hctrl
  have hdiff : MDifferentiableAt I 𝓘(Real, Real)
      (CenterOfMass.halfSqDist pt) y :=
    (hsmooth.contMDiffAt (hSopen.mem_nhds hyS)).mdifferentiableAt (by simp)
  obtain ⟨v, _hdom, hinv, hexp, hlen⟩ :=
    inv_is_min_ctrl (I := I) Y hcomplete hconn x mb hq he hf
      hρ hρq hρmetric (hctrl y hyS).1 (hctrl y hyS).2.1
      (hctrl y hyS).2.2
  have hgrad := grad_halfSqDist_min (I := I) Y.metric
    (normal_enorm (I := I) Y) y pt v hexp hlen hdiff
  change gradientFun (I := I) Y.metric
    (CenterOfMass.halfSqDist pt) y =
      -(show TangentSpace I y from (B.inv (y, pt)).snd)
  rw [hinv]
  exact hgrad

omit [CompleteSpace E] in
theorem hess_half_ctrl
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology
      ConnectedSpace Y.M)
    (x : Y.M) {c : NormalChartAt (I := I) Y x}
    (mb :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : SigmaCompactSpace Y.M := Y.sigmaCompact
      letI : T2Space Y.M := Y.t2
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      c.MetricBounds Y.metric)
    {q : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) Y hcomplete hconn x q δ e (c := c))
    (hf : NormalDiagFence (I := I) Y x q e (c := c))
    {y pt : Y.M} {S : Set Y.M} :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun z : Y.M ↦ TangentSpace I z) :=
      Y.riemBundle (I := I)
    letI : (z : Y.M) → InnerProductSpace Real (TangentSpace I z) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : Y.M ↦ TangentSpace I z) :=
      Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M :=
      MetricComplete.complete (I := I) Y hcomplete
    letI : MetricSpace Y.M :=
      HopfRinow.riemMetricSpace (I := I) (M := Y.M)
    ∀ v w : TangentSpace I y,
    0 < ρ →
    2 * ρ < (q : Real) →
    ρ ≤ mb.radius →
    IsOpen S →
    y ∈ S →
    (∀ z ∈ S,
      z ∈ c.restrictBall.target ∧
      ‖c.inv z‖ < ρ ∧
      riemannianEDist I z pt < ENNReal.ofReal ρ) →
    let B := IsNormalDiag.toBranch (I := I) Y hcomplete hconn
      x hq he
    hessFun (I := I) Y.metric
        (CenterOfMass.halfSqDist pt) y v w =
      Y.metric.inner y
        ((LeviCivita (I := I) Y.metric).toFun
          (fun z => -(show TangentSpace I z from (B.inv (z, pt)).snd))
          y v) w := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun z : Y.M ↦ TangentSpace I z) :=
    Y.riemBundle (I := I)
  let : (z : Y.M) → InnerProductSpace Real (TangentSpace I z) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : Y.M ↦ TangentSpace I z) :=
    Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M :=
    MetricComplete.complete (I := I) Y hcomplete
  let : MetricSpace Y.M :=
    HopfRinow.riemMetricSpace (I := I) (M := Y.M)
  intro v w hρ hρq hρmetric hSopen hyS hctrl
  let B := IsNormalDiag.toBranch (I := I) Y hcomplete hconn x hq he
  have hsmooth : ContMDiffOn I 𝓘(Real) ∞
      (CenterOfMass.halfSqDist pt) S :=
    halfSqDist_contMDiffOn_of_normalDiagFence (I := I) Y hcomplete hconn x mb hq he hf
      hρ hρq hρmetric hctrl
  have hdom : ∀ z ∈ S, (z, pt) ∈ B.dom := by
    intro z hz
    exact (inv_is_min_ctrl (I := I) Y hcomplete hconn x mb hq he hf
      hρ hρq hρmetric (hctrl z hz).1 (hctrl z hz).2.1
      (hctrl z hz).2.2).choose_spec.1
  have hinv_at :=
    ((B.inv_vector_contMDiffOn_at_fixed_target hdom).contMDiffAt
      (hSopen.mem_nhds hyS)).mdifferentiableAt (by simp)
  have hneg_at := mdifferentiableAt_neg_section hinv_at
  have hgrad :
      (fun z => gradientFun (I := I) Y.metric
          (CenterOfMass.halfSqDist pt) z) =ᶠ[𝓝 y]
        (fun z => -(show TangentSpace I z from (B.inv (z, pt)).snd)) := by
    filter_upwards [hSopen.mem_nhds hyS] with z hz
    exact grad_half_ctrl (I := I) Y hcomplete hconn x mb hq he hf
      hρ hρq hρmetric hSopen hz hctrl
  have hgrad_total :
      (T% (fun z => gradientFun (I := I) Y.metric
          (CenterOfMass.halfSqDist pt) z)) =ᶠ[𝓝 y]
        (T% (fun z =>
          -(show TangentSpace I z from (B.inv (z, pt)).snd))) := by
    filter_upwards [hgrad] with z hz
    change TotalSpace.mk' E z
        (gradientFun (I := I) Y.metric
          (CenterOfMass.halfSqDist pt) z) =
      TotalSpace.mk' E z
        (-(show TangentSpace I z from (B.inv (z, pt)).snd))
    rw [hz]
  have hgrad_at := hneg_at.congr_of_eventuallyEq hgrad_total
  have hcov :
      (LeviCivita (I := I) Y.metric).toFun
          (fun z => gradientFun (I := I) Y.metric
            (CenterOfMass.halfSqDist pt) z) y =
        (LeviCivita (I := I) Y.metric).toFun
          (fun z => -(show TangentSpace I z from (B.inv (z, pt)).snd)) y :=
    (LeviCivita (I := I) Y.metric).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hgrad_at hneg_at Filter.univ_mem hgrad
  rw [hessFun_eq_cov_local (I := I) Y.metric hSopen hsmooth hyS v w]
  have hcov' := hcov
  simp only [gradient_eq_gradFun] at hcov'
  rw [hcov']

theorem tan_mem_of_small
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hb : NormalCoordMetricBounds (I := I) X) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn x q δ e)
    (hf : NormalDiagFence (I := I) (X.obj k) x q e)
    {y : (X.obj k).M} :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle (I := I)
    letI : (z : (X.obj k).M) → InnerProductSpace Real (TangentSpace I z) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    ∀ {v : TangentSpace I y},
    0 < ρ →
    2 * ρ < (q : Real) →
    ρ ≤ hb.radius k x →
    ρ / 2 ≤ metricCoerciveExpRadius (I := I) (X.obj k).metric x →
    riemannianEDist I x y < ENNReal.ofReal (ρ / 2) →
    Real.sqrt ((X.obj k).metric.inner y v v) < ρ →
    (⟨y, v⟩ : TangentBundle I (X.obj k).M) ∈
      (IsNormalDiag.toBranch (I := I) (X.obj k) hcomplete hconn
        x hq he).hom.source := by
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle (I := I)
  let : (z : (X.obj k).M) → InnerProductSpace Real (TangentSpace I z) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  intro v hρ hρq hρmetric hρexp hy hv
  have hyFin : riemannianEDist I x y ≠ ⊤ :=
    ne_of_lt (hy.trans ENNReal.ofReal_lt_top)
  have hyReal : (riemannianEDist I x y).toReal < ρ / 2 :=
    (ENNReal.lt_ofReal_iff_toReal_lt hyFin).mp hy
  have hyControl := hb.raw_chart_mem_norm_le k x y
    ⟨hyFin, hyReal.trans_le hρexp⟩
  let a : E := NormalCoordinates.normalChartAt
    (I := I) (X.obj k).metric x y
  have haρ : ‖a‖ < ρ := by
    calc
      ‖a‖ ≤ 2 * (riemannianEDist I x y).toReal := hyControl.2
      _ < 2 * (ρ / 2) := mul_lt_mul_of_pos_left hyReal (by norm_num)
      _ = ρ := by ring
  have hρq' : ρ < (q : Real) := by nlinarith
  have haClosed : (a, (0 : E)) ∈ Metric.closedBall (0 : E × E) q := by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le (haρ.trans hρq').le (by simp)
  have hfence := hf
  change ∀ z ∈ Metric.closedBall (0 : E × E) q,
    z.1 ∈ normalBall (I := I) (X.obj k) x ∧
    (e z).1 ∈ normalBall (I := I) (X.obj k) x ∧
    (e z).2 ∈ normalBall (I := I) (X.obj k) x at hfence
  have haNormal : a ∈ normalBall (I := I) (X.obj k) x :=
    (hfence (a, 0) haClosed).1
  have haSource : a ∈ (normalExpPD (I := I) (X.obj k) x).source := by
    with_unfolding_all exact haNormal
  have haNorm : ‖a‖ < expMapC2Radius (I := I) (X.obj k).metric x := by
    have haNormal' := haNormal
    change a ∈ Metric.ball (0 : E)
      (expMapC2Radius (I := I) (X.obj k).metric x) at haNormal'
    rwa [Metric.mem_ball, dist_zero_right] at haNormal'
  have haExpSource : a ∈
      (NormalCoordinates.expMapDiffeo (I := I) (X.obj k).metric x).source :=
    mem_expMapDiffeo_source_of_norm_lt_radius
      (I := I) (X.obj k).metric x haNorm
  have haTarget : a ∈
      (NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x).target :=
    (NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x).map_source
      hyControl.1
  have hyDecode : NormalCoordinates.expMapDiffeo
      (I := I) (X.obj k).metric x a = y := by
    calc
      NormalCoordinates.expMapDiffeo (I := I) (X.obj k).metric x a =
          expMap (I := I) (X.obj k).metric x a :=
        NormalCoordinates.expMapDiffeo_apply_eq
          (I := I) (X.obj k).metric x haExpSource
      _ = (NormalCoordinates.normalChartAt
          (I := I) (X.obj k).metric x).symm a :=
        (NormalCoordinates.normalChartAt_symm_apply
          (I := I) (X.obj k).metric x haTarget).symm
      _ = y :=
        (NormalCoordinates.normalChartAt
          (I := I) (X.obj k).metric x).left_inv hyControl.1
  have hyTarget : y ∈ (normalExpPD (I := I) (X.obj k) x).target := by
    have hmap := (normalExpPD (I := I) (X.obj k) x).map_source haSource
    change NormalCoordinates.expMapDiffeo
      (I := I) (X.obj k).metric x a ∈
        (normalExpPD (I := I) (X.obj k) x).target at hmap
    rwa [hyDecode] at hmap
  let A := normalTanHome (I := I) (X.obj k) x
  let u : TangentBundle I (X.obj k).M := ⟨y, v⟩
  have huTarget : u ∈ A.target := by
    change u ∈ (normalTanHome (I := I) (X.obj k) x).target
    rw [normalTanHome_target]
    exact hyTarget
  let z : E × E := A.symm u
  have hzSource : z ∈ A.source := A.map_target huTarget
  have hAz : A z = u := A.right_inv huTarget
  have hzNormal : z.1 ∈ normalBall (I := I) (X.obj k) x := by
    have hzSource' : z ∈ (normalTanHome (I := I) (X.obj k) x).source := hzSource
    rw [normalTanHome_source] at hzSource'
    exact hzSource'
  have hnt : normalTangent (I := I) (X.obj k) x z = u := by
    calc
      normalTangent (I := I) (X.obj k) x z = A z :=
        (normalTanHome_apply (I := I) (X.obj k) x z hzNormal).symm
      _ = u := hAz
  have hbase : NormalCoordinates.expMapDiffeo
      (I := I) (X.obj k).metric x z.1 = y := by
    with_unfolding_all exact
      (congrArg (Bundle.TotalSpace.proj :
        TangentBundle I (X.obj k).M → (X.obj k).M) hnt)
  have hzLeft := (normalExpPD (I := I) (X.obj k) x).left_inv (by
    with_unfolding_all exact hzNormal)
  have hz1 : z.1 = a := by
    calc
      z.1 = NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x
          (NormalCoordinates.expMapDiffeo
            (I := I) (X.obj k).metric x z.1) := hzLeft.symm
      _ = NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x y :=
        congrArg (NormalCoordinates.normalChartAt
          (I := I) (X.obj k).metric x) hbase
      _ = a := rfl
  have hzMetric : z.1 ∈ Metric.ball (0 : E) (hb.radius k x) := by
    rw [Metric.mem_ball, dist_zero_right, hz1]
    exact haρ.trans_le hρmetric
  have hcoerc := (hb.metric_equiv k x z.1 hzMetric z.2).1
  have hmetric : normalCoordMetric (I := I) (X.obj k) x z.1 z.2 z.2 =
      (X.obj k).metric.inner y v v := by
    calc
      normalCoordMetric (I := I) (X.obj k) x z.1 z.2 z.2 =
          (X.obj k).metric.inner
            (normalTangent (I := I) (X.obj k) x z).proj
            (normalTangent (I := I) (X.obj k) x z).snd
            (normalTangent (I := I) (X.obj k) x z).snd :=
        normalTan_metric (I := I) (X.obj k) x z
      _ = (X.obj k).metric.inner u.proj u.snd u.snd :=
        congrArg (fun w : TangentBundle I (X.obj k).M ↦
          (X.obj k).metric.inner w.proj w.snd w.snd) hnt
      _ = (X.obj k).metric.inner y v v := rfl
  rw [hmetric] at hcoerc
  have hinnerNonneg : 0 ≤ (X.obj k).metric.inner y v v := by
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    · exact ((X.obj k).metric.pos y v hv0).le
  have hinnerLt : (X.obj k).metric.inner y v v < ρ ^ 2 := by
    nlinarith [Real.sq_sqrt hinnerNonneg,
      Real.sqrt_nonneg ((X.obj k).metric.inner y v v)]
  have hz2 : ‖z.2‖ < 2 * ρ := by
    by_contra hnot
    have hge : 2 * ρ ≤ ‖z.2‖ := le_of_not_gt hnot
    have hsq : (2 * ρ) ^ 2 ≤ ‖z.2‖ ^ 2 :=
      (sq_le_sq₀ (mul_nonneg (by norm_num) hρ.le) (norm_nonneg z.2)).2 hge
    nlinarith
  have hzBall : z ∈ Metric.ball (0 : E × E) q := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
    constructor
    · rw [hz1]
      exact haρ.trans (by nlinarith)
    · exact hz2.trans hρq
  have htransport := IsNormalDiag.branch_coordinate_transport (I := I) (X.obj k)
    hcomplete hconn x hq he hf
  rw [← htransport.1]
  exact ⟨z, hzBall, hAz⟩

theorem inv_is_min
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hb : NormalCoordMetricBounds (I := I) X) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn x q δ e
      (c := c2RadiusNormalBallChart (I := I) (X.obj k) x))
    (hf : NormalDiagFence (I := I) (X.obj k) x q e
      (c := c2RadiusNormalBallChart (I := I) (X.obj k) x))
    {y pt : (X.obj k).M} :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle (I := I)
    letI : (z : (X.obj k).M) → InnerProductSpace Real (TangentSpace I z) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    0 < ρ →
    2 * ρ < (q : Real) →
    ρ ≤ hb.radius k x →
    ρ / 2 ≤ metricCoerciveExpRadius (I := I) (X.obj k).metric x →
    max (riemannianEDist I x y) (riemannianEDist I x pt) <
      ENNReal.ofReal (ρ / 2) →
    let B := IsNormalDiag.toBranch (I := I) (X.obj k) hcomplete hconn
      x hq he
    ∃ v : TangentSpace I y,
      (y, pt) ∈ B.dom ∧
      B.inv (y, pt) = (⟨y, v⟩ : TangentBundle I (X.obj k).M) ∧
      expMapIntrinsic (I := I) (X.obj k).metric
        (normal_enorm (I := I) (X.obj k)) y v = pt ∧
      Real.sqrt ((X.obj k).metric.inner y v v) =
        (riemannianEDist I y pt).toReal := by
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle (I := I)
  let : (z : (X.obj k).M) → InnerProductSpace Real (TangentSpace I z) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  intro hρ hρq hρmetric hρexp hpairs
  have hy : riemannianEDist I x y < ENNReal.ofReal (ρ / 2) :=
    (le_max_left _ _).trans_lt hpairs
  have hpt : riemannianEDist I x pt < ENNReal.ofReal (ρ / 2) :=
    (le_max_right _ _).trans_lt hpairs
  have hyx : riemannianEDist I y x < ENNReal.ofReal (ρ / 2) := by
    simpa only [riemannianEDist_comm] using hy
  have hsum : ENNReal.ofReal (ρ / 2) + ENNReal.ofReal (ρ / 2) =
      ENNReal.ofReal ρ := by
    calc
      ENNReal.ofReal (ρ / 2) + ENNReal.ofReal (ρ / 2) =
          ENNReal.ofReal (ρ / 2 + ρ / 2) :=
        (ENNReal.ofReal_add (by linarith) (by linarith)).symm
      _ = ENNReal.ofReal ρ := by ring_nf
  have hyperbolic : riemannianEDist I y pt < ENNReal.ofReal ρ := by
    calc
      riemannianEDist I y pt ≤
      riemannianEDist I y x + riemannianEDist I x pt :=
        Manifold.riemannianEDist_triangle
      _ < ENNReal.ofReal (ρ / 2) + ENNReal.ofReal (ρ / 2) :=
        ENNReal.add_lt_add hyx hpt
      _ = ENNReal.ofReal ρ := hsum
  have hyperbolicReal : (riemannianEDist I y pt).toReal < ρ :=
    (ENNReal.lt_ofReal_iff_toReal_lt
      (riemannianEDist_ne_top (I := I) y pt)).mp hyperbolic
  obtain ⟨v, hexp, hlen⟩ :=
    hopf_rinow_expMapIntrinsic_surjective_minimizing
      (I := I) (X.obj k).metric (normal_enorm (I := I) (X.obj k)) y pt
  have hvSmall : Real.sqrt ((X.obj k).metric.inner y v v) < ρ := by
    rw [hlen]
    exact hyperbolicReal
  have hvsrc := tan_mem_of_small (I := I) hb k hcomplete hconn x hq he hf
    hρ hρq hρmetric hρexp hy hvSmall
  let B := IsNormalDiag.toBranch (I := I) (X.obj k) hcomplete hconn x hq he
  have hinv : B.inv (y, pt) =
      (⟨y, v⟩ : TangentBundle I (X.obj k).M) :=
    B.inv_eq_of_exp hvsrc hexp
  have hdom : (y, pt) ∈ B.dom := by
    have hmap := B.hom.map_source hvsrc
    have hhom : B.hom (⟨y, v⟩ : TangentBundle I (X.obj k).M) = (y, pt) := by
      calc
        B.hom (⟨y, v⟩ : TangentBundle I (X.obj k).M) =
            diagExp (I := I) (X.obj k).metric
              (normal_enorm (I := I) (X.obj k))
              (⟨y, v⟩ : TangentBundle I (X.obj k).M) := B.hom_eq hvsrc
        _ = (y, pt) := by simp only [diagExp_apply, hexp]
    rw [hhom] at hmap
    exact hmap
  exact ⟨v, hdom, hinv, hexp, hlen⟩

theorem halfSq_eq_inv
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hb : NormalCoordMetricBounds (I := I) X) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn x q δ e
      (c := c2RadiusNormalBallChart (I := I) (X.obj k) x))
    (hf : NormalDiagFence (I := I) (X.obj k) x q e
      (c := c2RadiusNormalBallChart (I := I) (X.obj k) x))
    {y pt : (X.obj k).M} :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle (I := I)
    letI : (z : (X.obj k).M) → InnerProductSpace Real (TangentSpace I z) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    0 < ρ →
    2 * ρ < (q : Real) →
    ρ ≤ hb.radius k x →
    ρ / 2 ≤ metricCoerciveExpRadius (I := I) (X.obj k).metric x →
    max (riemannianEDist I x y) (riemannianEDist I x pt) <
      ENNReal.ofReal (ρ / 2) →
    let B := IsNormalDiag.toBranch (I := I) (X.obj k) hcomplete hconn
      x hq he
    CenterOfMass.halfSqDist pt y =
      (1 / 2 : Real) * (X.obj k).metric.inner
        (B.inv (y, pt)).proj (B.inv (y, pt)).snd (B.inv (y, pt)).snd := by
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle (I := I)
  let : (z : (X.obj k).M) → InnerProductSpace Real (TangentSpace I z) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  intro hρ hρq hρmetric hρexp hpairs
  obtain ⟨v, _hdom, hinv, _hexp, hlen⟩ :=
    inv_is_min (I := I) hb k hcomplete hconn x hq he hf
      hρ hρq hρmetric hρexp hpairs
  have hinnerNonneg : 0 ≤ (X.obj k).metric.inner y v v := by
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    · exact ((X.obj k).metric.pos y v hv0).le
  unfold CenterOfMass.halfSqDist
  rw [HopfRinow.riemMetric_dist_eq (I := I) (M := (X.obj k).M) y pt]
  dsimp only
  rw [hinv, ← hlen, Real.sq_sqrt hinnerNonneg]

theorem halfSqDist_contMDiffOn
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hb : NormalCoordMetricBounds (I := I) X) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn x q δ e
      (c := c2RadiusNormalBallChart (I := I) (X.obj k) x))
    (hf : NormalDiagFence (I := I) (X.obj k) x q e
      (c := c2RadiusNormalBallChart (I := I) (X.obj k) x))
    {pt : (X.obj k).M} :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle (I := I)
    letI : (z : (X.obj k).M) → InnerProductSpace Real (TangentSpace I z) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    0 < ρ →
    2 * ρ < (q : Real) →
    ρ ≤ hb.radius k x →
    ρ / 2 ≤ metricCoerciveExpRadius (I := I) (X.obj k).metric x →
    ContMDiffOn I 𝓘(Real) ∞ (CenterOfMass.halfSqDist pt)
      {y : (X.obj k).M |
        max (riemannianEDist I x y) (riemannianEDist I x pt) <
          ENNReal.ofReal (ρ / 2)} := by
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle (I := I)
  let : (z : (X.obj k).M) → InnerProductSpace Real (TangentSpace I z) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  intro hρ hρq hρmetric hρexp
  let S : Set (X.obj k).M :=
    {y | max (riemannianEDist I x y) (riemannianEDist I x pt) <
      ENNReal.ofReal (ρ / 2)}
  let B := IsNormalDiag.toBranch (I := I) (X.obj k) hcomplete hconn x hq he
  have hdom : ∀ y ∈ S, (y, pt) ∈ B.dom := by
    intro y hy
    exact (inv_is_min (I := I) hb k hcomplete hconn x hq he hf
      hρ hρq hρmetric hρexp hy).choose_spec.1
  have hpair : ContMDiffOn I (I.prod I) ∞ (fun y : (X.obj k).M ↦ (y, pt)) S :=
    (contMDiff_id.prodMk contMDiff_const).contMDiffOn
  have hu : ContMDiffOn I I.tangent ∞ (fun y : (X.obj k).M ↦ B.inv (y, pt)) S := by
    with_unfolding_all exact B.inv_contMDiffOn.comp hpair hdom
  have hbase : ContMDiffOn I I ∞
      (fun y : (X.obj k).M ↦ (B.inv (y, pt)).proj) S := by
    intro y hy
    have h_at := hu y hy
    rw [contMDiffWithinAt_totalSpace] at h_at
    exact h_at.1
  have hg : ContMDiffOn I
      (I.prod 𝓘(Real, E →L[Real] E →L[Real] Real)) ∞
      (fun y : (X.obj k).M ↦
        TotalSpace.mk' (E →L[Real] E →L[Real] Real)
          (E := fun z : (X.obj k).M ↦
            TangentSpace I z →L[Real] TangentSpace I z →L[Real] Real)
          (B.inv (y, pt)).proj ((X.obj k).metric.inner (B.inv (y, pt)).proj))
      S :=
    (X.obj k).metric.contMDiff.comp_contMDiffOn hbase
  have htotal : ContMDiffOn I (I.prod 𝓘(Real, Real)) ∞
      (fun y : (X.obj k).M ↦
        TotalSpace.mk' Real (E := Bundle.Trivial (X.obj k).M Real)
          (B.inv (y, pt)).proj
          ((X.obj k).metric.inner (B.inv (y, pt)).proj
            (B.inv (y, pt)).snd (B.inv (y, pt)).snd)) S :=
    ContMDiffOn.clm_bundle_apply₂
      (F₁ := E) (F₂ := E) (F₃ := Real)
      (E₁ := fun z : (X.obj k).M ↦ TangentSpace I z)
      (E₂ := fun z : (X.obj k).M ↦ TangentSpace I z)
      (E₃ := Bundle.Trivial (X.obj k).M Real)
      (b := fun y ↦ (B.inv (y, pt)).proj)
      (ψ := fun y ↦ (X.obj k).metric.inner (B.inv (y, pt)).proj)
      (v := fun y ↦ (B.inv (y, pt)).snd)
      (w := fun y ↦ (B.inv (y, pt)).snd)
      hg hu hu
  have hinner : ContMDiffOn I 𝓘(Real) ∞
      (fun y : (X.obj k).M ↦
        (X.obj k).metric.inner (B.inv (y, pt)).proj
          (B.inv (y, pt)).snd (B.inv (y, pt)).snd) S := by
    intro y hy
    have h_at := htotal y hy
    rw [contMDiffWithinAt_totalSpace] at h_at
    exact h_at.2
  have henergy : ContMDiffOn I 𝓘(Real) ∞
      (fun y : (X.obj k).M ↦ (1 / 2 : Real) *
        (X.obj k).metric.inner (B.inv (y, pt)).proj
          (B.inv (y, pt)).snd (B.inv (y, pt)).snd) S :=
    (contMDiffOn_const (c := (1 / 2 : Real))).mul hinner
  refine henergy.congr ?_
  intro y hy
  exact halfSq_eq_inv (I := I) hb k hcomplete hconn x hq he hf
    hρ hρq hρmetric hρexp hy

theorem grad_half_inv
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hb : NormalCoordMetricBounds (I := I) X) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn x q δ e
      (c := c2RadiusNormalBallChart (I := I) (X.obj k) x))
    (hf : NormalDiagFence (I := I) (X.obj k) x q e
      (c := c2RadiusNormalBallChart (I := I) (X.obj k) x))
    {y pt : (X.obj k).M} :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle (I := I)
    letI : (z : (X.obj k).M) → InnerProductSpace Real (TangentSpace I z) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    0 < ρ →
    2 * ρ < (q : Real) →
    ρ ≤ hb.radius k x →
    ρ / 2 ≤ metricCoerciveExpRadius (I := I) (X.obj k).metric x →
    max (riemannianEDist I x y) (riemannianEDist I x pt) <
      ENNReal.ofReal (ρ / 2) →
    let B := IsNormalDiag.toBranch (I := I) (X.obj k) hcomplete hconn
      x hq he
    gradientFun (I := I) (X.obj k).metric
      (CenterOfMass.halfSqDist pt) y =
        -(show TangentSpace I y from (B.inv (y, pt)).snd) := by
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle (I := I)
  let : (z : (X.obj k).M) → InnerProductSpace Real (TangentSpace I z) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  intro hρ hρq hρmetric hρexp hpairs
  dsimp only
  let S : Set (X.obj k).M :=
    {z | max (riemannianEDist I x z) (riemannianEDist I x pt) <
      ENNReal.ofReal (ρ / 2)}
  let B := IsNormalDiag.toBranch (I := I) (X.obj k) hcomplete hconn x hq he
  have hSopen : IsOpen S := by
    dsimp only [S]
    exact isOpen_lt
      ((continuous_riemannianEDist (I := I) (X.obj k).metric x).max
        continuous_const) continuous_const
  have hsmooth : ContMDiffOn I 𝓘(Real) ∞
      (CenterOfMass.halfSqDist pt) S := by
    simpa only [S] using
      halfSqDist_contMDiffOn (I := I) hb k hcomplete hconn x hq he hf
        hρ hρq hρmetric hρexp
  have hyS : y ∈ S := by
    with_unfolding_all exact hpairs
  have hdiff : MDifferentiableAt I 𝓘(Real, Real)
      (CenterOfMass.halfSqDist pt) y :=
    (hsmooth.contMDiffAt (hSopen.mem_nhds hyS)).mdifferentiableAt (by simp)
  obtain ⟨v, _hdom, hinv, hexp, hlen⟩ :=
    inv_is_min (I := I) hb k hcomplete hconn x hq he hf
      hρ hρq hρmetric hρexp hpairs
  have hgrad := grad_halfSqDist_min (I := I) (X.obj k).metric
    (normal_enorm (I := I) (X.obj k)) y pt v hexp hlen hdiff
  change gradientFun (I := I) (X.obj k).metric
    (CenterOfMass.halfSqDist pt) y =
      -(show TangentSpace I y from (B.inv (y, pt)).snd)
  rw [hinv]
  exact hgrad

theorem hess_half_inv
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hb : NormalCoordMetricBounds (I := I) X) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn x q δ e
      (c := c2RadiusNormalBallChart (I := I) (X.obj k) x))
    (hf : NormalDiagFence (I := I) (X.obj k) x q e
      (c := c2RadiusNormalBallChart (I := I) (X.obj k) x))
    {y pt : (X.obj k).M} :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle (I := I)
    letI : (z : (X.obj k).M) → InnerProductSpace Real (TangentSpace I z) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    ∀ v w : TangentSpace I y,
    0 < ρ →
    2 * ρ < (q : Real) →
    ρ ≤ hb.radius k x →
    ρ / 2 ≤ metricCoerciveExpRadius (I := I) (X.obj k).metric x →
    max (riemannianEDist I x y) (riemannianEDist I x pt) <
      ENNReal.ofReal (ρ / 2) →
    let B := IsNormalDiag.toBranch (I := I) (X.obj k) hcomplete hconn
      x hq he
    hessFun (I := I) (X.obj k).metric
        (CenterOfMass.halfSqDist pt) y v w =
      (X.obj k).metric.inner y
        ((LeviCivita (I := I) (X.obj k).metric).toFun
          (fun z => -(show TangentSpace I z from (B.inv (z, pt)).snd))
          y v) w := by
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle (I := I)
  let : (z : (X.obj k).M) → InnerProductSpace Real (TangentSpace I z) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  intro v w hρ hρq hρmetric hρexp hpairs
  dsimp only
  let S : Set (X.obj k).M :=
    {z | max (riemannianEDist I x z) (riemannianEDist I x pt) <
      ENNReal.ofReal (ρ / 2)}
  let B := IsNormalDiag.toBranch (I := I) (X.obj k) hcomplete hconn x hq he
  have hSopen : IsOpen S := by
    dsimp only [S]
    exact isOpen_lt
      ((continuous_riemannianEDist (I := I) (X.obj k).metric x).max
        continuous_const) continuous_const
  have hyS : y ∈ S := by
    with_unfolding_all exact hpairs
  have hsmooth : ContMDiffOn I 𝓘(Real) ∞
      (CenterOfMass.halfSqDist pt) S := by
    simpa only [S] using
      halfSqDist_contMDiffOn (I := I) hb k hcomplete hconn x hq he hf
        hρ hρq hρmetric hρexp
  have hdom : ∀ z ∈ S, (z, pt) ∈ B.dom := by
    intro z hz
    exact (inv_is_min (I := I) hb k hcomplete hconn x hq he hf
      hρ hρq hρmetric hρexp hz).choose_spec.1
  have hinv_at :=
    ((B.inv_vector_contMDiffOn_at_fixed_target hdom).contMDiffAt (hSopen.mem_nhds hyS)).mdifferentiableAt
      (by simp)
  have hneg_at := mdifferentiableAt_neg_section hinv_at
  have hgrad :
      (fun z => gradientFun (I := I) (X.obj k).metric
          (CenterOfMass.halfSqDist pt) z) =ᶠ[𝓝 y]
        (fun z => -(show TangentSpace I z from (B.inv (z, pt)).snd)) := by
    filter_upwards [hSopen.mem_nhds hyS] with z hz
    with_unfolding_all exact
      (grad_half_inv (I := I) hb k hcomplete hconn x hq he hf
        hρ hρq hρmetric hρexp hz)
  have hgrad_total :
      (T% (fun z => gradientFun (I := I) (X.obj k).metric
          (CenterOfMass.halfSqDist pt) z)) =ᶠ[𝓝 y]
        (T% (fun z => -(show TangentSpace I z from (B.inv (z, pt)).snd))) := by
    filter_upwards [hgrad] with z hz
    change TotalSpace.mk' E z
        (gradientFun (I := I) (X.obj k).metric
          (CenterOfMass.halfSqDist pt) z) =
      TotalSpace.mk' E z
        (-(show TangentSpace I z from (B.inv (z, pt)).snd))
    rw [hz]
  have hgrad_at := hneg_at.congr_of_eventuallyEq hgrad_total
  have hcov :
      (LeviCivita (I := I) (X.obj k).metric).toFun
          (fun z => gradientFun (I := I) (X.obj k).metric
            (CenterOfMass.halfSqDist pt) z) y =
        (LeviCivita (I := I) (X.obj k).metric).toFun
          (fun z => -(show TangentSpace I z from (B.inv (z, pt)).snd)) y :=
    (LeviCivita (I := I) (X.obj k).metric).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hgrad_at hneg_at Filter.univ_mem hgrad
  rw [hessFun_eq_cov_local (I := I) (X.obj k).metric hSopen hsmooth hyS v w]
  have hcov' := hcov
  simp only [gradient_eq_gradFun] at hcov'
  rw [hcov']

end IsNormalDiag

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/NormalCoordinates/InverseDistance.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/NormalCoordinates/Hessian.lean ======
section


open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Bundle Manifold Set TopologicalSpace
open scoped BigOperators ContDiff Manifold NNReal Topology
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open DifferentialGeometry.Integral.DivergenceTheorem

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

private local instance : NormedAddCommGroup (E →L[Real] Real) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace Real (E →L[Real] Real) :=
  ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E →L[Real] E →L[Real] Real) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace Real (E →L[Real] E →L[Real] Real) :=
  ContinuousLinearMap.toNormedSpace

noncomputable def normalPhaseRead
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M)
    (z : E × E) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    E := by
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  exact (trivializationAt E (TangentSpace I) x
    (normalTanHome (I := I) Y x z)).2

noncomputable def normalReadCLM
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M)
    (u : E) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    E →L[Real] E := by
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  exact (trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real
    (expMapDiffeo (I := I) Y.metric x u) |>.comp
      (mfderiv 𝓘(Real, E) I
        (fun v : E ↦ expMapDiffeo (I := I) Y.metric x v) u)

omit [NeZero (Module.finrank ℝ E)] in
theorem normalPhaseRead_eq
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M)
    {u v : E} (hu : u ∈ normalBall (I := I) Y x) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    expMapDiffeo (I := I) Y.metric x u ∈
      (trivializationAt E (TangentSpace I) x).baseSet →
    normalPhaseRead (I := I) Y x (u, v) = normalReadCLM (I := I) Y x u v := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  intro hbase
  rw [normalPhaseRead, normalTanHome_apply (I := I) Y x (u, v) hu]
  unfold normalReadCLM normalTangent
  with_unfolding_all
    change (trivializationAt E (TangentSpace I) x
        ⟨expMapDiffeo (I := I) Y.metric x u,
          mfderiv 𝓘(Real, E) I
            (fun w : E ↦ expMapDiffeo (I := I) Y.metric x w) u v⟩).2 =
      (trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real
        (expMapDiffeo (I := I) Y.metric x u)
          (mfderiv 𝓘(Real, E) I
            (fun w : E ↦ expMapDiffeo (I := I) Y.metric x w) u v)
  rw [show ⇑((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real
      (expMapDiffeo (I := I) Y.metric x u)) =
        ⇑((trivializationAt E (TangentSpace I) x).linearMapAt Real
          (expMapDiffeo (I := I) Y.metric x u)) from rfl,
    (trivializationAt E (TangentSpace I) x).coe_linearMapAt_of_mem hbase]

noncomputable def normalReadCLE
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M)
    {u : E} (hu : u ∈ normalBall (I := I) Y x) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    expMapDiffeo (I := I) Y.metric x u ∈
      (trivializationAt E (TangentSpace I) x).baseSet →
    E ≃L[Real] E := by
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  intro hbase
  exact ((PartialDiffeomorph.isLocalDiffeomorphAt
      (I := 𝓘(Real, E)) (J := I) (n := ∞)
      (normalExpPD (I := I) Y x) (by
        with_unfolding_all
          exact hu)).mfderivToContinuousLinearEquiv
        (by simp)).trans
    ((trivializationAt E (TangentSpace I) x).continuousLinearEquivAt
      Real (expMapDiffeo (I := I) Y.metric x u) hbase)

omit [NeZero (Module.finrank ℝ E)] in
theorem normalReadCLE_coe
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M)
    {u : E} (hu : u ∈ normalBall (I := I) Y x) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    ∀ hbase : expMapDiffeo (I := I) Y.metric x u ∈
        (trivializationAt E (TangentSpace I) x).baseSet,
    (normalReadCLE (I := I) Y x hu hbase : E →L[Real] E) =
      normalReadCLM (I := I) Y x u := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  intro hbase
  let hloc : IsLocalDiffeomorphAt 𝓘(Real, E) I ∞
      (normalExpPD (I := I) Y x) u :=
    PartialDiffeomorph.isLocalDiffeomorphAt
      (I := 𝓘(Real, E)) (J := I) (n := ∞)
      (normalExpPD (I := I) Y x) (by
        with_unfolding_all
          exact hu)
  unfold normalReadCLE normalReadCLM
  ext v
  change
    ((trivializationAt E (TangentSpace I) x).continuousLinearEquivAt
        Real (expMapDiffeo (I := I) Y.metric x u) hbase
      ((hloc.mfderivToContinuousLinearEquiv (by simp)) v)) =
      (trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real
        (expMapDiffeo (I := I) Y.metric x u)
          (mfderiv 𝓘(Real, E) I
            (fun w : E ↦ expMapDiffeo (I := I) Y.metric x w) u v)
  rw [Bundle.Trivialization.coe_continuousLinearEquivAt_eq _ hbase]
  apply congrArg ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt
    Real (expMapDiffeo (I := I) Y.metric x u))
  exact congrArg (fun A : E →L[Real] TangentSpace I
      (expMapDiffeo (I := I) Y.metric x u) => A v)
    (hloc.mfderivToContinuousLinearEquiv_coe (by simp))

omit [NeZero (Module.finrank ℝ E)] in
theorem normalPhaseRead_cd
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M)
    {u v : E} (hu : u ∈ normalBall (I := I) Y x) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    expMapDiffeo (I := I) Y.metric x u ∈
      (trivializationAt E (TangentSpace I) x).baseSet →
    ContDiffAt Real ∞ (normalPhaseRead (I := I) Y x) (u, v) := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  intro hbase
  have hzSource : (u, v) ∈ (normalTanHome (I := I) Y x).source := by
    rw [normalTanHome_source]
    exact hu
  have htan : ContMDiffAt 𝓘(Real, E × E) I.tangent ∞
      (normalTanHome (I := I) Y x) (u, v) :=
    ((normalTanHome_contMDiffOn (I := I) Y x) (u, v) hzSource).contMDiffAt
      ((normalTanHome (I := I) Y x).open_source.mem_nhds hzSource)
  have hzTriv : normalTanHome (I := I) Y x (u, v) ∈
      (trivializationAt E (TangentSpace I) x).source := by
    apply (trivializationAt E (TangentSpace I) x).mem_source.mpr
    rw [normalTanHome_apply (I := I) Y x (u, v) hu]
    exact hbase
  have hread :=
    (((trivializationAt E (TangentSpace I) x).contMDiffAt_iff hzTriv).mp htan).2
  exact contMDiffAt_iff_contDiffAt.mp hread

omit [NeZero (Module.finrank ℝ E)] in
theorem normalReadCLM_cd
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M)
    {u : E} (hu : u ∈ normalBall (I := I) Y x) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    expMapDiffeo (I := I) Y.metric x u ∈
      (trivializationAt E (TangentSpace I) x).baseSet →
    ContDiffAt Real ∞ (normalReadCLM (I := I) Y x) u := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  intro hbase
  rw [← contMDiffAt_iff_contDiffAt]
  apply contMDiffAt_clm_of_pointwise (IB := 𝓘(Real, E)) (X := E)
  intro v
  have hpair : ContDiffAt Real ∞ (fun a : E => (a, v)) u := by
    fun_prop
  have hphase : ContMDiffAt 𝓘(Real, E) 𝓘(Real, E) ∞
      (fun a : E => normalPhaseRead (I := I) Y x (a, v)) u :=
    ((normalPhaseRead_cd (I := I) Y x (u := u) (v := v) hu hbase).comp u
      hpair).contMDiffAt
  refine hphase.congr_of_eventuallyEq ?_
  have huSource : u ∈ (normalExpPD (I := I) Y x).source := by
    with_unfolding_all
      exact hu
  have hExp : ContinuousAt
      (fun a : E => expMapDiffeo (I := I) Y.metric x a) u := by
    exact (((normalExpPD (I := I) Y x).contMDiffOn_toFun u huSource).contMDiffAt
      ((normalExpPD (I := I) Y x).open_source.mem_nhds huSource)).continuousAt
  have hnormal : (↑(normalBall (I := I) Y x) : Set E) ∈ nhds u :=
    (normalBall (I := I) Y x).isOpen.mem_nhds hu
  have hbaseNhd :
      (fun a : E => expMapDiffeo (I := I) Y.metric x a) ⁻¹'
          (trivializationAt E (TangentSpace I) x).baseSet ∈ nhds u :=
    hExp.preimage_mem_nhds
      ((trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds hbase)
  filter_upwards [hnormal, hbaseNhd] with a ha hb
  exact (normalPhaseRead_eq (I := I) Y x (u := a) (v := v) ha hb).symm

noncomputable def invVelocitySum {ι : Type*} [Fintype ι]
    (e : OpenPartialHomeomorph (E × E) (E × E))
    (mu : ι → Real) (xi : ι → E) (z : E) : E :=
  ∑ i, mu i • (e.symm (z, xi i)).2

omit [FiniteDimensional Real E] [CompleteSpace E]
    [NeZero (Module.finrank Real E)] in
theorem invVelocitySum_congr_ne {ι : Type*} [Fintype ι]
    (e : OpenPartialHomeomorph (E × E) (E × E))
    (mu : ι → Real) (xi xi' : ι → E) (z : E)
    (hxi : ∀ i, mu i ≠ 0 → xi i = xi' i) :
    invVelocitySum e mu xi z = invVelocitySum e mu xi' z := by
  classical
  apply Finset.sum_congr rfl
  intro i _hi
  by_cases hi : mu i = 0
  · simp only [hi, zero_smul]
  · rw [hxi i hi]

omit [FiniteDimensional Real E] [CompleteSpace E]
    [NeZero (Module.finrank Real E)] in
theorem invVelocitySum_congr_br {ι : Type*} [Fintype ι]
    (e e' : OpenPartialHomeomorph (E × E) (E × E))
    (mu : ι → Real) (xi : ι → E) (z : E) (heq : e ≈ e')
    (htgt : ∀ i, mu i ≠ 0 → (z, xi i) ∈ e.target) :
    invVelocitySum e mu xi z = invVelocitySum e' mu xi z := by
  classical
  apply Finset.sum_congr rfl
  intro i _hi
  by_cases hmu : mu i = 0
  · simp only [hmu, zero_smul]
  · rw [heq.symm_eqOn_target (htgt i hmu)]

omit [FiniteDimensional Real E] [CompleteSpace E]
    [NeZero (Module.finrank Real E)] in
theorem invVelocitySum_fderiv {ι : Type*} [Fintype ι]
    (e : OpenPartialHomeomorph (E × E) (E × E))
    (mu : ι → Real) (xi : ι → E) {z : E}
    (hinv : ContDiffOn Real ∞ (e.symm : E × E → E × E) e.target)
    (htgt : ∀ i, (z, xi i) ∈ e.target) :
    HasFDerivAt (invVelocitySum e mu xi)
      (∑ i, mu i • fderiv Real (fun u : E => (e.symm (u, xi i)).2) z) z := by
  classical
  have hvel : ∀ i, DifferentiableAt Real
      (fun u : E => (e.symm (u, xi i)).2) z := by
    intro i
    have hInvAt : ContDiffAt Real ∞ (e.symm : E × E → E × E) (z, xi i) :=
      (hinv (z, xi i) (htgt i)).contDiffAt
        (e.open_target.mem_nhds (htgt i))
    have hpair : DifferentiableAt Real (fun u : E => (u, xi i)) z := by
      fun_prop
    exact ((hInvAt.differentiableAt (by simp)).comp z hpair).snd
  with_unfolding_all
    exact HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hvel i).hasFDerivAt.const_smul (mu i)

omit [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] in
theorem invVelocitySum_inv {ι : Type*} [Fintype ι]
    (e : OpenPartialHomeomorph (E × E) (E × E))
    (mu : ι → Real) (xi : ι → E) {z : E} {eta : NNReal}
    (hinv : ContDiffOn Real ∞ (e.symm : E × E → E × E) e.target)
    (htgt : ∀ i, (z, xi i) ∈ e.target)
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    (hmu : ∀ i, 0 ≤ mu i) (hsum : ∑ i, mu i = 1) (heta : eta < 1) :
    ∃ L : E ≃L[Real] E,
      HasFDerivAt (invVelocitySum e mu xi) (L : E →L[Real] E) z := by
  classical
  let A : ι → E →L[Real] E := fun i =>
    fderiv Real (fun u : E => (e.symm (u, xi i)).2) z
  have hInvDiff : ∀ i,
      DifferentiableAt Real (e.symm : E × E → E × E) (z, xi i) := by
    intro i
    exact ((hinv (z, xi i) (htgt i)).contDiffAt
      (e.open_target.mem_nhds (htgt i))).differentiableAt (by simp)
  have hA : ∀ i, ‖A i + ContinuousLinearMap.id Real E‖ ≤ (eta : Real) := by
    intro i
    exact PhaseFlow.invVelocity_fderiv_le happrox
      (e.open_target.mem_nhds (htgt i)) (hInvDiff i)
  have hetaReal : (eta : Real) < 1 := by exact_mod_cast heta
  obtain ⟨L, hL⟩ := ContinuousLinearMap.sum_near_neg_inv
    mu A (eta : Real) hmu hsum hA hetaReal
  refine ⟨L, ?_⟩
  have hderiv : HasFDerivAt (invVelocitySum e mu xi)
      (∑ i, mu i • A i) z := by
    simpa only [A] using invVelocitySum_fderiv e mu xi hinv htgt
  rw [hL]
  exact hderiv

omit [NeZero (Module.finrank ℝ E)] in
theorem normalComp_inv {ι : Type*} [Fintype ι]
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M)
    (e : OpenPartialHomeomorph (E × E) (E × E))
    (mu : ι → Real) (xi : ι → E) {z : E} {eta : NNReal}
    (hu : z ∈ normalBall (I := I) Y x)
    (hinv : ContDiffOn Real ∞ (e.symm : E × E → E × E) e.target)
    (htgt : ∀ i, (z, xi i) ∈ e.target)
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    (hmu : ∀ i, 0 ≤ mu i) (hsum : ∑ i, mu i = 1) (heta : eta < 1)
    (hzero : invVelocitySum e mu xi z = 0) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    expMapDiffeo (I := I) Y.metric x z ∈
      (trivializationAt E (TangentSpace I) x).baseSet →
    ∃ L : E ≃L[Real] E,
      HasFDerivAt
        (fun u : E => normalReadCLM (I := I) Y x u (invVelocitySum e mu xi u))
        (L : E →L[Real] E) z := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  intro hbase
  obtain ⟨LS, hLS⟩ := invVelocitySum_inv e mu xi hinv htgt happrox hmu hsum heta
  have hK : HasFDerivAt (normalReadCLM (I := I) Y x)
      (fderiv Real (normalReadCLM (I := I) Y x) z) z :=
    ((normalReadCLM_cd (I := I) Y x hu hbase).differentiableAt
      (by simp)).hasFDerivAt
  have happ : HasFDerivAt
      (fun u : E => normalReadCLM (I := I) Y x u (invVelocitySum e mu xi u))
      ((normalReadCLM (I := I) Y x z).comp (LS : E →L[Real] E)) z := by
    simpa only [hzero, map_zero, add_zero] using hK.clm_apply hLS
  let KR : E ≃L[Real] E := normalReadCLE (I := I) Y x hu hbase
  let L : E ≃L[Real] E := LS.trans KR
  have hL : (L : E →L[Real] E) =
      (normalReadCLM (I := I) Y x z).comp (LS : E →L[Real] E) := by
    ext v
    change normalReadCLE (I := I) Y x hu hbase (LS v) =
      normalReadCLM (I := I) Y x z (LS v)
    exact congrArg (fun A : E →L[Real] E => A (LS v))
      (normalReadCLE_coe (I := I) Y x hu hbase)
  refine ⟨L, ?_⟩
  rw [hL]
  exact happ

namespace IsNormalDiag

theorem diagonalInverseCoordinates_normalPair_eq
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {q : NNReal} {delta : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q) (he : IsNormalDiag (I := I) Y hcomplete hconn x q delta e)
    (hf : NormalDiagFence (I := I) Y x q e) {w : E × E} (hw : w ∈ e.target) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
    (toBranch (I := I) Y hcomplete hconn x hq he).diagonalInverseCoordinates
        (normalPair (I := I) Y x w) =
      normalReadCLM (I := I) Y x w.1 (e.symm w).2 := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
    (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  have heData := he
  change e.source = Metric.ball (0 : E × E) q ∧
    e 0 = 0 ∧
    ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
    Metric.closedBall (0 : E × E) delta ⊆ e.target ∧
    ContDiffOn Real ∞ e.symm e.target ∧
    ∀ z ∈ Metric.closedBall (0 : E × E) q,
      normalPair (I := I) Y x (e z) =
        diagExp (I := I) Y.metric (normal_enorm (I := I) Y)
          (normalTangent (I := I) Y x z) at heData
  have hzBall : e.symm w ∈ Metric.ball (0 : E × E) q := by
    rw [← heData.1]
    exact e.map_target hw
  have hfence := hf
  change ∀ z ∈ Metric.closedBall (0 : E × E) q,
    z.1 ∈ normalBall (I := I) Y x ∧
    (e z).1 ∈ normalBall (I := I) Y x ∧
    (e z).2 ∈ normalBall (I := I) Y x at hfence
  have hzNormal : (e.symm w).1 ∈ normalBall (I := I) Y x :=
    (hfence (e.symm w) (Metric.ball_subset_closedBall hzBall)).1
  have hzNormLt : ‖(e.symm w).1‖ <
      expMapC2Radius (I := I) Y.metric x := by
    have hzNormal' := hzNormal
    change (e.symm w).1 ∈
      Metric.ball (0 : E) (expMapC2Radius (I := I) Y.metric x) at hzNormal'
    rwa [Metric.mem_ball, dist_zero_right] at hzNormal'
  have hzExpSource : (e.symm w).1 ∈
      (expMapDiffeo (I := I) Y.metric x).source :=
    mem_expMapDiffeo_source_of_norm_lt_radius (I := I) Y.metric x hzNormLt
  have hbase : expMapDiffeo (I := I) Y.metric x (e.symm w).1 ∈
      (trivializationAt E (TangentSpace I) x).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact NormalCoordinates.exp_target_sub_chart (I := I) Y.metric x
      ((expMapDiffeo (I := I) Y.metric x).map_source hzExpSource)
  have htransport := branch_coordinate_transport (I := I) Y hcomplete hconn x hq he hf
  unfold DiagonalInverseBranch.diagonalInverseCoordinates
  rw [htransport.2.2 w hw,
    ← normalTanHome_apply (I := I) Y x (e.symm w) hzNormal]
  change normalPhaseRead (I := I) Y x (e.symm w) = _
  rw [normalPhaseRead_eq (I := I) Y x hzNormal hbase,
    symm_fst_eq (I := I) Y hcomplete hconn x he hf hw]

theorem inv_cov_coord
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {q : NNReal} {delta : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q) (he : IsNormalDiag (I := I) Y hcomplete hconn x q delta e)
    (hf : NormalDiagFence (I := I) Y x q e)
    {z xi : E} (hw : (z, xi) ∈ e.target)
    (hzQ : z ∈ normalQuarter (I := I) Y x) (v : E) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
    let B := toBranch (I := I) Y hcomplete hconn x hq he
    mfderiv 𝓘(Real, E) I
        (fun u : E => expMapDiffeo (I := I) Y.metric x u) z
        (((DifferentialGeometry.Geometry.Curvature.metricCov (I := 𝓘(Real, E)) (M := E)
          (normalTotal (I := I) Y x)).toFun
          (fun u : E => (e.symm (u, xi)).2) z) v) =
      ((DifferentialGeometry.Geometry.Curvature.metricCov (I := I) (M := Y.M) Y.metric).toFun
        (fun y : Y.M => (B.inv
          (y, expMapDiffeo (I := I) Y.metric x xi)).snd)
        (expMapDiffeo (I := I) Y.metric x z))
        (mfderiv 𝓘(Real, E) I
          (fun u : E => expMapDiffeo (I := I) Y.metric x u) z v) := by
  classical
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
    (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  dsimp only
  let B := toBranch (I := I) Y hcomplete hconn x hq he
  let pt : Y.M := expMapDiffeo (I := I) Y.metric x xi
  let y0 : Y.M := expMapDiffeo (I := I) Y.metric x z
  let Vloc : E → E := fun u => (e.symm (u, xi)).2
  let VTan : (u : E) → TangentSpace 𝓘(Real, E) u := fun u => Vloc u
  let Zloc : (y : Y.M) → TangentSpace I y := fun y =>
    show TangentSpace I y from (B.inv (y, pt)).snd
  let Umod : Set E := (fun u : E => (u, xi)) ⁻¹' e.target
  have hUopen : IsOpen Umod := by
    exact e.open_target.preimage (continuous_id.prodMk continuous_const)
  have hzU : z ∈ Umod := hw
  have heData := he
  change e.source = Metric.ball (0 : E × E) q ∧
    e 0 = 0 ∧
    ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
    Metric.closedBall (0 : E × E) delta ⊆ e.target ∧
    ContDiffOn Real ∞ e.symm e.target ∧
    ∀ a ∈ Metric.closedBall (0 : E × E) q,
      normalPair (I := I) Y x (e a) =
        diagExp (I := I) Y.metric (normal_enorm (I := I) Y)
          (normalTangent (I := I) Y x a) at heData
  have hpair : ContDiffOn Real ∞ (fun u : E => (u, xi)) Umod :=
    (contDiff_id.prodMk contDiff_const).contDiffOn
  have hsymm : ContDiffOn Real ∞ (fun u : E => e.symm (u, xi)) Umod :=
    heData.2.2.2.2.1.comp hpair (by
      intro u hu
      exact hu)
  have hVfun : ContDiffOn Real ∞ Vloc Umod := by
    simpa only [Vloc] using hsymm.snd
  have hVsec : ContMDiffOn 𝓘(Real, E)
      (𝓘(Real, E).prod 𝓘(Real, E)) ∞
      (T% VTan) Umod := by
    exact contMDiffOn_vectorSpace_iff_contDiffOn.mpr (by simpa only [VTan] using hVfun)
  obtain ⟨Vexts, hVexts⟩ := exists_contMDiffSection_eqOn_nhd
    (I := 𝓘(Real, E)) (F := E) (V := TangentSpace 𝓘(Real, E))
    (n := (⊤ : ℕ∞)) (s := fun _ : Unit => VTan)
    (u := Umod) (p := z) (fun _ => hVsec) hUopen hzU
  let Vext : Cₛ^∞⟮𝓘(Real, E); E,
      (TangentSpace 𝓘(Real, E) : E → Type _)⟯ := Vexts ()
  have hVext : (fun u : E => Vext u) =ᶠ[nhds z] Vloc := by
    filter_upwards [hVexts] with u hu using hu ()
  let S : Set Y.M := (fun y : Y.M => (y, pt)) ⁻¹' B.dom
  have hSopen : IsOpen S := by
    change IsOpen ((fun y : Y.M => (y, pt)) ⁻¹' B.hom.target)
    exact B.hom.open_target.preimage (continuous_id.prodMk continuous_const)
  have htransport := branch_coordinate_transport (I := I) Y hcomplete hconn x hq he hf
  have hpairDom : normalPair (I := I) Y x (z, xi) ∈ B.dom := by
    rw [← htransport.2.1]
    refine ⟨(z, xi), hw, ?_⟩
    exact normalPairHome_apply (I := I) Y x (z, xi)
  have hyS : y0 ∈ S := by
    with_unfolding_all
      exact hpairDom
  have hdom : ∀ y ∈ S, (y, pt) ∈ B.dom := by
    intro y hy
    exact hy
  have hZsec : ContMDiffOn I I.tangent ∞
      (T% Zloc) S :=
    B.inv_vector_contMDiffOn_at_fixed_target hdom
  obtain ⟨Zexts, hZexts⟩ := exists_contMDiffSection_eqOn_nhd
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
    (s := fun _ : Unit => Zloc)
    (u := S) (p := y0) (fun _ => hZsec) hSopen hyS
  let Zext : Cₛ^∞⟮I; E, (TangentSpace I : Y.M → Type _)⟯ := Zexts ()
  have hZext : (fun y : Y.M => Zext y) =ᶠ[nhds y0]
      Zloc := by
    filter_upwards [hZexts] with y hy using hy ()
  let UQ := normalQuarter (I := I) Y x
  let WQ := normalQuarterImage (I := I) Y x
  let : SigmaCompactSpace UQ := normalQuarterSigma (I := I) Y x
  let : SigmaCompactSpace WQ := normalQuarterImageSigma (I := I) Y x
  let zQ : UQ := ⟨z, hzQ⟩
  let Phi := normalQuarterDiffeo (I := I) Y x
  have hback : Filter.Tendsto (fun a : WQ => ((Phi.symm a : UQ) : E))
      (nhds (Phi zQ)) (nhds z) := by
    have hc : ContinuousAt (fun a : WQ => ((Phi.symm a : UQ) : E))
        (Phi zQ) :=
      (continuous_subtype_val.comp Phi.symm.continuous).continuousAt
    have hz : ((Phi.symm (Phi zQ) : UQ) : E) = z := by
      simpa only [zQ] using congrArg Subtype.val (Phi.symm_apply_apply zQ)
    rw [← hz]
    exact hc
  have hfront : Filter.Tendsto (fun a : WQ => (a : Y.M))
      (nhds (Phi zQ)) (nhds y0) := by
    have hc : ContinuousAt (fun a : WQ => (a : Y.M)) (Phi zQ) :=
      continuous_subtype_val.continuousAt
    with_unfolding_all
      exact hc
  have hEq :
      (fun a : WQ =>
        DifferentialGeometry.Geometry.Curvature.restrictOpenTangentSection (I := I) WQ Zext a) =ᶠ[
        nhds (Phi zQ)]
      (fun a : WQ =>
        DifferentialGeometry.Geometry.Curvature.pushFwdSectionCross
          (I := 𝓘(Real, E)) (J := I) Phi
          (DifferentialGeometry.Geometry.Curvature.restrictOpenTangentSection
            (I := 𝓘(Real, E)) UQ Vext) a) := by
    filter_upwards [hfront.eventually hZext, hback.eventually hVext,
      hback.eventually (hUopen.mem_nhds hzU)] with a haZ haV haU
    let u : UQ := Phi.symm a
    have hau : Phi u = a := Phi.apply_symm_apply a
    rw [← hau] at haZ ⊢
    simp only [DifferentialGeometry.Geometry.Curvature.restrictOpenTangentSection_apply,
      DifferentialGeometry.Geometry.Curvature.pushFwdSectionCross_apply_at_image]
    rw [haZ, haV]
    have hInv := htransport.2.2 (((u : E), xi)) haU
    have hfst := symm_fst_eq (I := I) Y hcomplete hconn x he hf haU
    have hInv' : B.inv (normalPair (I := I) Y x ((u : E), xi)) =
        normalTangent (I := I) Y x ((u : E), (e.symm ((u : E), xi)).2) := by
      rw [hInv]
      congr 1
      exact Prod.ext hfst rfl
    change (B.inv (normalPair (I := I) Y x ((u : E), xi))).snd =
      mfderiv 𝓘(Real, E) I (Phi : UQ → WQ) u (Vloc (u : E))
    rw [hInv']
    change mfderiv 𝓘(Real, E) I
        (fun a : E => expMapDiffeo (I := I) Y.metric x a) (u : E)
        (Vloc (u : E)) = _
    exact (quarterDiffeo_mfd (I := I) Y x u (Vloc (u : E))).symm
  have hmap := normal_cov_map (I := I) Y x Vext Zext zQ v hEq
  have hVlocAt : MDifferentiableAt 𝓘(Real, E)
      (𝓘(Real, E).prod 𝓘(Real, E)) (T% VTan) z :=
    (hVsec.contMDiffAt (hUopen.mem_nhds hzU)).mdifferentiableAt (by simp)
  have hVextAt : MDifferentiableAt 𝓘(Real, E)
      (𝓘(Real, E).prod 𝓘(Real, E))
      (T% fun u : E => Vext u) z :=
    Vext.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hsrc := DifferentialGeometry.Geometry.Curvature.metricCov_congr_nhds
    (I := 𝓘(Real, E)) (M := E) (normalTotal (I := I) Y x)
    hVextAt hVlocAt hVext
  have hZlocAt : MDifferentiableAt I I.tangent
      (T% Zloc) y0 :=
    (hZsec.contMDiffAt (hSopen.mem_nhds hyS)).mdifferentiableAt (by simp)
  have hZextAt : MDifferentiableAt I I.tangent
      (T% fun y : Y.M => Zext y) y0 :=
    Zext.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have htgt := DifferentialGeometry.Geometry.Curvature.metricCov_congr_nhds
    (I := I) (M := Y.M) Y.metric hZextAt hZlocAt hZext
  rw [hsrc, htgt] at hmap
  with_unfolding_all
    exact hmap

theorem hess_inv_coord
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hb : NormalCoordMetricBounds (I := I) X) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn x q δ e)
    (hf : NormalDiagFence (I := I) (X.obj k) x q e)
    {z xi : E} (hw : (z, xi) ∈ e.target)
    (hzQ : z ∈ normalQuarter (I := I) (X.obj k) x)
    (v w : E) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun y : (X.obj k).M => TangentSpace I y) :=
      (X.obj k).riemBundle (I := I)
    letI : (y : (X.obj k).M) → InnerProductSpace Real (TangentSpace I y) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : (X.obj k).M => TangentSpace I y) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    let dExp := mfderiv 𝓘(Real, E) I
      (fun u : E => expMapDiffeo (I := I) (X.obj k).metric x u) z
    0 < ρ →
    2 * ρ < (q : Real) →
    ρ ≤ hb.radius k x →
    ρ / 2 ≤ metricCoerciveExpRadius (I := I) (X.obj k).metric x →
    max
      (riemannianEDist I x
        (expMapDiffeo (I := I) (X.obj k).metric x z))
      (riemannianEDist I x
        (expMapDiffeo (I := I) (X.obj k).metric x xi)) <
        ENNReal.ofReal (ρ / 2) →
    hessFun (I := I) (X.obj k).metric
        (CenterOfMass.halfSqDist
          (expMapDiffeo (I := I) (X.obj k).metric x xi))
        (expMapDiffeo (I := I) (X.obj k).metric x z)
        (dExp v) (dExp w) =
      -normalCoordMetric (I := I) (X.obj k) x z
        ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) z)
          (((DifferentialGeometry.Geometry.Curvature.metricCov
            (I := 𝓘(Real, E)) (M := E)
            (normalTotal (I := I) (X.obj k) x)).toFun
            (fun u : E => (tangentSpaceModelContinuousLinearEquiv
              (I := 𝓘(Real, E)) u).symm (e.symm (u, xi)).2) z)
            ((tangentSpaceModelContinuousLinearEquiv
              (I := 𝓘(Real, E)) z).symm v))) w := by
  classical
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun y : (X.obj k).M => TangentSpace I y) :=
    (X.obj k).riemBundle (I := I)
  let : (y : (X.obj k).M) → InnerProductSpace Real (TangentSpace I y) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : (X.obj k).M => TangentSpace I y) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  dsimp only
  intro hρ hρq hρmetric hρexp hpairs
  let B := toBranch (I := I) (X.obj k) hcomplete hconn x hq he
  let pt : (X.obj k).M :=
    expMapDiffeo (I := I) (X.obj k).metric x xi
  let y0 : (X.obj k).M :=
    expMapDiffeo (I := I) (X.obj k).metric x z
  let dExp := mfderiv 𝓘(Real, E) I
    (fun u : E => expMapDiffeo (I := I) (X.obj k).metric x u) z
  let Vloc : (u : E) → TangentSpace 𝓘(Real, E) u := fun u =>
    show TangentSpace 𝓘(Real, E) u from (e.symm (u, xi)).2
  let K : E :=
    ((DifferentialGeometry.Geometry.Curvature.metricCov
      (I := 𝓘(Real, E)) (M := E)
      (normalTotal (I := I) (X.obj k) x)).toFun Vloc z) v
  let Z : (y : (X.obj k).M) → TangentSpace I y := fun y =>
    show TangentSpace I y from (B.inv (y, pt)).snd
  let S : Set (X.obj k).M :=
    {y | max (riemannianEDist I x y) (riemannianEDist I x pt) <
      ENNReal.ofReal (ρ / 2)}
  have hSopen : IsOpen S := by
    dsimp only [S]
    exact isOpen_lt
      ((continuous_riemannianEDist (I := I) (X.obj k).metric x).max
        continuous_const) continuous_const
  have hyS : y0 ∈ S := by
    with_unfolding_all
      exact hpairs
  have hdom : ∀ y ∈ S, (y, pt) ∈ B.dom := by
    intro y hy
    exact (inv_is_min (I := I) hb k hcomplete hconn x hq he hf
      hρ hρq hρmetric hρexp (by
        with_unfolding_all
          exact hy)).choose_spec.1
  have hZat : MDifferentiableAt I I.tangent (T% Z) y0 :=
    ((B.inv_vector_contMDiffOn_at_fixed_target hdom).contMDiffAt (hSopen.mem_nhds hyS)).mdifferentiableAt
      (by simp)
  have hneg :
      (LeviCivita (I := I) (X.obj k).metric).toFun
          (fun y => -Z y) y0 (dExp v) =
        -(LeviCivita (I := I) (X.obj k).metric).toFun Z y0 (dExp v) := by
    have hsmul :=
      (LeviCivita (I := I) (X.obj k).metric).isCovariantDerivativeOnUniv.smul_const
        (-1 : Real) hZat
    have happ := congrArg (fun A => A (dExp v)) hsmul
    have hZneg : (-1 : Real) • Z = fun y => -Z y := by
      funext y
      simp
    rw [← hZneg]
    simpa using happ
  have hhess := hess_half_inv (I := I) hb k hcomplete hconn x hq he hf
    (dExp v) (dExp w) hρ hρq hρmetric hρexp hpairs
  have hcov := inv_cov_coord (I := I) (X.obj k) hcomplete hconn x
    hq he hf hw hzQ v
  have hcov' :
      (LeviCivita (I := I) (X.obj k).metric).toFun Z y0 (dExp v) =
        dExp K := by
    with_unfolding_all
      exact hcov.symm
  have hmain :
    hessFun (I := I) (X.obj k).metric
        (CenterOfMass.halfSqDist pt) y0 (dExp v) (dExp w) =
      -normalCoordMetric (I := I) (X.obj k) x z K w := by
    calc
      hessFun (I := I) (X.obj k).metric
          (CenterOfMass.halfSqDist pt) y0 (dExp v) (dExp w) =
        (X.obj k).metric.inner y0
          ((LeviCivita (I := I) (X.obj k).metric).toFun
            (fun y => -Z y) y0 (dExp v)) (dExp w) := by
              simpa only [B, Z, y0, pt] using hhess
      _ = (X.obj k).metric.inner y0
          (-(LeviCivita (I := I) (X.obj k).metric).toFun
            Z y0 (dExp v)) (dExp w) := by rw [hneg]
      _ = -((X.obj k).metric.inner y0
          ((LeviCivita (I := I) (X.obj k).metric).toFun
            Z y0 (dExp v)) (dExp w)) := by
              rw [ContinuousLinearMap.map_neg, neg_apply]
      _ = -((X.obj k).metric.inner y0 (dExp K) (dExp w)) := by
              rw [hcov']
      _ = -normalCoordMetric (I := I) (X.obj k) x z K w := by
              rw [normal_coord_metric_apply (I := I)]
  with_unfolding_all
    exact hmain

theorem inv_cov_expand
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hb : NormalCoordMetricBounds (I := I) X) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn x q δ e)
    {z xi : E} (hw : (z, xi) ∈ e.target)
    (hzQ : z ∈ normalQuarter (I := I) (X.obj k) x)
    (hzMetric : z ∈ Metric.ball (0 : E) (hb.radius k x)) (v : E) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) z)
        (((DifferentialGeometry.Geometry.Curvature.metricCov
          (I := 𝓘(Real, E)) (M := E)
          (normalTotal (I := I) (X.obj k) x)).toFun
          (fun u : E => (tangentSpaceModelContinuousLinearEquiv
            (I := 𝓘(Real, E)) u).symm (e.symm (u, xi)).2) z)
          ((tangentSpaceModelContinuousLinearEquiv
            (I := 𝓘(Real, E)) z).symm v)) =
      fderiv Real (fun u : E => (e.symm (u, xi)).2) z v +
        MetricKoszul.koszulVec
          ((hb.metric_equiv k x).coercive hzMetric)
          (fderiv Real (normalCoordMetric (I := I) (X.obj k) x) z)
          v (e.symm (z, xi)).2 := by
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : RiemannianBundle
      (fun y : (X.obj k).M => TangentSpace I y) :=
    (X.obj k).riemBundle (I := I)
  let : (y : (X.obj k).M) → InnerProductSpace Real (TangentSpace I y) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : (X.obj k).M => TangentSpace I y) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let V : E → E := fun u => (e.symm (u, xi)).2
  let VTan : (u : E) → TangentSpace 𝓘(Real, E) u := fun u => V u
  have heData := he
  change e.source = Metric.ball (0 : E × E) q ∧
    e 0 = 0 ∧
    ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
    Metric.closedBall (0 : E × E) δ ⊆ e.target ∧
    ContDiffOn Real ∞ e.symm e.target ∧
    ∀ a ∈ Metric.closedBall (0 : E × E) q,
      normalPair (I := I) (X.obj k) x (e a) =
        diagExp (I := I) (X.obj k).metric
          (normal_enorm (I := I) (X.obj k))
          (normalTangent (I := I) (X.obj k) x a) at heData
  have hInvAt : ContDiffAt Real ∞ (e.symm : E × E → E × E) (z, xi) :=
    (heData.2.2.2.2.1 (z, xi) hw).contDiffAt
      (e.open_target.mem_nhds hw)
  have hpair : ContDiffAt Real ∞ (fun u : E => (u, xi)) z :=
    (contDiff_id.prodMk contDiff_const).contDiffAt
  have hVcd : ContDiffAt Real ∞ V z := by
    with_unfolding_all
      exact (hInvAt.comp z hpair).snd
  have hVmd : MDifferentiableAt 𝓘(Real, E)
      (𝓘(Real, E).prod 𝓘(Real, E)) (T% VTan) z :=
    (contMDiffAt_vectorSpace_iff_contDiffAt.mpr
      (by simpa only [VTan] using hVcd)).mdifferentiableAt (by simp)
  have hzQuarter : z ∈ Metric.ball (0 : E)
      (expMapC2Radius (I := I) (X.obj k).metric x / 4) := by
    exact hzQ
  have hcov := normal_cov_eq_fderiv (I := I) (X.obj k) x z hzQuarter
    ((hb.metric_equiv k x).coercive hzMetric) V hVmd v
  simpa only [V, VTan, DifferentialGeometry.Geometry.Curvature.metricCov] using hcov

theorem hess_inv_lower
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hb : NormalCoordMetricBounds (I := I) X) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q eta : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn x q δ e)
    (hf : NormalDiagFence (I := I) (X.obj k) x q e)
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    {z xi : E} (hw : (z, xi) ∈ e.target)
    (hzQ : z ∈ normalQuarter (I := I) (X.obj k) x)
    (hzMetric : z ∈ Metric.ball (0 : E) (hb.radius k x)) (v : E) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle (I := I)
    letI : (y : (X.obj k).M) → InnerProductSpace Real (TangentSpace I y) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    let dExp := mfderiv 𝓘(Real, E) I
      (fun u : E ↦ expMapDiffeo (I := I) (X.obj k).metric x u) z
    0 < ρ →
    2 * ρ < (q : Real) →
    ρ ≤ hb.radius k x →
    ρ / 2 ≤ metricCoerciveExpRadius (I := I) (X.obj k).metric x →
    max
      (riemannianEDist I x
        (expMapDiffeo (I := I) (X.obj k).metric x z))
      (riemannianEDist I x
        (expMapDiffeo (I := I) (X.obj k).metric x xi)) <
        ENNReal.ofReal (ρ / 2) →
    (1 - 4 * (eta : Real) -
        12 * hb.metricC 1 * (q : Real)) *
        normalCoordMetric (I := I) (X.obj k) x z v v ≤
      hessFun (I := I) (X.obj k).metric
        (CenterOfMass.halfSqDist
          (expMapDiffeo (I := I) (X.obj k).metric x xi))
        (expMapDiffeo (I := I) (X.obj k).metric x z)
        (dExp v) (dExp v) := by
  classical
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle (I := I)
  let : (y : (X.obj k).M) → InnerProductSpace Real (TangentSpace I y) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  dsimp only
  intro hρ hρq hρmetric hρexp hpairs
  let V : E → E := fun u ↦ (e.symm (u, xi)).2
  let A : E →L[Real] E := fderiv Real V z
  let K : E := MetricKoszul.koszulVec
    ((hb.metric_equiv k x).coercive hzMetric)
    (fderiv Real (normalCoordMetric (I := I) (X.obj k) x) z)
    v (e.symm (z, xi)).2
  let g : E →L[Real] E →L[Real] Real :=
    normalCoordMetric (I := I) (X.obj k) x z
  have heData := he
  change e.source = Metric.ball (0 : E × E) q ∧
    e 0 = 0 ∧
    ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
    Metric.closedBall (0 : E × E) δ ⊆ e.target ∧
    ContDiffOn Real ∞ e.symm e.target ∧
    ∀ a ∈ Metric.closedBall (0 : E × E) q,
      normalPair (I := I) (X.obj k) x (e a) =
        diagExp (I := I) (X.obj k).metric
          (normal_enorm (I := I) (X.obj k))
          (normalTangent (I := I) (X.obj k) x a) at heData
  have hInvDiff : DifferentiableAt Real
      (e.symm : E × E → E × E) (z, xi) :=
    ((heData.2.2.2.2.1 (z, xi) hw).contDiffAt
      (e.open_target.mem_nhds hw)).differentiableAt (by simp)
  have hAop : ‖A + ContinuousLinearMap.id Real E‖ ≤ (eta : Real) := by
    simpa only [A, V] using PhaseFlow.invVelocity_fderiv_le happrox
      (e.open_target.mem_nhds hw) hInvDiff
  have hAeval :
      ‖(A + ContinuousLinearMap.id Real E) v‖ ≤ (eta : Real) * ‖v‖ :=
    (A + ContinuousLinearMap.id Real E).le_opNorm v |>.trans
      (mul_le_mul_of_nonneg_right hAop (norm_nonneg v))
  have hpre : e.symm (z, xi) ∈ Metric.ball (0 : E × E) q := by
    rw [← heData.1]
    exact e.map_target hw
  have hpreNorm : ‖e.symm (z, xi)‖ < (q : Real) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hpre
  have hVnorm : ‖(e.symm (z, xi)).2‖ ≤ (q : Real) :=
    (norm_snd_le (e.symm (z, xi))).trans hpreNorm.le
  have hKnorm : ‖K‖ ≤ 3 * hb.metricC 1 * ‖v‖ * (q : Real) := by
    with_unfolding_all
      refine (hb.koszul_vec_norm_le k x hzMetric v
        (e.symm (z, xi)).2).trans ?_
    exact mul_le_mul_of_nonneg_left hVnorm
      (mul_nonneg
        (mul_nonneg (by norm_num) (hb.metricC_nonneg 1)) (norm_nonneg v))
  have hquad := hb.metric_equiv k x z hzMetric v
  have hg0 : 0 ≤ g v v := by
    dsimp only [g]
    exact (mul_nonneg (by norm_num) (sq_nonneg ‖v‖)).trans hquad.1
  have hvSq : ‖v‖ ^ 2 ≤ 2 * g v v := by
    dsimp only [g]
    nlinarith [hquad.1]
  have hAabs :
      |g ((A + ContinuousLinearMap.id Real E) v) v| ≤
        4 * (eta : Real) * g v v := by
    calc
      |g ((A + ContinuousLinearMap.id Real E) v) v| ≤
          2 * ‖(A + ContinuousLinearMap.id Real E) v‖ * ‖v‖ := by
            dsimp only [g]
            exact NormalCoordMetricEquivOn.abs_apply_le
              (hb.metric_equiv k x) hzMetric _ _
      _ ≤ 2 * ((eta : Real) * ‖v‖) * ‖v‖ := by
        gcongr
      _ ≤ 4 * (eta : Real) * g v v := by
        have heta0 : 0 ≤ (eta : Real) := NNReal.coe_nonneg eta
        nlinarith
  have hKabs : |g K v| ≤ 12 * hb.metricC 1 * (q : Real) * g v v := by
    calc
      |g K v| ≤ 2 * ‖K‖ * ‖v‖ := by
        dsimp only [g]
        exact NormalCoordMetricEquivOn.abs_apply_le
          (hb.metric_equiv k x) hzMetric _ _
      _ ≤ 2 * (3 * hb.metricC 1 * ‖v‖ * (q : Real)) * ‖v‖ := by
        gcongr
      _ ≤ 12 * hb.metricC 1 * (q : Real) * g v v := by
        have hC0 := hb.metricC_nonneg 1
        have hq0 : 0 ≤ (q : Real) := NNReal.coe_nonneg q
        calc
          2 * (3 * hb.metricC 1 * ‖v‖ * (q : Real)) * ‖v‖ =
              6 * hb.metricC 1 * (q : Real) * ‖v‖ ^ 2 := by ring
          _ ≤ 6 * hb.metricC 1 * (q : Real) * (2 * g v v) := by
            gcongr
          _ = 12 * hb.metricC 1 * (q : Real) * g v v := by ring
  have hdecomp :
      -g (A v + K) v =
        g v v - g ((A + ContinuousLinearMap.id Real E) v) v - g K v := by
    have hAg : g (A v) v =
        g ((A + ContinuousLinearMap.id Real E) v) v - g v v := by
      have hsum : (A + ContinuousLinearMap.id Real E) v = A v + v := by
        simp only [add_apply, ContinuousLinearMap.id_apply]
      rw [hsum, map_add, add_apply]
      ring
    calc
      -g (A v + K) v = -(g (A v) v + g K v) := by
        rw [map_add, add_apply]
      _ = -(g ((A + ContinuousLinearMap.id Real E) v) v -
          g v v + g K v) := by rw [hAg]
      _ = g v v - g ((A + ContinuousLinearMap.id Real E) v) v -
          g K v := by ring
  have hhess := hess_inv_coord (I := I) hb k hcomplete hconn x hq he hf
    hw hzQ v v hρ hρq hρmetric hρexp hpairs
  have hcov := inv_cov_expand (I := I) hb k hcomplete hconn x he hw hzQ
    hzMetric v
  have hhess' :
      hessFun (I := I) (X.obj k).metric
          (CenterOfMass.halfSqDist
            (expMapDiffeo (I := I) (X.obj k).metric x xi))
          (expMapDiffeo (I := I) (X.obj k).metric x z)
          (mfderiv 𝓘(Real, E) I
            (fun u : E ↦ expMapDiffeo (I := I) (X.obj k).metric x u) z v)
          (mfderiv 𝓘(Real, E) I
            (fun u : E ↦ expMapDiffeo (I := I) (X.obj k).metric x u) z v) =
        -g (A v + K) v := by
    rw [hhess, hcov]
  rw [hhess', hdecomp]
  have hAupper : g ((A + ContinuousLinearMap.id Real E) v) v ≤
      4 * (eta : Real) * g v v := (le_abs_self _).trans hAabs
  have hKupper : g K v ≤
      12 * hb.metricC 1 * (q : Real) * g v v :=
    (le_abs_self _).trans hKabs
  nlinarith

theorem hess_inv_sixth
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hb : NormalCoordMetricBounds (I := I) X) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q eta : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn x q δ e)
    (hf : NormalDiagFence (I := I) (X.obj k) x q e)
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    (heta : eta < (1 / 24 : NNReal))
    (hqAcc : 3 * hb.metricC 1 * (2 * (q : Real)) ^ 2 ≤
      (2 / 3 : Real) * (q : Real))
    {z xi : E} (hw : (z, xi) ∈ e.target)
    (hzQ : z ∈ normalQuarter (I := I) (X.obj k) x)
    (hzMetric : z ∈ Metric.ball (0 : E) (hb.radius k x)) (v : E) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle (I := I)
    letI : (y : (X.obj k).M) → InnerProductSpace Real (TangentSpace I y) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    let dExp := mfderiv 𝓘(Real, E) I
      (fun u : E ↦ expMapDiffeo (I := I) (X.obj k).metric x u) z
    0 < ρ →
    2 * ρ < (q : Real) →
    ρ ≤ hb.radius k x →
    ρ / 2 ≤ metricCoerciveExpRadius (I := I) (X.obj k).metric x →
    max
      (riemannianEDist I x
        (expMapDiffeo (I := I) (X.obj k).metric x z))
      (riemannianEDist I x
        (expMapDiffeo (I := I) (X.obj k).metric x xi)) <
        ENNReal.ofReal (ρ / 2) →
    (1 / 6 : Real) *
        normalCoordMetric (I := I) (X.obj k) x z v v ≤
      hessFun (I := I) (X.obj k).metric
        (CenterOfMass.halfSqDist
          (expMapDiffeo (I := I) (X.obj k).metric x xi))
        (expMapDiffeo (I := I) (X.obj k).metric x z)
        (dExp v) (dExp v) := by
  classical
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle (I := I)
  let : (y : (X.obj k).M) → InnerProductSpace Real (TangentSpace I y) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  dsimp only
  intro hρ hρq hρmetric hρexp hpairs
  have hlower := hess_inv_lower (I := I) hb k hcomplete hconn x hq he hf
    happrox hw hzQ hzMetric v hρ hρq hρmetric hρexp hpairs
  have hqReal : 0 < (q : Real) := by exact_mod_cast hq
  have hqCoef : 12 * hb.metricC 1 * (q : Real) ≤ (2 / 3 : Real) := by
    refine le_of_mul_le_mul_right ?_ hqReal
    nlinarith [hqAcc]
  have hetaReal : (eta : Real) < (1 / 24 : Real) := by
    exact_mod_cast heta
  have hcoef : (1 / 6 : Real) ≤
      1 - 4 * (eta : Real) - 12 * hb.metricC 1 * (q : Real) := by
    nlinarith
  have hquad := hb.metric_equiv k x z hzMetric v
  have hg0 : 0 ≤ normalCoordMetric (I := I) (X.obj k) x z v v :=
    (mul_nonneg (by norm_num) (sq_nonneg ‖v‖)).trans hquad.1
  exact (mul_le_mul_of_nonneg_right hcoef hg0).trans hlower

omit [CompleteSpace E] in
theorem chartCenterOfMassEquation_factor
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {c : NormalChartAt (I := I) Y x}
    {q : NNReal} {delta : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) Y hcomplete hconn x q delta e (c := c))
    (hf : NormalDiagFence (I := I) Y x q e (c := c))
    {ι : Type} [Fintype ι] (z : E) (mu : ι → Real) (xi : ι → E)
    (htgt : ∀ i, (z, xi i) ∈ e.target) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
    chartCenterOfMassEquation (I := I) Y.metric (normal_enorm (I := I) Y) x c
        (IsNormalDiag.toBranch (I := I) Y hcomplete hconn x hq he)
        z (mu, xi) =
      invVelocitySum e mu xi z := by
  classical
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
    (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  unfold chartCenterOfMassEquation invVelocitySum
  apply Finset.sum_congr rfl
  intro i _hi
  congr 1
  change
    (IsNormalDiag.toBranch (I := I) Y hcomplete hconn x hq he).chartDiagonalInverseCoordinates c
        (normalPair (I := I) Y x (z, xi i) (c := c)) =
      (e.symm (z, xi i)).2
  exact IsNormalDiag.chartDiagonalInverseCoordinates_normalPair (I := I) Y hcomplete hconn x
    hq he hf (htgt i)

omit [CompleteSpace E] in
theorem chartCenterOfMassEquation_zero_iff
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {c : NormalChartAt (I := I) Y x}
    {q : NNReal} {delta : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) Y hcomplete hconn x q delta e (c := c))
    (hf : NormalDiagFence (I := I) Y x q e (c := c))
    {ι : Type} [Fintype ι] (z : E) (mu : ι → Real) (xi : ι → E)
    (htgt : ∀ i, (z, xi i) ∈ e.target) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
    (chartCenterOfMassEquation (I := I) Y.metric (normal_enorm (I := I) Y) x c
        (IsNormalDiag.toBranch (I := I) Y hcomplete hconn x hq he)
        z (mu, xi) = 0 ↔
      invVelocitySum e mu xi z = 0) := by
  rw [chartCenterOfMassEquation_factor (I := I) Y hcomplete hconn x
    hq he hf z mu xi htgt]

omit [CompleteSpace E] in
theorem HasCenterOfMassChartSolution.target_mem
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {c : NormalChartAt (I := I) Y x}
    {q : NNReal} {delta : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) Y hcomplete hconn x q delta e (c := c))
    {ι : Type} [Fintype ι] (z : E) (mu : ι → Real) (xi : ι → E) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : Y.M ↦ TangentSpace I y) :=
      Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
    HasCenterOfMassChartSolution (I := I) Y.metric (normal_enorm (I := I) Y) x c
        (IsNormalDiag.toBranch (I := I) Y hcomplete hconn x hq he)
        z (mu, xi) →
      ∀ i, (z, xi i) ∈ e.target := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : Y.M ↦ TangentSpace I y) :=
    Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  intro hsol
  rcases hsol with ⟨hzBall, hxiBall, hdom, _hzero, _hstrict⟩
  have hzTarget : c.hom z ∈ c.restrictBall.target := by
    have hmap := c.restrictBall.map_source hzBall
    change c.hom z ∈ c.restrictBall.target at hmap
    exact hmap
  have hxiTarget (i : ι) : c.hom (xi i) ∈ c.restrictBall.target := by
    have hmap := c.restrictBall.map_source (hxiBall i)
    change c.hom (xi i) ∈ c.restrictBall.target at hmap
    exact hmap
  intro i
  have hout := IsNormalDiag.target_of_inv_dom (I := I) Y hcomplete hconn x
    hq he hzTarget (hxiTarget i) (hdom i).1
  have hzDecode : c.inv (c.hom z) = z :=
    c.hom.left_inv (c.ball_subset hzBall)
  have hxiDecode : c.inv (c.hom (xi i)) = xi i :=
    c.hom.left_inv (c.ball_subset (hxiBall i))
  rwa [hzDecode, hxiDecode] at hout

omit [CompleteSpace E] in
theorem HasCenterOfMassChartSolution.invVelocity_zero
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {c : NormalChartAt (I := I) Y x}
    {q : NNReal} {delta : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) Y hcomplete hconn x q delta e (c := c))
    (hf : NormalDiagFence (I := I) Y x q e (c := c))
    {ι : Type} [Fintype ι] (z : E) (mu : ι → Real) (xi : ι → E) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : Y.M ↦ TangentSpace I y) :=
      Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
    HasCenterOfMassChartSolution (I := I) Y.metric (normal_enorm (I := I) Y) x c
        (IsNormalDiag.toBranch (I := I) Y hcomplete hconn x hq he)
        z (mu, xi) →
      invVelocitySum e mu xi z = 0 := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : Y.M ↦ TangentSpace I y) :=
    Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  intro hsol
  have htgt := HasCenterOfMassChartSolution.target_mem (I := I) Y hcomplete hconn x
    hq he z mu xi hsol
  exact (IsNormalDiag.chartCenterOfMassEquation_zero_iff (I := I) Y hcomplete hconn x
    hq he hf z mu xi htgt).mp hsol.2.2.2.1

theorem chartCenterOfMassEquation_has_invertible_derivative
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {c : NormalChartAt (I := I) Y x}
    {q : NNReal} {delta : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) Y hcomplete hconn x q delta e (c := c))
    (hf : NormalDiagFence (I := I) Y x q e (c := c))
    {eta : NNReal}
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    (heta : eta < 1)
    {ι : Type} [Fintype ι] (z : E) (mu : ι → Real) (xi : ι → E)
    (htgt : ∀ i, (z, xi i) ∈ e.target)
    (hmu : ∀ i, 0 ≤ mu i) (hsum : ∑ i, mu i = 1) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
    ∃ L : E ≃L[Real] E,
      HasFDerivAt
        (fun u : E =>
          chartCenterOfMassEquation (I := I) Y.metric (normal_enorm (I := I) Y) x c
            (IsNormalDiag.toBranch (I := I) Y hcomplete hconn x hq he)
            u (mu, xi))
        (L : E →L[Real] E) z := by
  classical
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
    (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  have heData := he
  change e.source = Metric.ball (0 : E × E) q ∧
    e 0 = 0 ∧
    ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
    Metric.closedBall (0 : E × E) delta ⊆ e.target ∧
    ContDiffOn Real ∞ e.symm e.target ∧
    ∀ a ∈ Metric.closedBall (0 : E × E) q,
      normalPair (I := I) Y x (e a) (c := c) =
        diagExp (I := I) Y.metric (normal_enorm (I := I) Y)
          (normalTangent (I := I) Y x a (c := c)) at heData
  have hinv : ContDiffOn Real ∞ (e.symm : E × E → E × E) e.target :=
    heData.2.2.2.2.1
  obtain ⟨L, hL⟩ :=
    invVelocitySum_inv e mu xi hinv htgt happrox hmu hsum heta
  have htgtNhd : ∀ i, ∀ᶠ u in nhds z, (u, xi i) ∈ e.target := by
    intro i
    have hpair : ContinuousAt (fun u : E => (u, xi i)) z := by fun_prop
    exact hpair.preimage_mem_nhds (e.open_target.mem_nhds (htgt i))
  have heq :
      (fun u : E =>
        chartCenterOfMassEquation (I := I) Y.metric (normal_enorm (I := I) Y) x c
          (IsNormalDiag.toBranch (I := I) Y hcomplete hconn x hq he)
          u (mu, xi)) =ᶠ[nhds z]
      invVelocitySum e mu xi := by
    filter_upwards [Filter.eventually_all.mpr htgtNhd] with u hu
    exact chartCenterOfMassEquation_factor (I := I) Y hcomplete hconn x
      hq he hf u mu xi hu
  exact ⟨L, hL.congr_of_eventuallyEq heq⟩

theorem chartCenterOfMassEquation_has_strict_solution
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {c : NormalChartAt (I := I) Y x}
    {q : NNReal} {delta : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) Y hcomplete hconn x q delta e (c := c))
    (hf : NormalDiagFence (I := I) Y x q e (c := c))
    {eta : NNReal}
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    (heta : eta < 1)
    {ι : Type} [Fintype ι] (z : E) (mu : ι → Real) (xi : ι → E)
    (htgt : ∀ i, (z, xi i) ∈ e.target)
    (hmu : ∀ i, 0 ≤ mu i) (hsum : ∑ i, mu i = 1)
    (hdata :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : IsManifold I 1 Y.M := IsManifold.of_le
        (I := I) (M := Y.M) (n := ∞) (by decide)
      letI : SigmaCompactSpace Y.M := Y.sigmaCompact
      letI : T2Space Y.M := Y.t2
      letI : ConnectedSpace Y.M := hconn
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      letI : TopologicalSpace.MetrizableSpace Y.M :=
        Manifold.metrizableSpace I Y.M
      letI : T3Space Y.M := inferInstance
      letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
        Y.riemBundle (I := I)
      letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
        Y.riemInner (I := I)
      letI : IsContinuousRiemannianBundle E
        (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
      letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
      letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
      let B := IsNormalDiag.toBranch (I := I) Y hcomplete hconn x hq he
      z ∈ Metric.ball (0 : E) c.radius ∧
        (∀ i, xi i ∈ Metric.ball (0 : E) c.radius) ∧
        (∀ i, (c.hom z, c.hom (xi i)) ∈ B.chartCoordinateDomain c) ∧
        chartCenterOfMassEquation (I := I) Y.metric (normal_enorm (I := I) Y) x c
          B z (mu, xi) = 0) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
    let B := IsNormalDiag.toBranch (I := I) Y hcomplete hconn x hq he
    ∃ L : E ≃L[Real] E,
      HasFDerivAt
          (fun u : E =>
            chartCenterOfMassEquation (I := I) Y.metric (normal_enorm (I := I) Y)
              x c B u (mu, xi))
          (L : E →L[Real] E) z ∧
        ∃ (f : ((ι → Real) × (ι → E)) → E)
            (Df : ((ι → Real) × (ι → E)) →L[Real] E),
          f (mu, xi) = z ∧ HasStrictFDerivAt f Df (mu, xi) ∧
            (∀ᶠ params in nhds (mu, xi),
              chartCenterOfMassEquation (I := I) Y.metric (normal_enorm (I := I) Y)
                x c B (f params) params = 0) ∧
            (∀ᶠ zp in nhds (z, (mu, xi)),
              chartCenterOfMassEquation (I := I) Y.metric (normal_enorm (I := I) Y)
                  x c B zp.1 zp.2 = 0 →
                zp.1 = f zp.2) := by
  classical
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  let B := IsNormalDiag.toBranch (I := I) Y hcomplete hconn x hq he
  rcases hdata with ⟨hz, hxi, hdom, hzero⟩
  obtain ⟨L, hL⟩ := chartCenterOfMassEquation_has_invertible_derivative (I := I) Y hcomplete hconn x hq he hf
    happrox heta z mu xi htgt hmu hsum
  refine ⟨L, hL, ?_⟩
  exact chartCenterOfMassEquation_implicitFunction_hasStrictFDerivAt (I := I) Y.metric (normal_enorm (I := I) Y)
    x c B z (mu, xi) hz hxi hdom ⟨L, hL⟩ hzero

theorem chartCenterOfMassEquation_has_contDiff_solution
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {c : NormalChartAt (I := I) Y x}
    {q : NNReal} {delta : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) Y hcomplete hconn x q delta e (c := c))
    (hf : NormalDiagFence (I := I) Y x q e (c := c))
    {eta : NNReal}
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    (heta : eta < 1)
    {ι : Type} [Fintype ι] (z : E) (mu : ι → Real) (xi : ι → E)
    (n : Nat) (hn : 1 ≤ n)
    (htgt : ∀ i, (z, xi i) ∈ e.target)
    (hmu : ∀ i, 0 ≤ mu i) (hsum : ∑ i, mu i = 1)
    (hdata :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : IsManifold I 1 Y.M := IsManifold.of_le
        (I := I) (M := Y.M) (n := ∞) (by decide)
      letI : SigmaCompactSpace Y.M := Y.sigmaCompact
      letI : T2Space Y.M := Y.t2
      letI : ConnectedSpace Y.M := hconn
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      letI : TopologicalSpace.MetrizableSpace Y.M :=
        Manifold.metrizableSpace I Y.M
      letI : T3Space Y.M := inferInstance
      letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
        Y.riemBundle (I := I)
      letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
        Y.riemInner (I := I)
      letI : IsContinuousRiemannianBundle E
        (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
      letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
      letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
      let B := IsNormalDiag.toBranch (I := I) Y hcomplete hconn x hq he
      z ∈ Metric.ball (0 : E) c.radius ∧
        (∀ i, xi i ∈ Metric.ball (0 : E) c.radius) ∧
        (∀ i, (c.hom z, c.hom (xi i)) ∈ B.chartCoordinateDomain c) ∧
        chartCenterOfMassEquation (I := I) Y.metric (normal_enorm (I := I) Y) x c
          B z (mu, xi) = 0) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
    let B := IsNormalDiag.toBranch (I := I) Y hcomplete hconn x hq he
    ∃ f : ((ι → Real) × (ι → E)) → E,
      f (mu, xi) = z ∧ ContDiffAt Real (n : ℕ∞) f (mu, xi) ∧
        (∀ᶠ params in nhds (mu, xi),
          chartCenterOfMassEquation (I := I) Y.metric (normal_enorm (I := I) Y)
            x c B (f params) params = 0) ∧
        (∀ᶠ zp in nhds (z, (mu, xi)),
          chartCenterOfMassEquation (I := I) Y.metric (normal_enorm (I := I) Y)
              x c B zp.1 zp.2 = 0 →
            zp.1 = f zp.2) := by
  classical
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  let B := IsNormalDiag.toBranch (I := I) Y hcomplete hconn x hq he
  rcases hdata with ⟨hz, hxi, hdom, hzero⟩
  obtain ⟨L, hL⟩ := chartCenterOfMassEquation_has_invertible_derivative (I := I) Y hcomplete hconn x hq he hf
    happrox heta z mu xi htgt hmu hsum
  exact chartCenterOfMassEquation_implicitFunction_contDiffAt (I := I) Y.metric (normal_enorm (I := I) Y)
    x c B z (mu, xi) n hn hz hxi hdom ⟨L, hL⟩ hzero
theorem normalChartCenterOfMassEquationWithBranch_factor
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {q : NNReal} {delta : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q) (he : IsNormalDiag (I := I) Y hcomplete hconn x q delta e)
    (hf : NormalDiagFence (I := I) Y x q e)
    {ι : Type} [Fintype ι] (z : E) (mu : ι → Real) (xi : ι → E)
    (htgt : ∀ i, (z, xi i) ∈ e.target) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
    normalChartCenterOfMassEquationWithBranch (I := I) Y.metric (normal_enorm (I := I) Y) x
        (toBranch (I := I) Y hcomplete hconn x hq he) z (mu, xi) =
      normalReadCLM (I := I) Y x z (invVelocitySum e mu xi z) := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
    (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  unfold normalChartCenterOfMassEquationWithBranch invVelocitySum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul]
  congr 1
  change (toBranch (I := I) Y hcomplete hconn x hq he).diagonalInverseCoordinates
      (normalPair (I := I) Y x (z, xi i)) =
    normalReadCLM (I := I) Y x z (e.symm (z, xi i)).2
  exact diagonalInverseCoordinates_normalPair_eq (I := I) Y hcomplete hconn x hq he hf (htgt i)

theorem normalChartCenterOfMass_zero_iff
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {q : NNReal} {delta : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q) (he : IsNormalDiag (I := I) Y hcomplete hconn x q delta e)
    (hf : NormalDiagFence (I := I) Y x q e)
    {ι : Type} [Fintype ι] (z : E) (mu : ι → Real) (xi : ι → E)
    (htgt : ∀ i, (z, xi i) ∈ e.target)
    (hz : z ∈ normalBall (I := I) Y x) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
    (normalChartCenterOfMassEquationWithBranch (I := I) Y.metric (normal_enorm (I := I) Y) x
        (toBranch (I := I) Y hcomplete hconn x hq he) z (mu, xi) = 0 ↔
      invVelocitySum e mu xi z = 0) := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
    (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  have hzNormLt : ‖z‖ < expMapC2Radius (I := I) Y.metric x := by
    have hz' := hz
    change z ∈ Metric.ball (0 : E)
      (expMapC2Radius (I := I) Y.metric x) at hz'
    rwa [Metric.mem_ball, dist_zero_right] at hz'
  have hzSource : z ∈ (expMapDiffeo (I := I) Y.metric x).source :=
    mem_expMapDiffeo_source_of_norm_lt_radius (I := I) Y.metric x hzNormLt
  have hbase : expMapDiffeo (I := I) Y.metric x z ∈
      (trivializationAt E (TangentSpace I) x).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact NormalCoordinates.exp_target_sub_chart (I := I) Y.metric x
      ((expMapDiffeo (I := I) Y.metric x).map_source hzSource)
  rw [normalChartCenterOfMassEquationWithBranch_factor (I := I) Y hcomplete hconn x hq he hf z mu xi htgt,
    ← normalReadCLE_coe (I := I) Y x hz hbase]
  exact (normalReadCLE (I := I) Y x hz hbase).map_eq_zero_iff

theorem chartCenterOfMassEquation_solution_of_inverse_velocity_sum
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {q : NNReal} {delta : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) Y hcomplete hconn x q delta e
      (c := c2RadiusNormalBallChart (I := I) Y x))
    (hf : NormalDiagFence (I := I) Y x q e
      (c := c2RadiusNormalBallChart (I := I) Y x))
    {eta : NNReal}
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    (heta : eta < 1)
    {ι : Type} [Fintype ι] (z : E) (mu : ι → Real) (xi : ι → E)
    (htgt : ∀ i, (z, xi i) ∈ e.target)
    (hmu : ∀ i, 0 ≤ mu i) (hsum : ∑ i, mu i = 1)
    (hz : z ∈ normalBall (I := I) Y x)
    (hvel : invVelocitySum e mu xi z = 0) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
    let c := c2RadiusNormalBallChart (I := I) Y x
    let B := IsNormalDiag.toBranch (I := I) Y hcomplete hconn x hq he
    ∃ L : E ≃L[Real] E,
      HasFDerivAt
          (fun u : E =>
            chartCenterOfMassEquation (I := I) Y.metric (normal_enorm (I := I) Y)
              x c B u (mu, xi))
          (L : E →L[Real] E) z ∧
        ∃ (f : ((ι → Real) × (ι → E)) → E)
            (Df : ((ι → Real) × (ι → E)) →L[Real] E),
          f (mu, xi) = z ∧ HasStrictFDerivAt f Df (mu, xi) ∧
            (∀ᶠ params in nhds (mu, xi),
              chartCenterOfMassEquation (I := I) Y.metric (normal_enorm (I := I) Y)
                x c B (f params) params = 0) ∧
            (∀ᶠ zp in nhds (z, (mu, xi)),
              chartCenterOfMassEquation (I := I) Y.metric (normal_enorm (I := I) Y)
                  x c B zp.1 zp.2 = 0 →
                zp.1 = f zp.2) := by
  classical
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  let c := c2RadiusNormalBallChart (I := I) Y x
  let B := IsNormalDiag.toBranch (I := I) Y hcomplete hconn x hq he
  have hzBall : z ∈ Metric.ball (0 : E) c.radius := by
    with_unfolding_all
      exact hz
  have hxiBall (i : ι) : xi i ∈ Metric.ball (0 : E) c.radius :=
    (IsNormalDiag.target_mem_ball (I := I) Y hcomplete hconn x
      he hf (htgt i)).2
  have hzTarget : c.hom z ∈ c.restrictBall.target := by
    have hmap := c.restrictBall.map_source hzBall
    simpa only [NormalBallChart.restrict_ball_apply] using hmap
  have hdom (i : ι) :
      (c.hom z, c.hom (xi i)) ∈ B.chartCoordinateDomain c := by
    have hpair :
        normalPair (I := I) Y x (z, xi i) (c := c) ∈ B.dom := by
      rw [← (IsNormalDiag.branch_coordinate_transport (I := I) Y hcomplete hconn
        x hq he hf).2.1]
      refine ⟨(z, xi i), htgt i, ?_⟩
      exact c.pairHome_apply (z, xi i)
    refine ⟨?_, hzTarget⟩
    simpa only [normalPair, NormalBallChart.pair] using hpair
  have hzeroC :
      chartCenterOfMassEquation (I := I) Y.metric (normal_enorm (I := I) Y)
        x c B z (mu, xi) = 0 :=
    (IsNormalDiag.chartCenterOfMassEquation_zero_iff (I := I) Y hcomplete hconn x
      hq he hf z mu xi htgt).mpr hvel
  exact IsNormalDiag.chartCenterOfMassEquation_has_strict_solution (I := I) Y hcomplete hconn x
    hq he hf happrox heta z mu xi htgt hmu hsum
      ⟨hzBall, hxiBall, hdom, hzeroC⟩

theorem normalChartCenterOfMassEquationWithBranch_has_invertible_derivative
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {q : NNReal} {delta : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q) (he : IsNormalDiag (I := I) Y hcomplete hconn x q delta e)
    (hf : NormalDiagFence (I := I) Y x q e)
    {eta : NNReal}
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    (heta : eta < 1)
    {ι : Type} [Fintype ι] (z : E) (mu : ι → Real) (xi : ι → E)
    (htgt : ∀ i, (z, xi i) ∈ e.target)
    (hmu : ∀ i, 0 ≤ mu i) (hsum : ∑ i, mu i = 1) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
    normalChartCenterOfMassEquationWithBranch (I := I) Y.metric (normal_enorm (I := I) Y) x
        (toBranch (I := I) Y hcomplete hconn x hq he) z (mu, xi) = 0 →
      ∃ L : E ≃L[Real] E,
      HasFDerivAt
        (fun u : E => normalChartCenterOfMassEquationWithBranch (I := I) Y.metric
          (normal_enorm (I := I) Y) x
          (toBranch (I := I) Y hcomplete hconn x hq he) u (mu, xi))
        (L : E →L[Real] E) z := by
  classical
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
    (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  intro hzero
  have heData := he
  change e.source = Metric.ball (0 : E × E) q ∧
    e 0 = 0 ∧
    ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
    Metric.closedBall (0 : E × E) delta ⊆ e.target ∧
    ContDiffOn Real ∞ e.symm e.target ∧
    ∀ a ∈ Metric.closedBall (0 : E × E) q,
      normalPair (I := I) Y x (e a) =
        diagExp (I := I) Y.metric (normal_enorm (I := I) Y)
          (normalTangent (I := I) Y x a) at heData
  have hinv : ContDiffOn Real ∞ (e.symm : E × E → E × E) e.target :=
    heData.2.2.2.2.1
  have huniv : (Finset.univ : Finset ι).Nonempty := by
    by_contra hne
    have hempty : (Finset.univ : Finset ι) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hempty] at hsum
    simp at hsum
  obtain ⟨i0, hi0⟩ := huniv
  have hzBall : e.symm (z, xi i0) ∈ Metric.ball (0 : E × E) q := by
    rw [← heData.1]
    exact e.map_target (htgt i0)
  have hfence := hf
  change ∀ a ∈ Metric.closedBall (0 : E × E) q,
    a.1 ∈ normalBall (I := I) Y x ∧
    (e a).1 ∈ normalBall (I := I) Y x ∧
    (e a).2 ∈ normalBall (I := I) Y x at hfence
  have hzNormal : z ∈ normalBall (I := I) Y x := by
    have hz := (hfence (e.symm (z, xi i0))
      (Metric.ball_subset_closedBall hzBall)).2.1
    simpa only [e.right_inv (htgt i0)] using hz
  have hzNormLt : ‖z‖ < expMapC2Radius (I := I) Y.metric x := by
    have hzNormal' := hzNormal
    change z ∈ Metric.ball (0 : E)
      (expMapC2Radius (I := I) Y.metric x) at hzNormal'
    rwa [Metric.mem_ball, dist_zero_right] at hzNormal'
  have hzExpSource : z ∈ (expMapDiffeo (I := I) Y.metric x).source :=
    mem_expMapDiffeo_source_of_norm_lt_radius (I := I) Y.metric x hzNormLt
  have hbase : expMapDiffeo (I := I) Y.metric x z ∈
      (trivializationAt E (TangentSpace I) x).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact NormalCoordinates.exp_target_sub_chart (I := I) Y.metric x
      ((expMapDiffeo (I := I) Y.metric x).map_source hzExpSource)
  have hfactor := normalChartCenterOfMassEquationWithBranch_factor (I := I) Y hcomplete hconn x
    hq he hf z mu xi htgt
  have hreadZero : normalReadCLM (I := I) Y x z (invVelocitySum e mu xi z) = 0 := by
    rw [← hfactor]
    exact hzero
  have hvelZero : invVelocitySum e mu xi z = 0 := by
    apply (normalReadCLE (I := I) Y x hzNormal hbase).injective
    have hcoe := normalReadCLE_coe (I := I) Y x hzNormal hbase
    rw [show normalReadCLE (I := I) Y x hzNormal hbase (invVelocitySum e mu xi z) =
        normalReadCLM (I := I) Y x z (invVelocitySum e mu xi z) from
      congrArg (fun A : E →L[Real] E => A (invVelocitySum e mu xi z)) hcoe,
      show normalReadCLE (I := I) Y x hzNormal hbase 0 =
        normalReadCLM (I := I) Y x z 0 from
      congrArg (fun A : E →L[Real] E => A 0) hcoe,
      hreadZero, map_zero]
  obtain ⟨L, hL⟩ := normalComp_inv (I := I) Y x e mu xi hzNormal hinv
    htgt happrox hmu hsum heta hvelZero hbase
  have htgtNhd : ∀ i, ∀ᶠ u in nhds z, (u, xi i) ∈ e.target := by
    intro i
    have hpair : ContinuousAt (fun u : E => (u, xi i)) z := by fun_prop
    exact hpair.preimage_mem_nhds (e.open_target.mem_nhds (htgt i))
  have heq :
      (fun u : E => normalChartCenterOfMassEquationWithBranch (I := I) Y.metric
        (normal_enorm (I := I) Y) x
        (toBranch (I := I) Y hcomplete hconn x hq he) u (mu, xi)) =ᶠ[nhds z]
      (fun u : E => normalReadCLM (I := I) Y x u (invVelocitySum e mu xi u)) := by
    filter_upwards [Filter.eventually_all.mpr htgtNhd] with u hu
    exact normalChartCenterOfMassEquationWithBranch_factor (I := I) Y hcomplete hconn x
      hq he hf u mu xi hu
  exact ⟨L, hL.congr_of_eventuallyEq heq⟩

theorem normalChartCenterOfMassEquationWithBranch_has_strict_solution
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {q : NNReal} {delta : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q) (he : IsNormalDiag (I := I) Y hcomplete hconn x q delta e)
    (hf : NormalDiagFence (I := I) Y x q e)
    {eta : NNReal}
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    (heta : eta < 1)
    {ι : Type} [Fintype ι] (z : E) (mu : ι → Real) (xi : ι → E)
    (htgt : ∀ i, (z, xi i) ∈ e.target)
    (hmu : ∀ i, 0 ≤ mu i) (hsum : ∑ i, mu i = 1)
    (hzero :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : IsManifold I 1 Y.M := IsManifold.of_le
        (I := I) (M := Y.M) (n := ∞) (by decide)
      letI : SigmaCompactSpace Y.M := Y.sigmaCompact
      letI : T2Space Y.M := Y.t2
      letI : ConnectedSpace Y.M := hconn
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      letI : TopologicalSpace.MetrizableSpace Y.M :=
        Manifold.metrizableSpace I Y.M
      letI : T3Space Y.M := inferInstance
      letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
        Y.riemBundle (I := I)
      letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
        Y.riemInner (I := I)
      letI : IsContinuousRiemannianBundle E
        (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
      letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
      letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
      normalChartCenterOfMassEquationWithBranch (I := I) Y.metric (normal_enorm (I := I) Y) x
        (toBranch (I := I) Y hcomplete hconn x hq he) z (mu, xi) = 0) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
    let B := toBranch (I := I) Y hcomplete hconn x hq he
    ∃ L : E ≃L[Real] E,
      HasFDerivAt
          (fun u : E => normalChartCenterOfMassEquationWithBranch (I := I) Y.metric
            (normal_enorm (I := I) Y) x B u (mu, xi))
          (L : E →L[Real] E) z ∧
        ∃ (f : ((ι → Real) × (ι → E)) → E)
            (Df : ((ι → Real) × (ι → E)) →L[Real] E),
          f (mu, xi) = z ∧ HasStrictFDerivAt f Df (mu, xi) ∧
            (∀ᶠ params in nhds (mu, xi),
              normalChartCenterOfMassEquationWithBranch (I := I) Y.metric (normal_enorm (I := I) Y)
                x B (f params) params = 0) ∧
            (∀ᶠ zp in nhds (z, (mu, xi)),
              normalChartCenterOfMassEquationWithBranch (I := I) Y.metric (normal_enorm (I := I) Y)
                  x B zp.1 zp.2 = 0 →
                zp.1 = f zp.2) := by
  classical
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
    (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  let B := toBranch (I := I) Y hcomplete hconn x hq he
  obtain ⟨L, hL⟩ := normalChartCenterOfMassEquationWithBranch_has_invertible_derivative (I := I) Y hcomplete hconn x hq he hf
    happrox heta z mu xi htgt hmu hsum hzero
  refine ⟨L, hL, ?_⟩
  have heData := he
  change e.source = Metric.ball (0 : E × E) q ∧
    e 0 = 0 ∧
    ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
    Metric.closedBall (0 : E × E) delta ⊆ e.target ∧
    ContDiffOn Real ∞ e.symm e.target ∧
    ∀ a ∈ Metric.closedBall (0 : E × E) q,
      normalPair (I := I) Y x (e a) =
        diagExp (I := I) Y.metric (normal_enorm (I := I) Y)
          (normalTangent (I := I) Y x a) at heData
  have hfence := hf
  change ∀ a ∈ Metric.closedBall (0 : E × E) q,
    a.1 ∈ normalBall (I := I) Y x ∧
    (e a).1 ∈ normalBall (I := I) Y x ∧
    (e a).2 ∈ normalBall (I := I) Y x at hfence
  have hnormal (i : ι) : z ∈ normalBall (I := I) Y x ∧
      xi i ∈ normalBall (I := I) Y x := by
    have hpre : e.symm (z, xi i) ∈ Metric.ball (0 : E × E) q := by
      rw [← heData.1]
      exact e.map_target (htgt i)
    have hout := (hfence (e.symm (z, xi i))
      (Metric.ball_subset_closedBall hpre)).2
    simpa only [e.right_inv (htgt i)] using hout
  have hcoordTarget {v : E} (hv : v ∈ normalBall (I := I) Y x) :
      v ∈ (NormalCoordinates.normalChartAt (I := I) Y.metric x).target := by
    change v ∈ Metric.ball (0 : E) (expMapC2Radius (I := I) Y.metric x) at hv
    rw [NormalCoordinates.normalChartAt_target_eq]
    exact mem_expMapDiffeo_source_of_norm_lt_radius (I := I) Y.metric x
      (by rwa [Metric.mem_ball, dist_zero_right] at hv)
  have huniv : (Finset.univ : Finset ι).Nonempty := by
    by_contra hne
    have hempty : (Finset.univ : Finset ι) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hempty] at hsum
    simp at hsum
  obtain ⟨i0, _hi0⟩ := huniv
  have hchz : ContMDiffAt 𝓘(Real, E) I 1
      (fun u : E =>
        (NormalCoordinates.normalChartAt (I := I) Y.metric x).symm u) z := by
    have hzTarget := hcoordTarget (hnormal i0).1
    exact (NormalCoordinates.normalChartAt_symm_contMDiffOn
      (I := I) Y.metric x z hzTarget).contMDiffAt
        ((NormalCoordinates.normalChartAt (I := I) Y.metric x).open_target.mem_nhds
          hzTarget)
  have hchxi (i : ι) : ContMDiffAt 𝓘(Real, E) I 1
      (fun u : E =>
        (NormalCoordinates.normalChartAt (I := I) Y.metric x).symm u) (xi i) := by
    have hiTarget := hcoordTarget (hnormal i).2
    exact (NormalCoordinates.normalChartAt_symm_contMDiffOn
      (I := I) Y.metric x (xi i) hiTarget).contMDiffAt
        ((NormalCoordinates.normalChartAt (I := I) Y.metric x).open_target.mem_nhds
          hiTarget)
  have htransport := branch_coordinate_transport (I := I) Y hcomplete hconn x hq he hf
  have hread (i : ι) :
      ContMDiffAt (I.prod I) 𝓘(Real, E) 1
        (fun yq : Y.M × Y.M => B.diagonalInverseCoordinates yq)
        ((NormalCoordinates.normalChartAt (I := I) Y.metric x).symm z,
          (NormalCoordinates.normalChartAt (I := I) Y.metric x).symm (xi i)) := by
    have hdom :
        ((NormalCoordinates.normalChartAt (I := I) Y.metric x).symm z,
          (NormalCoordinates.normalChartAt (I := I) Y.metric x).symm (xi i)) ∈ B.dom := by
      rw [← htransport.2.1]
      refine ⟨(z, xi i), htgt i, ?_⟩
      rfl
    have hzTarget := hcoordTarget (hnormal i).1
    have hbase :
        (NormalCoordinates.normalChartAt (I := I) Y.metric x).symm z ∈
          (trivializationAt E (TangentSpace I) x).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact NormalCoordinates.exp_target_sub_chart (I := I) Y.metric x
        ((expMapDiffeo (I := I) Y.metric x).map_source (by
          simpa only [NormalCoordinates.normalChartAt_target_eq] using hzTarget))
    have hmem :
        ((NormalCoordinates.normalChartAt (I := I) Y.metric x).symm z,
          (NormalCoordinates.normalChartAt (I := I) Y.metric x).symm (xi i)) ∈
            B.coordinateDomain := ⟨hdom, hbase⟩
    have hdata := B.diagonalInverseCoordinates_properties
    exact ((hdata.2.2.1 _ hmem).contMDiffAt (hdata.1.mem_nhds hmem)).of_le
      (by simp)
  exact normalChartCenterOfMassEquationWithBranch_implicitFunction_hasStrictFDerivAt (I := I) Y.metric (normal_enorm (I := I) Y) x B
    z (mu, xi) hchz hchxi hread ⟨L, hL⟩ hzero

theorem normalChartCenterOfMassEquationWithBranch_has_contDiff_solution
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {q : NNReal} {delta : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q) (he : IsNormalDiag (I := I) Y hcomplete hconn x q delta e)
    (hf : NormalDiagFence (I := I) Y x q e)
    {eta : NNReal}
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    (heta : eta < 1)
    {ι : Type} [Fintype ι] (z : E) (mu : ι → Real) (xi : ι → E)
    (htgt : ∀ i, (z, xi i) ∈ e.target)
    (hmu : ∀ i, 0 ≤ mu i) (hsum : ∑ i, mu i = 1)
    (n : Nat) (hn : 1 ≤ n)
    (hzero :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : IsManifold I 1 Y.M := IsManifold.of_le
        (I := I) (M := Y.M) (n := ∞) (by decide)
      letI : SigmaCompactSpace Y.M := Y.sigmaCompact
      letI : T2Space Y.M := Y.t2
      letI : ConnectedSpace Y.M := hconn
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      letI : TopologicalSpace.MetrizableSpace Y.M :=
        Manifold.metrizableSpace I Y.M
      letI : T3Space Y.M := inferInstance
      letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
        Y.riemBundle (I := I)
      letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
        Y.riemInner (I := I)
      letI : IsContinuousRiemannianBundle E
        (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
      letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
      letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
      normalChartCenterOfMassEquationWithBranch (I := I) Y.metric (normal_enorm (I := I) Y) x
        (toBranch (I := I) Y hcomplete hconn x hq he) z (mu, xi) = 0) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
    let B := toBranch (I := I) Y hcomplete hconn x hq he
    ∃ f : ((ι → Real) × (ι → E)) → E,
      f (mu, xi) = z ∧ ContDiffAt Real (n : ℕ∞) f (mu, xi) ∧
        (∀ᶠ params in nhds (mu, xi),
          normalChartCenterOfMassEquationWithBranch (I := I) Y.metric (normal_enorm (I := I) Y)
            x B (f params) params = 0) ∧
        (∀ᶠ zp in nhds (z, (mu, xi)),
          normalChartCenterOfMassEquationWithBranch (I := I) Y.metric (normal_enorm (I := I) Y)
              x B zp.1 zp.2 = 0 →
            zp.1 = f zp.2) := by
  classical
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  let B := toBranch (I := I) Y hcomplete hconn x hq he
  obtain ⟨L, hL, _hstrict⟩ := normalChartCenterOfMassEquationWithBranch_has_strict_solution (I := I) Y hcomplete hconn x
    hq he hf happrox heta z mu xi htgt hmu hsum hzero
  have heData := he
  change e.source = Metric.ball (0 : E × E) q ∧
    e 0 = 0 ∧
    ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
    Metric.closedBall (0 : E × E) delta ⊆ e.target ∧
    ContDiffOn Real ∞ e.symm e.target ∧
    ∀ a ∈ Metric.closedBall (0 : E × E) q,
      normalPair (I := I) Y x (e a) =
        diagExp (I := I) Y.metric (normal_enorm (I := I) Y)
          (normalTangent (I := I) Y x a) at heData
  have hfence := hf
  change ∀ a ∈ Metric.closedBall (0 : E × E) q,
    a.1 ∈ normalBall (I := I) Y x ∧
    (e a).1 ∈ normalBall (I := I) Y x ∧
    (e a).2 ∈ normalBall (I := I) Y x at hfence
  have hnormal (i : ι) : z ∈ normalBall (I := I) Y x ∧
      xi i ∈ normalBall (I := I) Y x := by
    have hpre : e.symm (z, xi i) ∈ Metric.ball (0 : E × E) q := by
      rw [← heData.1]
      exact e.map_target (htgt i)
    have hout := (hfence (e.symm (z, xi i))
      (Metric.ball_subset_closedBall hpre)).2
    simpa only [e.right_inv (htgt i)] using hout
  have hcoordTarget {v : E} (hv : v ∈ normalBall (I := I) Y x) :
      v ∈ (NormalCoordinates.normalChartAt (I := I) Y.metric x).target := by
    change v ∈ Metric.ball (0 : E) (expMapC2Radius (I := I) Y.metric x) at hv
    rw [NormalCoordinates.normalChartAt_target_eq]
    exact mem_expMapDiffeo_source_of_norm_lt_radius (I := I) Y.metric x
      (by rwa [Metric.mem_ball, dist_zero_right] at hv)
  have huniv : (Finset.univ : Finset ι).Nonempty := by
    by_contra hne
    have hempty : (Finset.univ : Finset ι) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hempty] at hsum
    simp at hsum
  obtain ⟨i0, _hi0⟩ := huniv
  have hchz : ContMDiffAt 𝓘(Real, E) I (n : ℕ∞)
      (fun u : E =>
        (NormalCoordinates.normalChartAt (I := I) Y.metric x).symm u) z := by
    change ContMDiffAt 𝓘(Real, E) I (n : ℕ∞)
      (fun u : E => expMapDiffeo (I := I) Y.metric x u) z
    exact ((exp_map_diffeo_cont_mdiff_on_exp_ball (I := I) Y x).contMDiffAt
      (Metric.isOpen_ball.mem_nhds (hnormal i0).1)).of_le
        (WithTop.coe_le_coe.mpr le_top)
  have hchxi (i : ι) : ContMDiffAt 𝓘(Real, E) I (n : ℕ∞)
      (fun u : E =>
        (NormalCoordinates.normalChartAt (I := I) Y.metric x).symm u) (xi i) := by
    change ContMDiffAt 𝓘(Real, E) I (n : ℕ∞)
      (fun u : E => expMapDiffeo (I := I) Y.metric x u) (xi i)
    exact ((exp_map_diffeo_cont_mdiff_on_exp_ball (I := I) Y x).contMDiffAt
      (Metric.isOpen_ball.mem_nhds (hnormal i).2)).of_le
        (WithTop.coe_le_coe.mpr le_top)
  have htransport := branch_coordinate_transport (I := I) Y hcomplete hconn x hq he hf
  have hread (i : ι) :
      ContMDiffAt (I.prod I) 𝓘(Real, E) (n : ℕ∞)
        (fun yq : Y.M × Y.M => B.diagonalInverseCoordinates yq)
        ((NormalCoordinates.normalChartAt (I := I) Y.metric x).symm z,
          (NormalCoordinates.normalChartAt (I := I) Y.metric x).symm (xi i)) := by
    have hdom :
        ((NormalCoordinates.normalChartAt (I := I) Y.metric x).symm z,
          (NormalCoordinates.normalChartAt (I := I) Y.metric x).symm (xi i)) ∈ B.dom := by
      rw [← htransport.2.1]
      refine ⟨(z, xi i), htgt i, ?_⟩
      rfl
    have hbase :
        (NormalCoordinates.normalChartAt (I := I) Y.metric x).symm z ∈
          (trivializationAt E (TangentSpace I) x).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact NormalCoordinates.exp_target_sub_chart (I := I) Y.metric x
        ((expMapDiffeo (I := I) Y.metric x).map_source
          (hcoordTarget (hnormal i).1))
    have hmem :
        ((NormalCoordinates.normalChartAt (I := I) Y.metric x).symm z,
          (NormalCoordinates.normalChartAt (I := I) Y.metric x).symm (xi i)) ∈
            B.coordinateDomain := ⟨hdom, hbase⟩
    have hdata := B.diagonalInverseCoordinates_properties
    exact ((hdata.2.2.1 _ hmem).contMDiffAt (hdata.1.mem_nhds hmem)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  exact normalChartCenterOfMassEquationWithBranch_implicitFunction_contDiffAt (I := I) Y.metric (normal_enorm (I := I) Y) x B
    z (mu, xi) n hn hchz hchxi hread ⟨L, hL⟩ hzero

end IsNormalDiag

namespace HasControlledNormalBranch

theorem hess_pos
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hb : NormalCoordMetricBounds (I := I) X) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ ρ : Real}
    (hfull : HasControlledNormalBranch (I := I) (X.obj k) hcomplete hconn x q δ ρ)
    (hqAcc : 3 * hb.metricC 1 * (2 * (q : Real)) ^ 2 ≤
      (2 / 3 : Real) * (q : Real)) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle (I := I)
    letI : (z : (X.obj k).M) → InnerProductSpace Real (TangentSpace I z) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    Metric.ball (0 : E) ρ ⊆ normalQuarter (I := I) (X.obj k) x →
      0 < ρ →
      2 * ρ < (q : Real) →
      ρ ≤ hb.radius k x →
      ρ / 2 ≤ metricCoerciveExpRadius (I := I) (X.obj k).metric x →
      ∀ {y pt : (X.obj k).M},
        max (riemannianEDist I x y) (riemannianEDist I x pt) <
            ENNReal.ofReal (ρ / 2) →
        ∀ {v : TangentSpace I y}, v ≠ 0 →
          0 < hessFun (I := I) (X.obj k).metric
            (CenterOfMass.halfSqDist pt) y v v := by
  classical
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle (I := I)
  let : (z : (X.obj k).M) → InnerProductSpace Real (TangentSpace I z) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  intro hquarter hρ hρq hρmetric hρexp y pt hpairs v hv
  dsimp only [HasControlledNormalBranch] at hfull
  rcases hfull with
    ⟨hq, e, he, hf, _hclosed, _hδdom, _hhom, _hpair, _hinv,
      _hδinv, eta, heta, happrox⟩
  have hyLt : riemannianEDist I x y < ENNReal.ofReal (ρ / 2) :=
    (le_max_left _ _).trans_lt hpairs
  have hptLt : riemannianEDist I x pt < ENNReal.ofReal (ρ / 2) :=
    (le_max_right _ _).trans_lt hpairs
  have hyFin : riemannianEDist I x y ≠ ⊤ :=
    ne_of_lt (hyLt.trans ENNReal.ofReal_lt_top)
  have hptFin : riemannianEDist I x pt ≠ ⊤ :=
    ne_of_lt (hptLt.trans ENNReal.ofReal_lt_top)
  have hyReal : (riemannianEDist I x y).toReal < ρ / 2 :=
    (ENNReal.lt_ofReal_iff_toReal_lt hyFin).mp hyLt
  have hptReal : (riemannianEDist I x pt).toReal < ρ / 2 :=
    (ENNReal.lt_ofReal_iff_toReal_lt hptFin).mp hptLt
  have hyControl := hb.raw_chart_mem_norm_le k x y
    ⟨hyFin, hyReal.trans_le hρexp⟩
  have hptControl := hb.raw_chart_mem_norm_le k x pt
    ⟨hptFin, hptReal.trans_le hρexp⟩
  let z : E := NormalCoordinates.normalChartAt
    (I := I) (X.obj k).metric x y
  let xi : E := NormalCoordinates.normalChartAt
    (I := I) (X.obj k).metric x pt
  have hzρ : ‖z‖ < ρ := by
    calc
      ‖z‖ ≤ 2 * (riemannianEDist I x y).toReal := hyControl.2
      _ < 2 * (ρ / 2) := mul_lt_mul_of_pos_left hyReal (by norm_num)
      _ = ρ := by ring
  have hzBall : z ∈ Metric.ball (0 : E) ρ := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hzρ
  have hzQ : z ∈ normalQuarter (I := I) (X.obj k) x := hquarter hzBall
  have hzMetric : z ∈ Metric.ball (0 : E) (hb.radius k x) :=
    Metric.ball_subset_ball hρmetric hzBall
  have hdom := (IsNormalDiag.inv_is_min (I := I) hb k hcomplete hconn x
    hq he hf hρ hρq hρmetric hρexp hpairs).choose_spec.1
  have hw : (z, xi) ∈ e.target := by
    simpa only [z, xi] using
      IsNormalDiag.target_of_chart_dom (I := I) (X.obj k) hcomplete hconn x
        hq he hf hyControl.1 hptControl.1 hdom
  have hzSource : z ∈
      (expMapDiffeo (I := I) (X.obj k).metric x).source := by
    change z ∈ (NormalCoordinates.normalChartAt
      (I := I) (X.obj k).metric x).target
    simpa only [z] using
      (NormalCoordinates.normalChartAt
        (I := I) (X.obj k).metric x).map_source hyControl.1
  have hyDecode : expMapDiffeo (I := I) (X.obj k).metric x z = y := by
    change (NormalCoordinates.normalChartAt
      (I := I) (X.obj k).metric x).symm z = y
    simpa only [z] using NormalCoordinates.normalChartAt_left_inv
      (I := I) (X.obj k).metric x hyControl.1
  let hloc : IsLocalDiffeomorphAt 𝓘(Real, E) I 1
      (expMapDiffeo (I := I) (X.obj k).metric x) z :=
    PartialDiffeomorph.isLocalDiffeomorphAt
      (I := 𝓘(Real, E)) (J := I) (n := 1)
      (expMapDiffeo (I := I) (X.obj k).metric x) hzSource
  let dExpEquiv : E ≃L[Real] TangentSpace I
      (expMapDiffeo (I := I) (X.obj k).metric x z) :=
    hloc.mfderivToContinuousLinearEquiv (by norm_num)
  let vExp : TangentSpace I
      (expMapDiffeo (I := I) (X.obj k).metric x z) :=
    (tangentSpaceModelContinuousLinearEquiv (I := I)
      (expMapDiffeo (I := I) (X.obj k).metric x z)).symm
        ((tangentSpaceModelContinuousLinearEquiv (I := I) y) v)
  have hvExp : vExp ≠ 0 := by
    intro hvExp0
    have hmodel := congrArg
      (tangentSpaceModelContinuousLinearEquiv (I := I)
        (expMapDiffeo (I := I) (X.obj k).metric x z)) hvExp0
    apply hv
    apply (tangentSpaceModelContinuousLinearEquiv (I := I) y).injective
    simpa only [vExp, ContinuousLinearEquiv.apply_symm_apply, map_zero] using hmodel
  let u : E := dExpEquiv.symm vExp
  have hu : u ≠ 0 := by
    intro hu0
    apply hvExp
    change dExpEquiv.symm vExp = 0 at hu0
    have hzero := congrArg dExpEquiv hu0
    simpa only [map_zero, dExpEquiv.apply_symm_apply] using hzero
  have hdExp : mfderiv 𝓘(Real, E) I
      (fun w : E ↦ expMapDiffeo (I := I) (X.obj k).metric x w) z u = vExp := by
    have hcoe := hloc.mfderivToContinuousLinearEquiv_coe (by norm_num)
    change (mfderiv 𝓘(Real, E) I
      (expMapDiffeo (I := I) (X.obj k).metric x) z) u = vExp
    rw [← hcoe, ContinuousLinearEquiv.coe_coe]
    change dExpEquiv (dExpEquiv.symm vExp) = vExp
    exact dExpEquiv.apply_symm_apply vExp
  have hptDecode : expMapDiffeo (I := I) (X.obj k).metric x xi = pt := by
    change (NormalCoordinates.normalChartAt
      (I := I) (X.obj k).metric x).symm xi = pt
    simpa only [xi] using NormalCoordinates.normalChartAt_left_inv
      (I := I) (X.obj k).metric x hptControl.1
  have hmetric := hb.metric_equiv k x z hzMetric u
  have hnorm : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hgpos : 0 < normalCoordMetric (I := I) (X.obj k) x z u u := by
    nlinarith [hmetric.1]
  have hpairs' : max
      (riemannianEDist I x
        (expMapDiffeo (I := I) (X.obj k).metric x z))
      (riemannianEDist I x
        (expMapDiffeo (I := I) (X.obj k).metric x xi)) <
        ENNReal.ofReal (ρ / 2) := by
    simpa only [hyDecode, hptDecode] using hpairs
  have hhess := IsNormalDiag.hess_inv_sixth (I := I) hb k hcomplete hconn x
    hq he hf happrox heta hqAcc hw hzQ hzMetric u hρ hρq hρmetric hρexp hpairs'
  have hdExp' : mfderiv 𝓘(Real, E) I
      (fun w : E ↦ expMapDiffeo (I := I) (X.obj k).metric x w) z u = vExp :=
    hdExp
  rw [hdExp'] at hhess
  rw [hyDecode] at hhess
  rw [hptDecode] at hhess
  let vY : TangentSpace I y :=
    (tangentSpaceModelContinuousLinearEquiv (I := I) y).symm
      ((tangentSpaceModelContinuousLinearEquiv (I := I)
        (expMapDiffeo (I := I) (X.obj k).metric x z)) vExp)
  have hvY : vY = v := by
    with_unfolding_all
      exact (tangentSpaceModelContinuousLinearEquiv (I := I) y).apply_symm_apply v
  have hhessY : (1 / 6 : Real) *
        normalCoordMetric (I := I) (X.obj k) x z u u ≤
      hessFun (I := I) (X.obj k).metric
        (CenterOfMass.halfSqDist pt) y vY vY := by
    with_unfolding_all
      exact hhess
  have hhess' : (1 / 6 : Real) *
        normalCoordMetric (I := I) (X.obj k) x z u u ≤
      hessFun (I := I) (X.obj k).metric
        (CenterOfMass.halfSqDist pt) y v v := by
    simpa only [hvY] using hhessY
  nlinarith

end HasControlledNormalBranch

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/NormalCoordinates/Hessian.lean ======
