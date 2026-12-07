-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/TensorNabla/Connection/Tangent.lean, DifferentialGeometry/Geometry/Connection/TensorNabla/Connection/Endomorphism.lean, DifferentialGeometry/Geometry/Connection/TensorNabla/FixedChart/Models.lean, DifferentialGeometry/Geometry/Connection/TensorNabla/FixedChart/Nabla0S.lean, DifferentialGeometry/Geometry/Connection/TensorNabla/RawDefs/MCovariant.lean, DifferentialGeometry/Geometry/Connection/TensorNabla/RawDefs/Bundled.lean, DifferentialGeometry/Geometry/Connection/TensorNabla/Regularity/Derivation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Submission.DG.Geometry.Connection.TensorNabla.Connection.Smooth
import Submission.DG.Bundle.Section
import Submission.DG.Geometry.Connection.TensorNabla.InducedConnection
import Submission.DG.Bundle.TangentSpace
import Submission.DG.Tensor.Multilinear.Bundle.Evaluation
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Data.Bundle
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Submission.DG.Tensor.RSTensor.Coordinates.BundleBasis
import Submission.DG.Tensor.Multilinear.Bundle.Basis
import Submission.DG.Tensor.Alternating.Composition
import Submission.DG.Bundle.PartialMfderiv.Basic
import Submission.DG.Geometry.Coordinates.Calculus.FixedBaseDerivative

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Connection/TensorNabla/Connection/Tangent.lean ======
section


namespace DifferentialGeometry
namespace TensorLieDeriv

noncomputable section


open Bundle Set IsManifold ContinuousLinearMap VectorField Filter
    DifferentialGeometry.Tensor0SBundle Function
open scoped Manifold Topology Bundle ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable (n : WithTop ℕ∞ := ⊤) [IsManifold I n M]
variable {x x₀ : M} {s : Set M}

variable [CompleteSpace 𝕜]

section TangentCovariantDerivative

variable [IsManifold I 1 M]

omit [FiniteDimensional 𝕜 E] [CompleteSpace 𝕜] in
theorem covariantDeriv_vectorField_contMDiff
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov (∞ : WithTop ℕ∞))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (Y : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _)) :
    ContMDiff I (I.prod 𝓘(𝕜, E)) (∞ : WithTop ℕ∞)
      (fun p : M =>
        (⟨p, covariantDerivVectorField (I := I) cov (fun q => X q) (fun q => Y q) p⟩ :
          TotalSpace E (TangentSpace I : M → Type _))) := by
  refine (CovariantDerivative.ContMDiffCovariantDerivative.contMDiff_apply
    (𝕜 := 𝕜) (I := I) (M := M) cov hcov X Y).congr ?_
  intro p
  rfl

noncomputable def covSection
    [VectorBundle 𝕜 E (TangentSpace I : M → Type _)]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov (∞ : WithTop ℕ∞))
    (X Y : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _)) :
    ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) where
  toFun := fun p : M => (cov (fun q : M => Y q) p) (X p)
  contMDiff_toFun := by
    simpa [covariantDerivVectorField] using
      covariantDeriv_vectorField_contMDiff (I := I) cov hcov X Y

omit [FiniteDimensional 𝕜 E] [CompleteSpace 𝕜] in
@[simp] theorem covSection_apply
    [VectorBundle 𝕜 E (TangentSpace I : M → Type _)]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov (∞ : WithTop ℕ∞))
    (X Y : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (p : M) :
    covSection (I := I) cov hcov X Y p = (cov (fun q : M => Y q) p) (X p) :=
  rfl

noncomputable def tangentFieldModelInChart (x₀ : M)
    (V : (x : M) → TangentSpace I x) (y : E) : E :=
  (trivializationAt E (TangentSpace I : M → Type _) x₀).continuousLinearMapAt 𝕜
    ((extChartAt I x₀).symm y) (V ((extChartAt I x₀).symm y))

omit [FiniteDimensional 𝕜 E] [CompleteSpace 𝕜] in
theorem tangentFieldModelInChart_tangentConstInChart_apply_of_mem
    (x₀ : M) {y : E} (hy : y ∈ (extChartAt I x₀).target) (v : E) :
    tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀
        (tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ v) y = v := by
  let e := trivializationAt E (TangentSpace I : M → Type _) x₀
  have hp_source : (extChartAt I x₀).symm y ∈ (extChartAt I x₀).source :=
    (extChartAt I x₀).map_target hy
  have hp_base : (extChartAt I x₀).symm y ∈ e.baseSet := by
    simpa [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hp_source
  unfold tangentFieldModelInChart tangentConstInChart
  exact e.continuousLinearMapAt_symmL (R := 𝕜) hp_base v

omit [FiniteDimensional 𝕜 E] [CompleteSpace 𝕜] in
theorem tangentConstInChart_self_continuousLinearMapAt
    (x : M) (v : TangentSpace I x) :
    tangentConstInChart (𝕜 := 𝕜) (I := I) x
        ((trivializationAt E (TangentSpace I : M → Type _) x).continuousLinearMapAt
          𝕜 x v) x =
      v := by
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  rw [tangentConstInChart_apply]
  exact e.symmL_continuousLinearMapAt (R := 𝕜) hx v

omit [CompleteSpace 𝕜] in
theorem tangentField_eq_sum_modelCoord_tangentConst_eventually_of_mem
    (x₀ : M) (V : (x : M) → TangentSpace I x) {p₀ : M}
    (hp₀ : p₀ ∈ (trivializationAt E (TangentSpace I : M → Type _) x₀).baseSet) :
    V =ᶠ[𝓝 p₀]
      fun p : M =>
        ∑ i : Fin (Module.finrank 𝕜 E),
          (Module.finBasis 𝕜 E).coord i
              (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
                (extChartAt I x₀ p)) •
            tangentConstInChart (𝕜 := 𝕜) (I := I) x₀
              ((Module.finBasis 𝕜 E) i) p := by
  classical
  let e := trivializationAt E (TangentSpace I : M → Type _) x₀
  let b := Module.finBasis 𝕜 E
  filter_upwards [e.open_baseSet.mem_nhds hp₀] with p hp
  have hp_source : p ∈ (extChartAt I x₀).source := by
    simpa [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hp
  have hsymm :
      e.symmL 𝕜 p (e.continuousLinearMapAt 𝕜 p (V p)) = V p :=
    e.symmL_continuousLinearMapAt (R := 𝕜) hp (V p)
  calc
    V p = e.symmL 𝕜 p (e.continuousLinearMapAt 𝕜 p (V p)) := hsymm.symm
    _ = e.symmL 𝕜 p
          (∑ i : Fin (Module.finrank 𝕜 E),
            b.coord i (e.continuousLinearMapAt 𝕜 p (V p)) • b i) := by
          congr 1
          exact (b.sum_repr (e.continuousLinearMapAt 𝕜 p (V p))).symm
    _ = ∑ i : Fin (Module.finrank 𝕜 E),
          b.coord i (e.continuousLinearMapAt 𝕜 p (V p)) • e.symmL 𝕜 p (b i) := by
          rw [map_sum]
          congr
          ext i
          rw [map_smul]
    _ = ∑ i : Fin (Module.finrank 𝕜 E),
          b.coord i
              (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
                (extChartAt I x₀ p)) •
            tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ (b i) p := by
          have hleft : (extChartAt I x₀).symm (extChartAt I x₀ p) = p :=
            (extChartAt I x₀).left_inv hp_source
          have hmodel :
              tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
                  (extChartAt I x₀ p) =
                e.continuousLinearMapAt 𝕜 p (V p) := by
            unfold tangentFieldModelInChart
            rw [hleft]
          congr
          ext i
          rw [tangentConstInChart_apply]
          rw [hmodel]

omit [CompleteSpace 𝕜] in
theorem tangentField_eq_sum_modelCoord_tangentConst_eventually
    (x₀ : M) (V : (x : M) → TangentSpace I x) :
    V =ᶠ[𝓝 x₀]
      fun p : M =>
        ∑ i : Fin (Module.finrank 𝕜 E),
          (Module.finBasis 𝕜 E).coord i
              (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
                (extChartAt I x₀ p)) •
            tangentConstInChart (𝕜 := 𝕜) (I := I) x₀
              ((Module.finBasis 𝕜 E) i) p := by
  exact tangentField_eq_sum_modelCoord_tangentConst_eventually_of_mem
    (𝕜 := 𝕜) (I := I) x₀ V (FiberBundle.mem_baseSet_trivializationAt' x₀)

omit [FiniteDimensional 𝕜 E] [CompleteSpace 𝕜] in
omit [IsManifold I n M] in
lemma tangentConstInChart_contMDiffOn_baseSet (x₀ : M) (v : E)
    [IsManifold I (n + 1) M] :
    CMDiff[(trivializationAt E (TangentSpace I) x₀).baseSet] n
      (T% (tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ v :
        (p : M) → TangentSpace I p)) := by
  let e := trivializationAt E (TangentSpace I) x₀
  have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := n)
  rw [e.contMDiffOn_section_baseSet_iff]
  refine (contMDiffOn_const (c := v)).congr ?_
  intro y hy
  have hcoe : ⇑(e.linearMapAt 𝕜 y) = fun z => (e ⟨y, z⟩).2 :=
    e.coe_linearMapAt_of_mem (R := 𝕜) hy
  simpa [e, tangentConstInChart, Bundle.Trivialization.continuousLinearMapAt_apply, hcoe] using
    (e.continuousLinearMapAt_symmL (R := 𝕜) hy v)

end TangentCovariantDerivative

end

end TensorLieDeriv

end DifferentialGeometry
namespace CovariantDerivative
open DifferentialGeometry

open Bundle
open scoped Manifold ContDiff

theorem smoothSections_cov_contMDiffAt_one
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [hM2 : IsManifold I 2 M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : ContMDiffCovariantDerivativeLocally cov (1 : WithTop ℕ∞))
    (X Y : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (x : M) :
    ContMDiffAt I (I.prod 𝓘(𝕜, E)) (1 : WithTop ℕ∞)
      (fun p : M =>
        (⟨p, (cov (fun q : M => Y q) p) (X p)⟩ :
          TotalSpace E (TangentSpace I : M → Type _))) x := by
  rcases hM2 with ⟨⟩
  let : IsManifold I 2 M := IsManifold.mk
  have : IsManifold I ((1 : WithTop ℕ∞) + 1) M := by
    have h : ((1 : WithTop ℕ∞) + 1) = (2 : WithTop ℕ∞) := by
      norm_num
    exact h.symm ▸ (inferInstance : IsManifold I 2 M)
  have hY :
      ContMDiffOn I (I.prod 𝓘(𝕜, E)) ((1 : WithTop ℕ∞) + 1)
        (fun p : M =>
          (⟨p, Y p⟩ : TotalSpace E (TangentSpace I : M → Type _))) Set.univ :=
    (Y.contMDiff.of_le
      (by
        change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
        exact WithTop.coe_le_coe.2 le_top)).contMDiffOn
  have hcovY :
      ContMDiffOn I (I.prod 𝓘(𝕜, E →L[𝕜] E)) (1 : WithTop ℕ∞)
        (fun p : M =>
          (⟨p, cov (fun q : M => Y q) p⟩ :
            TotalSpace (E →L[𝕜] E)
              (fun p : M =>
                TangentSpace I p →L[𝕜] TangentSpace I p))) Set.univ :=
    (hcov isOpen_univ).contMDiff hY
  have hX :
      ContMDiffOn I (I.prod 𝓘(𝕜, E)) (1 : WithTop ℕ∞)
        (fun p : M =>
          (⟨p, X p⟩ : TotalSpace E (TangentSpace I : M → Type _))) Set.univ :=
    (X.contMDiff.of_le
      (by
        change ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
        exact WithTop.coe_le_coe.2 le_top)).contMDiffOn
  exact (hcovY.clm_bundle_apply hX).contMDiffAt (by simp)

theorem tangentConst_cov_mdiffAt
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : ContMDiffCovariantDerivativeLocally cov (1 : WithTop ℕ∞))
    {x : M} (v w : TangentSpace I x) :
    MDiffAt
      (T% (fun p : M =>
        (cov (TensorLieDeriv.tangentConstInChart (𝕜 := 𝕜) (I := I) x
            ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt 𝕜 x w)) p)
          ((TensorLieDeriv.tangentConstInChart (𝕜 := 𝕜) (I := I) x
            ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt 𝕜 x v)) p))) x := by
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  let vModel : E := e.continuousLinearMapAt 𝕜 x v
  let wModel : E := e.continuousLinearMapAt 𝕜 x w
  change MDiffAt
    (T% (fun p : M =>
      (cov (TensorLieDeriv.tangentConstInChart (𝕜 := 𝕜) (I := I) x wModel) p)
        ((TensorLieDeriv.tangentConstInChart (𝕜 := 𝕜) (I := I) x vModel) p))) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have : IsManifold I ((1 : WithTop ℕ∞) + 1) M := by
    have h : ((1 : WithTop ℕ∞) + 1) = (2 : WithTop ℕ∞) := by
      norm_num
    exact h.symm ▸ (inferInstance : IsManifold I 2 M)
  have : IsManifold I (((1 : WithTop ℕ∞) + 1) + 1) M := by
    have h : (((1 : WithTop ℕ∞) + 1) + 1) = (3 : WithTop ℕ∞) := by
      norm_num
    exact h.symm ▸ (inferInstance : IsManifold I 3 M)
  have hw :
      CMDiff[e.baseSet] ((1 : WithTop ℕ∞) + 1)
        (T% (TensorLieDeriv.tangentConstInChart (𝕜 := 𝕜) (I := I) x wModel :
          (p : M) → TangentSpace I p)) := by
    simpa [e] using
      (TensorLieDeriv.tangentConstInChart_contMDiffOn_baseSet
        (𝕜 := 𝕜) (I := I) (M := M)
        (n := (1 : WithTop ℕ∞) + 1) x wModel)
  have hcovw :
      ContMDiffOn I (I.prod 𝓘(𝕜, E →L[𝕜] E)) (1 : WithTop ℕ∞)
        (fun p : M =>
          (⟨p, cov (TensorLieDeriv.tangentConstInChart (𝕜 := 𝕜) (I := I) x wModel) p⟩ :
            TotalSpace (E →L[𝕜] E)
              (fun p : M =>
                TangentSpace I p →L[𝕜] TangentSpace I p)))
        e.baseSet := by
    exact (hcov e.open_baseSet).contMDiff hw
  have hv :
      CMDiff[e.baseSet] (1 : WithTop ℕ∞)
        (T% (TensorLieDeriv.tangentConstInChart (𝕜 := 𝕜) (I := I) x vModel :
          (p : M) → TangentSpace I p)) := by
    simpa [e] using
      (TensorLieDeriv.tangentConstInChart_contMDiffOn_baseSet
        (𝕜 := 𝕜) (I := I) (M := M)
        (n := (1 : WithTop ℕ∞)) x vModel)
  have h_on :
      CMDiff[e.baseSet] (1 : WithTop ℕ∞)
        (T% (fun p : M =>
          (cov (TensorLieDeriv.tangentConstInChart (𝕜 := 𝕜) (I := I) x wModel) p)
            ((TensorLieDeriv.tangentConstInChart (𝕜 := 𝕜) (I := I) x vModel) p))) := by
    simpa [e] using hcovw.clm_bundle_apply hv
  exact ((h_on x hx).contMDiffAt (e.open_baseSet.mem_nhds hx)).mdifferentiableAt
    (by norm_num : (1 : WithTop ℕ∞) ≠ 0)

end CovariantDerivative
end
-- ====== end DifferentialGeometry/Geometry/Connection/TensorNabla/Connection/Tangent.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/TensorNabla/Connection/Endomorphism.lean ======
section


namespace DifferentialGeometry
namespace TensorLieDeriv

noncomputable section


open Bundle Set IsManifold ContinuousLinearMap VectorField Filter
    DifferentialGeometry.Tensor0SBundle Function
open scoped Manifold Topology Bundle ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable (n : WithTop ℕ∞ := ⊤) [IsManifold I n M]
variable {x x₀ : M} {s : Set M}

variable [CompleteSpace 𝕜]

private theorem contDiffWithinAt_clm_of_apply
    {D F : Type*} [NormedAddCommGroup D] [NormedSpace 𝕜 D]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {n : WithTop ℕ∞} {Γ : D → E →L[𝕜] F} {u : Set D} {y : D}
    (hΓ : ∀ v : E, ContDiffWithinAt 𝕜 n (fun z => Γ z v) u y) :
    ContDiffWithinAt 𝕜 n Γ u y := by
  classical
  let d := Module.finrank 𝕜 E
  have hd : d = Module.finrank 𝕜 (Fin d → 𝕜) :=
    (Module.finrank_fin_fun (R := 𝕜) (n := d)).symm
  let e₁ : E ≃L[𝕜] (Fin d → 𝕜) := ContinuousLinearEquiv.ofFinrankEq hd
  let e₂ : (E →L[𝕜] F) ≃L[𝕜] (Fin d → F) :=
    (e₁.arrowCongr (ContinuousLinearEquiv.refl 𝕜 F)).trans
      (ContinuousLinearEquiv.piRing (Fin d))
  rw [← id_comp Γ, ← e₂.symm_comp_self]
  refine e₂.symm.contDiff.comp_contDiffWithinAt ?_
  refine contDiffWithinAt_pi.mpr fun i => ?_
  apply ContDiffWithinAt.congr_of_eventuallyEq
    (hΓ (e₁.symm (Pi.single i (1 : 𝕜))))
  · exact Filter.Eventually.of_forall fun z => by
      simp [e₁, e₂, ContinuousLinearEquiv.piRing]
  · simp [e₁, e₂, ContinuousLinearEquiv.piRing]

section ConnectionEndomorphism

variable [IsManifold I 2 M]

omit [FiniteDimensional 𝕜 E] [CompleteSpace 𝕜] in
private theorem covariantDerivative_finset_sum
    {ι : Type*} (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (t : Finset ι) (σ : ι → (x : M) → TangentSpace I x)
    {x : M} (v : TangentSpace I x)
    (hσ : ∀ i, MDiffAt (T% (σ i)) x) :
    (cov (t.sum σ) x) v = t.sum (fun i => (cov (σ i) x) v) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      simp [cov.isCovariantDerivativeOnUniv.zero]
  | insert i t hit ih =>
      have hσi : MDiffAt (T% (σ i)) x := hσ i
      have hsum : MDiffAt (T% (t.sum σ)) x := by
        have hsum_raw := MDifferentiableAt.sum_section (s := t) (t := σ)
          (fun i _ => hσ i)
        simpa using hsum_raw
      calc
        (cov ((insert i t).sum σ) x) v
            = (cov (σ i + t.sum σ) x) v := by
              simp [Finset.sum_insert, hit]
        _ = ((cov (σ i) x + cov (t.sum σ) x) v) := by
              rw [cov.isCovariantDerivativeOnUniv.add hσi hsum]
        _ = (cov (σ i) x) v + (cov (t.sum σ) x) v := by
              simp
        _ = (insert i t).sum (fun j => (cov (σ j) x) v) := by
              rw [ih]
              simp [Finset.sum_insert, hit]

omit [FiniteDimensional 𝕜 E] [CompleteSpace 𝕜] in
omit [IsManifold I n M] in
lemma covariantDerivative_tangentConst_apply_contMDiffOn_baseSet
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov n)
    (X : ContMDiffSection I E n (TangentSpace I : M → Type _))
    (x₀ : M) (v : E) [IsManifold I (n + 1 + 1) M] :
    CMDiff[(trivializationAt E (TangentSpace I) x₀).baseSet] n
      (T% (fun p : M =>
        (cov (tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ v) p) (X p))) := by
  let e := trivializationAt E (TangentSpace I) x₀
  have hσ :
      CMDiff[e.baseSet] (n + 1)
        (T% (tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ v :
          (p : M) → TangentSpace I p)) := by
    simpa [e] using
      (tangentConstInChart_contMDiffOn_baseSet (𝕜 := 𝕜) (I := I) (M := M)
        (n := n + 1) x₀ v)
  have hcovσ :
      ContMDiffOn I (I.prod 𝓘(𝕜, E →L[𝕜] E)) n
        (fun p : M =>
          (⟨p, cov (tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ v) p⟩ :
            TotalSpace (E →L[𝕜] E)
              (fun p : M => TangentSpace I p →L[𝕜] TangentSpace I p)))
        e.baseSet := by
    exact (hcov e.open_baseSet).contMDiff hσ
  have hX :
      CMDiff[e.baseSet] n (T% (fun p : M => X p)) :=
    X.contMDiff.contMDiffOn
  simpa [e] using hcovσ.clm_bundle_apply hX

noncomputable def connectionEndomorphismInChartL
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x₀ : M) (y : E) : E →L[𝕜] E →L[𝕜] E := by
  classical
  let e := trivializationAt E (TangentSpace I) x₀
  let p := (extChartAt I x₀).symm y
  refine LinearMap.toContinuousLinearMap ?_
  refine
    { toFun := fun X =>
        LinearMap.toContinuousLinearMap
          { toFun := fun v =>
              if y ∈ (extChartAt I x₀).target then
                e.continuousLinearMapAt 𝕜 p
                  ((cov (tangentConstInChart x₀ v) p) (e.symmL 𝕜 p X))
              else
                0
            map_add' := ?_
            map_smul' := ?_ }
      map_add' := ?_
      map_smul' := ?_ }
  · intro v w
    by_cases hy : y ∈ (extChartAt I x₀).target
    · have hp_source : p ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hy
      have hp_base : p ∈ e.baseSet := by
        simpa [e, p, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hp_source
      have hv : MDiffAt
          (T% (tangentConstInChart x₀ v : (p : M) → TangentSpace I p)) p :=
        mdifferentiableAt_tangentConstInChart_of_mem
          (x₀ := x₀) (p := p) v hp_base
      have hw : MDiffAt
          (T% (tangentConstInChart x₀ w : (p : M) → TangentSpace I p)) p :=
        mdifferentiableAt_tangentConstInChart_of_mem
          (x₀ := x₀) (p := p) w hp_base
      have hsection :
          (tangentConstInChart x₀ (v + w) : (p : M) → TangentSpace I p) =
            (tangentConstInChart x₀ v : (p : M) → TangentSpace I p) +
              tangentConstInChart x₀ w :=
        tangentConstInChart_add x₀ v w
      have hcov :
          cov ((tangentConstInChart x₀ v : (p : M) → TangentSpace I p) +
              tangentConstInChart x₀ w) p =
            cov (tangentConstInChart x₀ v) p +
              cov (tangentConstInChart x₀ w) p :=
        cov.isCovariantDerivativeOnUniv.add hv hw
      rw [ite_eq_left hy, ite_eq_left hy, ite_eq_left hy]
      rw [hsection, hcov]
      simp [map_add]
    · rw [ite_eq_right hy, ite_eq_right hy, ite_eq_right hy]
      simp
  · intro a v
    by_cases hy : y ∈ (extChartAt I x₀).target
    · have hp_source : p ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hy
      have hp_base : p ∈ e.baseSet := by
        simpa [e, p, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hp_source
      have hv : MDiffAt
          (T% (tangentConstInChart x₀ v : (p : M) → TangentSpace I p)) p :=
        mdifferentiableAt_tangentConstInChart_of_mem
          (x₀ := x₀) (p := p) v hp_base
      have hsection :
          (tangentConstInChart x₀ (a • v) : (p : M) → TangentSpace I p) =
            a • (tangentConstInChart x₀ v : (p : M) → TangentSpace I p) :=
        tangentConstInChart_smul x₀ a v
      have hcov :
          cov (a • (tangentConstInChart x₀ v : (p : M) → TangentSpace I p)) p =
            a • cov (tangentConstInChart x₀ v) p :=
        cov.isCovariantDerivativeOnUniv.smul_const a hv
      rw [ite_eq_left hy, ite_eq_left hy]
      rw [hsection, hcov]
      simp [map_smul]
    · rw [ite_eq_right hy, ite_eq_right hy]
      simp
  · intro X Y
    ext v
    change (if y ∈ (extChartAt I x₀).target then
        e.continuousLinearMapAt 𝕜 p
          ((cov (tangentConstInChart x₀ v) p) (e.symmL 𝕜 p (X + Y)))
      else 0) =
      (if y ∈ (extChartAt I x₀).target then
        e.continuousLinearMapAt 𝕜 p
          ((cov (tangentConstInChart x₀ v) p) (e.symmL 𝕜 p X))
      else 0) +
      (if y ∈ (extChartAt I x₀).target then
        e.continuousLinearMapAt 𝕜 p
          ((cov (tangentConstInChart x₀ v) p) (e.symmL 𝕜 p Y))
      else 0)
    by_cases hy : y ∈ (extChartAt I x₀).target
    · rw [ite_eq_left hy, ite_eq_left hy, ite_eq_left hy]
      simp [map_add]
    · rw [ite_eq_right hy, ite_eq_right hy, ite_eq_right hy]
      simp
  · intro a X
    ext v
    change (if y ∈ (extChartAt I x₀).target then
        e.continuousLinearMapAt 𝕜 p
          ((cov (tangentConstInChart x₀ v) p) (e.symmL 𝕜 p (a • X)))
      else 0) =
      a •
        (if y ∈ (extChartAt I x₀).target then
          e.continuousLinearMapAt 𝕜 p
            ((cov (tangentConstInChart x₀ v) p) (e.symmL 𝕜 p X))
        else 0)
    by_cases hy : y ∈ (extChartAt I x₀).target
    · rw [ite_eq_left hy, ite_eq_left hy]
      simp [map_smul]
    · rw [ite_eq_right hy, ite_eq_right hy]
      simp

lemma connectionEndomorphismInChartL_apply_of_mem
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x₀ : M) {y : E}
    (hy : y ∈ (extChartAt I x₀).target) (X v : E) :
    connectionEndomorphismInChartL (𝕜 := 𝕜) (I := I) cov x₀ y X v =
      (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt 𝕜
        ((extChartAt I x₀).symm y)
        ((cov (tangentConstInChart x₀ v)
          ((extChartAt I x₀).symm y))
          ((trivializationAt E (TangentSpace I) x₀).symmL 𝕜
            ((extChartAt I x₀).symm y) X)) := by
  classical
  change (if y ∈ (extChartAt I x₀).target then
      (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt 𝕜
        ((extChartAt I x₀).symm y)
        ((cov (tangentConstInChart x₀ v) ((extChartAt I x₀).symm y))
          ((trivializationAt E (TangentSpace I) x₀).symmL 𝕜
            ((extChartAt I x₀).symm y) X))
    else 0) =
      (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt 𝕜
        ((extChartAt I x₀).symm y)
        ((cov (tangentConstInChart x₀ v) ((extChartAt I x₀).symm y))
          ((trivializationAt E (TangentSpace I) x₀).symmL 𝕜
            ((extChartAt I x₀).symm y) X))
  rw [ite_eq_left hy]

lemma connectionEndomorphismInChartL_apply_of_notMem
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x₀ : M) {y : E}
    (hy : y ∉ (extChartAt I x₀).target) (X v : E) :
    connectionEndomorphismInChartL (𝕜 := 𝕜) (I := I) cov x₀ y X v = 0 := by
  classical
  change (if y ∈ (extChartAt I x₀).target then
      (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt 𝕜
        ((extChartAt I x₀).symm y)
        ((cov (tangentConstInChart x₀ v) ((extChartAt I x₀).symm y))
          ((trivializationAt E (TangentSpace I) x₀).symmL 𝕜
            ((extChartAt I x₀).symm y) X))
    else 0) = 0
  rw [ite_eq_right hy]

lemma connectionEndomorphismInChartL_apply_modelVector
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : (x : M) → TangentSpace I x) (x₀ : M) {y : E}
    (hy : y ∈ (extChartAt I x₀).target) (v : E) :
    connectionEndomorphismInChartL (𝕜 := 𝕜) (I := I) cov x₀ y
        ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt 𝕜
          ((extChartAt I x₀).symm y) (X ((extChartAt I x₀).symm y))) v =
      connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov X x₀ y v := by
  rw [connectionEndomorphismInChartL_apply_of_mem (𝕜 := 𝕜) (I := I) cov x₀ hy]
  rw [connectionEndomorphismInChart_apply_of_mem (𝕜 := 𝕜) (I := I) cov X x₀ hy]
  rw [(trivializationAt E (TangentSpace I) x₀).symmL_continuousLinearMapAt
      (R := 𝕜)
      (by
        have hp_source : (extChartAt I x₀).symm y ∈ (extChartAt I x₀).source :=
          (extChartAt I x₀).map_target hy
        simpa [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hp_source)
      (X ((extChartAt I x₀).symm y))]

lemma connectionEndomorphismInChartL_apply_center_modelVector
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : (x : M) → TangentSpace I x) (x : M) (v : E) :
    connectionEndomorphismInChartL (𝕜 := 𝕜) (I := I) cov x (extChartAt I x x)
        ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt 𝕜
          x (X x)) v =
      connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov X x
        (extChartAt I x x) v := by
  have h :=
    connectionEndomorphismInChartL_apply_modelVector
      (𝕜 := 𝕜) (I := I) cov X x (mem_extChartAt_target (I := I) x) v
  rw [extChartAt_to_inv] at h
  exact h

lemma connectionEndomorphismInChartL_apply_center
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : (x : M) → TangentSpace I x) (x : M) (v : E) :
    connectionEndomorphismInChartL (𝕜 := 𝕜) (I := I) cov x (extChartAt I x x)
        (X x) v =
      connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov X x
        (extChartAt I x x) v := by
  have h :=
    connectionEndomorphismInChartL_apply_center_modelVector
      (𝕜 := 𝕜) (I := I) cov X x v
  rw [TangentBundle.continuousLinearMapAt_trivializationAt
    (I := I) (x₀ := x) (x := x) (mem_chart_source H x)] at h
  rw [mfderiv_extChartAt_self] at h
  have hid :
      (ContinuousLinearMap.id 𝕜 (TangentSpace I x)) (X x) = X x := rfl
  exact (congrArg
    (fun w : TangentSpace I x =>
      connectionEndomorphismInChartL (𝕜 := 𝕜) (I := I) cov x
        (extChartAt I x x) w v) hid).symm.trans h

theorem covariantDerivative_modelInChart_center_eq_sum
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X V : (x : M) → TangentSpace I x) (x₀ : M)
    (hV : MDiffAt (T% V) x₀)
    (hz : ∀ i : Fin (Module.finrank 𝕜 E),
      MDiffAt
        (fun p : M =>
          (Module.finBasis 𝕜 E).coord i
            (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
              (extChartAt I x₀ p))) x₀) :
    let b := Module.finBasis 𝕜 E
    let zfun : Fin (Module.finrank 𝕜 E) → M → 𝕜 :=
      fun i p =>
        b.coord i
          (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
            (extChartAt I x₀ p))
    tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀
        (fun p : M => (cov V p) (X p)) (extChartAt I x₀ x₀) =
      (∑ i : Fin (Module.finrank 𝕜 E),
        mvfderiv (I := I) (zfun i) x₀ (X x₀) • b i) +
        connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov X x₀
          (extChartAt I x₀ x₀)
          (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
            (extChartAt I x₀ x₀)) := by
  classical
  let e := trivializationAt E (TangentSpace I : M → Type _) x₀
  let b := Module.finBasis 𝕜 E
  let zfun : Fin (Module.finrank 𝕜 E) → M → 𝕜 :=
    fun i p =>
      b.coord i
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V (extChartAt I x₀ p))
  let term : Fin (Module.finrank 𝕜 E) → (p : M) → TangentSpace I p :=
    fun i => zfun i • tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ (b i)
  have hx_base : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hconst_diff (i : Fin (Module.finrank 𝕜 E)) :
      MDiffAt
        (T% (tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ (b i) :
          (p : M) → TangentSpace I p)) x₀ :=
    mdifferentiableAt_tangentConstInChart_of_mem
      (𝕜 := 𝕜) (I := I) (x₀ := x₀) (p := x₀) (b i) hx_base
  have hterm_diff : ∀ i : Fin (Module.finrank 𝕜 E), MDiffAt (T% (term i)) x₀ := by
    intro i
    exact (hz i).smul_section (hconst_diff i)
  have hsum_diff : MDiffAt (T% ((Finset.univ : Finset (Fin (Module.finrank 𝕜 E))).sum term))
    x₀ := by
    simpa using MDifferentiableAt.sum_section
      (s := (Finset.univ : Finset (Fin (Module.finrank 𝕜 E)))) (t := term)
      (fun i _ => hterm_diff i)
  have hV_ev :
      V =ᶠ[𝓝 x₀]
        fun p : M =>
          ∑ i : Fin (Module.finrank 𝕜 E),
            zfun i p • tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ (b i) p := by
    simpa [zfun, b, term] using
      (tangentField_eq_sum_modelCoord_tangentConst_eventually
        (𝕜 := 𝕜) (I := I) x₀ V)
  have hcov_congr :
      cov V x₀ = cov ((Finset.univ : Finset (Fin (Module.finrank 𝕜 E))).sum term) x₀ :=
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hV hsum_diff
      (by simp) (by
        filter_upwards [hV_ev] with q hq
        rw [Finset.sum_apply]
        change V q = ∑ i : Fin (Module.finrank 𝕜 E),
          zfun i q • tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ (b i) q
        exact hq)
  have hcov_sum :
      (cov V x₀) (X x₀) =
        ∑ i : Fin (Module.finrank 𝕜 E),
          (mvfderiv (I := I) (zfun i) x₀ (X x₀) •
              tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ (b i) x₀ +
            zfun i x₀ •
              (cov (tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ (b i)) x₀) (X x₀)) := by
    calc
      (cov V x₀) (X x₀)
          = (cov ((Finset.univ : Finset (Fin (Module.finrank 𝕜 E))).sum term) x₀)
              (X x₀) := by
            rw [hcov_congr]
      _ = ∑ i : Fin (Module.finrank 𝕜 E), (cov (term i) x₀) (X x₀) := by
            exact covariantDerivative_finset_sum (𝕜 := 𝕜) (I := I) cov
              (Finset.univ : Finset (Fin (Module.finrank 𝕜 E))) term (X x₀) hterm_diff
      _ = ∑ i : Fin (Module.finrank 𝕜 E),
            (mvfderiv (I := I) (zfun i) x₀ (X x₀) •
                tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ (b i) x₀ +
              zfun i x₀ •
                (cov (tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ (b i)) x₀) (X x₀)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hleib := congr($(cov.isCovariantDerivativeOnUniv.leibniz
              (σ := tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ (b i))
              (g := zfun i) (x := x₀)
              (hconst_diff i) (hz i)) (X x₀))
            simpa [term, zfun, Pi.smul_apply, add_comm] using hleib
  have hconst_model (i : Fin (Module.finrank 𝕜 E)) :
      e.continuousLinearMapAt 𝕜 x₀
          (tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ (b i) x₀) =
        b i := by
    unfold tangentConstInChart
    exact e.continuousLinearMapAt_symmL (R := 𝕜) hx_base (b i)
  have hΓ_basis (i : Fin (Module.finrank 𝕜 E)) :
      e.continuousLinearMapAt 𝕜 x₀
          ((cov (tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ (b i)) x₀) (X x₀)) =
        connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov X x₀
          (extChartAt I x₀ x₀) (b i) := by
    rw [connectionEndomorphismInChart_apply_of_mem
      (𝕜 := 𝕜) (I := I) cov X x₀ (mem_extChartAt_target (I := I) x₀) (b i)]
    rw [extChartAt_to_inv]
  have hcenter_model :
      tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
          (extChartAt I x₀ x₀) =
        e.continuousLinearMapAt 𝕜 x₀ (V x₀) := by
    unfold tangentFieldModelInChart
    rw [extChartAt_to_inv]
  have hmodel_sum :
      tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
          (extChartAt I x₀ x₀) =
        ∑ i : Fin (Module.finrank 𝕜 E), zfun i x₀ • b i := by
    calc
      tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
          (extChartAt I x₀ x₀)
          = e.continuousLinearMapAt 𝕜 x₀ (V x₀) := hcenter_model
      _ = ∑ i : Fin (Module.finrank 𝕜 E),
            b.coord i (e.continuousLinearMapAt 𝕜 x₀ (V x₀)) • b i := by
            exact (b.sum_repr (e.continuousLinearMapAt 𝕜 x₀ (V x₀))).symm
      _ = ∑ i : Fin (Module.finrank 𝕜 E), zfun i x₀ • b i := by
            congr
            ext i
            rw [← hcenter_model]
  have hΓ_sum :
      connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov X x₀
          (extChartAt I x₀ x₀)
          (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
            (extChartAt I x₀ x₀)) =
        ∑ i : Fin (Module.finrank 𝕜 E),
          zfun i x₀ •
            connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov X x₀
              (extChartAt I x₀ x₀) (b i) := by
    rw [hmodel_sum, map_sum]
    simp_rw [map_smul]
  dsimp only
  unfold tangentFieldModelInChart
  rw [extChartAt_to_inv]
  change e.continuousLinearMapAt 𝕜 x₀ ((cov V x₀) (X x₀)) =
    (∑ i : Fin (Module.finrank 𝕜 E),
      mvfderiv (I := I) (zfun i) x₀ (X x₀) • b i) +
      connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov X x₀
        (extChartAt I x₀ x₀)
        (e.continuousLinearMapAt 𝕜 x₀ (V x₀))
  rw [hcov_sum]
  rw [map_sum]
  simp_rw [map_add, map_smul, hconst_model, hΓ_basis]
  rw [Finset.sum_add_distrib]
  rw [← hcenter_model]
  rw [hΓ_sum]

theorem covariantDerivative_modelInChart_eq_sum
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X V : (x : M) → TangentSpace I x) (x₀ p : M)
    (hp : p ∈ (trivializationAt E (TangentSpace I : M → Type _) x₀).baseSet)
    (hV : MDiffAt (T% V) p)
    (hz : ∀ i : Fin (Module.finrank 𝕜 E),
      MDiffAt
        (fun q : M =>
          (Module.finBasis 𝕜 E).coord i
            (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
              (extChartAt I x₀ q))) p) :
    let b := Module.finBasis 𝕜 E
    let zfun : Fin (Module.finrank 𝕜 E) → M → 𝕜 :=
      fun i q =>
        b.coord i
          (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
            (extChartAt I x₀ q))
    tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀
        (fun q : M => (cov V q) (X q)) (extChartAt I x₀ p) =
      (∑ i : Fin (Module.finrank 𝕜 E),
        mvfderiv (I := I) (zfun i) p (X p) • b i) +
        connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov X x₀
          (extChartAt I x₀ p)
          (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
            (extChartAt I x₀ p)) := by
  classical
  let e := trivializationAt E (TangentSpace I : M → Type _) x₀
  let b := Module.finBasis 𝕜 E
  let zfun : Fin (Module.finrank 𝕜 E) → M → 𝕜 :=
    fun i q =>
      b.coord i
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V (extChartAt I x₀ q))
  let term : Fin (Module.finrank 𝕜 E) → (q : M) → TangentSpace I q :=
    fun i => zfun i • tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ (b i)
  have hconst_diff (i : Fin (Module.finrank 𝕜 E)) :
      MDiffAt
        (T% (tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ (b i) :
          (q : M) → TangentSpace I q)) p :=
    mdifferentiableAt_tangentConstInChart_of_mem
      (𝕜 := 𝕜) (I := I) (x₀ := x₀) (p := p) (b i) hp
  have hterm_diff : ∀ i : Fin (Module.finrank 𝕜 E), MDiffAt (T% (term i)) p := by
    intro i
    exact (hz i).smul_section (hconst_diff i)
  have hsum_diff : MDiffAt (T% ((Finset.univ : Finset (Fin (Module.finrank 𝕜 E))).sum term)) p := by
    simpa using MDifferentiableAt.sum_section
      (s := (Finset.univ : Finset (Fin (Module.finrank 𝕜 E)))) (t := term)
      (fun i _ => hterm_diff i)
  have hV_ev :
      V =ᶠ[𝓝 p]
        fun q : M =>
          ∑ i : Fin (Module.finrank 𝕜 E),
            zfun i q • tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ (b i) q := by
    simpa [zfun, b, term] using
      (tangentField_eq_sum_modelCoord_tangentConst_eventually_of_mem
        (𝕜 := 𝕜) (I := I) x₀ V hp)
  have hcov_congr :
      cov V p = cov ((Finset.univ : Finset (Fin (Module.finrank 𝕜 E))).sum term) p :=
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hV hsum_diff
      (by simp) (by
        filter_upwards [hV_ev] with q hq
        rw [Finset.sum_apply]
        change V q = ∑ i : Fin (Module.finrank 𝕜 E),
          zfun i q • tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ (b i) q
        exact hq)
  have hcov_sum :
      (cov V p) (X p) =
        ∑ i : Fin (Module.finrank 𝕜 E),
          (mvfderiv (I := I) (zfun i) p (X p) •
              tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ (b i) p +
            zfun i p •
              (cov (tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ (b i)) p) (X p)) := by
    calc
      (cov V p) (X p)
          = (cov ((Finset.univ : Finset (Fin (Module.finrank 𝕜 E))).sum term) p)
              (X p) := by
            rw [hcov_congr]
      _ = ∑ i : Fin (Module.finrank 𝕜 E), (cov (term i) p) (X p) := by
            exact covariantDerivative_finset_sum (𝕜 := 𝕜) (I := I) cov
              (Finset.univ : Finset (Fin (Module.finrank 𝕜 E))) term (X p) hterm_diff
      _ = ∑ i : Fin (Module.finrank 𝕜 E),
            (mvfderiv (I := I) (zfun i) p (X p) •
                tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ (b i) p +
              zfun i p •
                (cov (tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ (b i)) p) (X p)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hleib := congr($(cov.isCovariantDerivativeOnUniv.leibniz
              (σ := tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ (b i))
              (g := zfun i) (x := p)
              (hconst_diff i) (hz i)) (X p))
            simpa [term, zfun, Pi.smul_apply, add_comm] using hleib
  have hp_target : extChartAt I x₀ p ∈ (extChartAt I x₀).target := by
    have hp_source : p ∈ (extChartAt I x₀).source := by
      simpa [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hp
    exact (extChartAt I x₀).map_source hp_source
  have hleft : (extChartAt I x₀).symm (extChartAt I x₀ p) = p := by
    have hp_source : p ∈ (extChartAt I x₀).source := by
      simpa [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hp
    exact (extChartAt I x₀).left_inv hp_source
  have hconst_model (i : Fin (Module.finrank 𝕜 E)) :
      e.continuousLinearMapAt 𝕜 p
          (tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ (b i) p) =
        b i := by
    unfold tangentConstInChart
    exact e.continuousLinearMapAt_symmL (R := 𝕜) hp (b i)
  have hΓ_basis (i : Fin (Module.finrank 𝕜 E)) :
      e.continuousLinearMapAt 𝕜 p
          ((cov (tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ (b i)) p) (X p)) =
        connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov X x₀
          (extChartAt I x₀ p) (b i) := by
    rw [connectionEndomorphismInChart_apply_of_mem
      (𝕜 := 𝕜) (I := I) cov X x₀ hp_target (b i)]
    rw [hleft]
  have hcenter_model :
      tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
          (extChartAt I x₀ p) =
        e.continuousLinearMapAt 𝕜 p (V p) := by
    unfold tangentFieldModelInChart
    rw [hleft]
  have hmodel_sum :
      tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
          (extChartAt I x₀ p) =
        ∑ i : Fin (Module.finrank 𝕜 E), zfun i p • b i := by
    calc
      tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
          (extChartAt I x₀ p)
          = e.continuousLinearMapAt 𝕜 p (V p) := hcenter_model
      _ = ∑ i : Fin (Module.finrank 𝕜 E),
            b.coord i (e.continuousLinearMapAt 𝕜 p (V p)) • b i := by
            exact (b.sum_repr (e.continuousLinearMapAt 𝕜 p (V p))).symm
      _ = ∑ i : Fin (Module.finrank 𝕜 E), zfun i p • b i := by
            congr
            ext i
            rw [← hcenter_model]
  have hΓ_sum :
      connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov X x₀
          (extChartAt I x₀ p)
          (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
            (extChartAt I x₀ p)) =
        ∑ i : Fin (Module.finrank 𝕜 E),
          zfun i p •
            connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov X x₀
              (extChartAt I x₀ p) (b i) := by
    rw [hmodel_sum, map_sum]
    simp_rw [map_smul]
  dsimp only
  unfold tangentFieldModelInChart
  rw [hleft]
  change e.continuousLinearMapAt 𝕜 p ((cov V p) (X p)) =
    (∑ i : Fin (Module.finrank 𝕜 E),
      mvfderiv (I := I) (zfun i) p (X p) • b i) +
      connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov X x₀
        (extChartAt I x₀ p)
        (e.continuousLinearMapAt 𝕜 p (V p))
  rw [hcov_sum]
  rw [map_sum]
  simp_rw [map_add, map_smul, hconst_model, hΓ_basis]
  rw [Finset.sum_add_distrib]
  rw [← hcenter_model]
  rw [hΓ_sum]

omit [IsManifold I n M] in
lemma connectionEndomorphismInChart_apply_contDiffWithinAt
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov n)
    (X : ContMDiffSection I E n (TangentSpace I : M → Type _))
    (x₀ : M) (v : E) [IsManifold I (n + 1) M] [IsManifold I (n + 1 + 1) M] :
    ContDiffWithinAt 𝕜 n
      (fun y : E =>
        connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀ y v)
      (Set.range I) (extChartAt I x₀ x₀) := by
  let e := trivializationAt E (TangentSpace I) x₀
  have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := n)
  let σ : (p : M) → TangentSpace I p :=
    tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ v
  let W : (p : M) → TangentSpace I p := fun p => (cov σ p) (X p)
  have hp₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hW_on :
      CMDiff[e.baseSet] n (T% W) := by
    simpa [e, σ, W] using
      (covariantDerivative_tangentConst_apply_contMDiffOn_baseSet
        (𝕜 := 𝕜) (I := I) (M := M) (n := n) cov hcov X x₀ v)
  have hW_at : CMDiffAt n (T% W) x₀ :=
    (hW_on x₀ hp₀).contMDiffAt (e.open_baseSet.mem_nhds hp₀)
  have hcoord :
      ContMDiffAt I 𝓘(𝕜, E) n
        (fun p : M => (e ⟨p, W p⟩).2) x₀ :=
    (e.contMDiffAt_section_iff hp₀).mp hW_at
  have hsymm :
      ContMDiffWithinAt 𝓘(𝕜, E) I n (extChartAt I x₀).symm
        (Set.range I) (extChartAt I x₀ x₀) := by
    simpa using
      contMDiffWithinAt_extChartAt_symm_range_self (I := I) (n := n) x₀
  have hcenter :
      (extChartAt I x₀).symm (extChartAt I x₀ x₀) = x₀ :=
    (extChartAt I x₀).left_inv (mem_extChartAt_source (I := I) x₀)
  have hcoord_center :
      ContMDiffAt I 𝓘(𝕜, E) n
        (fun p : M => (e ⟨p, W p⟩).2)
        ((extChartAt I x₀).symm (extChartAt I x₀ x₀)) := by
    simpa [hcenter] using hcoord
  have hfixed :
      ContMDiffWithinAt 𝓘(𝕜, E) 𝓘(𝕜, E) n
        ((fun p : M => (e ⟨p, W p⟩).2) ∘ (extChartAt I x₀).symm)
        (Set.range I) (extChartAt I x₀ x₀) :=
    hcoord_center.comp_contMDiffWithinAt (x := extChartAt I x₀ x₀) hsymm
  have hmdiff : ContMDiffWithinAt 𝓘(𝕜, E) 𝓘(𝕜, E) n
      (fun y : E =>
        connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀ y v)
      (Set.range I) (extChartAt I x₀ x₀) := by
    refine hfixed.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x₀] with y hy
      have hp_source : (extChartAt I x₀).symm y ∈ (extChartAt I x₀).source :=
        (extChartAt I x₀).map_target hy
      have hp_base : (extChartAt I x₀).symm y ∈ e.baseSet := by
        simpa [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hp_source
      have hcoe :
          ⇑(e.linearMapAt 𝕜 ((extChartAt I x₀).symm y)) =
            fun z => (e ⟨(extChartAt I x₀).symm y, z⟩).2 :=
        e.coe_linearMapAt_of_mem (R := 𝕜) hp_base
      rw [connectionEndomorphismInChart_apply_of_mem
        (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀ hy v]
      rw [Bundle.Trivialization.continuousLinearMapAt_apply]
      change (e.linearMapAt 𝕜 ((extChartAt I x₀).symm y))
          (W ((extChartAt I x₀).symm y)) =
        (e ⟨(extChartAt I x₀).symm y, W ((extChartAt I x₀).symm y)⟩).2
      rw [hcoe]
    · have hy : extChartAt I x₀ x₀ ∈ (extChartAt I x₀).target :=
        mem_extChartAt_target (I := I) x₀
      have hp_source :
          (extChartAt I x₀).symm (extChartAt I x₀ x₀) ∈ (extChartAt I x₀).source :=
        (extChartAt I x₀).map_target hy
      have hp_base : (extChartAt I x₀).symm (extChartAt I x₀ x₀) ∈ e.baseSet := by
        simp [e, TangentBundle.trivializationAt_baseSet] at hp_source ⊢
      have hcoe :
          ⇑(e.linearMapAt 𝕜 ((extChartAt I x₀).symm (extChartAt I x₀ x₀))) =
            fun z => (e ⟨(extChartAt I x₀).symm (extChartAt I x₀ x₀), z⟩).2 :=
        e.coe_linearMapAt_of_mem (R := 𝕜) hp_base
      rw [connectionEndomorphismInChart_apply_of_mem
        (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀ hy v]
      rw [Bundle.Trivialization.continuousLinearMapAt_apply]
      change (e.linearMapAt 𝕜 ((extChartAt I x₀).symm (extChartAt I x₀ x₀)))
          (W ((extChartAt I x₀).symm (extChartAt I x₀ x₀))) =
        (e ⟨(extChartAt I x₀).symm (extChartAt I x₀ x₀),
          W ((extChartAt I x₀).symm (extChartAt I x₀ x₀))⟩).2
      rw [hcoe]
  exact hmdiff.contDiffWithinAt

omit [IsManifold I n M] in
lemma connectionEndomorphismInChart_contDiffWithinAt
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov n)
    (X : ContMDiffSection I E n (TangentSpace I : M → Type _))
    (x₀ : M) [IsManifold I (n + 1) M] [IsManifold I (n + 1 + 1) M] :
    ContDiffWithinAt 𝕜 n
      (connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀)
      (Set.range I) (extChartAt I x₀ x₀) := by
  refine contDiffWithinAt_clm_of_apply (𝕜 := 𝕜) (E := E) ?_
  intro v
  exact connectionEndomorphismInChart_apply_contDiffWithinAt
    (𝕜 := 𝕜) (I := I) (M := M) (n := n) cov hcov X x₀ v

end ConnectionEndomorphism

end

end TensorLieDeriv
end DifferentialGeometry
end
-- ====== end DifferentialGeometry/Geometry/Connection/TensorNabla/Connection/Endomorphism.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/TensorNabla/FixedChart/Models.lean ======
section


namespace DifferentialGeometry
namespace TensorLieDeriv

noncomputable section


open Bundle Set IsManifold ContinuousLinearMap VectorField Filter
    DifferentialGeometry.Tensor0SBundle Function
open scoped Manifold Topology Bundle ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable (n : WithTop ℕ∞ := ⊤) [IsManifold I n M]
variable {x x₀ : M} {s : Set M}

variable [CompleteSpace 𝕜]

section SmoothVectorFieldRSNabla

variable [IsManifold I 1 M] [IsManifold I (n + 1) M]

omit [CompleteSpace 𝕜] in
theorem tensor0SModelAt_apply (s : ℕ) (x₀ x : M)
    (A : Tensor0SSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) s x)
    (slots : Fin s → E) :
    tensor0SModelAt (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        s x₀ x A slots =
      A (fun a : Fin s =>
        (trivializationAt E (TangentSpace I : M → Type _) x₀).symmL 𝕜 x (slots a)) := by
  unfold tensor0SModelAt
  let e₀ := trivializationAt E (TangentSpace I : M → Type _) x₀
  change (((e₀.continuousMultilinearMap 𝕜 s) ⟨x, A⟩).2) slots =
    A (fun a : Fin s => e₀.symmL 𝕜 x (slots a))
  rw [Bundle.Trivialization.continuousMultilinearMap_apply]
  rfl

omit [CompleteSpace 𝕜] in
theorem tensor0SModelInChart_center_eq_tensor0SModelAt (s : ℕ) (x₀ : M)
    (A : (x : M) →
      Tensor0SSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) s x) :
    tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        s x₀ A (extChartAt I x₀ x₀) =
      tensor0SModelAt (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        s x₀ x₀ (A x₀) := by
  unfold tensor0SModelInChart
  rw [extChartAt_to_inv]

omit [CompleteSpace 𝕜] in
theorem tensor0SModelInChart_apply (s : ℕ) (x₀ : M)
    (A : (x : M) →
      Tensor0SSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) s x)
    (y : E) (slots : Fin s → E) :
    tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H)
        (I := I) (M := M) s x₀ A y slots =
      A ((extChartAt I x₀).symm y)
        (fun a : Fin s =>
          (trivializationAt E (TangentSpace I : M → Type _) x₀).symmL 𝕜
            ((extChartAt I x₀).symm y) (slots a)) := by
  unfold tensor0SModelInChart
  rw [tensor0SModelAt_apply]

noncomputable def tensorRSModelAt (r s : ℕ) (x₀ x : M)
    (T : TensorRSSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r s x) :
    TensorRSModel r s 𝕜 E := by
  letI := tensorRSBundleTopology (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r s
  exact ((trivializationAt (TensorRSModel r s 𝕜 E)
    (fun x => TensorRSSpace r s I x) x₀) ⟨x, T⟩).2

omit [CompleteSpace 𝕜] in
theorem tensorRSModelAt_trivializationAt_symm (r s : ℕ) (x₀ : M)
    (T : TensorRSModel r s 𝕜 E) :
    letI := tensorRSBundleTopology (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r s
    tensorRSModelAt (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        r s x₀ x₀
        ((trivializationAt (TensorRSModel r s 𝕜 E)
          (fun x => TensorRSSpace r s I x) x₀).symm x₀ T) = T := by
  let := tensorRSBundleTopology (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r s
  unfold tensorRSModelAt
  exact congrArg Prod.snd
    ((trivializationAt (TensorRSModel r s 𝕜 E)
      (fun x => TensorRSSpace r s I x) x₀).apply_mk_symm
        (mem_baseSet_trivializationAt (TensorRSModel r s 𝕜 E)
          (fun x => TensorRSSpace r s I x) x₀)
        T)

noncomputable def tensorRSModelInChart (r s : ℕ) (x₀ : M)
    (T : (x : M) →
      TensorRSSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r s x)
    (y : E) : TensorRSModel r s 𝕜 E :=
  tensorRSModelAt (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
    r s x₀ ((extChartAt I x₀).symm y) (T ((extChartAt I x₀).symm y))
end SmoothVectorFieldRSNabla

end

end TensorLieDeriv
end DifferentialGeometry
end
-- ====== end DifferentialGeometry/Geometry/Connection/TensorNabla/FixedChart/Models.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/TensorNabla/FixedChart/Nabla0S.lean ======
section


namespace DifferentialGeometry
namespace TensorLieDeriv

noncomputable section


open Bundle Set IsManifold ContinuousLinearMap VectorField Filter
    DifferentialGeometry.Tensor0SBundle Function
open scoped Manifold Topology Bundle ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable (n : WithTop ℕ∞ := ⊤) [IsManifold I n M]
variable {x x₀ : M} {s : Set M}

variable [CompleteSpace 𝕜]

section SmoothVectorFieldRSNabla

variable [IsManifold I 1 M] [IsManifold I (n + 1) M]

noncomputable def fixedChartNabla0SModel (s : ℕ)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ContMDiffSection I E n (TangentSpace I : M → Type _))
    (α : Tensor0SField (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      (n := n) s)
    (x₀ : M) [IsManifold I 2 M] (y : E) :
    Tensor0SModel (𝕜 := 𝕜) (E := E) s :=
  covariantDerivTensor0SModelWithin (𝕜 := 𝕜) (E := E) s
    (fun z => tangentSpaceModelContinuousLinearEquiv z
      (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm X (range I) z))
    (connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀)
    (tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H)
      (I := I) (M := M) s x₀ (fun x => α x))
    (range I) y

omit [IsManifold I n M] [IsManifold I (n + 1) M] in
theorem fixedChartNabla0SModel_apply_slots (s : ℕ)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ContMDiffSection I E n (TangentSpace I : M → Type _))
    (α : Tensor0SField (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      (n := n) s)
    (x₀ : M) [IsManifold I 2 M] (y : E) (slots : Fin s → E) :
    fixedChartNabla0SModel (𝕜 := 𝕜) (E := E) (H := H)
        (I := I) (M := M) (n := n) s cov X α x₀ y slots =
      fderivWithin 𝕜
        (tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H)
          (I := I) (M := M) s x₀ (fun x => α x))
        (range I) y
        (tangentSpaceModelContinuousLinearEquiv y
          (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm X (range I) y))
        slots -
      ∑ a : Fin s,
        (tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H)
          (I := I) (M := M) s x₀ (fun x => α x)) y
          (Function.update slots a
            ((connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov
              (fun x => X x) x₀ y) (slots a))) := by
  unfold fixedChartNabla0SModel
  rw [covariantDeriv_tensor0SModelWithin_apply_slots]

omit [IsManifold I n M] [IsManifold I (n + 1) M] in
theorem fixedChartNabla0SModel_apply_slots_of_mem (s : ℕ)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ContMDiffSection I E n (TangentSpace I : M → Type _))
    (α : Tensor0SField (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      (n := n) s)
    (x₀ : M) [IsManifold I 2 M] {y : E}
    (hy : y ∈ (extChartAt I x₀).target) (slots : Fin s → E) :
    fixedChartNabla0SModel (𝕜 := 𝕜) (E := E) (H := H)
        (I := I) (M := M) (n := n) s cov X α x₀ y slots =
      fderivWithin 𝕜
        (tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H)
          (I := I) (M := M) s x₀ (fun x => α x))
        (range I) y
        (tangentSpaceModelContinuousLinearEquiv y
          (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm X (range I) y))
        slots -
      ∑ a : Fin s,
        (tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H)
          (I := I) (M := M) s x₀ (fun x => α x)) y
          (Function.update slots a
            ((trivializationAt E (TangentSpace I : M → Type _) x₀).continuousLinearMapAt
              𝕜 ((extChartAt I x₀).symm y)
                ((cov (tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ (slots a))
                ((extChartAt I x₀).symm y))
                (X ((extChartAt I x₀).symm y))))) := by
  unfold fixedChartNabla0SModel
  rw [covariantDeriv_tensor0SModelWithin_apply_slots]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 2
  exact connectionEndomorphismInChart_apply_of_mem
    (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀ hy (slots a)

omit [IsManifold I n M] in
theorem fixedChartNabla0SModel_contDiffWithinAt (s : ℕ)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov n)
    (X : ContMDiffSection I E n (TangentSpace I : M → Type _))
    (α : Tensor0SField (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      (n := n) s)
    (x₀ : M) [IsManifold I 2 M] [IsManifold I (n + 1 + 1) M]
    (hmn : n + 1 ≤ n) :
    ContDiffWithinAt 𝕜 n
      (fixedChartNabla0SModel (𝕜 := 𝕜) (E := E) (H := H)
        (I := I) (M := M) (n := n) s cov X α x₀)
      (range I) (extChartAt I x₀ x₀) := by
  have hα :
      ContDiffWithinAt 𝕜 n
        (tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H)
          (I := I) (M := M) s x₀ (fun x => α x))
        (range I) (extChartAt I x₀ x₀) := by
    have h := tensor0SModelInChart_contMDiffWithinAt
      (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      (n := n) s x₀ α
    simpa using h.contDiffWithinAt
  have hX :
      ContDiffWithinAt 𝕜 n
        (fun y => tangentSpaceModelContinuousLinearEquiv y
          (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm X (range I) y))
        (range I) (extChartAt I x₀ x₀) := by
    have : CompleteSpace E := FiniteDimensional.complete 𝕜 E
    let z₀ : E := extChartAt I x₀ x₀
    let Wraw : (y : E) → TangentSpace 𝓘(𝕜, E) y :=
      mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm X (range I)
    let W : E → E := fun y => tangentSpaceModelContinuousLinearEquiv y (Wraw y)
    let e := trivializationAt E (TangentSpace 𝓘(𝕜, E) : E → Type _) z₀
    have h :=
      VectorField.contMDiffWithinAt_mpullbackWithin_extChartAt_symm
        (I := I) (M := M) (n := n + 1)
        (m := n) (s := Set.univ) (V := fun x => X x)
        (X.contMDiff x₀) uniqueMDiffOn_univ (Set.mem_univ x₀)
        (by simp)
    have htotal :
        ContMDiffWithinAt 𝓘(𝕜, E) (𝓘(𝕜, E).prod 𝓘(𝕜, E)) n
          (fun y : E =>
            (⟨y, Wraw y⟩ :
              TotalSpace E (TangentSpace 𝓘(𝕜, E) : E → Type _)))
          (range I) z₀ := by
      have htarget :
          (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' Set.univ
            ∈ 𝓝[range I] z₀ := by
        simpa [z₀] using extChartAt_target_mem_nhdsWithin (I := I) x₀
      have h' := h.mono_of_mem_nhdsWithin htarget
      simpa [Wraw, z₀, Set.univ_inter] using h'
    have hzsrc :
        (⟨z₀, Wraw z₀⟩ :
          TotalSpace E (TangentSpace 𝓘(𝕜, E) : E → Type _)) ∈ e.source := by
      exact FiberBundle.mem_trivializationAt_proj_source
    have hcoord :
        ContMDiffWithinAt 𝓘(𝕜, E) 𝓘(𝕜, E) n
          (fun y : E =>
            (e (⟨y, Wraw y⟩ :
              TotalSpace E (TangentSpace 𝓘(𝕜, E) : E → Type _))).2)
          (range I) z₀ :=
      ((Bundle.Trivialization.contMDiffWithinAt_iff
        (e := e)
        (f := fun y : E =>
          (⟨y, Wraw y⟩ :
            TotalSpace E (TangentSpace 𝓘(𝕜, E) : E → Type _)))
        (s := range I) (x₀ := z₀) hzsrc).mp htotal).2
    have heq :
        (fun y : E =>
            (e (⟨y, Wraw y⟩ :
              TotalSpace E (TangentSpace 𝓘(𝕜, E) : E → Type _))).2)
          =ᶠ[𝓝[range I] z₀] W := by
      filter_upwards with y
      simp [e, W, tangentSpaceModelContinuousLinearEquiv_apply]
      rfl
    have heq₀ :
        (e (⟨z₀, Wraw z₀⟩ :
          TotalSpace E (TangentSpace 𝓘(𝕜, E) : E → Type _))).2 = W z₀ := by
      simp [e, W, tangentSpaceModelContinuousLinearEquiv_apply]
      rfl
    simpa [Wraw, W, z₀] using
      hcoord.contDiffWithinAt.congr_of_eventuallyEq heq.symm heq₀.symm
  have hΓ :
      ContDiffWithinAt 𝕜 n
        (connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀)
        (range I) (extChartAt I x₀ x₀) :=
    connectionEndomorphismInChart_contDiffWithinAt
      (𝕜 := 𝕜) (I := I) (M := M) (n := n) cov hcov X x₀
  have hx : extChartAt I x₀ x₀ ∈ range I :=
    extChartAt_target_subset_range x₀ (mem_extChartAt_target (I := I) x₀)
  unfold fixedChartNabla0SModel
  exact contDiffWithinAt_covariantDeriv_tensor0SModelWithin
    (𝕜 := 𝕜) (E := E) s hα hX hΓ I.uniqueDiffOn hmn hx
end SmoothVectorFieldRSNabla

end

end TensorLieDeriv
end DifferentialGeometry
end
-- ====== end DifferentialGeometry/Geometry/Connection/TensorNabla/FixedChart/Nabla0S.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/TensorNabla/RawDefs/MCovariant.lean ======
section


namespace DifferentialGeometry
namespace TensorLieDeriv

noncomputable section


open Bundle Set IsManifold ContinuousLinearMap VectorField Filter
    DifferentialGeometry.Tensor0SBundle Function
open scoped Manifold Topology Bundle ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable (n : WithTop ℕ∞ := ∞) [IsManifold I n M]
variable {x x₀ : M} {s : Set M}

variable [CompleteSpace 𝕜]

section SmoothVectorFieldRSNabla

variable [IsManifold I 1 M] [IsManifold I (n + 1) M]

omit [IsManifold I n M] [IsManifold I (n + 1) M] in
theorem modelAt_mcovRS {r s : ℕ}
    (X : ContMDiffSection I E n (TangentSpace I : M → Type _))
    (ΓX : E → E →L[𝕜] E)
    (T : TensorRSField (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      (n := n) r s)
    (u : Set M) (x₀ : M) :
    tensorRSModelAt (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        r s x₀ x₀
        (mcovariantDerivTensorRSWithin (𝕜 := 𝕜) (E := E) (H := H)
          (I := I) (M := M) (n := n) r s X ΓX T u x₀) =
      covariantDerivTensorRSModelWithin (𝕜 := 𝕜) (E := E) r s
        (fun z => tangentSpaceModelContinuousLinearEquiv z
          (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm
            X (Set.range I) z))
        ΓX
        (tensorRSModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
          (M := M) r s x₀ (fun x => T x))
        ((extChartAt I x₀).symm ⁻¹' u ∩ Set.range I)
        (extChartAt I x₀ x₀) := by
  unfold mcovariantDerivTensorRSWithin
  rw [tensorRSModelAt_trivializationAt_symm]
  rfl

omit [IsManifold I n M] [IsManifold I (n + 1) M] in
omit [CompleteSpace 𝕜] in
theorem mcovariantDeriv_tensor0SWithin_apply_slots {s : ℕ}
    (X : ContMDiffSection I E n (TangentSpace I : M → Type _))
    (ΓX : E → E →L[𝕜] E)
    (α : Tensor0SField (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      (n := n) s)
    (u : Set M) (x₀ : M) (slots : Fin s → E) :
    (tensor0SModelAt (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        s x₀ x₀
        (mcovariantDerivTensor0SWithin (𝕜 := 𝕜) (E := E) (H := H)
          (I := I) (M := M) (n := n) s X ΓX α u x₀))
        slots =
      fderivWithin 𝕜
          (fun y =>
            tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H)
              (I := I) (M := M) s x₀ (fun x => α x) y)
          (((extChartAt I x₀).symm ⁻¹' u) ∩ range I)
          (extChartAt I x₀ x₀)
          (tangentSpaceModelContinuousLinearEquiv (extChartAt I x₀ x₀)
            (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm
              X (range I) (extChartAt I x₀ x₀)))
          slots -
        ∑ a : Fin s,
          (tensor0SModelAt (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
            s x₀ x₀ (α x₀))
            (Function.update slots a (ΓX (extChartAt I x₀ x₀) (slots a))) := by
  unfold mcovariantDerivTensor0SWithin
  rw [tensor0SModelAt_trivializationAt_symm]
  rw [covariantDeriv_tensor0SModelWithin_apply_slots]
  simp only [tensor0SModelInChart]
  rw [extChartAt_to_inv]
  rfl

section ExtractedConnection

variable [IsManifold I 2 M]

end ExtractedConnection

end SmoothVectorFieldRSNabla

end

end TensorLieDeriv
end DifferentialGeometry
end
-- ====== end DifferentialGeometry/Geometry/Connection/TensorNabla/RawDefs/MCovariant.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/TensorNabla/RawDefs/Bundled.lean ======
section


namespace DifferentialGeometry
namespace Tensor0SBundle

noncomputable section


open Bundle Set IsManifold ContinuousLinearMap VectorField Filter Function
    DifferentialGeometry.TensorLieDeriv
open scoped Manifold Topology Bundle ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [CompleteSpace 𝕜]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [IsManifold I (∞ : WithTop ℕ∞) M]

omit [IsManifold I ∞ M] in
theorem nabla0SFun_apply_selfChart_slots (s : ℕ)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (α : Tensor0SField (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (x : M) (slots : Fin s → E) :
    (nabla0SFun (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        s cov X α x)
      (fun a : Fin s =>
        tangentConstInChart (𝕜 := 𝕜) (I := I) x (slots a) x) =
      fixedChartNabla0SModel (𝕜 := 𝕜) (E := E) (H := H)
        (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s cov X α x
        (extChartAt I x x) slots := by
  unfold tangentConstInChart
  rw [← tensor0SModelAt_apply (𝕜 := 𝕜) (E := E) (H := H)
    (I := I) (M := M) s x x
    (nabla0SFun (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      s cov X α x) slots]
  unfold nabla0SFun TensorLieDeriv.mcovariantDerivTensor0SFromConnection
    TensorLieDeriv.mcovariantDerivTensor0SWithinFromConnection
  rw [TensorLieDeriv.mcovariantDeriv_tensor0SWithin_apply_slots
    (n := (∞ : WithTop ℕ∞))]
  rw [fixedChartNabla0SModel_apply_slots
    (n := (∞ : WithTop ℕ∞))]
  simp only [Set.preimage_univ, Set.univ_inter, tensor0SModelInChart]
  rw [extChartAt_to_inv]
  rfl

end

noncomputable section RealDerivationSmoothness

open Bundle
open scoped Manifold Topology Bundle ContDiff BigOperators

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace Real E₀]
variable [FiniteDimensional Real E₀]
variable {H₀ : Type*} [TopologicalSpace H₀]
variable {I₀ : ModelWithCorners Real E₀ H₀}
variable {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
variable [IsManifold I₀ ∞ M₀]

theorem tensor0S_eval_covariantDerivative_slot_contMDiff {s : ℕ}
    (cov : CovariantDerivative I₀ E₀ (TangentSpace I₀ : M₀ → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (X : ContMDiffSection I₀ E₀ ∞ (TangentSpace I₀ : M₀ → Type _))
    (α : Tensor0SField (𝕜 := Real) (E := E₀) (H := H₀) (I := I₀) (M := M₀)
      (n := ∞) s)
    (Y : Fin s → ContMDiffSection I₀ E₀ ∞ (TangentSpace I₀ : M₀ → Type _))
    (a : Fin s) :
    ContMDiff I₀ 𝓘(Real, Real) ∞
      (fun p : M₀ =>
        α p
          (Function.update (fun b : Fin s => Y b p) a
            ((cov (fun q : M₀ => Y a q) p) (X p)))) := by
  let W : (p : M₀) → TangentSpace I₀ p :=
    fun p => (cov (fun q : M₀ => Y a q) p) (X p)
  have hW :
      ContMDiff I₀ (I₀.prod 𝓘(Real, E₀)) ∞
        (fun p : M₀ => (⟨p, W p⟩ : TotalSpace E₀ (TangentSpace I₀ : M₀ → Type _))) := by
    refine
      (CovariantDerivative.ContMDiffCovariantDerivative.contMDiff_apply
        (𝕜 := Real) (I := I₀) (M := M₀) cov hcov X (Y a)).congr ?_
    intro p
    rfl
  let V : Fin s → (p : M₀) → TangentSpace I₀ p :=
    Function.update (fun b : Fin s => fun p : M₀ => Y b p) a W
  have hV : ∀ i : Fin s,
      ContMDiff I₀ (I₀.prod 𝓘(Real, E₀)) ∞
        (fun p : M₀ => (⟨p, V i p⟩ : TotalSpace E₀ (TangentSpace I₀ : M₀ → Type _))) := by
    intro i
    by_cases hi : i = a
    · subst hi
      simpa [V] using hW
    · simpa [V, Function.update, hi] using (Y i).contMDiff
  let Vsec : Fin s → ContMDiffSection I₀ E₀ ∞ (TangentSpace I₀ : M₀ → Type _) :=
    fun i => ⟨V i, hV i⟩
  have hev' := TensorMultilinear.contMDiff_tensor0SField_apply
    (E := E₀) (H := H₀) (I := I₀) (M := M₀) (n := s) α Vsec
  refine hev'.congr ?_
  intro p
  congr 1
  funext i
  by_cases hi : i = a
  · subst hi
    simp [Vsec, V, W]
  · simp [Vsec, V, Function.update, hi]

end RealDerivationSmoothness

end Tensor0SBundle
end DifferentialGeometry
end
-- ====== end DifferentialGeometry/Geometry/Connection/TensorNabla/RawDefs/Bundled.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/TensorNabla/Regularity/Derivation.lean ======
section


namespace DifferentialGeometry
namespace Tensor0SBundle

open Bundle Set DifferentialGeometry.TensorLieDeriv
open scoped BigOperators Manifold ContDiff Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners 𝕜 E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

private noncomputable def vectorFieldModelPullbackWithin (x₀ : M)
    (X : (x : M) → TangentSpace I x) (z : E) : E :=
  tangentSpaceModelContinuousLinearEquiv (I := 𝓘(𝕜, E)) z
    (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm
      X (Set.range I) z)

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] [IsManifold I ∞ M] in
theorem vector_field_model_pullback_within_eq_mpullback_within (x₀ : M)
    (X : (x : M) → TangentSpace I x) (z : E) :
    vectorFieldModelPullbackWithin (I := I) x₀ X z =
      VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm
        X (Set.range I) z := by
  unfold vectorFieldModelPullbackWithin
  rw [tangentSpaceModelContinuousLinearEquiv_apply]

private theorem fderivWithin_eq_sum_basis_coord
    {F : E -> E} {u : Set E} {y Xy : E}
    (hF : DifferentiableWithinAt 𝕜 F u y)
    (hu : UniqueDiffWithinAt 𝕜 u y) :
    fderivWithin 𝕜 F u y Xy =
      ∑ i : Fin (Module.finrank 𝕜 E),
        fderivWithin 𝕜
          (fun z : E => (Module.finBasis 𝕜 E).coord i (F z)) u y Xy •
          (Module.finBasis 𝕜 E) i := by
  classical
  let b : Module.Basis (Fin (Module.finrank 𝕜 E)) 𝕜 E := Module.finBasis 𝕜 E
  apply b.ext_elem
  intro i
  let L : E →L[𝕜] 𝕜 := LinearMap.toContinuousLinearMap (b.coord i)
  have hcomp :
      fderivWithin 𝕜 (fun z : E => L (F z)) u y =
        L.comp (fderivWithin 𝕜 F u y) := by
    have hlin :
        DifferentiableAt 𝕜 (fun w : E => L w) (F y) :=
      L.differentiableAt
    have hcomp0 :=
      (fderivWithin_comp (x := y) (f := F)
        (g := fun w : E => L w) (s := u) (t := Set.univ)
        (by simpa using hlin.differentiableWithinAt)
        hF (by intro z hz; simp) hu)
    rw [L.fderivWithin (s := Set.univ) (x := F y) uniqueDiffWithinAt_univ] at hcomp0
    simpa [L, b, Function.comp_def] using hcomp0
  have hcoord' :
      b.coord i ((fderivWithin 𝕜 F u y) Xy) =
        fderivWithin 𝕜 (fun z : E => b.coord i (F z)) u y Xy := by
    change L ((fderivWithin 𝕜 F u y) Xy) =
      fderivWithin 𝕜 (fun z : E => L (F z)) u y Xy
    rw [hcomp]
    simp [L, LinearMap.coe_toContinuousLinearMap']
  have hcoord :
      b.repr ((fderivWithin 𝕜 F u y) Xy) i =
        fderivWithin 𝕜 (fun z : E => b.coord i (F z)) u y Xy := by
    simpa [Module.Basis.coord_apply] using hcoord'
  rw [hcoord]
  change (fderivWithin 𝕜 (fun z : E => b.coord i (F z)) u y) Xy =
    b.coord i
      (∑ j : Fin (Module.finrank 𝕜 E),
        (fderivWithin 𝕜
          (fun z : E => (Module.finBasis 𝕜 E).coord j (F z)) u y) Xy •
          (Module.finBasis 𝕜 E) j)
  rw [map_sum]
  simp only [b, Module.Basis.coord_apply, map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have hrepr :
        ((Module.finBasis 𝕜 E).repr ((Module.finBasis 𝕜 E) j)) i = 0 := by
      have hji : i ≠ j := fun h => hj h.symm
      rw [(Module.finBasis 𝕜 E).repr_self j]
      exact Finsupp.single_eq_of_ne hji
    rw [hrepr]
    simp
  · intro hi
    simp at hi

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] in
private theorem fderivWithin_chart_scalar_eq_mvfderiv
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (x₀ : M) (φ : E -> 𝕜) (f : M -> 𝕜)
    (hf : MDifferentiableAt I 𝓘(𝕜, 𝕜) f x₀)
    (heq :
      φ =ᶠ[𝓝[Set.range I] (extChartAt I x₀ x₀)]
        writtenInExtChartAt I 𝓘(𝕜, 𝕜) x₀ f) :
    fderivWithin 𝕜 φ (Set.range I) (extChartAt I x₀ x₀)
        (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x)
          (extChartAt I x₀ x₀)) =
      mvfderiv (I := I) f x₀ (X x₀) := by
  let z₀ : E := extChartAt I x₀ x₀
  have hzRange : z₀ ∈ Set.range I :=
    extChartAt_target_subset_range x₀ (mem_extChartAt_target (I := I) x₀)
  have hX :
      VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm
          (fun x => X x) (Set.range I) z₀ =
        X x₀ := by
    simp only [z₀, VectorField.mpullbackWithin_apply]
    rw [extChartAt_to_inv]
    exact mfderivWithin_extChartAt_symm_inverse_apply (I := I) (x := x₀) (X x₀)
  have hfd :
      fderivWithin 𝕜 φ (Set.range I) z₀ =
        fderivWithin 𝕜 (writtenInExtChartAt I 𝓘(𝕜, 𝕜) x₀ f)
          (Set.range I) z₀ :=
    heq.fderivWithin_eq_of_mem hzRange
  change
    fderivWithin 𝕜 φ (Set.range I) z₀
        (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x) z₀) =
      mvfderiv (I := I) f x₀ (X x₀)
  unfold vectorFieldModelPullbackWithin mvfderiv
  rw [hX, hf.mfderiv, hfd]
  rfl

private theorem tangentFieldModelInChart_fderivWithin_eq_sum_mvfderiv_coord
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (V : (x : M) -> TangentSpace I x) (x₀ : M)
    (hVmodel :
      DifferentiableWithinAt 𝕜
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V)
        (Set.range I) (extChartAt I x₀ x₀))
    (hcoord : ∀ i : Fin (Module.finrank 𝕜 E),
      MDifferentiableAt I 𝓘(𝕜, 𝕜)
        (fun p : M =>
          (Module.finBasis 𝕜 E).coord i
            (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
              (extChartAt I x₀ p))) x₀) :
    fderivWithin 𝕜
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V)
        (Set.range I) (extChartAt I x₀ x₀)
        (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x)
          (extChartAt I x₀ x₀)) =
      ∑ i : Fin (Module.finrank 𝕜 E),
        mvfderiv (I := I)
          (fun p : M =>
            (Module.finBasis 𝕜 E).coord i
              (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
                (extChartAt I x₀ p))) x₀ (X x₀) •
          (Module.finBasis 𝕜 E) i := by
  classical
  let F : E -> E := tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
  let b : Module.Basis (Fin (Module.finrank 𝕜 E)) 𝕜 E := Module.finBasis 𝕜 E
  have hbasis := fderivWithin_eq_sum_basis_coord
    (F := F) (u := Set.range I) (y := extChartAt I x₀ x₀)
    (Xy := vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x)
      (extChartAt I x₀ x₀))
    hVmodel (I.uniqueDiffOn (extChartAt I x₀ x₀)
      (extChartAt_target_subset_range x₀ (mem_extChartAt_target (I := I) x₀)))
  rw [hbasis]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  let f : M -> 𝕜 := fun p : M => b.coord i (F (extChartAt I x₀ p))
  let φ : E -> 𝕜 := fun y : E => b.coord i (F y)
  have hφ : DifferentiableWithinAt 𝕜 φ (Set.range I) (extChartAt I x₀ x₀) := by
    exact (LinearMap.toContinuousLinearMap (b.coord i)).differentiableAt.comp_differentiableWithinAt
      (x := extChartAt I x₀ x₀) hVmodel
  have heq :
      φ =ᶠ[𝓝[Set.range I] (extChartAt I x₀ x₀)]
        writtenInExtChartAt I 𝓘(𝕜, 𝕜) x₀ f := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x₀] with y hy
    have hright : extChartAt I x₀ ((extChartAt I x₀).symm y) = y :=
      (extChartAt I x₀).right_inv hy
    simp only [φ, f, writtenInExtChartAt, Function.comp_apply, ext_chart_model_space_apply]
    change b.coord i (F y) =
      b.coord i (F (extChartAt I x₀ ((extChartAt I x₀).symm y)))
    rw [hright]
  exact fderivWithin_chart_scalar_eq_mvfderiv
    (I := I) X x₀ φ f (hcoord i) heq

theorem covariantDerivative_modelInChart_center_eq_fderiv_plus_connection
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (V : (x : M) -> TangentSpace I x) (x₀ : M)
    (hV : MDiffAt (T% V) x₀)
    (hVmodel :
      DifferentiableWithinAt 𝕜
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V)
        (Set.range I) (extChartAt I x₀ x₀))
    (hcoord : ∀ i : Fin (Module.finrank 𝕜 E),
      MDifferentiableAt I 𝓘(𝕜, 𝕜)
        (fun p : M =>
          (Module.finBasis 𝕜 E).coord i
            (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
              (extChartAt I x₀ p))) x₀) :
    tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀
        (fun p : M => (cov V p) (X p)) (extChartAt I x₀ x₀) =
      fderivWithin 𝕜
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V)
        (Set.range I) (extChartAt I x₀ x₀)
        (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x)
          (extChartAt I x₀ x₀)) +
      connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀
        (extChartAt I x₀ x₀)
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
          (extChartAt I x₀ x₀)) := by
  classical
  let b := Module.finBasis 𝕜 E
  let zfun : Fin (Module.finrank 𝕜 E) -> M -> 𝕜 :=
    fun i p =>
      b.coord i
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
          (extChartAt I x₀ p))
  have hsum := covariantDerivative_modelInChart_center_eq_sum
    (𝕜 := 𝕜) (I := I) cov (fun x => X x) V x₀ hV hcoord
  have hderiv :=
    tangentFieldModelInChart_fderivWithin_eq_sum_mvfderiv_coord
      (I := I) X V x₀ hVmodel hcoord
  calc
    tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀
        (fun p : M => (cov V p) (X p)) (extChartAt I x₀ x₀)
        =
      (∑ i : Fin (Module.finrank 𝕜 E),
        mvfderiv (I := I) (zfun i) x₀ (X x₀) • b i) +
      connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀
        (extChartAt I x₀ x₀)
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
          (extChartAt I x₀ x₀)) := by
          simpa [b, zfun] using hsum
    _ =
      fderivWithin 𝕜
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V)
        (Set.range I) (extChartAt I x₀ x₀)
        (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x)
          (extChartAt I x₀ x₀)) +
      connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀
        (extChartAt I x₀ x₀)
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
          (extChartAt I x₀ x₀)) := by
          rw [hderiv]

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] in
private theorem tangentFieldModelInChart_center_symmL
    (V : (x : M) -> TangentSpace I x) (x₀ : M) :
    (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL 𝕜 x₀
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
          (extChartAt I x₀ x₀)) =
      V x₀ := by
  let e := trivializationAt E (TangentSpace I : M -> Type _) x₀
  unfold tangentFieldModelInChart
  change e.symmL 𝕜 x₀
      (e.continuousLinearMapAt 𝕜 ((extChartAt I x₀).symm (extChartAt I x₀ x₀))
        (V ((extChartAt I x₀).symm (extChartAt I x₀ x₀)))) =
    V x₀
  rw [extChartAt_to_inv]
  exact e.symmL_continuousLinearMapAt
    (R := 𝕜) (FiberBundle.mem_baseSet_trivializationAt' x₀) (V x₀)

omit [CompleteSpace 𝕜] in
private theorem tensor0SModelInChart_apply_modelSlots_center {s : ℕ}
    (A : (x : M) -> Tensor0SSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I)
      (M := M) s x)
    (V : Fin s -> (x : M) -> TangentSpace I x) (x₀ : M) :
    tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        s x₀ A (extChartAt I x₀ x₀)
        (fun a : Fin s =>
          tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a)
            (extChartAt I x₀ x₀)) =
      A x₀ (fun a : Fin s => V a x₀) := by
  rw [tensor0SModelInChart_apply]
  rw [extChartAt_to_inv]
  congr
  funext a
  exact tangentFieldModelInChart_center_symmL (I := I) (V a) x₀

omit [CompleteSpace 𝕜] in
private theorem tensor0SModelInChart_apply_update_modelSlot_center {s : ℕ}
    (A : (x : M) -> Tensor0SSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I)
      (M := M) s x)
    (V : Fin s -> (x : M) -> TangentSpace I x)
    (W : (x : M) -> TangentSpace I x) (x₀ : M) (a : Fin s) :
    tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        s x₀ A (extChartAt I x₀ x₀)
        (Function.update
          (fun b : Fin s =>
            tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V b)
              (extChartAt I x₀ x₀))
          a
          (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ W
            (extChartAt I x₀ x₀))) =
      A x₀ (Function.update (fun b : Fin s => V b x₀) a (W x₀)) := by
  rw [tensor0SModelInChart_apply]
  rw [extChartAt_to_inv]
  congr
  funext b
  by_cases hb : b = a
  · subst hb
    simp only [extChartAt, OpenPartialHomeomorph.extend, PartialEquiv.coe_trans,
      ModelWithCorners.toPartialEquiv_coe, OpenPartialHomeomorph.toFun_eq_coe,
      Function.comp_apply, Function.update_self]
    exact tangentFieldModelInChart_center_symmL (I := I) W x₀
  · simp only [extChartAt, OpenPartialHomeomorph.extend, PartialEquiv.coe_trans,
      ModelWithCorners.toPartialEquiv_coe, OpenPartialHomeomorph.toFun_eq_coe,
      Function.comp_apply, Function.update_of_ne hb]
    exact tangentFieldModelInChart_center_symmL (I := I) (V b) x₀

omit [CompleteSpace 𝕜] in
private theorem fderivWithin_tensor0S_eval_modelSlots_center_eq_mvfderiv {s : ℕ}
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (α : Tensor0SField (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (V : Fin s -> (x : M) -> TangentSpace I x) (x₀ : M)
    (hpair : MDifferentiableAt I 𝓘(𝕜, 𝕜)
      (fun p : M => α p (fun a : Fin s => V a p)) x₀) :
    fderivWithin 𝕜
        (fun y : E =>
          tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
            (M := M) s x₀ (fun x => α x) y
            (fun a : Fin s =>
              tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a) y))
        (Set.range I) (extChartAt I x₀ x₀)
        (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x)
          (extChartAt I x₀ x₀)) =
      mvfderiv (I := I) (fun p : M => α p (fun a : Fin s => V a p))
        x₀ (X x₀) := by
  let φ : E -> 𝕜 :=
    fun y : E =>
      tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
        (M := M) s x₀ (fun x => α x) y
        (fun a : Fin s =>
          tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a) y)
  let f : M -> 𝕜 := fun p : M => α p (fun a : Fin s => V a p)
  have heq :
      φ =ᶠ[𝓝[Set.range I] (extChartAt I x₀ x₀)]
        writtenInExtChartAt I 𝓘(𝕜, 𝕜) x₀ f := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x₀] with y hy
    have hleft : (extChartAt I x₀).symm y ∈ (extChartAt I x₀).source :=
      (extChartAt I x₀).map_target hy
    have hbase :
        (extChartAt I x₀).symm y ∈
          (trivializationAt E (TangentSpace I : M -> Type _) x₀).baseSet := by
      simpa [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hleft
    simp only [φ, f, writtenInExtChartAt, Function.comp_apply, ext_chart_model_space_apply]
    rw [tensor0SModelInChart_apply]
    congr
    funext a
    unfold tangentFieldModelInChart
    exact (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL_continuousLinearMapAt
      (R := 𝕜) hbase (V a ((extChartAt I x₀).symm y))
  exact fderivWithin_chart_scalar_eq_mvfderiv
    (I := I) X x₀ φ f hpair heq

omit [CompleteSpace 𝕜] in
private theorem fderivWithin_localTensor0S_eval_modelSlots_center_eq_mvfderiv {s : ℕ}
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (β : (x : M) -> Tensor0SSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I)
      (M := M) s x)
    (V : Fin s -> (x : M) -> TangentSpace I x) (x₀ : M)
    (hpair : MDifferentiableAt I 𝓘(𝕜, 𝕜)
      (fun p : M => β p (fun a : Fin s => V a p)) x₀) :
    fderivWithin 𝕜
        (fun y : E =>
          tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
            (M := M) s x₀ β y
            (fun a : Fin s =>
              tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a) y))
        (Set.range I) (extChartAt I x₀ x₀)
        (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x)
          (extChartAt I x₀ x₀)) =
      mvfderiv (I := I) (fun p : M => β p (fun a : Fin s => V a p))
        x₀ (X x₀) := by
  let φ : E -> 𝕜 :=
    fun y : E =>
      tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
        (M := M) s x₀ β y
        (fun a : Fin s =>
          tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a) y)
  let f : M -> 𝕜 := fun p : M => β p (fun a : Fin s => V a p)
  have heq :
      φ =ᶠ[𝓝[Set.range I] (extChartAt I x₀ x₀)]
        writtenInExtChartAt I 𝓘(𝕜, 𝕜) x₀ f := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x₀] with y hy
    have hleft : (extChartAt I x₀).symm y ∈ (extChartAt I x₀).source :=
      (extChartAt I x₀).map_target hy
    have hbase :
        (extChartAt I x₀).symm y ∈
          (trivializationAt E (TangentSpace I : M -> Type _) x₀).baseSet := by
      simpa [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hleft
    simp only [φ, f, writtenInExtChartAt, Function.comp_apply, ext_chart_model_space_apply]
    rw [tensor0SModelInChart_apply]
    congr
    funext a
    unfold tangentFieldModelInChart
    exact (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL_continuousLinearMapAt
      (R := 𝕜) hbase (V a ((extChartAt I x₀).symm y))
  exact fderivWithin_chart_scalar_eq_mvfderiv
    (I := I) X x₀ φ f hpair heq

omit [CompleteSpace 𝕜] in
private theorem fderivWithin_tensorRS_eval_modelSlots_center_eq_mvfderiv {r s : ℕ}
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (T : TensorRSField (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) r s)
    (β : (x : M) -> Tensor0SSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I)
      (M := M) r x)
    (V : Fin s -> (x : M) -> TangentSpace I x) (x₀ : M)
    (hpair : MDifferentiableAt I 𝓘(𝕜, 𝕜)
      (fun p : M => (T p (β p)) (fun a : Fin s => V a p)) x₀) :
    fderivWithin 𝕜
        (fun y : E =>
          (tensorRSModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
              (M := M) r s x₀ (fun x => T x) y
            (tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
              (M := M) r x₀ β y))
            (fun a : Fin s =>
              tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a) y))
        (Set.range I) (extChartAt I x₀ x₀)
        (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x)
          (extChartAt I x₀ x₀)) =
      mvfderiv (I := I) (fun p : M => (T p (β p)) (fun a : Fin s => V a p))
        x₀ (X x₀) := by
  let := tensor0SBundleTopology (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r
  let : NormedSpace 𝕜 (Tensor0SModel r 𝕜 E) := inferInstance
  let φ : E -> 𝕜 :=
    fun y : E =>
      (tensorRSModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
          (M := M) r s x₀ (fun x => T x) y
        (tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
          (M := M) r x₀ β y))
        (fun a : Fin s =>
          tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a) y)
  let f : M -> 𝕜 := fun p : M => (T p (β p)) (fun a : Fin s => V a p)
  have heq :
      φ =ᶠ[𝓝[Set.range I] (extChartAt I x₀ x₀)]
        writtenInExtChartAt I 𝓘(𝕜, 𝕜) x₀ f := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x₀] with y hy
    have hleft : (extChartAt I x₀).symm y ∈ (extChartAt I x₀).source :=
      (extChartAt I x₀).map_target hy
    have hbase :
        (extChartAt I x₀).symm y ∈
          (trivializationAt E (TangentSpace I : M -> Type _) x₀).baseSet := by
      simpa [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hleft
    simp only [φ, f, writtenInExtChartAt, Function.comp_apply, ext_chart_model_space_apply]
    unfold tensorRSModelInChart tensorRSModelAt
    rw [TensorRSSpace.trivializationAt_apply]
    · congr 2
      · unfold tensor0SModelInChart tensor0SModelAt
        let eβ := trivializationAt (Tensor0SModel r 𝕜 E)
          (fun x => Tensor0SSpace r I x) x₀
        let p := (extChartAt I x₀).symm y
        have hbaseβ : p ∈ eβ.baseSet := hbase
        change eβ.symmL 𝕜 p ((eβ ⟨p, β p⟩).2) = β p
        have hcoord : (eβ ⟨p, β p⟩).2 = eβ.continuousLinearMapAt 𝕜 p (β p) := by
          rw [Bundle.Trivialization.continuousLinearMapAt_apply]
          rw [eβ.coe_linearMapAt_of_mem (R := 𝕜) hbaseβ]
        rw [hcoord]
        exact eβ.symmL_continuousLinearMapAt (R := 𝕜) hbaseβ (β p)
      · funext a
        unfold tangentFieldModelInChart
        exact (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL_continuousLinearMapAt
          (R := 𝕜) hbase (V a ((extChartAt I x₀).symm y))
    · exact hbase
  exact fderivWithin_chart_scalar_eq_mvfderiv
    (I := I) X x₀ φ f hpair heq

noncomputable def localCovariantDerivTensor0SAt (r : ℕ)
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (β : (x : M) -> Tensor0SSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I)
      (M := M) r x)
    (x₀ : M) : Tensor0SSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r x₀ := by
  letI := tensor0SBundleTopology (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r
  exact (trivializationAt (Tensor0SModel r 𝕜 E)
      (fun x => Tensor0SSpace r I x) x₀).symm x₀
    (covariantDerivTensor0SModelWithin (𝕜 := 𝕜) (E := E) r
      (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x))
      (connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀)
      (tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
        (M := M) r x₀ β)
      (Set.range I) (extChartAt I x₀ x₀))

theorem localCovariantDerivTensor0SAt_eval_moving {r : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (β : (x : M) -> Tensor0SSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I)
      (M := M) r x)
    (V : Fin r -> (x : M) -> TangentSpace I x) (x₀ : M)
    (hpair : MDifferentiableAt I 𝓘(𝕜, 𝕜)
      (fun p : M => β p (fun a : Fin r => V a p)) x₀)
    (hβmodel : DifferentiableWithinAt 𝕜
      (tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
        (M := M) r x₀ β)
      (Set.range I) (extChartAt I x₀ x₀))
    (hV : ∀ a : Fin r, MDiffAt (T% (V a)) x₀)
    (hVmodel : ∀ a : Fin r,
      DifferentiableWithinAt 𝕜
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a))
        (Set.range I) (extChartAt I x₀ x₀))
    (hcoord : ∀ a : Fin r, ∀ i : Fin (Module.finrank 𝕜 E),
      MDifferentiableAt I 𝓘(𝕜, 𝕜)
        (fun p : M =>
          (Module.finBasis 𝕜 E).coord i
            (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a)
              (extChartAt I x₀ p))) x₀) :
    (localCovariantDerivTensor0SAt
      (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov X β x₀)
      (fun a : Fin r => V a x₀) =
      mvfderiv (I := I) (fun p : M => β p (fun a : Fin r => V a p))
        x₀ (X x₀) -
        ∑ a : Fin r,
          β x₀
            (Function.update (fun b : Fin r => V b x₀) a
              ((cov (V a) x₀) (X x₀))) := by
  let := tensor0SBundleTopology (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r
  classical
  let y₀ : E := extChartAt I x₀ x₀
  let Xmodel : E :=
    vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x) y₀
  let βm : E -> Tensor0SModel (𝕜 := 𝕜) (E := E) r :=
    tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
      (M := M) r x₀ β
  let Vm : Fin r -> E -> E :=
    fun a => tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a)
  let Γ : E →L[𝕜] E :=
    connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀ y₀
  let slots : Fin r -> E := fun a => Vm a y₀
  have hprod :=
    fderivWithin_tensor0SModel_eval_slots
      (𝕜 := 𝕜) (E := E) (s := r) βm Vm (Set.range I) y₀ Xmodel
      hβmodel hVmodel
      (I.uniqueDiffOn y₀
        (extChartAt_target_subset_range x₀ (mem_extChartAt_target (I := I) x₀)))
  have hpair_deriv :
      fderivWithin 𝕜 (fun y : E => βm y (fun a : Fin r => Vm a y))
          (Set.range I) y₀ Xmodel =
        mvfderiv (I := I) (fun p : M => β p (fun a : Fin r => V a p))
          x₀ (X x₀) := by
    simpa [βm, Vm, Xmodel, y₀] using
      fderivWithin_localTensor0S_eval_modelSlots_center_eq_mvfderiv
        (I := I) X β V x₀ hpair
  have hcov_model : ∀ a : Fin r,
      tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀
          (fun p : M => (cov (V a) p) (X p)) y₀ =
        fderivWithin 𝕜 (Vm a) (Set.range I) y₀ Xmodel + Γ (slots a) := by
    intro a
    simpa [Vm, Xmodel, Γ, slots, y₀] using
      covariantDerivative_modelInChart_center_eq_fderiv_plus_connection
        (I := I) cov X (V a) x₀ (hV a) (hVmodel a) (hcoord a)
  have hslots_center :
      (fun a : Fin r =>
        (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL 𝕜 x₀
          (slots a)) =
        fun a : Fin r => V a x₀ := by
    funext a
    simpa [slots, Vm, y₀] using
      tangentFieldModelInChart_center_symmL (I := I) (V a) x₀
  have hleft_model :
      (localCovariantDerivTensor0SAt
        (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov X β x₀)
        (fun a : Fin r => V a x₀) =
      (covariantDerivTensor0SModelWithin (𝕜 := 𝕜) (E := E) r
        (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x))
        (connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀)
        βm (Set.range I) y₀) slots := by
    let eβ := trivializationAt (Tensor0SModel r 𝕜 E)
      (fun x => Tensor0SSpace r I x) x₀
    let Mβ : Tensor0SModel r 𝕜 E :=
      covariantDerivTensor0SModelWithin (𝕜 := 𝕜) (E := E) r
        (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x))
        (connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀)
        βm (Set.range I) y₀
    have hcoordEval :
        ((eβ ⟨x₀, localCovariantDerivTensor0SAt
          (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov X β x₀⟩).2)
            slots =
          (localCovariantDerivTensor0SAt
            (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov X β x₀)
            (fun a : Fin r => V a x₀) := by
      have h := Tensor0SSpace.trivializationAt_apply
        (𝕜 := 𝕜) (I := I) (x₀ := x₀) (x := x₀) r
        (localCovariantDerivTensor0SAt
          (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov X β x₀)
        slots
      rw [hslots_center] at h
      exact h
    have hmodel :
        (eβ ⟨x₀, localCovariantDerivTensor0SAt
          (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov X β x₀⟩).2 =
          Mβ := by
      unfold localCovariantDerivTensor0SAt
      change (eβ ⟨x₀, eβ.symm x₀ Mβ⟩).2 = Mβ
      rw [eβ.apply_mk_symm
        (mem_baseSet_trivializationAt (Tensor0SModel r 𝕜 E)
          (fun x => Tensor0SSpace r I x) x₀)]
    calc
      (localCovariantDerivTensor0SAt
        (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov X β x₀)
        (fun a : Fin r => V a x₀)
          = ((eβ ⟨x₀, localCovariantDerivTensor0SAt
              (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov X β x₀⟩).2)
              slots := hcoordEval.symm
      _ = Mβ slots := by rw [hmodel]
  have hcorr_sum :
      ∑ a : Fin r,
        βm y₀
          (Function.update slots a
            (fderivWithin 𝕜 (Vm a) (Set.range I) y₀ Xmodel + Γ (slots a))) =
      ∑ a : Fin r,
        β x₀
          (Function.update (fun b : Fin r => V b x₀) a
            ((cov (V a) x₀) (X x₀))) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hcov_model a]
    exact tensor0SModelInChart_apply_update_modelSlot_center
      (I := I) β V (fun p : M => (cov (V a) p) (X p)) x₀ a
  calc
    (localCovariantDerivTensor0SAt
      (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov X β x₀)
      (fun a : Fin r => V a x₀)
        =
      (covariantDerivTensor0SModelWithin (𝕜 := 𝕜) (E := E) r
        (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x))
        (connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀)
        βm (Set.range I) y₀) slots := hleft_model
    _ =
      fderivWithin 𝕜 βm (Set.range I) y₀ Xmodel slots -
        ∑ a : Fin r, βm y₀ (Function.update slots a (Γ (slots a))) := by
          simp [covariantDeriv_tensor0SModelWithin_apply_slots, βm, Xmodel, Γ, slots, y₀]
    _ =
      mvfderiv (I := I) (fun p : M => β p (fun a : Fin r => V a p))
          x₀ (X x₀) -
        ∑ a : Fin r,
          βm y₀
            (Function.update slots a
              (fderivWithin 𝕜 (Vm a) (Set.range I) y₀ Xmodel + Γ (slots a))) := by
          rw [← hpair_deriv]
          rw [hprod]
          simp_rw [(βm y₀).map_update_add]
          rw [Finset.sum_add_distrib]
          abel
    _ =
      mvfderiv (I := I) (fun p : M => β p (fun a : Fin r => V a p))
          x₀ (X x₀) -
        ∑ a : Fin r,
          β x₀
            (Function.update (fun b : Fin r => V b x₀) a
              ((cov (V a) x₀) (X x₀))) := by
          rw [hcorr_sum]

omit [CompleteSpace 𝕜] in
private theorem tensorRSModelInChart_apply_modelSlots_center {r s : ℕ}
    (A : (x : M) -> TensorRSSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I)
      (M := M) r s x)
    (βm : Tensor0SModel r 𝕜 E) (slots : Fin s -> E) (x₀ : M) :
    letI := tensor0SBundleTopology (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r
    (tensorRSModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        r s x₀ A (extChartAt I x₀ x₀) βm) slots =
      (A x₀
        ((trivializationAt (Tensor0SModel r 𝕜 E)
          (fun x => Tensor0SSpace r I x) x₀).symmL 𝕜 x₀ βm))
        (fun a : Fin s =>
          (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL 𝕜 x₀
            (slots a)) := by
  let := tensor0SBundleTopology (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r
  rw [tensorRSModelInChart, extChartAt_to_inv]
  exact TensorRSSpace.trivializationAt_apply
    (𝕜 := 𝕜) (I := I) (x₀ := x₀) (x := x₀) r s
    (FiberBundle.mem_baseSet_trivializationAt' x₀) (A x₀) βm slots

omit [CompleteSpace 𝕜] in
private theorem tensorRSModelInChart_apply_update_modelOutputSlot_center {r s : ℕ}
    (A : (x : M) -> TensorRSSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I)
      (M := M) r s x)
    (β : (x : M) -> Tensor0SSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I)
      (M := M) r x)
    (V : Fin s -> (x : M) -> TangentSpace I x)
    (W : (x : M) -> TangentSpace I x) (x₀ : M) (a : Fin s) :
    (tensorRSModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        r s x₀ A (extChartAt I x₀ x₀)
        (tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
          (M := M) r x₀ β (extChartAt I x₀ x₀)))
        (Function.update
          (fun b : Fin s =>
            tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V b)
              (extChartAt I x₀ x₀))
          a
          (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ W
            (extChartAt I x₀ x₀))) =
      (A x₀ (β x₀)) (Function.update (fun b : Fin s => V b x₀) a (W x₀)) := by
  let := tensor0SBundleTopology (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r
  rw [tensorRSModelInChart_apply_modelSlots_center]
  have hβ :
      (trivializationAt (Tensor0SModel r 𝕜 E)
        (fun x => Tensor0SSpace r I x) x₀).symmL 𝕜 x₀
          (tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
            (M := M) r x₀ β (extChartAt I x₀ x₀)) =
        β x₀ := by
    unfold tensor0SModelInChart tensor0SModelAt
    rw [extChartAt_to_inv]
    let eβ := trivializationAt (Tensor0SModel r 𝕜 E)
      (fun x => Tensor0SSpace r I x) x₀
    change eβ.symmL 𝕜 x₀ ((eβ ⟨x₀, β x₀⟩).2) = β x₀
    have hcoord : (eβ ⟨x₀, β x₀⟩).2 = eβ.continuousLinearMapAt 𝕜 x₀ (β x₀) := by
      rw [Bundle.Trivialization.continuousLinearMapAt_apply]
      rw [eβ.coe_linearMapAt_of_mem (R := 𝕜)
        (FiberBundle.mem_baseSet_trivializationAt' x₀)]
    rw [hcoord]
    exact eβ.symmL_continuousLinearMapAt (R := 𝕜)
      (FiberBundle.mem_baseSet_trivializationAt' x₀) (β x₀)
  have hslots :
      (fun b : Fin s =>
        (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL 𝕜 x₀
          ((Function.update
            (fun b : Fin s =>
              tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V b)
                (extChartAt I x₀ x₀))
            a
            (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ W
              (extChartAt I x₀ x₀))) b)) =
        Function.update (fun b : Fin s => V b x₀) a (W x₀) := by
    funext b
    by_cases hb : b = a
    · subst hb
      simp only [Function.update_self]
      exact tangentFieldModelInChart_center_symmL (I := I) W x₀
    · simp only [Function.update_of_ne hb]
      exact tangentFieldModelInChart_center_symmL (I := I) (V b) x₀
  rw [hβ, hslots]

theorem localCovDeriv0S_sub {r : ℕ}
    (cov cov' : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (β : (x : M) -> Tensor0SSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I)
      (M := M) r x)
    (V : Fin r -> (x : M) -> TangentSpace I x) (x₀ : M)
    (hpair : MDifferentiableAt I 𝓘(𝕜, 𝕜)
      (fun p : M => β p (fun a : Fin r => V a p)) x₀)
    (hβmodel : DifferentiableWithinAt 𝕜
      (tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
        (M := M) r x₀ β)
      (Set.range I) (extChartAt I x₀ x₀))
    (hV : ∀ a : Fin r, MDiffAt (T% (V a)) x₀)
    (hVmodel : ∀ a : Fin r,
      DifferentiableWithinAt 𝕜
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a))
        (Set.range I) (extChartAt I x₀ x₀))
    (hcoord : ∀ a : Fin r, ∀ i : Fin (Module.finrank 𝕜 E),
      MDifferentiableAt I 𝓘(𝕜, 𝕜)
        (fun p : M =>
          (Module.finBasis 𝕜 E).coord i
            (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a)
              (extChartAt I x₀ p))) x₀) :
    (localCovariantDerivTensor0SAt
        (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov X β x₀
        (fun a : Fin r => V a x₀) -
      localCovariantDerivTensor0SAt
        (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov' X β x₀
        (fun a : Fin r => V a x₀)) =
      -∑ a : Fin r,
        β x₀
          (Function.update (fun b : Fin r => V b x₀) a
            (((CovariantDerivative.difference cov cov' x₀) (V a x₀)) (X x₀))) := by
  classical
  let slots : Fin r -> TangentSpace I x₀ := fun a => V a x₀
  have hcov := localCovariantDerivTensor0SAt_eval_moving
    (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
    cov X β V x₀ hpair hβmodel hV hVmodel hcoord
  have hcov' := localCovariantDerivTensor0SAt_eval_moving
    (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
    cov' X β V x₀ hpair hβmodel hV hVmodel hcoord
  have hdiff (a : Fin r) :
      β x₀
          (Function.update slots a ((cov (V a) x₀) (X x₀))) -
        β x₀
          (Function.update slots a ((cov' (V a) x₀) (X x₀))) =
        β x₀
          (Function.update slots a
            (((CovariantDerivative.difference cov cov' x₀) (V a x₀)) (X x₀))) := by
    have hconn :
        ((CovariantDerivative.difference cov cov' x₀) (V a x₀)) (X x₀) =
          ((cov (V a) x₀) (X x₀)) - ((cov' (V a) x₀) (X x₀)) := by
      have h :=
        IsCovariantDerivativeOn.difference_apply
          (hcov := cov.isCovariantDerivativeOnUniv)
          (hcov' := cov'.isCovariantDerivativeOnUniv)
          (σ := V a) (x := x₀) (hx := by trivial) (hV a)
      exact congrArg (fun L : TangentSpace I x₀ →L[𝕜] TangentSpace I x₀ => L (X x₀)) h
    rw [hconn]
    exact ((β x₀).map_update_sub slots a
      ((cov (V a) x₀) (X x₀))
      ((cov' (V a) x₀) (X x₀))).symm
  let D : 𝕜 :=
    mvfderiv (I := I) (fun p : M => β p (fun a : Fin r => V a p))
      x₀ (X x₀)
  let Scov : 𝕜 :=
    ∑ a : Fin r, β x₀ (Function.update slots a ((cov (V a) x₀) (X x₀)))
  let Scov' : 𝕜 :=
    ∑ a : Fin r, β x₀ (Function.update slots a ((cov' (V a) x₀) (X x₀)))
  let Sdiff : 𝕜 :=
    ∑ a : Fin r,
      β x₀
        (Function.update slots a
          (((CovariantDerivative.difference cov cov' x₀) (V a x₀)) (X x₀)))
  have hsum : Scov - Scov' = Sdiff := by
    dsimp [Scov, Scov', Sdiff]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact hdiff a
  change
      ((localCovariantDerivTensor0SAt
          (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov X β x₀) slots -
        (localCovariantDerivTensor0SAt
          (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov' X β x₀) slots) =
        -Sdiff
  rw [hcov, hcov']
  change (D - Scov) - (D - Scov') = -Sdiff
  rw [← hsum]
  abel

theorem nablaRSFun_eval_moving {r s : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (T : TensorRSField (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) r s)
    (β : (x : M) -> Tensor0SSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I)
      (M := M) r x)
    (V : Fin s -> (x : M) -> TangentSpace I x) (x₀ : M)
    (hpair : MDifferentiableAt I 𝓘(𝕜, 𝕜)
      (fun p : M => (T p (β p)) (fun a : Fin s => V a p)) x₀)
    (hβmodel : DifferentiableWithinAt 𝕜
      (tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
        (M := M) r x₀ β)
      (Set.range I) (extChartAt I x₀ x₀))
    (hV : ∀ a : Fin s, MDiffAt (T% (V a)) x₀)
    (hVmodel : ∀ a : Fin s,
      DifferentiableWithinAt 𝕜
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a))
        (Set.range I) (extChartAt I x₀ x₀))
    (hcoord : ∀ a : Fin s, ∀ i : Fin (Module.finrank 𝕜 E),
      MDifferentiableAt I 𝓘(𝕜, 𝕜)
        (fun p : M =>
          (Module.finBasis 𝕜 E).coord i
            (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a)
              (extChartAt I x₀ p))) x₀) :
    (nablaRSFun (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      r s cov X T x₀) (β x₀) (fun a : Fin s => V a x₀) =
      mvfderiv (I := I) (fun p : M => (T p (β p)) (fun a : Fin s => V a p))
        x₀ (X x₀) -
        (T x₀ (localCovariantDerivTensor0SAt
          (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov X β x₀))
          (fun a : Fin s => V a x₀) -
        ∑ a : Fin s,
          (T x₀ (β x₀))
            (Function.update (fun b : Fin s => V b x₀) a
              ((cov (V a) x₀) (X x₀))) := by
  let := tensor0SBundleTopology (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r
  classical
  let y₀ : E := extChartAt I x₀ x₀
  let Xmodel : E :=
    vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x) y₀
  let Tm : E -> TensorRSModel r s 𝕜 E :=
    tensorRSModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
      (M := M) r s x₀ (fun x => T x)
  let βm : E -> Tensor0SModel r 𝕜 E :=
    tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
      (M := M) r x₀ β
  let Vm : Fin s -> E -> E :=
    fun a => tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a)
  let Γ : E →L[𝕜] E :=
    connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀ y₀
  let slots : Fin s -> E := fun a => Vm a y₀
  have hTdiff : DifferentiableWithinAt 𝕜 Tm (Set.range I) y₀ := by
    have hcd := (T.contMDiff x₀)
    rw [contMDiffAt_section] at hcd
    have hsymm :
        ContMDiffWithinAt 𝓘(𝕜, E) I (∞ : WithTop ℕ∞)
          (extChartAt I x₀).symm (Set.range I) y₀ := by
      simpa [y₀] using
        contMDiffWithinAt_extChartAt_symm_range_self
          (I := I) (n := (∞ : WithTop ℕ∞)) x₀
    have hmodel_center :
        ContMDiffAt I 𝓘(𝕜, TensorRSModel r s 𝕜 E) (∞ : WithTop ℕ∞)
          (fun x : M => tensorRSModelAt (𝕜 := 𝕜) (E := E) (H := H)
            (I := I) (M := M) r s x₀ x (T x))
          ((extChartAt I x₀).symm y₀) := by
      simpa [tensorRSModelAt, y₀, extChartAt_to_inv] using hcd
    have hcomp := ContMDiffAt.comp_contMDiffWithinAt
      (I := 𝓘(𝕜, E)) (I' := I)
      (I'' := 𝓘(𝕜, TensorRSModel r s 𝕜 E))
      (x := y₀) hmodel_center hsymm
    have hdiff := hcomp.contDiffWithinAt.differentiableWithinAt (by simp)
    let hdiff' : DifferentiableWithinAt 𝕜 Tm (Set.range I) y₀ := hdiff
    exact hdiff'
  have hprod := covariantDeriv_tensorRSModelWithin_eval_derivation
    (𝕜 := 𝕜) (E := E) (r := r) (s := s)
    Tm βm Vm
    (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x))
    (connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀)
    (Set.range I) y₀ hTdiff hβmodel hVmodel
    (I.uniqueDiffOn y₀
      (extChartAt_target_subset_range x₀ (mem_extChartAt_target (I := I) x₀)))
  have hpair_deriv :
      fderivWithin 𝕜 (fun y : E => (Tm y (βm y)) (fun a : Fin s => Vm a y))
          (Set.range I) y₀ Xmodel =
        mvfderiv (I := I) (fun p : M => (T p (β p)) (fun a : Fin s => V a p))
          x₀ (X x₀) := by
    simpa [Tm, βm, Vm, Xmodel, y₀] using
      fderivWithin_tensorRS_eval_modelSlots_center_eq_mvfderiv
        (I := I) X T β V x₀ hpair
  have hcov_model : ∀ a : Fin s,
      tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀
          (fun p : M => (cov (V a) p) (X p)) y₀ =
        fderivWithin 𝕜 (Vm a) (Set.range I) y₀ Xmodel + Γ (slots a) := by
    intro a
    simpa [Vm, Xmodel, Γ, slots, y₀] using
      covariantDerivative_modelInChart_center_eq_fderiv_plus_connection
        (I := I) cov X (V a) x₀ (hV a) (hVmodel a) (hcoord a)
  have hslots_center :
      (fun a : Fin s =>
        (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL 𝕜 x₀
          (slots a)) =
        fun a : Fin s => V a x₀ := by
    funext a
    simpa [slots, Vm, y₀] using
      tangentFieldModelInChart_center_symmL (I := I) (V a) x₀
  have hleft_model :
      (nablaRSFun (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        r s cov X T x₀) (β x₀) (fun a : Fin s => V a x₀) =
        (covariantDerivTensorRSModelWithin (𝕜 := 𝕜) (E := E) r s
          (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x))
          (connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀)
          Tm (Set.range I) y₀ (βm y₀)) slots := by
    have hβcenter :
        (trivializationAt (Tensor0SModel r 𝕜 E)
          (fun x => Tensor0SSpace r I x) x₀).symmL 𝕜 x₀ (βm y₀) =
          β x₀ := by
      unfold βm tensor0SModelInChart tensor0SModelAt
      rw [extChartAt_to_inv]
      let eβ := trivializationAt (Tensor0SModel r 𝕜 E)
        (fun x => Tensor0SSpace r I x) x₀
      change eβ.symmL 𝕜 x₀ ((eβ ⟨x₀, β x₀⟩).2) = β x₀
      have hcoord : (eβ ⟨x₀, β x₀⟩).2 = eβ.continuousLinearMapAt 𝕜 x₀ (β x₀) := by
        rw [Bundle.Trivialization.continuousLinearMapAt_apply]
        rw [eβ.coe_linearMapAt_of_mem (R := 𝕜)
          (FiberBundle.mem_baseSet_trivializationAt' x₀)]
      rw [hcoord]
      exact eβ.symmL_continuousLinearMapAt (R := 𝕜)
        (FiberBundle.mem_baseSet_trivializationAt' x₀) (β x₀)
    let F : (p : M) -> TensorRSSpace (𝕜 := 𝕜) (E := E) (H := H)
        (I := I) (M := M) r s p := fun p =>
      nablaRSFun (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        r s cov X T p
    have hmodel :
        tensorRSModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
            r s x₀ F y₀ =
          covariantDerivTensorRSModelWithin (𝕜 := 𝕜) (E := E) r s
            (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x))
            (connectionEndomorphismInChart
              (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀)
            Tm (Set.range I) y₀ := by
      unfold tensorRSModelInChart
      dsimp only [y₀]
      rw [extChartAt_to_inv]
      dsimp only [F]
      unfold nablaRSFun TensorLieDeriv.mcovariantDerivTensorRSFromConnection
        TensorLieDeriv.mcovariantDerivTensorRSWithinFromConnection
      rw [TensorLieDeriv.modelAt_mcovRS]
      simp only [Tm, Set.preimage_univ, Set.univ_inter]
      rfl
    calc
      (nablaRSFun (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        r s cov X T x₀) (β x₀) (fun a : Fin s => V a x₀) =
          (tensorRSModelInChart (𝕜 := 𝕜) (E := E) (H := H)
            (I := I) (M := M) r s x₀ F y₀ (βm y₀)) slots := by
            rw [tensorRSModelInChart_apply_modelSlots_center,
              hβcenter, hslots_center]
      _ = (covariantDerivTensorRSModelWithin (𝕜 := 𝕜) (E := E) r s
          (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x))
          (connectionEndomorphismInChart
            (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀)
          Tm (Set.range I) y₀ (βm y₀)) slots := by rw [hmodel]
  have hinput :
      (Tm y₀
        (covariantDerivTensor0SModelWithin (𝕜 := 𝕜) (E := E) r
          (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x))
          (connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀)
          βm (Set.range I) y₀)) slots =
        (T x₀ (localCovariantDerivTensor0SAt
          (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov X β x₀))
          (fun a : Fin s => V a x₀) := by
    have h := tensorRSModelInChart_apply_modelSlots_center
      (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      (r := r) (s := s) (A := fun x => T x)
      (βm := covariantDerivTensor0SModelWithin (𝕜 := 𝕜) (E := E) r
        (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x))
        (connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀)
        βm (Set.range I) y₀)
      (slots := slots) x₀
    rw [hslots_center] at h
    rw [Trivialization.symmL_apply _
      (FiberBundle.mem_baseSet_trivializationAt' x₀)] at h
    simpa [Tm, βm, localCovariantDerivTensor0SAt, Xmodel, Γ, y₀] using h
  have houtput_sum :
      (∑ a : Fin s,
        (Tm y₀ (βm y₀))
          (Function.update (fun b : Fin s => Vm b y₀) a
            (fderivWithin 𝕜 (Vm a) (Set.range I) y₀ Xmodel + Γ (Vm a y₀)))) =
        ∑ a : Fin s,
          (T x₀ (β x₀))
            (Function.update (fun b : Fin s => V b x₀) a
              ((cov (V a) x₀) (X x₀))) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hcov_model a]
    simpa [Tm, βm, Vm, slots, y₀] using
      tensorRSModelInChart_apply_update_modelOutputSlot_center
        (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        (r := r) (s := s) (A := fun x => T x) (β := β)
        (V := V) (W := fun p : M => (cov (V a) p) (X p)) x₀ a
  calc
    (nablaRSFun (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      r s cov X T x₀) (β x₀) (fun a : Fin s => V a x₀)
        =
      (covariantDerivTensorRSModelWithin (𝕜 := 𝕜) (E := E) r s
          (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x))
          (connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀)
          Tm (Set.range I) y₀ (βm y₀)) slots := hleft_model
    _ =
      fderivWithin 𝕜 (fun y : E => (Tm y (βm y)) (fun a : Fin s => Vm a y))
          (Set.range I) y₀ Xmodel -
        (Tm y₀
          (covariantDerivTensor0SModelWithin (𝕜 := 𝕜) (E := E) r
            (vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x))
            (connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀)
            βm (Set.range I) y₀))
          (fun a : Fin s => Vm a y₀) -
        ∑ a : Fin s,
          (Tm y₀ (βm y₀))
            (Function.update
              (fun b : Fin s => Vm b y₀)
              a
              (fderivWithin 𝕜 (Vm a) (Set.range I) y₀ Xmodel + Γ (Vm a y₀))) := by
          simpa [Xmodel, Γ, slots] using hprod
    _ =
      mvfderiv (I := I) (fun p : M => (T p (β p)) (fun a : Fin s => V a p))
          x₀ (X x₀) -
        (T x₀ (localCovariantDerivTensor0SAt
          (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov X β x₀))
          (fun a : Fin s => V a x₀) -
        ∑ a : Fin s,
          (T x₀ (β x₀))
            (Function.update (fun b : Fin s => V b x₀) a
              ((cov (V a) x₀) (X x₀))) := by
          rw [hpair_deriv, hinput, houtput_sum]

theorem nablaRSFun_connection_difference_apply {r s : ℕ}
    (cov cov' : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (T : TensorRSField (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) r s)
    (β : (x : M) -> Tensor0SSpace (𝕜 := 𝕜) (E := E) (H := H) (I := I)
      (M := M) r x)
    (V : Fin s -> (x : M) -> TangentSpace I x) (x₀ : M)
    (hpair : MDifferentiableAt I 𝓘(𝕜, 𝕜)
      (fun p : M => (T p (β p)) (fun a : Fin s => V a p)) x₀)
    (hβmodel : DifferentiableWithinAt 𝕜
      (tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
        (M := M) r x₀ β)
      (Set.range I) (extChartAt I x₀ x₀))
    (hV : ∀ a : Fin s, MDiffAt (T% (V a)) x₀)
    (hVmodel : ∀ a : Fin s,
      DifferentiableWithinAt 𝕜
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a))
        (Set.range I) (extChartAt I x₀ x₀))
    (hcoord : ∀ a : Fin s, ∀ i : Fin (Module.finrank 𝕜 E),
      MDifferentiableAt I 𝓘(𝕜, 𝕜)
        (fun p : M =>
          (Module.finBasis 𝕜 E).coord i
            (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a)
              (extChartAt I x₀ p))) x₀) :
    (nablaRSFun (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        r s cov X T x₀ (β x₀) (fun a : Fin s => V a x₀) -
      nablaRSFun (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        r s cov' X T x₀ (β x₀) (fun a : Fin s => V a x₀)) =
      -(((T x₀
          (localCovariantDerivTensor0SAt
            (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov X β x₀))
          (fun a : Fin s => V a x₀)) -
        ((T x₀
          (localCovariantDerivTensor0SAt
            (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov' X β x₀))
          (fun a : Fin s => V a x₀))) -
      ∑ a : Fin s,
        (T x₀ (β x₀))
          (Function.update (fun b : Fin s => V b x₀) a
            (((CovariantDerivative.difference cov cov' x₀) (V a x₀)) (X x₀))) := by
  classical
  let slots : Fin s -> TangentSpace I x₀ := fun a => V a x₀
  have hcov := nablaRSFun_eval_moving
    (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
    cov X T β V x₀ hpair hβmodel hV hVmodel hcoord
  have hcov' := nablaRSFun_eval_moving
    (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
    cov' X T β V x₀ hpair hβmodel hV hVmodel hcoord
  have hdiff (a : Fin s) :
      (T x₀ (β x₀))
          (Function.update slots a ((cov (V a) x₀) (X x₀))) -
        (T x₀ (β x₀))
          (Function.update slots a ((cov' (V a) x₀) (X x₀))) =
        (T x₀ (β x₀))
          (Function.update slots a
            (((CovariantDerivative.difference cov cov' x₀) (V a x₀)) (X x₀))) := by
    have hconn :
        ((CovariantDerivative.difference cov cov' x₀) (V a x₀)) (X x₀) =
          ((cov (V a) x₀) (X x₀)) - ((cov' (V a) x₀) (X x₀)) := by
      have h :=
        IsCovariantDerivativeOn.difference_apply
          (hcov := cov.isCovariantDerivativeOnUniv)
          (hcov' := cov'.isCovariantDerivativeOnUniv)
          (σ := V a) (x := x₀) (hx := by trivial) (hV a)
      exact congrArg (fun L : TangentSpace I x₀ →L[𝕜] TangentSpace I x₀ => L (X x₀)) h
    rw [hconn]
    exact ((T x₀ (β x₀)).map_update_sub slots a
      ((cov (V a) x₀) (X x₀))
      ((cov' (V a) x₀) (X x₀))).symm
  let D : 𝕜 :=
    mvfderiv (I := I) (fun p : M => (T p (β p)) (fun a : Fin s => V a p))
      x₀ (X x₀)
  let Lcov : 𝕜 :=
    (T x₀
      (localCovariantDerivTensor0SAt
        (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov X β x₀)) slots
  let Lcov' : 𝕜 :=
    (T x₀
      (localCovariantDerivTensor0SAt
        (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r cov' X β x₀)) slots
  let Scov : 𝕜 :=
    ∑ a : Fin s, (T x₀ (β x₀))
      (Function.update slots a ((cov (V a) x₀) (X x₀)))
  let Scov' : 𝕜 :=
    ∑ a : Fin s, (T x₀ (β x₀))
      (Function.update slots a ((cov' (V a) x₀) (X x₀)))
  let Sdiff : 𝕜 :=
    ∑ a : Fin s,
      (T x₀ (β x₀))
        (Function.update slots a
          (((CovariantDerivative.difference cov cov' x₀) (V a x₀)) (X x₀)))
  have hsum : Scov - Scov' = Sdiff := by
    dsimp [Scov, Scov', Sdiff]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact hdiff a
  rw [hcov, hcov']
  change (D - Lcov - Scov) - (D - Lcov' - Scov') = -(Lcov - Lcov') - Sdiff
  rw [← hsum]
  abel

theorem nabla0SFun_eval_coordFrame_moving {s : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (V : Fin s -> (x : M) -> TangentSpace I x)
    (α : Tensor0SField (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (x₀ : M)
    (hpair : MDifferentiableAt I 𝓘(𝕜, 𝕜)
      (fun p : M => α p (fun a : Fin s => V a p)) x₀)
    (hV : ∀ a : Fin s, MDiffAt (T% (V a)) x₀)
    (hVmodel : ∀ a : Fin s,
      DifferentiableWithinAt 𝕜
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a))
        (Set.range I) (extChartAt I x₀ x₀))
    (hcoord : ∀ a : Fin s, ∀ i : Fin (Module.finrank 𝕜 E),
      MDifferentiableAt I 𝓘(𝕜, 𝕜)
        (fun p : M =>
          (Module.finBasis 𝕜 E).coord i
            (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a)
              (extChartAt I x₀ p))) x₀) :
    (nabla0SFun (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      s cov X α x₀) (fun a : Fin s => V a x₀) =
      mvfderiv (I := I) (fun p : M => α p (fun a : Fin s => V a p))
        x₀ (X x₀) -
        ∑ a : Fin s,
          α x₀
            (Function.update (fun b : Fin s => V b x₀) a
              ((cov (V a) x₀) (X x₀))) := by
  classical
  let y₀ : E := extChartAt I x₀ x₀
  let Xmodel : E :=
    vectorFieldModelPullbackWithin (I := I) x₀ (fun x => X x) y₀
  let αm : E -> Tensor0SModel (𝕜 := 𝕜) (E := E) s :=
    tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
      (M := M) s x₀ (fun x => α x)
  let Vm : Fin s -> E -> E :=
    fun a => tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ (V a)
  let Γ : E →L[𝕜] E :=
    connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀ y₀
  let slots : Fin s -> E := fun a => Vm a y₀
  have hαdiff : DifferentiableWithinAt 𝕜 αm (Set.range I) y₀ := by
    have hcd := tensor0SModelInChart_contMDiffWithinAt
      (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s x₀ α
    have hdiff := hcd.contDiffWithinAt.differentiableWithinAt (by simp)
    simpa [αm, y₀] using hdiff
  have hprod :=
    fderivWithin_tensor0SModel_eval_slots
      (𝕜 := 𝕜) (E := E) (s := s) αm Vm (Set.range I) y₀ Xmodel
      hαdiff hVmodel
      (I.uniqueDiffOn y₀
        (extChartAt_target_subset_range x₀ (mem_extChartAt_target (I := I) x₀)))
  have hpair_deriv :
      fderivWithin 𝕜 (fun y : E => αm y (fun a : Fin s => Vm a y))
          (Set.range I) y₀ Xmodel =
        mvfderiv (I := I) (fun p : M => α p (fun a : Fin s => V a p))
          x₀ (X x₀) := by
    simpa [αm, Vm, Xmodel, y₀] using
      fderivWithin_tensor0S_eval_modelSlots_center_eq_mvfderiv
        (I := I) X α V x₀ hpair
  have hcov_model : ∀ a : Fin s,
      tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀
          (fun p : M => (cov (V a) p) (X p)) y₀ =
        fderivWithin 𝕜 (Vm a) (Set.range I) y₀ Xmodel + Γ (slots a) := by
    intro a
    simpa [Vm, Xmodel, Γ, slots, y₀] using
      covariantDerivative_modelInChart_center_eq_fderiv_plus_connection
        (I := I) cov X (V a) x₀ (hV a) (hVmodel a) (hcoord a)
  have hfixed := fixedChartNabla0SModel_apply_slots
    (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
    (n := (∞ : WithTop ℕ∞)) s cov X α x₀ y₀ slots
  have hself := nabla0SFun_apply_selfChart_slots
    (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
    s cov X α x₀ slots
  have hslot :
      (fun a : Fin s =>
        tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ (slots a) x₀) =
        fun a : Fin s => V a x₀ := by
    funext a
    simpa [slots, Vm, y₀, tangentConstInChart] using
      tangentFieldModelInChart_center_symmL (I := I) (V a) x₀
  have hcorr_sum :
      ∑ a : Fin s,
        αm y₀
          (Function.update slots a
            (fderivWithin 𝕜 (Vm a) (Set.range I) y₀ Xmodel + Γ (slots a))) =
      ∑ a : Fin s,
        α x₀
          (Function.update (fun b : Fin s => V b x₀) a
            ((cov (V a) x₀) (X x₀))) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hcov_model a]
    exact tensor0SModelInChart_apply_update_modelSlot_center
      (I := I) (fun x => α x) V (fun p : M => (cov (V a) p) (X p)) x₀ a
  calc
    (nabla0SFun (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      s cov X α x₀) (fun a : Fin s => V a x₀)
        =
      (nabla0SFun (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        s cov X α x₀)
        (fun a : Fin s =>
          tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ (slots a) x₀) := by
          rw [hslot]
    _ = fixedChartNabla0SModel (𝕜 := 𝕜) (E := E) (H := H)
          (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s cov X α x₀ y₀ slots := hself
    _ =
      fderivWithin 𝕜 αm (Set.range I) y₀ Xmodel slots -
        ∑ a : Fin s, αm y₀ (Function.update slots a (Γ (slots a))) := by
          simpa [αm, Xmodel, Γ, y₀, vectorFieldModelPullbackWithin] using hfixed
    _ =
      mvfderiv (I := I) (fun p : M => α p (fun a : Fin s => V a p))
          x₀ (X x₀) -
        ∑ a : Fin s,
          αm y₀
            (Function.update slots a
              (fderivWithin 𝕜 (Vm a) (Set.range I) y₀ Xmodel + Γ (slots a))) := by
          rw [← hpair_deriv]
          rw [hprod]
          simp_rw [(αm y₀).map_update_add]
          rw [Finset.sum_add_distrib]
          abel
    _ =
      mvfderiv (I := I) (fun p : M => α p (fun a : Fin s => V a p))
          x₀ (X x₀) -
        ∑ a : Fin s,
          α x₀
            (Function.update (fun b : Fin s => V b x₀) a
              ((cov (V a) x₀) (X x₀))) := by
          rw [hcorr_sum]
end Tensor0SBundle
end DifferentialGeometry
end
-- ====== end DifferentialGeometry/Geometry/Connection/TensorNabla/Regularity/Derivation.lean ======
