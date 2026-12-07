import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace.SpinColumnComparison
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.HeatColumns
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace.MatrixInsertion

/-! # The real physical rows of a complex spin kernel -/

noncomputable section

namespace Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.FramedWeitzenbock
open Submission.Lib.FramedHessianL2 Submission.Lib.FramedHeatTrace
open Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Geometry
open Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution
open MeasureTheory Set
open scoped Manifold ContDiff RealInnerProductSpace

/-- Read a complex spin matrix as a column in the spin summand of the real variation fiber. -/
def columnMap : SpinEnd →L[ℝ] SpinHilbert →L[ℝ] Fiber :=
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).toContinuousLinearMap
  let incl : Spinor →L[ℝ] Fiber := fiberEquiv.toContinuousLinearMap.comp
    ((0 : Spinor →L[ℝ] (Fin 3 → ℝ)).prod ((ContinuousLinearMap.id ℝ Spinor).prod 0))
  (incl.postcomp SpinHilbert).comp ((e.precomp Spinor).comp
    (ContinuousLinearMap.restrictScalarsL ℂ Spinor Spinor ℝ ℝ))

theorem columnMap_apply (T : SpinEnd) (z : SpinHilbert) :
    columnMap T z = fiberEquiv (0,T z.ofLp,0) := rfl

def rowMap : SpinEnd →L[ℝ] Fiber →L[ℝ] SpinHilbert :=
  ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap.comp columnMap

theorem rowMap_adjoint (T : SpinEnd) : (rowMap T).adjoint = columnMap T :=
  ContinuousLinearMap.adjoint_adjoint _

theorem columnMap_inner (T U : SpinEnd) (z w : SpinHilbert) :
    ⟪columnMap T z,columnMap U w⟫ = realPair (T z.ofLp) (U w.ofLp) := by
  change ⟪(0 : EuclideanSpace ℝ (Fin 3)),0⟫ +
    (⟪WithLp.toLp 2 (T z.ofLp), WithLp.toLp 2 (U w.ofLp)⟫ + ⟪(0:ℝ),0⟫) = _
  simp only [inner_zero_left,zero_add,add_zero]
  exact spin_inner ..

theorem spinBasis_axis (j : Fin 4) : (spinBasis j).ofLp = realSpinAxis j := by
  rw [congrFun spinBasis_values j]
  fin_cases j <;> simp [realSpinAxis]

variable {M : Type*} [TopologicalSpace M]

/-- The adjoint matrix kernel used by the mode evolution. Applying this fixed continuous
linear map also transports uniform time derivatives. -/
def rowKernelMap (M : Type*) [TopologicalSpace M] :
    C(M × M,SpinEnd) →L[ℝ] C(M × M,Fiber →L[ℝ] SpinHilbert) :=
  rowMap.compLeftContinuous ℝ (M × M)

theorem rowKernelMap_apply (T : C(M × M,SpinEnd)) (x y : M) :
    rowKernelMap M T (x,y) = rowMap (T (x,y)) := rfl

def columnFunction (T : C(M × M,SpinEnd)) (z : SpinHilbert) : C(M × M,Fiber) :=
  (((ContinuousLinearMap.apply ℝ Fiber z).comp columnMap).compLeftContinuous ℝ (M × M)) T

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] (μ : Measure M) [IsFiniteMeasure μ]

/-- For each source, the four spin columns are physical L² sections in the target variable. -/
def sectionColumn (T : C(M × M,SpinEnd)) (x : M) : SpinHilbert →L[ℝ] Lp Fiber 2 μ :=
  (ContinuousMap.toLp 2 μ ℝ).comp (LinearMap.toContinuousLinearMap
    { toFun := fun z => (columnFunction T z).curry x
      map_add' := fun z w => ContinuousMap.ext fun y => (columnMap (T (x,y))).map_add z w
      map_smul' := fun k z => ContinuousMap.ext fun y => (columnMap (T (x,y))).map_smul k z })

theorem sectionColumn_apply (T : C(M × M,SpinEnd)) (x : M) (z : SpinHilbert) :
    ⇑(sectionColumn μ T x z) =ᵐ[μ] fun y => columnMap (T (x,y)) z :=
  ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ ((columnFunction T z).curry x)

theorem sectionColumn_continuous (T : C(M × M,SpinEnd)) (z : SpinHilbert) :
    Continuous (fun x => sectionColumn μ T x z) :=
  (ContinuousMap.toLp 2 μ ℝ).continuous.comp (columnFunction T z).curry.continuous

theorem sectionColumn_inner (T : C(M × M,SpinEnd)) (x : M) (z w : SpinHilbert) :
    ⟪sectionColumn μ T x z,sectionColumn μ T x w⟫ =
      ∫ y, realPair (T (x,y) z.ofLp) (T (x,y) w.ofLp) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [sectionColumn_apply μ T x z,sectionColumn_apply μ T x w] with y hz hw
  rw [hz,hw,columnMap_inner]

variable [FirstCountableTopology M] [LocallyCompactSpace M]

/-- Applying the adjoint row to a continuous representative is exactly the adjoint
of the physical L² column on its equivalence class. -/
theorem sectionColumn_adjoint (T : C(M × M,SpinEnd)) (v : C(M,Fiber))
    (u : Lp Fiber 2 μ) (hu : ⇑u =ᵐ[μ] ⇑v) (x : M) :
    (sectionColumn μ T x).adjoint u = SpatialKernels.applyKernel μ (rowKernelMap M T) v x := by
  apply ext_inner_right ℝ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_left,L2.inner_def]
  let K := rowKernelMap M T
  have hi : Integrable (fun y => K (x,y) (v y)) μ :=
    ((K.continuous.comp (continuous_const.prodMk continuous_id)).clm_apply
      v.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  change _ = ⟪∫ y, K (x,y) (v y) ∂μ,z⟫
  rw [real_inner_comm z (∫ y, K (x,y) (v y) ∂μ), ← integral_inner hi]
  apply integral_congr_ae
  filter_upwards [hu,sectionColumn_apply μ T x z] with y hy hz
  rw [hy,hz]
  exact (real_inner_comm ..).trans ((columnMap (T (x,y))).adjoint_inner_right z (v y)).symm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  [IsFiniteMeasure g.vol]

/-- The spectral sum for a continuous trial matrix equals its four-spin trace
integrated first in the target and then in the source. -/
theorem matrixRows_hasSum {r s : ℝ} {u : Configuration I M} (m : Modes g r u s)
    [Countable m.carrier] (T : C(M × M,SpinEnd)) (P : OneForm I (M := M)) :
    let Y := fun i => ContinuousMap.toLp 2 g.vol ℝ
      (SpatialKernels.applyKernel g.vol (rowKernelMap M T) (HeatColumns.representative m i))
    HasSum (fun i => ⟪spinMultiplication g P (Y i),Y i⟫)
      (∫ x, ∫ y, matrixInsertion (T (x,y)) (g.frame.components P x) ∂g.vol ∂g.vol) := by
  let Y := fun i => ContinuousMap.toLp 2 g.vol ℝ
    (SpatialKernels.applyKernel g.vol (rowKernelMap M T) (HeatColumns.representative m i))
  let K := sectionColumn g.vol T
  have hY (i) : ⇑(Y i) =ᵐ[g.vol] fun x => (K x).adjoint (m.basis i) := by
    apply (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) g.vol _).trans
    exact Filter.Eventually.of_forall fun x =>
      (sectionColumn_adjoint g.vol T _ _ (HeatColumns.representative_ae m i) x).symm
  have hI : Integrable (fun x => ‖spinAction g P x‖ * ∑ j, ‖K x (spinBasis j)‖^2) g.vol :=
    ((spinAction g P).continuous.norm.mul (continuous_finsetSum _ fun j _ =>
      (sectionColumn_continuous g.vol T _).norm.pow 2)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have h := spin_trial_hasSum g m P K Y hY hI
  convert h using 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  let b := g.frame.components P x
  let z (j) := spinAction g P x (spinBasis j)
  have hv j : (z j).ofLp = spinCliffImag b (realSpinAxis j) :=
    (spinActionCoeff_apply b _).trans (congrArg (spinCliffImag b) (spinBasis_axis j))
  have he j (y : M) : ⟪columnFunction T (z j) (x,y), columnFunction T (spinBasis j) (x,y)⟫ =
      realPair (T (x,y) (spinCliffImag b (realSpinAxis j))) (T (x,y) (realSpinAxis j)) := by
    change ⟪columnMap _ _, columnMap _ _⟫ = _
    rw [columnMap_inner,hv,spinBasis_axis]
  have hi j : Integrable (fun y => ⟪columnFunction T (z j) (x,y),
      columnFunction T (spinBasis j) (x,y)⟫) g.vol :=
    (((columnFunction T (z j)).curry x).continuous.inner
      ((columnFunction T (spinBasis j)).curry x).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  dsimp only [matrixInsertion]
  change (∫ y, ∑ j, realPair (T (x,y) (spinCliffImag b (realSpinAxis j)))
    (T (x,y) (realSpinAxis j)) ∂g.vol) = ∑ j, ⟪K x (z j),K x (spinBasis j)⟫
  simp_rw [← he]
  rw [integral_finsetSum _ (fun j _ => hi j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [sectionColumn_inner g.vol T x]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => columnMap_inner ..)

end Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace
