-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/ChartTensorNabla/Tensor0S/ChartTensor0SSlotShift.lean, DifferentialGeometry/Geometry/Connection/ChartTensorNabla/Agreement/ChartTensor0SCovariantDerivativeAgreement.lean, DifferentialGeometry/Geometry/Connection/ChartTensorNabla/Agreement/TensorSectionMDifferentiability.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Connection.ChartTensorNabla.Tensor0S.ChartTensor0SCovariantDerivative
import Submission.DG.Geometry.Connection.TensorNabla.Tensor0S.PartialEvaluation
import Submission.DG.Geometry.Connection.LeviCivita.Defs
import Submission.DG.Geometry.Connection.ChartTensorNabla.Tensor0S.ChartLeviCivitaParallelExtend
import Submission.DG.Geometry.Connection.ChartTensorNabla.Tensor0S.Tensor0SIntrinsicChartCurryFactor

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Connection/ChartTensorNabla/Tensor0S/ChartTensor0SSlotShift.lean ======
section



noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor0SPartialEval

namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

def localSlotCLM (s : ℕ) {b : M}
    (k : Fin s) (Φ : TangentSpace I b →L[ℝ] TangentSpace I b)
    (i : Fin s) : TangentSpace I b →L[ℝ] TangentSpace I b :=
  if i = k then Φ else ContinuousLinearMap.id ℝ (TangentSpace I b)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [SigmaCompactSpace M]
    [T2Space M] in
@[simp] lemma localSlotCLM_self (s : ℕ) {b : M}
    (k : Fin s) (Φ : TangentSpace I b →L[ℝ] TangentSpace I b) :
    localSlotCLM (I := I) s k Φ k = Φ := by
  unfold localSlotCLM
  simp

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [SigmaCompactSpace M]
    [T2Space M] in
lemma localSlotCLM_other (s : ℕ) {b : M}
    (k : Fin s) (Φ : TangentSpace I b →L[ℝ] TangentSpace I b)
    {i : Fin s} (h : i ≠ k) :
    localSlotCLM (I := I) s k Φ i = ContinuousLinearMap.id ℝ (TangentSpace I b) := by
  unfold localSlotCLM
  simp [h]

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
lemma chartTensor0SSlotCorrection_eq_localSlotCLM_compose (s : ℕ)
    (g : SmoothRiemannianMetric I M) (α : M)
    (T : Π b' : M, Tensor0SSpace s I b')
    (X : Π b' : M, TangentSpace I b') (b : M) (k : Fin s) :
    chartTensor0SSlotCorrection (I := I) s g α T X b k =
      ContinuousMultilinearMap.compContinuousLinearMap
        (show ContinuousMultilinearMap ℝ
            (fun _ : Fin s => TangentSpace I b) ℝ from T b)
        (localSlotCLM (I := I) s k
          (chartLeviCivitaParallelCLM (I := I) g α b X)) := by
  rfl

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
lemma chartTensor0SSlotCorrection_apply_localSlotCLM (s : ℕ)
    (g : SmoothRiemannianMetric I M) (α : M)
    (T : Π b' : M, Tensor0SSpace s I b')
    (X : Π b' : M, TangentSpace I b') (b : M) (k : Fin s)
    (m : Fin s → TangentSpace I b) :
    Tensor0SSpace.eval (chartTensor0SSlotCorrection (I := I) s g α T X b k) m =
      Tensor0SSpace.eval (T b) (fun i : Fin s =>
        localSlotCLM (I := I) s k
            (chartLeviCivitaParallelCLM (I := I) g α b X) i (m i)) := by
  rw [chartTensor0SSlotCorrection_eq_localSlotCLM_compose
    (I := I) s g α T X b k]
  rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
lemma tensor0SPartialEval_apply_tangent (s : ℕ)
    (T : Π b' : M, Tensor0SSpace (s + 1) I b')
    (Y : Π b' : M, TangentSpace I b') (b : M)
    (vs : Fin s → TangentSpace I b) :
    Tensor0SSpace.eval (tensor0SPartialEval I M T Y b) vs =
      Tensor0SSpace.eval (T b) (Fin.cons (Y b) vs) := by
  classical
  exact (Tensor0SSpace.eval_eq _ _).trans
    ((TensorMultilinear.tensor0S_curry_apply_eval (I := I) (M := M)
      (T := T b) (v0 := Y b) (vs := vs)).trans
        (Tensor0SSpace.eval_eq _ _).symm)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [SigmaCompactSpace M]
    [T2Space M] in
private lemma slot_shift_tuple_eq (s : ℕ) {b : M}
    (k : Fin s) (Φ : TangentSpace I b →L[ℝ] TangentSpace I b)
    (w : TangentSpace I b) (m : Fin s → TangentSpace I b) :
    (fun i : Fin (s + 1) =>
        localSlotCLM (I := I) (s + 1) k.succ Φ i
          ((Fin.cons w m : Fin (s + 1) → TangentSpace I b) i)) =
      (Fin.cons w (fun j : Fin s =>
        localSlotCLM (I := I) s k Φ j (m j))
        : Fin (s + 1) → TangentSpace I b) := by
  classical
  funext i
  refine Fin.cases ?_ ?_ i
  · have h_ne : (0 : Fin (s + 1)) ≠ k.succ := by
      intro h
      exact (Fin.succ_ne_zero k h.symm).elim
    have hL_cons : (Fin.cons w m : Fin (s + 1) → TangentSpace I b) 0 = w :=
      Fin.cons_zero (α := fun _ : Fin (s + 1) => TangentSpace I b) w m
    have hR_cons : (Fin.cons w (fun j : Fin s =>
        localSlotCLM (I := I) s k Φ j (m j))
        : Fin (s + 1) → TangentSpace I b) 0 = w :=
      Fin.cons_zero (α := fun _ : Fin (s + 1) => TangentSpace I b) w _
    change localSlotCLM (I := I) (s + 1) k.succ Φ 0
        ((Fin.cons w m : Fin (s + 1) → TangentSpace I b) 0) =
      (Fin.cons w _ : Fin (s + 1) → TangentSpace I b) 0
    rw [hL_cons, hR_cons]
    rw [localSlotCLM_other (I := I) (s + 1) k.succ Φ h_ne]
    rfl
  · intro j
    have hL_cons : (Fin.cons w m : Fin (s + 1) → TangentSpace I b) j.succ = m j :=
      Fin.cons_succ (α := fun _ : Fin (s + 1) => TangentSpace I b) w m j
    have hR_cons : (Fin.cons w (fun j' : Fin s =>
        localSlotCLM (I := I) s k Φ j' (m j'))
        : Fin (s + 1) → TangentSpace I b) j.succ =
      localSlotCLM (I := I) s k Φ j (m j) :=
      Fin.cons_succ (α := fun _ : Fin (s + 1) => TangentSpace I b) w _ j
    change localSlotCLM (I := I) (s + 1) k.succ Φ j.succ
        ((Fin.cons w m : Fin (s + 1) → TangentSpace I b) j.succ) =
      (Fin.cons w _ : Fin (s + 1) → TangentSpace I b) j.succ
    rw [hL_cons, hR_cons]
    have hCLM_eq :
        localSlotCLM (I := I) (s + 1) k.succ Φ j.succ =
          localSlotCLM (I := I) s k Φ j := by
      unfold localSlotCLM
      by_cases hjk : j = k
      · subst hjk; simp
      · have hsucc_ne : (j.succ : Fin (s + 1)) ≠ k.succ := by
          intro h
          exact hjk (Fin.succ_injective _ h)
        simp [hjk, hsucc_ne]
    rw [hCLM_eq]

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem chartTensor0SSlotCorrection_succ_eq_partialEval
    (g : SmoothRiemannianMetric I M) (s : ℕ) (α : M)
    (T : Π b' : M, Tensor0SSpace (s + 1) I b')
    (X : Π b' : M, TangentSpace I b')
    (b : M) (v : TangentSpace I b)
    (k : Fin s) (m : Fin s → TangentSpace I b) :
    Tensor0SSpace.eval
        (chartTensor0SSlotCorrection (I := I) (s + 1) g α T X b k.succ)
          (Fin.cons (chartParallelExtend (I := I) α b v b) m) =
      Tensor0SSpace.eval
        (chartTensor0SSlotCorrection (I := I) s g α
          (tensor0SPartialEval I M T
            (chartParallelExtend (I := I) α b v)) X b k) m := by
  classical
  set Φ : TangentSpace I b →L[ℝ] TangentSpace I b :=
    chartLeviCivitaParallelCLM (I := I) g α b X with hΦ_def
  set w : TangentSpace I b := chartParallelExtend (I := I) α b v b with hw_def
  rw [chartTensor0SSlotCorrection_apply_localSlotCLM (I := I) (s + 1) g α
    T X b k.succ (Fin.cons w m)]
  rw [chartTensor0SSlotCorrection_apply_localSlotCLM (I := I) s g α
    (tensor0SPartialEval I M T (chartParallelExtend (I := I) α b v)) X b k m]
  rw [tensor0SPartialEval_apply_tangent (s := s) (T := T)
    (Y := chartParallelExtend (I := I) α b v) (b := b)
    (vs := fun j : Fin s =>
      localSlotCLM (I := I) s k Φ j (m j))]
  congr 1
  exact slot_shift_tuple_eq (I := I) s k Φ w m

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem chartTensor0SSlotCorrection_succ_eq_partialEval_of_mem
    (g : SmoothRiemannianMetric I M) (s : ℕ) (α : M)
    (T : Π b' : M, Tensor0SSpace (s + 1) I b')
    (X : Π b' : M, TangentSpace I b')
    {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (v : TangentSpace I b)
    (k : Fin s) (m : Fin s → TangentSpace I b) :
    Tensor0SSpace.eval
        (chartTensor0SSlotCorrection (I := I) (s + 1) g α T X b k.succ)
          (Fin.cons v m) =
      Tensor0SSpace.eval
        (chartTensor0SSlotCorrection (I := I) s g α
          (tensor0SPartialEval I M T
            (chartParallelExtend (I := I) α b v)) X b k) m := by
  classical
  have hcollapse : chartParallelExtend (I := I) α b v b = v := by
    unfold chartParallelExtend
    exact trivFromE_trivToE (I := I) α hb v
  rw [show
      (Fin.cons v m : Fin (s + 1) → TangentSpace I b) =
        Fin.cons (chartParallelExtend (I := I) α b v b) m from by
      rw [hcollapse]]
  exact chartTensor0SSlotCorrection_succ_eq_partialEval (I := I)
    g s α T X b v k m

end Connection
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Connection/ChartTensorNabla/Tensor0S/ChartTensor0SSlotShift.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/ChartTensorNabla/Agreement/ChartTensor0SCovariantDerivativeAgreement.lean ======
section

open DifferentialGeometry.Geometry.Curvature


noncomputable section


open Bundle Manifold Set
open scoped Manifold Topology ContDiff
open DifferentialGeometry.Tensor0SBundle


namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor0SNabla

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [T2Space M]
    [BoundarylessManifold I M] in
private lemma tensor0Iso_symm_apply_empty (x : M) (a : ℝ) :
    (show ContinuousMultilinearMap ℝ (fun _ : Fin 0 => TangentSpace I x) ℝ from
        ((tensor0Iso (I := I) (M := M) x).symm a))
      (fun i => Fin.elim0 i) = a := by
  classical
  let T₀ : Π y : M, Tensor0SSpace 0 I y :=
    fun y => if h : y = x then h ▸ ((tensor0Iso (I := I) (M := M) x).symm a) else 0
  have hT0x : T₀ x = (tensor0Iso (I := I) (M := M) x).symm a := by
    simp [T₀]
  have hscalarFn :
      (show ContinuousMultilinearMap ℝ (fun _ : Fin 0 => TangentSpace I x) ℝ from
          T₀ x) (0 : Fin 0 → TangentSpace I x) = scalarFn I M T₀ x :=
    (scalarFn_eq_apply_zero (I := I) (M := M) T₀ x).symm
  have hscalar :
      scalarFn I M T₀ x = a := by
    change (tensor0Iso (I := I) (M := M) x) (T₀ x) = a
    rw [hT0x]
    exact (tensor0Iso (I := I) (M := M) x).apply_symm_apply a
  have h_inputs : (fun i : Fin 0 => Fin.elim0 i) =
      (0 : Fin 0 → TangentSpace I x) :=
    Subsingleton.elim _ _
  rw [h_inputs]
  rw [← hT0x]
  rw [hscalarFn, hscalar]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [T2Space M] [BoundarylessManifold I M] in
private lemma mvfderiv_apply_scalar (f : M → ℝ) (x : M) (v : TangentSpace I x) :
    mvfderiv (I := I) f x v =
      tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ)) (f x)
        (mfderiv I 𝓘(ℝ) f x v) := by
  simp only [mvfderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  simp only [NormedSpace.fromTangentSpace]
  rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [T2Space M]
    [BoundarylessManifold I M] in
private lemma mfderiv_section_zero_eq_scalarFn
    (T : Π b : M, Tensor0SSpace 0 I b) (b : M) (v : TangentSpace I b) :
    tangentSpaceModelContinuousLinearEquiv
        (I := 𝓘(ℝ)) (Tensor0SSpace.eval (T b) (fun i => Fin.elim0 i))
        (mfderiv I 𝓘(ℝ)
          (fun b' : M => Tensor0SSpace.eval (T b') (fun i => Fin.elim0 i)) b v) =
      tangentSpaceModelContinuousLinearEquiv
        (I := 𝓘(ℝ)) (scalarFn I M T b)
        (mfderiv I 𝓘(ℝ) (scalarFn I M T) b v) := by
  classical
  have h_funeq :
      (fun b' : M =>
          Tensor0SSpace.eval (T b') (fun i => Fin.elim0 i)) =
        scalarFn I M T := by
    funext b'
    rw [Tensor0SSpace.eval_eq]
    rw [scalarFn_eq_apply_zero (I := I) (M := M) T b']
    congr 1
    funext i
    exact i.elim0
  rw [h_funeq]
  rfl

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartTensor0SCovariantDerivative_eq_abstract_zero
    (g : SmoothRiemannianMetric I M) (α : M)
    (T : Π b : M, Tensor0SSpace 0 I b) (X : Π b : M, TangentSpace I b)
    {b : M} :
    chartTensor0SCovariantDerivative (I := I) 0 g α T X b =
      Tensor0SNabla.tensor0SCovariantDerivative I M 0
          (LeviCivita (I := I) g) T b (X b) := by
  classical
  apply tensor0SSpace_ext
  intro m
  change Tensor0SSpace.eval
      (chartTensor0SCovariantDerivative (I := I) 0 g α T X b) m =
    Tensor0SSpace.eval
      (Tensor0SNabla.tensor0SCovariantDerivative I M 0
        (LeviCivita (I := I) g) T b (X b)) m
  have hm : m = (fun i : Fin 0 => Fin.elim0 i) := by
    funext i; exact i.elim0
  subst hm
  rw [chartTensor0SCovariantDerivative_zero_apply
      (I := I) g α T X b (fun i : Fin 0 => Fin.elim0 i)]
  rw [tensor0SCovariantDerivative_apply_zero
      (I := I) (M := M) (LeviCivita (I := I) g) T b (X b)]
  calc
    tangentSpaceModelContinuousLinearEquiv
        (I := 𝓘(ℝ)) (Tensor0SSpace.eval (T b) (fun i => Fin.elim0 i))
        (mfderiv I 𝓘(ℝ)
          (fun b' : M => Tensor0SSpace.eval (T b') (fun i => Fin.elim0 i)) b (X b)) =
        tangentSpaceModelContinuousLinearEquiv
          (I := 𝓘(ℝ)) (scalarFn I M T b)
          (mfderiv I 𝓘(ℝ) (scalarFn I M T) b (X b)) :=
      mfderiv_section_zero_eq_scalarFn (I := I) (M := M) T b (X b)
    _ = mvfderiv (I := I) (scalarFn I M T) b (X b) :=
      (mvfderiv_apply_scalar (I := I) (scalarFn I M T) b (X b)).symm
    _ = Tensor0SSpace.eval
        ((tensor0Iso I M b).symm
          (mvfderiv (I := I) (scalarFn I M T) b (X b)))
        (fun i : Fin 0 => Fin.elim0 i) :=
      ((Tensor0SSpace.eval_eq _ _).trans
        (tensor0Iso_symm_apply_empty (I := I) (M := M) b
          (mvfderiv (I := I) (scalarFn I M T) b (X b)))).symm

end Connection
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/ChartTensorNabla/Agreement/ChartTensor0SCovariantDerivativeAgreement.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/ChartTensorNabla/Agreement/TensorSectionMDifferentiability.lean ======
section

open DifferentialGeometry.Geometry.Curvature


noncomputable section


open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff
open DifferentialGeometry.Tensor0SBundle


namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor0SNabla
open DifferentialGeometry.Tensor0SPartialEval

def TensorSectionMDiffAt (n : ℕ)
    (T : Π b : M, Tensor0SSpace n I b) (b : M) : Prop :=
  letI _h_top : TopologicalSpace (TotalSpace (Tensor0SModel n ℝ E)
      (fun x : M => Tensor0SSpace n I x)) :=
    tensor0SBundleTopology n
  MDifferentiableAt I (I.prod 𝓘(ℝ, Tensor0SModel n ℝ E))
    (fun b' : M => TotalSpace.mk' (Tensor0SModel n ℝ E)
      (E := fun x : M => Tensor0SSpace n I x) b' (T b')) b

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem differentiableAt_tensor0SChartE_pullback_of_mdifferentiableAt
    (n : ℕ) (α : M) (T : Π b : M, Tensor0SSpace n I b)
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (hT_at : TensorSectionMDiffAt (I := I) n T b) :
    DifferentiableAt ℝ
      (tensor0SChartESectionRepr (I := I) n α T ∘ (extChartAt I α).symm)
      (extChartAt I α b) := by
  classical
  let _h_top : TopologicalSpace (TotalSpace (Tensor0SModel n ℝ E)
      (fun x : M => Tensor0SSpace n I x)) :=
    tensor0SBundleTopology n
  let _h_fib : FiberBundle (Tensor0SModel n ℝ E)
      (fun x : M => Tensor0SSpace n I x) :=
    tensor0SBundleFiber n
  have hb_base_α : b ∈ (trivializationAt (Tensor0SModel n ℝ E)
      (fun y : M => Tensor0SSpace n I y) α).baseSet := by
    change b ∈ (trivializationAt E (TangentSpace I) α).baseSet
    exact chartLeviCivitaGoodSet_mem_baseSet (I := I) hb
  have hα_repr_diff : MDifferentiableAt I 𝓘(ℝ, Tensor0SModel n ℝ E)
      (fun b' : M =>
        ((trivializationAt (Tensor0SModel n ℝ E)
            (fun y : M => Tensor0SSpace n I y) α) ⟨b', T b'⟩).2) b :=
    (Trivialization.mdifferentiableAt_section_iff (IB := I)
      (e := trivializationAt (Tensor0SModel n ℝ E)
        (fun y : M => Tensor0SSpace n I y) α) T hb_base_α).mp hT_at
  have hα_repr_eq : ∀ {b' : M}, b' ∈ (trivializationAt (Tensor0SModel n ℝ E)
      (fun y : M => Tensor0SSpace n I y) α).baseSet →
      ((trivializationAt (Tensor0SModel n ℝ E)
          (fun y : M => Tensor0SSpace n I y) α) ⟨b', T b'⟩).2 =
        tensor0SChartESectionRepr (I := I) n α T b' := by
    intro b' hb'
    unfold tensor0SChartESectionRepr
    have hcoe := (trivializationAt (Tensor0SModel n ℝ E)
      (fun y : M => Tensor0SSpace n I y) α).coe_linearMapAt_of_mem (R := ℝ) hb'
    have happ := congrFun hcoe (T b')
    exact happ.symm
  have hbase_α_open : IsOpen ((trivializationAt (Tensor0SModel n ℝ E)
      (fun y : M => Tensor0SSpace n I y) α).baseSet) :=
    (trivializationAt (Tensor0SModel n ℝ E)
      (fun y : M => Tensor0SSpace n I y) α).open_baseSet
  have hbase_α_nhds : (trivializationAt (Tensor0SModel n ℝ E)
      (fun y : M => Tensor0SSpace n I y) α).baseSet ∈ 𝓝 b :=
    hbase_α_open.mem_nhds hb_base_α
  have h_funeq :
      tensor0SChartESectionRepr (I := I) n α T =ᶠ[𝓝 b]
      (fun b' : M =>
        ((trivializationAt (Tensor0SModel n ℝ E)
            (fun y : M => Tensor0SSpace n I y) α) ⟨b', T b'⟩).2) := by
    filter_upwards [hbase_α_nhds] with b' hb' using (hα_repr_eq hb').symm
  have hrepr_α_diff : MDifferentiableAt I 𝓘(ℝ, Tensor0SModel n ℝ E)
      (tensor0SChartESectionRepr (I := I) n α T) b :=
    hα_repr_diff.congr_of_eventuallyEq h_funeq
  have hb_source : b ∈ (chartAt H α).source :=
    chartLeviCivitaGoodSet_mem_chartAt_source (I := I) hb
  have hb_int : extChartAt I α b ∈ interior ((extChartAt I α).target : Set E) :=
    chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hb
  have hpb := mdifferentiableAt_iff_source_of_mem_source (I := I)
    (E' := Tensor0SModel n ℝ E) (I' := 𝓘(ℝ, Tensor0SModel n ℝ E)) (x := α)
    (f := tensor0SChartESectionRepr (I := I) n α T) hb_source
  have hwithin : MDifferentiableWithinAt 𝓘(ℝ, E) 𝓘(ℝ, Tensor0SModel n ℝ E)
      (tensor0SChartESectionRepr (I := I) n α T ∘ (extChartAt I α).symm)
      (range I) (extChartAt I α b) := hpb.mp hrepr_α_diff
  have htgt_subset : (extChartAt I α).target ⊆ range I :=
    extChartAt_target_subset_range α
  have hint_open : IsOpen (interior ((extChartAt I α).target : Set E)) :=
    isOpen_interior
  have hrange_nhds : range I ∈ 𝓝 (extChartAt I α b) :=
    Filter.mem_of_superset (hint_open.mem_nhds hb_int)
      (interior_subset.trans htgt_subset)
  rw [mdifferentiableWithinAt_iff_differentiableWithinAt] at hwithin
  exact hwithin.differentiableAt hrange_nhds

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem mdifferentiableAt_curriedSection_of_section
    (s : ℕ) (T : Π b : M, Tensor0SSpace (s + 1) I b) {b : M}
    (hT_at : TensorSectionMDiffAt (I := I) (s + 1) T b) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] Tensor0SModel s ℝ E))
      (fun b' : M => TotalSpace.mk' (E →L[ℝ] Tensor0SModel s ℝ E)
        (E := fun y : M => TangentSpace I y →L[ℝ] Tensor0SSpace s I y)
        b' (curriedSection I M T b')) b :=
  (mdifferentiableAt_curriedSection_iff_section (I := I) (M := M) T).mp hT_at

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem TensorSectionMDiffAt_partialEval
    (s : ℕ) (α : M)
    (T : Π b : M, Tensor0SSpace (s + 1) I b)
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (hT_at : TensorSectionMDiffAt (I := I) (s + 1) T b)
    (v : TangentSpace I b) :
    TensorSectionMDiffAt (I := I) s
      (tensor0SPartialEval I M T (chartParallelExtend (I := I) α b v)) b := by
  classical
  unfold TensorSectionMDiffAt
  let _h_top : TopologicalSpace (TotalSpace (Tensor0SModel s ℝ E)
      (fun x : M => Tensor0SSpace s I x)) :=
    tensor0SBundleTopology s
  have hY_at : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun b' : M => TotalSpace.mk' E
        (E := fun x : M => TangentSpace I x) b'
        (chartParallelExtend (I := I) α b v b')) b :=
    chartParallelExtend_mdifferentiableAt (I := I) α hb v
  have hCurried_at := mdifferentiableAt_curriedSection_of_section
    (I := I) (M := M) s T hT_at
  exact MDifferentiableAt.clm_bundle_apply (𝕜 := ℝ)
    (F₁ := E) (F₂ := Tensor0SModel s ℝ E)
    (E₁ := fun x : M => TangentSpace I x)
    (E₂ := fun x : M => Tensor0SSpace s I x)
    (IM := I) (IB := I)
    (b := id) (ϕ := fun b' : M => curriedSection I M T b')
    (v := fun b' : M => chartParallelExtend (I := I) α b v b')
    hCurried_at hY_at

end Connection
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/ChartTensorNabla/Agreement/TensorSectionMDifferentiability.lean ======
