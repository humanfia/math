-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/InnerProductSpace/ProperConeFace.lean, DifferentialGeometry/Geometry/Connection/AlongCurveAlternating.lean, DifferentialGeometry/Tensor/Alternating/Contraction.lean, DifferentialGeometry/Tensor/Alternating/ContractionSubbundle.lean, DifferentialGeometry/Geometry/Connection/ParallelTransport/Alternating.lean, DifferentialGeometry/Geometry/Connection/ParallelTransport/Cone/Invariant.lean, DifferentialGeometry/Geometry/Connection/ParallelTransport/Kernel.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Convex.ProperConeFace
import Submission.DG.Geometry.Connection.AlongCurve
import Submission.DG.Geometry.Connection.TensorNabla.Alternating
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic
import Submission.DG.Tensor.Alternating.Curry
import Submission.DG.Bundle.SmoothSubbundle.Kernel
import Submission.DG.Tensor.Alternating.Coordinates.Basis
import Submission.DG.Tensor.Alternating.Bundle.Defs
import Submission.DG.Geometry.Connection.LeviCivita.AlongCurve
import Submission.DG.Geometry.Connection.ParallelTransport.Construction.Endpoint
import Submission.DG.Geometry.Connection.ParallelTransport.SubbundleInvariance
import Submission.DG.Bundle.SmoothSubbundle.Range
import Submission.DG.Geometry.Metric.TensorInner.Fiber.MetricData

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/InnerProductSpace/ProperConeFace.lean ======
section


set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace DifferentialGeometry.Analysis.InnerProductSpace

noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

noncomputable def ProperCone.innerDualZeroFace
    (C : ProperCone ℝ E) (y : E) : ProperCone ℝ E :=
  DifferentialGeometry.Analysis.Convex.ProperCone.dualZeroFace C (innerSL ℝ y)

theorem ProperCone.innerDualZeroFace_eq_dualZeroFace
    (C : ProperCone ℝ E) (y : E) :
    ProperCone.innerDualZeroFace C y =
      DifferentialGeometry.Analysis.Convex.ProperCone.dualZeroFace C (innerSL ℝ y) :=
  rfl

@[simp]
theorem ProperCone.mem_innerDualZeroFace
    {C : ProperCone ℝ E} {x y : E} :
    x ∈ ProperCone.innerDualZeroFace C y ↔ x ∈ C ∧ ⟪x, y⟫ = 0 := by
  simp [ProperCone.innerDualZeroFace, real_inner_comm]

@[simp]
theorem ProperCone.innerDualZeroFace_zero (C : ProperCone ℝ E) :
    ProperCone.innerDualZeroFace C 0 = C := by
  ext x
  simp

theorem ProperCone.innerDualZeroFace_le
    (C : ProperCone ℝ E) (y : E) :
    ProperCone.innerDualZeroFace C y ≤ C := by
  intro x hx
  exact (ProperCone.mem_innerDualZeroFace.mp hx).1

theorem ProperCone.innerDualZeroFace_isExposed
    [CompleteSpace E]
    (C : ProperCone ℝ E) {y : E}
    (hy : y ∈ ProperCone.innerDual (C : Set E)) :
    IsExposed ℝ (C : Set E) (ProperCone.innerDualZeroFace C y : Set E) := by
  intro _
  refine ⟨-(innerSL ℝ y), Set.ext fun x ↦ ?_⟩
  constructor
  · intro hx
    obtain ⟨hxC, hxy⟩ := ProperCone.mem_innerDualZeroFace.mp hx
    refine ⟨hxC, fun z hz ↦ ?_⟩
    have hznonneg : 0 ≤ ⟪z, y⟫ := hy hz
    simp only [neg_apply, innerSL_apply_apply]
    rw [real_inner_comm z y, real_inner_comm x y, hxy]
    simpa using neg_nonpos.mpr hznonneg
  · rintro ⟨hxC, hxmax⟩
    have hxnonneg : 0 ≤ ⟪x, y⟫ := hy hxC
    have hxmax0 := hxmax 0 C.zero_mem
    have hxnonpos : ⟪x, y⟫ ≤ 0 := by
      simpa [real_inner_comm] using hxmax0
    exact ProperCone.mem_innerDualZeroFace.mpr
      ⟨hxC, le_antisymm hxnonpos hxnonneg⟩

theorem ProperCone.innerDualZeroFace_isExtreme
    [CompleteSpace E]
    (C : ProperCone ℝ E) {y : E}
    (hy : y ∈ ProperCone.innerDual (C : Set E)) :
    IsExtreme ℝ (C : Set E) (ProperCone.innerDualZeroFace C y : Set E) :=
  (ProperCone.innerDualZeroFace_isExposed C hy).isExtreme

@[simp]
theorem ProperCone.innerDualZeroFace_map_linearIsometryEquiv
    (C : ProperCone ℝ E) (e : E ≃ₗᵢ[ℝ] F) (y : E) :
    (ProperCone.innerDualZeroFace C y).map
        e.toContinuousLinearEquiv.toContinuousLinearMap =
      ProperCone.innerDualZeroFace
        (C.map e.toContinuousLinearEquiv.toContinuousLinearMap) (e y) := by
  apply ProperCone.ext
  intro z
  rw [ProperCone.mem_map_continuousLinearEquiv_iff]
  rw [ProperCone.mem_innerDualZeroFace]
  rw [ProperCone.mem_innerDualZeroFace]
  rw [ProperCone.mem_map_continuousLinearEquiv_iff]
  constructor
  · rintro ⟨hzC, hzy⟩
    refine ⟨hzC, ?_⟩
    have hinner : ⟪z, e y⟫ = ⟪e.symm z, y⟫ := by
      simpa using e.inner_map_map (e.symm z) y
    exact hinner.trans hzy
  · rintro ⟨hzC, hzy⟩
    refine ⟨hzC, ?_⟩
    have hinner : ⟪z, e y⟫ = ⟪e.symm z, y⟫ := by
      simpa using e.inner_map_map (e.symm z) y
    exact hinner.symm.trans hzy

end

end DifferentialGeometry.Analysis.InnerProductSpace
end
-- ====== end DifferentialGeometry/Analysis/InnerProductSpace/ProperConeFace.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/AlongCurveAlternating.lean ======
section


noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

omit [T2Space M] [FiniteDimensional ℝ F] in
private theorem alternating_trivialization_coord_apply
    (k : ℕ) (x₀ : M) (x : M)
    (hx : x ∈ (trivializationAt F V x₀).baseSet)
    (a : V x [⋀^Fin k]→L[ℝ] ℝ) (v : Fin k → F) :
    (trivializationAt (F [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial M ℝ)) x₀).continuousLinearMapAt ℝ x a v =
        a (fun i => (trivializationAt F V x₀).symmL ℝ x (v i)) := by
  have hxa : x ∈ (trivializationAt (F [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial M ℝ)) x₀).baseSet :=
    ⟨hx, mem_baseSet_trivializationAt ℝ (Bundle.Trivial M ℝ) x⟩
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hxa,
    FiberBundle.trivializationAt_continuousAlternatingMap_apply]
  simp [ContinuousAlternatingMap.inCoordinates, Function.comp_def]

omit [T2Space M] [FiniteDimensional ℝ F] in
private theorem alternating_trivialization_symm_apply
    (k : ℕ) (x₀ : M) {x : M}
    (hx : x ∈ (trivializationAt F V x₀).baseSet)
    (a : F [⋀^Fin k]→L[ℝ] ℝ) (v : Fin k → F) :
    (trivializationAt (F [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial M ℝ)) x₀).symmL ℝ x a (fun i => (trivializationAt F V x₀).symmL ℝ x (v i)) = a v := by
  rw [← alternating_trivialization_coord_apply k x₀ x hx]
  let ea := trivializationAt (F [⋀^Fin k]→L[ℝ] ℝ)
    (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial M ℝ)) x₀
  have hxa : x ∈ ea.baseSet := ⟨hx, mem_univ x⟩
  exact congrArg (fun b : F [⋀^Fin k]→L[ℝ] ℝ => b v)
    (ea.continuousLinearMapAt_symmL hxa a)

private instance alternatingModelFiniteDimensional (k : ℕ) :
    FiniteDimensional ℝ (F [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ F)).finiteDimensional_of_finite

private theorem connectionForm_alternating_apply
    (cov : CovariantDerivative I F V) (k : ℕ)
    (x₀ : M) {x : M} (hx : x ∈ (trivializationAt F V x₀).baseSet)
    (X : TangentSpace I x) (a : F [⋀^Fin k]→L[ℝ] ℝ) (v : Fin k → F) :
    (cov.alternating k).connectionForm
      (trivializationAt (F [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial M ℝ)) x₀)
          x X a v = -∑ i, a (Function.update v i (cov.connectionForm
            (trivializationAt F V x₀) x X (v i))) := by
  let e := trivializationAt F V x₀
  let ea := trivializationAt (F [⋀^Fin k]→L[ℝ] ℝ)
    (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial M ℝ)) x₀
  have hxa : x ∈ ea.baseSet :=
    ⟨hx, mem_baseSet_trivializationAt ℝ (Bundle.Trivial M ℝ) x⟩
  let τ := fun y => ea.symmL ℝ y a
  let Y := fun i y => e.symmL ℝ y (v i)
  have hτ : MDifferentiableAt I (I.prod 𝓘(ℝ, F [⋀^Fin k]→L[ℝ] ℝ))
      (fun y => (⟨y, τ y⟩ : TotalSpace (F [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial M ℝ)))) x := by
    rw [ea.mdifferentiableAt_section_iff I _ hxa]
    apply (mdifferentiableAt_const (c := a)).congr_of_eventuallyEq
    filter_upwards [ea.open_baseSet.mem_nhds hxa] with y hy
    rw [← ea.continuousLinearMapAt_apply_of_mem ℝ hy]
    exact ea.continuousLinearMapAt_symmL hy a
  have hY : ∀ i, MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => (⟨y, Y i y⟩ : TotalSpace F V)) x := by
    intro i
    rw [e.mdifferentiableAt_section_iff I _ hx]
    apply (mdifferentiableAt_const (c := v i)).congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hy]
    exact e.continuousLinearMapAt_symmL hy (v i)
  have heq : (fun y => τ y (fun i => Y i y)) =ᶠ[𝓝 x] fun _ => a v := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    exact alternating_trivialization_symm_apply k x₀ hy a v
  have hd : mvfderiv (I := I) (fun y => τ y (fun i => Y i y)) x X = 0 := by
    unfold mvfderiv
    rw [heq.mfderiv_eq, mfderiv_const]
    change (NormedSpace.fromTangentSpace _) 0 = 0
    exact map_zero _
  rw [connectionForm_apply _ _ hxa, alternating_trivialization_coord_apply k x₀ x hx]
  change cov.alternating k τ x X (fun i => Y i x) = _
  rw [alternating_apply_of_mdifferentiableAt cov k Y hτ hY X, hd, zero_sub]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [connectionForm_apply cov e hx]
  have hh := alternating_trivialization_coord_apply k x₀ x hx (τ x)
    (Function.update v i (e.continuousLinearMapAt ℝ x (cov (Y i) x X)))
  rw [show ea.continuousLinearMapAt ℝ x (τ x) = a from
    ea.continuousLinearMapAt_symmL hxa a] at hh
  rw [hh]
  congr 1
  funext j
  by_cases hj : j = i
  · subst j
    simp only [Function.update_self]
    exact (e.symmL_continuousLinearMapAt hx _).symm
  · simp only [Function.update_of_ne hj]
    rfl


omit [FiniteDimensional ℝ F] in
private theorem derivWithin_alternating_apply {k : ℕ}
    {a : ℝ → F [⋀^Fin k]→L[ℝ] ℝ} {z : Fin k → ℝ → F}
    {J : Set ℝ} {t : ℝ}
    (ha : DifferentiableWithinAt ℝ a J t)
    (hz : ∀ i, DifferentiableWithinAt ℝ (z i) J t)
    (hJ : UniqueDiffWithinAt ℝ J t) :
    derivWithin (fun s => a s (fun i => z i s)) J t =
      derivWithin a J t (fun i => z i t) +
        ∑ i, a t (Function.update (fun j => z j t) i (derivWithin (z i) J t)) := by
  simpa only [derivWithin] using
    fderivWithin_continuousAlternatingMap_apply_apply ha hz hJ (1 : ℝ)


private theorem derivAlongWithin_alternating_apply_of_uniqueDiffWithinAt
    (cov : CovariantDerivative I F V) (k : ℕ)
    (γ : ℝ → M) (a : ∀ s, V (γ s) [⋀^Fin k]→L[ℝ] ℝ)
    (Z : Fin k → ∀ s, V (γ s)) {J : Set ℝ} {t : ℝ}
    (ha : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F [⋀^Fin k]→L[ℝ] ℝ))
      (fun s => (⟨γ s, a s⟩ : TotalSpace (F [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial M ℝ)))) J t)
    (hZ : ∀ i, MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s, Z i s⟩ : TotalSpace F V)) J t)
    (hJ : UniqueDiffWithinAt ℝ J t) :
    (cov.alternating k).derivAlongWithin γ a J t (fun i => Z i t) =
      derivWithin (fun s => a s (fun i => Z i s)) J t -
        ∑ i, a t (Function.update (fun j => Z j t) i (cov.derivAlongWithin γ (Z i) J t)) := by
  have hc := fun X b v => connectionForm_alternating_apply cov k (γ t)
    (mem_baseSet_trivializationAt F V (γ t)) X b v
  let e := trivializationAt F V (γ t)
  let ea := trivializationAt (F [⋀^Fin k]→L[ℝ] ℝ)
    (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial M ℝ)) (γ t)
  have he : γ t ∈ e.baseSet := mem_baseSet_trivializationAt F V (γ t)
  have hea : γ t ∈ ea.baseSet := ⟨he, mem_univ _⟩
  let b := fun s => ea.continuousLinearMapAt ℝ (γ s) (a s)
  let z := fun i s => e.continuousLinearMapAt ℝ (γ s) (Z i s)
  have hpre : ∀ᶠ s in 𝓝[J] t, γ s ∈ e.baseSet :=
    ((mdifferentiableWithinAt_totalSpace I _).mp ha).1.continuousWithinAt
      (e.open_baseSet.mem_nhds he)
  have hb : DifferentiableWithinAt ℝ b J t := by
    have hh := ((mdifferentiableWithinAt_totalSpace I _).mp ha).2
    apply (mdifferentiableWithinAt_iff_differentiableWithinAt.mp hh).congr_of_eventuallyEq
    · filter_upwards [hpre] with s hs
      exact ea.continuousLinearMapAt_apply_of_mem ℝ ⟨hs, mem_univ _⟩ (a s)
    · exact ea.continuousLinearMapAt_apply_of_mem ℝ hea (a t)
  have hz : ∀ i, DifferentiableWithinAt ℝ (z i) J t := by
    intro i
    have hh := ((mdifferentiableWithinAt_totalSpace I _).mp (hZ i)).2
    apply (mdifferentiableWithinAt_iff_differentiableWithinAt.mp hh).congr_of_eventuallyEq
    · filter_upwards [hpre] with s hs
      exact e.continuousLinearMapAt_apply_of_mem ℝ hs (Z i s)
    · exact e.continuousLinearMapAt_apply_of_mem ℝ he (Z i t)
  have hvalue (s : ℝ) (hs : γ s ∈ e.baseSet) :
      b s (fun i => z i s) = a s (fun i => Z i s) := by
    rw [alternating_trivialization_coord_apply k (γ t) (γ s) hs]
    congr 1
    funext i
    exact e.symmL_continuousLinearMapAt hs (Z i s)
  have hscalar : (fun s => b s (fun i => z i s)) =ᶠ[𝓝[J] t]
      fun s => a s (fun i => Z i s) := by
    filter_upwards [hpre] with s hs
    exact hvalue s hs
  have hd := derivWithin_alternating_apply hb hz hJ
  rw [hscalar.derivWithin_eq (hvalue t he)] at hd
  have hda := (cov.alternating k).derivAlongWithin_coord ea hea ha
  have hdb := congrArg (fun c : F [⋀^Fin k]→L[ℝ] ℝ => c (fun i => z i t)) hda
  rw [alternating_trivialization_coord_apply k (γ t) (γ t) he] at hdb
  have hZval : (fun i => e.symmL ℝ (γ t) (z i t)) = (fun i => Z i t) := by
    funext i
    exact e.symmL_continuousLinearMapAt he (Z i t)
  rw [hZval] at hdb
  change (cov.alternating k).derivAlongWithin γ a J t (fun i => Z i t) =
    derivWithin b J t (fun i => z i t) +
      (cov.alternating k).connectionForm ea (γ t) _ (b t) (fun i => z i t) at hdb
  rw [hc] at hdb
  rw [hdb, hd]
  have hsummand (i : Fin k) :
      a t (Function.update (fun j => Z j t) i (cov.derivAlongWithin γ (Z i) J t)) =
        b t (Function.update (fun j => z j t) i (derivWithin (z i) J t)) +
          b t (Function.update (fun j => z j t) i
            (cov.connectionForm e (γ t)
              (mfderivWithin 𝓘(ℝ, ℝ) I γ J t ((NormedSpace.fromTangentSpace t).symm 1)) (z i t))) := by
    have hzi := cov.derivAlongWithin_coord e he (hZ i)
    have hcoord := alternating_trivialization_coord_apply k (γ t) (γ t) he (a t)
      (Function.update (fun j => z j t) i
        (e.continuousLinearMapAt ℝ (γ t) (cov.derivAlongWithin γ (Z i) J t)))
    have heq : (fun j => e.symmL ℝ (γ t)
        (Function.update (fun j => z j t) i
          (e.continuousLinearMapAt ℝ (γ t) (cov.derivAlongWithin γ (Z i) J t)) j)) =
        Function.update (fun j => Z j t) i (cov.derivAlongWithin γ (Z i) J t) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp only [Function.update_self]
        exact e.symmL_continuousLinearMapAt he _
      · simp only [Function.update_of_ne hj]
        exact e.symmL_continuousLinearMapAt he _
    rw [heq] at hcoord
    rw [← hcoord, hzi]
    exact (b t).map_update_add (fun j => z j t) i _ _
  simp_rw [hsummand]
  rw [Finset.sum_add_distrib]
  ring


theorem derivAlongWithin_alternating_apply
    (cov : CovariantDerivative I F V) (k : ℕ)
    (γ : ℝ → M) (a : ∀ s, V (γ s) [⋀^Fin k]→L[ℝ] ℝ)
    (Z : Fin k → ∀ s, V (γ s)) {J : Set ℝ} {t : ℝ}
    (ha : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F [⋀^Fin k]→L[ℝ] ℝ))
      (fun s => (⟨γ s, a s⟩ : TotalSpace (F [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial M ℝ)))) J t)
    (hZ : ∀ i, MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s, Z i s⟩ : TotalSpace F V)) J t) :
    (cov.alternating k).derivAlongWithin γ a J t (fun i => Z i t) =
      derivWithin (fun s => a s (fun i => Z i s)) J t -
        ∑ i, a t (Function.update (fun j => Z j t) i (cov.derivAlongWithin γ (Z i) J t)) := by
  by_cases hJ : UniqueDiffWithinAt ℝ J t
  · exact derivAlongWithin_alternating_apply_of_uniqueDiffWithinAt cov k γ a Z ha hZ hJ
  · rw [(cov.alternating k).derivAlongWithin_eq_zero_of_not_uniqueDiffWithinAt γ a hJ,
      derivWithin_zero_of_not_uniqueDiffWithinAt hJ]
    simp_rw [cov.derivAlongWithin_eq_zero_of_not_uniqueDiffWithinAt γ _ hJ]
    have hsum : ∑ i, a t (Function.update (fun j => Z j t) i 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact (a t).map_coord_zero i (Function.update_self _ _ _)
    rw [hsum, sub_zero]
    rfl


private theorem derivAlongWithin_congrLeft_eq_zero_of_mdifferentiable
    {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (cov : CovariantDerivative I F V) (k : ℕ) (γ : ℝ → M)
    (T : ∀ s, F₀ ≃L[ℝ] V (γ s)) (a : F₀ [⋀^Fin k]→L[ℝ] ℝ)
    {J : Set ℝ} {t : ℝ}
    (hT : ∀ v, MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s, T s v⟩ : TotalSpace F V)) J t)
    (hpar : ∀ v, cov.derivAlongWithin γ (fun s => T s v) J t = 0)
    (ha : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F [⋀^Fin k]→L[ℝ] ℝ))
      (fun s => (⟨γ s, (T s).continuousAlternatingMapCongrLeft a⟩ :
        TotalSpace (F [⋀^Fin k]→L[ℝ] ℝ)
          (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial M ℝ)))) J t) :
    (cov.alternating k).derivAlongWithin γ
      (fun s => (T s).continuousAlternatingMapCongrLeft a) J t = 0 := by
  ext v
  change _ = (0 : ℝ)
  let w := fun i => (T t).symm (v i)
  have hv : (fun i => T t (w i)) = v := by
    funext i
    exact (T t).apply_symm_apply (v i)
  have h := derivAlongWithin_alternating_apply cov k γ
    (fun s => (T s).continuousAlternatingMapCongrLeft a)
    (fun i s => T s (w i)) ha (fun i => hT (w i))
  have hconst : (fun s => (T s).continuousAlternatingMapCongrLeft a
      (fun i => T s (w i))) = fun _ => a w := by
    funext s
    simp [ContinuousLinearEquiv.continuousAlternatingMapCongrLeft_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def]
  rw [hconst, hv] at h
  have hdconst : derivWithin (fun _ : ℝ => a w) J t = 0 := by
    exact congrFun (derivWithin_const (𝕜 := ℝ) (c := a w) (s := J)) t
  rw [hdconst] at h
  simp only [hpar] at h
  have hsum : ∑ i, (T t).continuousAlternatingMapCongrLeft a
      (Function.update v i (0 : V (γ t))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact ((T t).continuousAlternatingMapCongrLeft a).map_coord_zero i
      (Function.update_self _ _ _)
  simpa only [hsum, sub_zero] using h


theorem derivAlongWithin_alternating_congrLeft_eq_zero
    {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (cov : CovariantDerivative I F V) (k : ℕ) (γ : ℝ → M)
    (T : ∀ s, F₀ ≃L[ℝ] V (γ s)) (a : F₀ [⋀^Fin k]→L[ℝ] ℝ)
    {J : Set ℝ} {t : ℝ}
    (hT : ∀ v, MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s, T s v⟩ : TotalSpace F V)) J t)
    (hpar : ∀ v, cov.derivAlongWithin γ (fun s => T s v) J t = 0) :
    (cov.alternating k).derivAlongWithin γ
      (fun s => (T s).continuousAlternatingMapCongrLeft a) J t = 0 := by
  exact derivAlongWithin_congrLeft_eq_zero_of_mdifferentiable cov k γ T a hT hpar
    (mdifferentiableWithinAt_alternating_congrLeft_of_pointwise k γ T a hT)

end CovariantDerivative
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/AlongCurveAlternating.lean ======

-- ====== begin DifferentialGeometry/Tensor/Alternating/Contraction.lean ======
section


noncomputable section

open scoped BigOperators

namespace AlternatingMap

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def contractionAnnihilator
    (K : Submodule ℝ (E [⋀^Fin 2]→ₗ[ℝ] ℝ)) : Submodule ℝ E where
  carrier := {v | ∀ ω ∈ K, ω.curryLeft v = 0}
  zero_mem' := by
    intro ω hω
    simp
  add_mem' := by
    intro v w hv hw ω hω
    rw [map_add, hv ω hω, hw ω hω, add_zero]
  smul_mem' := by
    intro c v hv ω hω
    rw [map_smul, hv ω hω, smul_zero]

theorem mem_contractionAnnihilator_iff
    (K : Submodule ℝ (E [⋀^Fin 2]→ₗ[ℝ] ℝ)) (v : E) :
    v ∈ contractionAnnihilator K ↔ ∀ ω ∈ K, ω.curryLeft v = 0 :=
  Iff.rfl

theorem contractionAnnihilator_span_singleton
    (ω : E [⋀^Fin 2]→ₗ[ℝ] ℝ) :
    contractionAnnihilator (Submodule.span ℝ {ω}) = ω.curryLeft.ker := by
  apply le_antisymm
  · intro v hv
    exact LinearMap.mem_ker.mpr
      (hv ω (Submodule.subset_span (Set.mem_singleton ω)))
  · intro v hv ω' hω'
    let ev : (E [⋀^Fin 2]→ₗ[ℝ] ℝ) →ₗ[ℝ] (E [⋀^Fin 1]→ₗ[ℝ] ℝ) :=
      { toFun := fun η => η.curryLeft v
        map_add' := by
          intro η₁ η₂
          simp [AlternatingMap.curryLeft_add]
        map_smul' := by
          intro c η
          simp [AlternatingMap.curryLeft_smul] }
    have hspan : Submodule.span ℝ {ω} ≤ ev.ker := by
      rw [Submodule.span_le]
      intro η hη
      rw [Set.mem_singleton_iff.mp hη]
      exact LinearMap.mem_ker.mpr hv
    change ω'.curryLeft v = 0
    exact LinearMap.mem_ker.mp (hspan hω')

theorem contractionAnnihilator_eq_curryLeft_ker_of_finrank_eq_one
    (K : Submodule ℝ (E [⋀^Fin 2]→ₗ[ℝ] ℝ))
    (hK : Module.finrank ℝ K = 1) :
    ∃ ω, ω ≠ 0 ∧ K = Submodule.span ℝ {ω} ∧
      contractionAnnihilator K = ω.curryLeft.ker := by
  let _ : FiniteDimensional ℝ K := FiniteDimensional.of_finrank_eq_succ hK
  have hKne : K ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hK
    omega
  obtain ⟨ω, hωK, hω⟩ := K.ne_bot_iff.mp hKne
  have hspan : K = Submodule.span ℝ {ω} := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · exact (Submodule.span_singleton_le_iff_mem ω K).mpr hωK
    · rw [finrank_span_singleton hω, hK]
  refine ⟨ω, hω, hspan, ?_⟩
  rw [hspan]
  exact contractionAnnihilator_span_singleton ω

private lemma skew_two (ω : E [⋀^Fin 2]→ₗ[ℝ] ℝ) (u v : E) : ω ![v, u] = -ω ![u, v] := by
  simpa using ω.map_swap (v := ![u, v]) (i := (0 : Fin 2)) (j := 1) (by decide)

private lemma diag_two (ω : E [⋀^Fin 2]→ₗ[ℝ] ℝ) (u : E) : ω ![u, u] = 0 := by
  exact ω.map_eq_zero_of_eq ![u, u] rfl (i := (0 : Fin 2)) (j := 1) (by decide)

private lemma basis_zero_of_coeff (ω : E [⋀^Fin 2]→ₗ[ℝ] ℝ) (B : Module.Basis (Fin 3) ℝ E)
    (h : ∀ i j : Fin 3, ω ![B i, B j] = 0) : ω = 0 := by
  apply Module.Basis.ext_alternating B
  intro v hv
  have h' := h (v 0) (v 1)
  have hv' : (fun i => B (v i)) = ![B (v 0), B (v 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [hv']
  exact h'

private lemma kernel_vec (ω : E [⋀^Fin 2]→ₗ[ℝ] ℝ) (B : Module.Basis (Fin 3) ℝ E) :
    ω.curryLeft (ω ![B 1, B 2] • B 0 + ω ![B 2, B 0] • B 1 + ω ![B 0, B 1] • B 2) = 0 := by
  have h00 := diag_two ω (B 0)
  have h11 := diag_two ω (B 1)
  have h22 := diag_two ω (B 2)
  have h10 := skew_two ω (B 0) (B 1)
  have h20 := skew_two ω (B 0) (B 2)
  have h21 := skew_two ω (B 1) (B 2)
  apply Module.Basis.ext_alternating B
  intro v hv
  have hv' : v = ![v 0] := by
    funext i
    fin_cases i
    rfl
  rw [hv']
  have hv0 : v 0 = 0 ∨ v 0 = 1 ∨ v 0 = 2 := by omega
  rcases hv0 with hv0 | hv0 | hv0 <;> rw [hv0] at hv' <;> rw [hv']
  all_goals simp only [AlternatingMap.curryLeft_apply_apply, AlternatingMap.zero_apply]
  · have hargs : Matrix.vecCons
        (ω ![B 1, B 2] • B 0 + ω ![B 2, B 0] • B 1 + ω ![B 0, B 1] • B 2)
        (fun i => B (![![0] 0] i)) =
        ![ω ![B 1, B 2] • B 0 + ω ![B 2, B 0] • B 1 + ω ![B 0, B 1] • B 2,
          B 0] := by
      funext i
      fin_cases i <;> rfl
    rw [hargs]
    change ω (Matrix.vecCons
      (ω ![B 1, B 2] • B 0 + ω ![B 2, B 0] • B 1 + ω ![B 0, B 1] • B 2) ![B 0]) = 0
    rw [ω.map_vecCons_add, ω.map_vecCons_add, ω.map_vecCons_smul,
      ω.map_vecCons_smul, ω.map_vecCons_smul]
    simp only [h00, h10, h20, smul_eq_mul]
    ring
  · have hargs : Matrix.vecCons
        (ω ![B 1, B 2] • B 0 + ω ![B 2, B 0] • B 1 + ω ![B 0, B 1] • B 2)
        (fun i => B (![![1] 0] i)) =
        ![ω ![B 1, B 2] • B 0 + ω ![B 2, B 0] • B 1 + ω ![B 0, B 1] • B 2,
          B 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hargs]
    change ω (Matrix.vecCons
      (ω ![B 1, B 2] • B 0 + ω ![B 2, B 0] • B 1 + ω ![B 0, B 1] • B 2) ![B 1]) = 0
    rw [ω.map_vecCons_add, ω.map_vecCons_add, ω.map_vecCons_smul,
      ω.map_vecCons_smul, ω.map_vecCons_smul]
    simp only [h11, h21, smul_eq_mul]
    ring
  · have hargs : Matrix.vecCons
        (ω ![B 1, B 2] • B 0 + ω ![B 2, B 0] • B 1 + ω ![B 0, B 1] • B 2)
        (fun i => B (![![2] 0] i)) =
        ![ω ![B 1, B 2] • B 0 + ω ![B 2, B 0] • B 1 + ω ![B 0, B 1] • B 2,
          B 2] := by
      funext i
      fin_cases i <;> rfl
    rw [hargs]
    change ω (Matrix.vecCons
      (ω ![B 1, B 2] • B 0 + ω ![B 2, B 0] • B 1 + ω ![B 0, B 1] • B 2) ![B 2]) = 0
    rw [ω.map_vecCons_add, ω.map_vecCons_add, ω.map_vecCons_smul,
      ω.map_vecCons_smul, ω.map_vecCons_smul]
    simp only [h22, h20, smul_eq_mul]
    ring

theorem finrank_ker_curryLeft_eq_one [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 3)
    {ω : E [⋀^Fin 2]→ₗ[ℝ] ℝ} (hω : ω ≠ 0) :
    Module.finrank ℝ ω.curryLeft.ker = 1 := by
  let B := Module.finBasisOfFinrankEq ℝ E hE
  have hω' : ¬ ∀ z : Fin 2 → E, ω z = 0 := by
    intro hz
    apply hω
    ext z
    exact hz z
  obtain ⟨z, hz⟩ := Classical.not_forall.mp hω'
  let u := z 0
  let v := z 1
  have hz' : z = ![u, v] := by
    funext i
    fin_cases i <;> rfl
  have huv : ω ![u, v] ≠ 0 := by simpa [hz'] using hz
  have hlin : LinearIndependent ℝ (fun i : Fin 2 => ω.curryLeft (![u, v] i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    · have hc' := congrArg (fun α : E [⋀^Fin 1]→ₗ[ℝ] ℝ => α ![v]) hc
      simp only [Fin.sum_univ_two, AlternatingMap.add_apply, AlternatingMap.smul_apply,
        AlternatingMap.zero_apply, AlternatingMap.curryLeft_apply_apply] at hc'
      have hvv := diag_two ω v
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hvv, smul_eq_mul, mul_zero,
        add_zero] at hc'
      exact (mul_eq_zero.mp hc').resolve_right huv
    · have hc' := congrArg (fun α : E [⋀^Fin 1]→ₗ[ℝ] ℝ => α ![u]) hc
      simp only [Fin.sum_univ_two, AlternatingMap.add_apply, AlternatingMap.smul_apply,
        AlternatingMap.zero_apply, AlternatingMap.curryLeft_apply_apply] at hc'
      have huu := diag_two ω u
      have hvu := skew_two ω u v
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, huu, hvu, smul_eq_mul, mul_zero,
        zero_add] at hc'
      exact (mul_eq_zero.mp hc').resolve_right (neg_ne_zero.mpr huv)
  let g : Fin 2 → ω.curryLeft.range :=
    fun i => ⟨ω.curryLeft (![u, v] i), ⟨![u, v] i, rfl⟩⟩
  have hg : LinearIndependent ℝ g := by
    apply LinearIndependent.of_comp (ω.curryLeft.range.subtype)
    simpa [g, Function.comp_def] using hlin
  have hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range g)) = 2 := by
    simpa using finrank_span_eq_card hg
  have hmono : Module.finrank ℝ (Submodule.span ℝ (Set.range g)) ≤
      Module.finrank ℝ (ω.curryLeft.range : Type _) :=
    (Submodule.span ℝ (Set.range g)).finrank_le
  have hrange : 2 ≤ Module.finrank ℝ ω.curryLeft.range := by omega
  have hker : ω.curryLeft.ker ≠ ⊥ := by
    intro hbot
    let w := ω ![B 1, B 2] • B 0 + ω ![B 2, B 0] • B 1 + ω ![B 0, B 1] • B 2
    have hwker : w ∈ ω.curryLeft.ker := by
      rw [LinearMap.mem_ker]
      exact kernel_vec ω B
    have hwzero : w = 0 := by
      have : w ∈ (⊥ : Submodule ℝ E) := hbot ▸ hwker
      simpa using this
    have hc0 := congrArg (fun x : E => B.repr x 0) hwzero
    have hc1 := congrArg (fun x : E => B.repr x 1) hwzero
    have hc2 := congrArg (fun x : E => B.repr x 2) hwzero
    have h12 : ω ![B 1, B 2] = 0 := by
      simpa [w, B.repr_self_apply] using hc0
    have h20 : ω ![B 2, B 0] = 0 := by
      simpa [w, B.repr_self_apply] using hc1
    have h01 : ω ![B 0, B 1] = 0 := by
      simpa [w, B.repr_self_apply] using hc2
    apply hω
    apply basis_zero_of_coeff ω B
    intro i j
    fin_cases i <;> fin_cases j
    all_goals simp [diag_two, skew_two, h12, h20, h01]
  have hsum := ω.curryLeft.finrank_range_add_finrank_ker
  have hker_pos : 1 ≤ Module.finrank ℝ (ω.curryLeft.ker : Type _) :=
    (Submodule.one_le_finrank_iff).2 hker
  rw [hE] at hsum
  omega

theorem finrank_contractionAnnihilator_eq_one [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 3)
    (K : Submodule ℝ (E [⋀^Fin 2]→ₗ[ℝ] ℝ))
    (hK : Module.finrank ℝ K = 1) :
    Module.finrank ℝ (contractionAnnihilator K) = 1 := by
  obtain ⟨ω, hω, _, hann⟩ :=
    contractionAnnihilator_eq_curryLeft_ker_of_finrank_eq_one K hK
  rw [hann]
  exact finrank_ker_curryLeft_eq_one hE hω

theorem map_ker_curryLeft_compLinearEquiv
    {F : Type*} [AddCommGroup F] [Module ℝ F]
    (ω : E [⋀^Fin 2]→ₗ[ℝ] ℝ) (e : F ≃ₗ[ℝ] E) :
    Submodule.map e.toLinearMap (ω.compLinearMap e.toLinearMap).curryLeft.ker =
      ω.curryLeft.ker := by
  apply le_antisymm
  · rintro y ⟨x, hx, rfl⟩
    have hx0 : (ω.compLinearMap e.toLinearMap).curryLeft x = 0 := hx
    apply LinearMap.mem_ker.mpr
    apply AlternatingMap.ext
    intro z
    have hz := congrArg (fun α : F [⋀^Fin 1]→ₗ[ℝ] ℝ =>
      α (fun i : Fin 1 => e.symm (z i))) hx0
    simpa [AlternatingMap.curryLeft_compLinearMap] using hz
  · intro y hy
    refine ⟨e.symm y, ?_, ?_⟩
    · have hy0 : ω.curryLeft y = 0 := hy
      apply LinearMap.mem_ker.mpr
      apply AlternatingMap.ext
      intro z
      have hzy := congrArg (fun α : E [⋀^Fin 1]→ₗ[ℝ] ℝ =>
        α (fun i : Fin 1 => e (z i))) hy0
      simpa [AlternatingMap.curryLeft_compLinearMap] using hzy
    · simp

theorem ker_curryLeft_smul_eq (ω : E [⋀^Fin 2]→ₗ[ℝ] ℝ) {c : ℝ} (hc : c ≠ 0) :
    (c • ω).curryLeft.ker = ω.curryLeft.ker := by
  apply le_antisymm
  · intro v hv
    have hv' : (c • ω).curryLeft v = 0 := hv
    have hmul : c • ω.curryLeft v = 0 := by
      simpa [AlternatingMap.curryLeft_smul] using hv'
    have : ω.curryLeft v = 0 := by
      exact (smul_eq_zero.mp hmul).resolve_left hc
    exact this
  · intro v hv
    have hv' : ω.curryLeft v = 0 := hv
    have hmul : c • ω.curryLeft v = 0 := by simp [hv']
    simpa [AlternatingMap.curryLeft_smul] using hmul

theorem map_contractionAnnihilator_compLinearEquiv
    {F : Type*} [AddCommGroup F] [Module ℝ F]
    (K : Submodule ℝ (E [⋀^Fin 2]→ₗ[ℝ] ℝ)) (e : F ≃ₗ[ℝ] E) :
    Submodule.map e.toLinearMap
        (contractionAnnihilator
          (Submodule.map
            (AlternatingMap.domLCongr ℝ ℝ (Fin 2) ℝ e.symm).toLinearMap K)) =
      contractionAnnihilator K := by
  let e₂ := AlternatingMap.domLCongr ℝ ℝ (Fin 2) ℝ e.symm
  apply le_antisymm
  · rintro y ⟨x, hx, rfl⟩
    intro ω hω
    have hpull : e₂ ω ∈ Submodule.map e₂.toLinearMap K := ⟨ω, hω, rfl⟩
    have hx0 := hx (e₂ ω) hpull
    apply AlternatingMap.ext
    intro z
    have hz := congrArg
      (fun α : F [⋀^Fin 1]→ₗ[ℝ] ℝ => α (fun i => e.symm (z i))) hx0
    simpa [e₂, AlternatingMap.curryLeft_compLinearMap] using hz
  · intro y hy
    refine ⟨e.symm y, ?_, by simp⟩
    intro η hη
    rcases hη with ⟨ω, hω, rfl⟩
    apply AlternatingMap.ext
    intro z
    have hy0 := hy ω hω
    have hz := congrArg
      (fun α : E [⋀^Fin 1]→ₗ[ℝ] ℝ => α (fun i => e (z i))) hy0
    simpa [e₂, AlternatingMap.curryLeft_compLinearMap] using hz

end AlternatingMap

namespace ContinuousAlternatingMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def contractionAnnihilator
    (K : Submodule ℝ (E [⋀^Fin 2]→L[ℝ] ℝ)) : Submodule ℝ E :=
  AlternatingMap.contractionAnnihilator
    (Submodule.map (toAlternatingMapLinear (R := ℝ)) K)

theorem mem_contractionAnnihilator_iff
    {K : Submodule ℝ (E [⋀^Fin 2]→L[ℝ] ℝ)} {v : E} :
    v ∈ contractionAnnihilator K ↔
      ∀ ω ∈ K, ω.curryLeft v = 0 := by
  constructor
  · intro hv ω hω
    apply toAlternatingMap_injective
    exact hv ω.toAlternatingMap ⟨ω, hω, rfl⟩
  · intro hv ω hω
    rcases hω with ⟨η, hη, rfl⟩
    simpa using congrArg toAlternatingMap (hv η hη)

theorem contractionAnnihilator_span_singleton
    (ω : E [⋀^Fin 2]→L[ℝ] ℝ) :
    contractionAnnihilator (Submodule.span ℝ {ω}) = ω.curryLeft.ker := by
  rw [contractionAnnihilator]
  have hmap :
      Submodule.map (toAlternatingMapLinear (R := ℝ))
          (Submodule.span ℝ {ω}) =
        Submodule.span ℝ {ω.toAlternatingMap} := by
    rw [Submodule.map_span]
    congr 1
    ext η
    simp
  rw [hmap, AlternatingMap.contractionAnnihilator_span_singleton]
  ext v
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro hv
    apply toAlternatingMap_injective
    simpa using hv
  · intro hv
    simpa using congrArg toAlternatingMap hv

theorem finrank_contractionAnnihilator_eq_one [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 3)
    (K : Submodule ℝ (E [⋀^Fin 2]→L[ℝ] ℝ))
    (hK : Module.finrank ℝ K = 1) :
    Module.finrank ℝ (contractionAnnihilator K) = 1 := by
  rw [contractionAnnihilator]
  apply AlternatingMap.finrank_contractionAnnihilator_eq_one hE
  rw [← hK]
  exact (Submodule.equivMapOfInjective
    (toAlternatingMapLinear (R := ℝ)) toAlternatingMap_injective K).finrank_eq.symm

theorem map_contractionAnnihilator_compContinuousLinearEquiv
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Submodule ℝ (E [⋀^Fin 2]→L[ℝ] ℝ)) (e : F ≃L[ℝ] E) :
    Submodule.map e.toLinearMap
        (contractionAnnihilator
          (Submodule.map
            (e.symm.continuousAlternatingMapCongrLeft (ι := Fin 2)).toLinearMap K)) =
      contractionAnnihilator K := by
  let e₂ : (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ] (F [⋀^Fin 2]→L[ℝ] ℝ) :=
    e.symm.continuousAlternatingMapCongrLeft (ι := Fin 2)
  apply le_antisymm
  · rintro y ⟨x, hx, rfl⟩
    rw [mem_contractionAnnihilator_iff]
    intro ω hω
    have hpull : e₂ ω ∈ Submodule.map e₂.toLinearMap K := ⟨ω, hω, rfl⟩
    have hx0 := (mem_contractionAnnihilator_iff.mp hx) (e₂ ω) hpull
    apply ContinuousAlternatingMap.ext
    intro z
    have hz := congrArg
      (fun α : F [⋀^Fin 1]→L[ℝ] ℝ => α (fun i : Fin 1 => e.symm (z i))) hx0
    have htail : (⇑e ∘ fun i : Fin 1 => e.symm (z i)) = z := by
      funext i
      simp
    simpa [e₂, ContinuousAlternatingMap.curryLeft_compContinuousLinearMap,
      htail] using hz
  · intro y hy
    refine ⟨e.symm y, ?_, by simp⟩
    apply mem_contractionAnnihilator_iff.mpr
    intro η hη
    rcases hη with ⟨ω, hω, rfl⟩
    apply ContinuousAlternatingMap.ext
    intro z
    have hy0 := (mem_contractionAnnihilator_iff.mp hy) ω hω
    have hz := congrArg
      (fun α : E [⋀^Fin 1]→L[ℝ] ℝ => α (fun i : Fin 1 => e (z i))) hy0
    simpa [e₂, ContinuousAlternatingMap.curryLeft_compContinuousLinearMap,
      Function.comp_def] using hz

theorem map_contractionAnnihilator_of_map_eq
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Submodule ℝ (E [⋀^Fin 2]→L[ℝ] ℝ))
    (L : Submodule ℝ (F [⋀^Fin 2]→L[ℝ] ℝ)) (e : E ≃L[ℝ] F)
    (h : Submodule.map
      (e.continuousAlternatingMapCongrLeft (ι := Fin 2)).toLinearMap K = L) :
    Submodule.map e.toLinearMap (contractionAnnihilator K) =
      contractionAnnihilator L := by
  have hback :
      Submodule.map
          (e.symm.continuousAlternatingMapCongrLeft (ι := Fin 2)).toLinearMap L = K := by
    let e₂ : (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ] (F [⋀^Fin 2]→L[ℝ] ℝ) :=
      e.continuousAlternatingMapCongrLeft (ι := Fin 2)
    exact (Submodule.map_symm_eq_iff e₂.toLinearEquiv).2 h
  rw [← hback]
  exact map_contractionAnnihilator_compContinuousLinearEquiv L e

end ContinuousAlternatingMap
end
end
-- ====== end DifferentialGeometry/Tensor/Alternating/Contraction.lean ======

-- ====== begin DifferentialGeometry/Tensor/Alternating/ContractionSubbundle.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace ContinuousAlternatingMap

universe uE uH uM uF uV

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {V : M → Type uV} [∀ x, NormedAddCommGroup (V x)]
variable [∀ x, NormedSpace ℝ (V x)]
variable [totalSpaceTopology : TopologicalSpace (TotalSpace F V)]
variable [fiberBundle : FiberBundle F V]
variable [vectorBundle : VectorBundle ℝ F V]
variable [smoothVectorBundle : ContMDiffVectorBundle ∞ F V I]

noncomputable local instance contractionCurryTopology :
    TopologicalSpace (TotalSpace
      (F →L[ℝ] F [⋀^Fin 1]→L[ℝ] ℝ)
      (fun x : M => V x →L[ℝ] V x [⋀^Fin 1]→L[ℝ] ℝ)) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    F V (F [⋀^Fin 1]→L[ℝ] ℝ)
      (fun x : M => V x [⋀^Fin 1]→L[ℝ] ℝ)

noncomputable local instance contractionCurryFiber :
    FiberBundle (F →L[ℝ] F [⋀^Fin 1]→L[ℝ] ℝ)
      (fun x : M => V x →L[ℝ] V x [⋀^Fin 1]→L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
    F V (F [⋀^Fin 1]→L[ℝ] ℝ)
      (fun x : M => V x [⋀^Fin 1]→L[ℝ] ℝ)

private theorem exists_smooth_contractionAnnihilator_of_local_curry
    (hF : Module.finrank ℝ F = 3)
    (K : ∀ x : M,
      Submodule ℝ (V x [⋀^Fin 2]→L[ℝ] ℝ))
    (hK : ∀ x, Module.finrank ℝ (K x) = 1)
    (hlocal : ∀ x₀, ∃ W : Set M,
      ∃ form : (x : M) → V x [⋀^Fin 2]→L[ℝ] ℝ,
      IsOpen W ∧ x₀ ∈ W ∧
      ContMDiffOn I (I.prod
        𝓘(ℝ, F →L[ℝ] F [⋀^Fin 1]→L[ℝ] ℝ)) ∞
        (fun x => TotalSpace.mk'
          (F →L[ℝ] F [⋀^Fin 1]→L[ℝ] ℝ) x (form x).curryLeft) W ∧
      ∀ x ∈ W, K x = Submodule.span ℝ {form x}) :
    ∃ S : ContMDiffVectorSubbundle
        (I := I) (F := F) (V := V) (n := (∞ : WithTop ℕ∞)),
      S.rank = 1 ∧
      ∀ x, S.fiber x = contractionAnnihilator (K x) := by
  let basis := Module.finBasis ℝ F
  let _ : FiniteDimensional ℝ (F [⋀^Fin 1]→L[ℝ] ℝ) :=
    (elementaryCovectorBasis (k := 1) basis).finiteDimensional_of_finite
  apply ContMDiffVectorSubbundle.exists_smooth_subbundle_of_locally_eq_kernel
    (F₂ := F [⋀^Fin 1]→L[ℝ] ℝ)
    (V₂ := fun x : M => V x [⋀^Fin 1]→L[ℝ] ℝ)
    (fun x => contractionAnnihilator (K x)) 1
  intro x₀
  obtain ⟨W, form, hW, hx₀W, hform, hspan⟩ := hlocal x₀
  let A : ∀ x : M, V x →L[ℝ] V x [⋀^Fin 1]→L[ℝ] ℝ :=
    fun x => (form x).curryLeft
  refine ⟨W, A, hW, hx₀W, ?_, ?_, ?_⟩
  · simpa [A] using hform
  · intro x hx
    let e := (trivializationAt F V x).linearEquivAt ℝ x
      (mem_baseSet_trivializationAt F V x)
    let _ : FiniteDimensional ℝ (V x) :=
      FiniteDimensional.of_injective e.toLinearMap e.injective
    have hV : Module.finrank ℝ (V x) = 3 := e.finrank_eq.trans hF
    rw [← contractionAnnihilator_span_singleton (form x), ← hspan x hx]
    exact finrank_contractionAnnihilator_eq_one hV (K x) (hK x)
  · intro x hx
    rw [hspan x hx, contractionAnnihilator_span_singleton]

theorem exists_smooth_contractionAnnihilator
    (hF : Module.finrank ℝ F = 3)
    (K : ContMDiffVectorSubbundle
      (I := I) (F := F [⋀^Fin 2]→L[ℝ] ℝ)
      (V := fun x => V x [⋀^Fin 2]→L[ℝ] ℝ) (n := (∞ : WithTop ℕ∞)))
    (hK : K.rank = 1) :
    ∃ S : ContMDiffVectorSubbundle
        (I := I) (F := F) (V := V) (n := (∞ : WithTop ℕ∞)),
      S.rank = 1 ∧
      ∀ x, S.fiber x = contractionAnnihilator (K.fiber x) := by
  apply exists_smooth_contractionAnnihilator_of_local_curry hF K.fiber
  · intro x
    rw [K.finrank_fiber, hK]
  · intro x₀
    obtain ⟨W, s, hW, hx₀W, hs⟩ := K.exists_frame x₀
    let i₀ : Fin K.rank := ⟨0, by omega⟩
    refine ⟨W, fun x => s i₀ x, hW, hx₀W, ?_, ?_⟩
    · exact contMDiffOn_curryLeft (form := fun x => s i₀ x) (hs.contMDiffOn i₀)
    · intro x hx
      have hrange_s : Set.range (s · x) = {s i₀ x} := by
        ext form
        constructor
        · rintro ⟨i, rfl⟩
          have hi : i = i₀ := by
            apply Fin.ext
            omega
          subst i
          exact Set.mem_singleton _
        · intro hform
          have hform' : form = s i₀ x := by simpa using hform
          exact ⟨i₀, hform'.symm⟩
      rw [← hs.spans hx, hrange_s]

end ContinuousAlternatingMap
end
end
-- ====== end DifferentialGeometry/Tensor/Alternating/ContractionSubbundle.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/ParallelTransport/Alternating.lean ======
section


noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian.Variation

open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [I.Boundaryless]


theorem parallelTransportSectionOnIcc_derivAlongWithin
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ)
    {L : ℝ} (hL : 0 < L) (v₀ : TangentSpace I (γ 0))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) L) {J : Set ℝ}
    (hJ : UniqueDiffWithinAt ℝ J t) :
    (LeviCivita g).derivAlongWithin γ
      (parallelTransportSectionOnIcc g γ hγ hL v₀) J t = 0 := by
  rw [derivAlongWithin_leviCivita_eq_covDerivAlong_of_mdifferentiableAt g γ _ hJ
    (parallelTransportSectionOnIcc_mdifferentiableAt g γ hγ hL v₀ ht)
    BoundarylessManifold.isInteriorPoint]
  exact parallelTransportSectionOnIcc_covDerivAlong g γ hγ hL v₀ ht


private instance tangentT2Space (x : M) : T2Space (TangentSpace I x) :=
  FiberBundle.t2Space E (TangentSpace I) x

private instance tangentFiberBundle : FiberBundle E (TangentSpace I : M → Type _) :=
  TangentSpace.fiberBundle (I := I) (M := M)

private instance tangentVectorBundle : VectorBundle ℝ E (TangentSpace I : M → Type _) :=
  TangentSpace.vectorBundle (I := I) (M := M)

private instance tangentSmoothVectorBundle :
    ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I := by
  have h : IsManifold I ∞ M := inferInstance
  have : IsManifold I (∞ + 1) M := h
  exact TangentBundle.contMDiffVectorBundle (I := I) (M := M)

private instance alternatingModelFiniteDimensional (k : ℕ) :
    FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

private def parallelTransportFamilyOnIcc
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ)
    (L : ℝ) (t : ℝ) :
    TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t) := by
  classical
  exact if ht : t ∈ Icc (0 : ℝ) L then
    if ht₀ : t = 0 then
      ht₀ ▸ ContinuousLinearEquiv.refl ℝ (TangentSpace I (γ 0))
    else (parallelTransportLinearEquivOnIcc g γ hγ
      (lt_of_le_of_ne ht.1 (Ne.symm ht₀))).toContinuousLinearEquiv
  else
    (VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) (γ 0)).trans
      (VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) (γ t)).symm

omit [T2Space M] in
private theorem parallelTransportFamilyOnIcc_apply
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ)
    {L : ℝ} (hL : 0 < L) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) L)
    (v : TangentSpace I (γ 0)) :
    parallelTransportFamilyOnIcc g γ hγ L t v =
      parallelTransportSectionOnIcc g γ hγ hL v t := by
  classical
  by_cases ht₀ : t = 0
  · subst t
    simp [parallelTransportFamilyOnIcc, hL.le]
  · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht₀)
    simp only [parallelTransportFamilyOnIcc, dite_eq_left ht, dite_eq_right ht₀]
    exact parallelTransportSectionOnIcc_eq_of_mem g γ hγ htpos hL v
      (right_mem_Icc.mpr htpos.le) ht

omit [T2Space M] in
private theorem parallelTransportFamilyOnIcc_mdifferentiable
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ)
    {L : ℝ} (hL : 0 < L) (v : TangentSpace I (γ 0)) :
    MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E))
      (fun s => (⟨γ s, parallelTransportFamilyOnIcc g γ hγ L s v⟩ : TangentBundle I M))
      (Icc (0 : ℝ) L) := by
  have hs : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E))
      (fun s => (⟨γ s, parallelTransportSectionOnIcc g γ hγ hL v s⟩ : TangentBundle I M))
      (Icc (0 : ℝ) L) :=
    fun t ht => (parallelTransportSectionOnIcc_mdifferentiableAt g γ hγ hL v ht).mdifferentiableWithinAt
  apply hs.congr
  intro t ht
  congr 1
  exact parallelTransportFamilyOnIcc_apply g γ hγ hL ht v

private theorem parallelTransportFamilyOnIcc_derivAlongWithin
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ)
    {L : ℝ} (hL : 0 < L) (v : TangentSpace I (γ 0))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) L) :
    (LeviCivita g).derivAlongWithin γ
      (fun s => parallelTransportFamilyOnIcc g γ hγ L s v) (Icc (0 : ℝ) L) t = 0 := by
  rw [(LeviCivita g).derivAlongWithin_congr
    (fun s hs => parallelTransportFamilyOnIcc_apply g γ hγ hL hs v)
    (parallelTransportFamilyOnIcc_apply g γ hγ hL ht v)]
  exact parallelTransportSectionOnIcc_derivAlongWithin g γ hγ hL v ht
    (uniqueDiffOn_Icc hL t ht)


theorem exists_parallel_alternating_transport_on_Icc
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ)
    (k : ℕ) {L : ℝ} (hL : 0 < L)
    (a₀ : TangentSpace I (γ 0) [⋀^Fin k]→L[ℝ] ℝ) :
    ∃ A : ∀ t, TangentSpace I (γ t) [⋀^Fin k]→L[ℝ] ℝ,
      A 0 = a₀ ∧
      MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ))
        (fun t => (⟨γ t, A t⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
          (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I : M → Type _) ℝ
            (Bundle.Trivial M ℝ)))) (Icc (0 : ℝ) L) ∧
      (∀ t ∈ Icc (0 : ℝ) L,
        (CovariantDerivative.alternating (M := M) (F := E) (V := TangentSpace I) (LeviCivita g) k).derivAlongWithin γ A (Icc (0 : ℝ) L) t = 0) ∧
      A L = (parallelTransportLinearEquivOnIcc g γ hγ hL).toContinuousLinearEquiv.continuousAlternatingMapCongrLeft a₀ := by
  let T := parallelTransportFamilyOnIcc g γ hγ L
  refine ⟨fun t => (T t).continuousAlternatingMapCongrLeft a₀, ?_, ?_, ?_, ?_⟩
  · have hT₀ : T 0 = ContinuousLinearEquiv.refl ℝ (TangentSpace I (γ 0)) := by
      ext v
      exact (parallelTransportFamilyOnIcc_apply g γ hγ hL (left_mem_Icc.mpr hL.le) v).trans
        (parallelTransportSectionOnIcc_initial g γ hγ hL v)
    change (T 0).continuousAlternatingMapCongrLeft a₀ = a₀
    rw [hT₀]
    ext v
    rfl
  · intro t ht
    exact mdifferentiableWithinAt_alternating_congrLeft_of_pointwise k γ T a₀
      (fun v => parallelTransportFamilyOnIcc_mdifferentiable g γ hγ hL v t ht)
  · intro t ht
    exact CovariantDerivative.derivAlongWithin_alternating_congrLeft_eq_zero
      (LeviCivita g) k γ T a₀
      (fun v => parallelTransportFamilyOnIcc_mdifferentiable g γ hγ hL v t ht)
      (fun v => parallelTransportFamilyOnIcc_derivAlongWithin g γ hγ hL v ht)
  · have hTL : T L = (parallelTransportLinearEquivOnIcc g γ hγ hL).toContinuousLinearEquiv := by
      ext v
      exact parallelTransportFamilyOnIcc_apply g γ hγ hL (right_mem_Icc.mpr hL.le) v
    change (T L).continuousAlternatingMapCongrLeft a₀ = _
    rw [hTL]


theorem parallel_alternating_section_endpoint_eq
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ)
    (k : ℕ) {L : ℝ} (hL : 0 < L)
    (A : ∀ t, TangentSpace I (γ t) [⋀^Fin k]→L[ℝ] ℝ)
    (hA : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ))
      (fun t => (⟨γ t, A t⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I : M → Type _) ℝ
          (Bundle.Trivial M ℝ)))) (Icc (0 : ℝ) L))
    (hpar : ∀ t ∈ Icc (0 : ℝ) L,
      (CovariantDerivative.alternating (M := M) (F := E) (V := TangentSpace I) (LeviCivita g) k).derivAlongWithin γ A (Icc (0 : ℝ) L) t = 0) :
    A L = (parallelTransportLinearEquivOnIcc g γ hγ hL).toContinuousLinearEquiv.continuousAlternatingMapCongrLeft (A 0) := by
  obtain ⟨B, hB₀, hB, hBpar, hBL⟩ := exists_parallel_alternating_transport_on_Icc g γ hγ k hL (A 0)
  have hcov : CovariantDerivative.ContMDiffCovariantDerivative (CovariantDerivative.alternating (M := M) (F := E) (V := TangentSpace I) (LeviCivita g) k) ∞ :=
    inferInstance
  exact ((CovariantDerivative.alternating (M := M) (F := E) (V := TangentSpace I) (LeviCivita g) k).parallel_section_eq_on_Icc hcov
    (left_mem_Icc.mpr hL.le) (hγ.contMDiffOn.of_le (by norm_num)) hA hB hpar hBpar hB₀.symm
    L (right_mem_Icc.mpr hL.le)).trans hBL


end DifferentialGeometry.Geometry.Riemannian.Variation


namespace ContMDiffVectorSubbundle

open DifferentialGeometry (SmoothRiemannianMetric)
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [I.Boundaryless]

private instance alternatingModelFiniteDimensional (k : ℕ) :
    FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

theorem map_parallelTransportLinearEquivBetween_alternating
    (k : ℕ)
    (S : ContMDiffVectorSubbundle (I := I) (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (V := Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I : M → Type _) ℝ
        (Bundle.Trivial M ℝ)) (n := ∞))
    (g : SmoothRiemannianMetric I M)
    (hS : IsCovariantlyInvariantSubmoduleFamily (CovariantDerivative.alternating (LeviCivita g) k) S.fiber)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ)
    {a b : ℝ} (hab : a < b) :
    Submodule.map
      ((parallelTransportLinearEquivBetween g γ hγ hab).toContinuousLinearEquiv.continuousAlternatingMapCongrLeft
        (ι := Fin k)).toLinearMap (S.fiber (γ a)) = S.fiber (γ b) := by
  let δ := fun s => γ (s + a)
  let L := b - a
  have hL : 0 < L := sub_pos.mpr hab
  have hδ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) δ :=
    hγ.comp (contMDiff_id.add contMDiff_const)
  let e : (TangentSpace I (δ 0) [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ]
      (TangentSpace I (δ L) [⋀^Fin k]→L[ℝ] ℝ) :=
    (parallelTransportLinearEquivOnIcc g δ hδ hL).toContinuousLinearEquiv.continuousAlternatingMapCongrLeft
    (ι := Fin k)
  have hcov : CovariantDerivative.ContMDiffCovariantDerivative
      (CovariantDerivative.alternating (LeviCivita g) k) ∞ := inferInstance
  have hpreserves (v : TangentSpace I (δ 0) [⋀^Fin k]→L[ℝ] ℝ)
      (hv : v ∈ S.fiber (δ 0)) : e v ∈ S.fiber (δ L) := by
    obtain ⟨A, hA₀, hA, hpar, hAL⟩ := exists_parallel_alternating_transport_on_Icc g δ hδ k hL v
    have hmem := S.mem_of_parallel_section_of_covariantly_invariant
      (CovariantDerivative.alternating (LeviCivita g) k) hS hcov ordConnected_Icc
      (left_mem_Icc.mpr hL.le) (hδ.contMDiffOn.of_le (by norm_num)) hA hpar
      (by rw [hA₀]; exact hv) L (right_mem_Icc.mpr hL.le)
    rw [hAL] at hmem
    exact hmem
  have hm : Submodule.map e.toLinearMap (S.fiber (δ 0)) = S.fiber (δ L) := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro w ⟨v, hv, rfl⟩
      exact hpreserves v hv
    · rw [← (Submodule.equivMapOfInjective e.toLinearMap e.injective (S.fiber (δ 0))).finrank_eq,
        S.finrank_fiber, S.finrank_fiber]
  dsimp only [e, δ, L] at hm
  rw [zero_add, sub_add_cancel] at hm
  exact hm



end ContMDiffVectorSubbundle
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/ParallelTransport/Alternating.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/ParallelTransport/Cone/Invariant.lean ======
section


open Set
open DifferentialGeometry.Analysis.Convex
open DifferentialGeometry.Analysis.InnerProductSpace

namespace DifferentialGeometry.Geometry.Connection

variable {X : Type*} (V : X → Type*)
  [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]

structure LinearIsometricTransport where
  transport : ∀ x y, V x ≃ₗᵢ[ℝ] V y
  transport_refl : ∀ x, transport x x = LinearIsometryEquiv.refl ℝ (V x)
  transport_trans : ∀ x y z, (transport x y).trans (transport y z) = transport x z

def ProperConeFamily := ∀ x, ProperCone ℝ (V x)

def IsParallelProperConeFamily
    (P : LinearIsometricTransport V) (C : ProperConeFamily V) : Prop :=
  ∀ x y, (C x).map
    (P.transport x y).toContinuousLinearEquiv.toContinuousLinearMap = C y

namespace LinearIsometricTransport

def transportSectionTo
    (P : LinearIsometricTransport V) (y : X) (u : ∀ x, V x) : X → V y :=
  fun x ↦ P.transport x y (u x)

@[simp]
theorem transportSectionTo_apply
    (P : LinearIsometricTransport V) (y : X) (u : ∀ x, V x) (x : X) :
    P.transportSectionTo V y u x = P.transport x y (u x) :=
  rfl

def ofBasepoint (x₀ : X) (e : ∀ x, V x₀ ≃ₗᵢ[ℝ] V x) :
    LinearIsometricTransport V where
  transport x y := (e x).symm.trans (e y)
  transport_refl x := by
    apply LinearIsometryEquiv.ext
    intro v
    simp
  transport_trans x y z := by
    apply LinearIsometryEquiv.ext
    intro v
    simp

@[simp]
theorem ofBasepoint_transport_apply
    (x₀ : X) (e : ∀ x, V x₀ ≃ₗᵢ[ℝ] V x) (x y : X) (v : V x) :
    (ofBasepoint V x₀ e).transport x y v = e y ((e x).symm v) :=
  rfl

@[simp]
theorem transport_self (P : LinearIsometricTransport V) (x : X) :
    P.transport x x = LinearIsometryEquiv.refl ℝ (V x) :=
  P.transport_refl x

@[simp]
theorem transport_trans_apply (P : LinearIsometricTransport V) (x y z : X) (v : V x) :
    P.transport y z (P.transport x y v) = P.transport x z v := by
  simpa using congrArg (fun e : V x ≃ₗᵢ[ℝ] V z ↦ e v) (P.transport_trans x y z)

@[simp]
theorem transport_symm (P : LinearIsometricTransport V) (x y : X) :
    (P.transport x y).symm = P.transport y x := by
  apply LinearIsometryEquiv.ext
  intro v
  calc
    (P.transport x y).symm v =
        (P.transport x y).symm (P.transport x y (P.transport y x v)) := by
      rw [P.transport_trans_apply V y x y]
      simp
    _ = P.transport y x v :=
      (P.transport x y).symm_apply_apply (P.transport y x v)

end LinearIsometricTransport

namespace ProperConeFamily

variable [∀ x, CompleteSpace (V x)]

noncomputable def innerDual (C : ProperConeFamily V) : ProperConeFamily V :=
  fun x ↦ ProperCone.innerDual (C x : Set (V x))

end ProperConeFamily

theorem IsParallelProperConeFamily.image_transport
    {P : LinearIsometricTransport V} {C : ProperConeFamily V}
    (h : IsParallelProperConeFamily V P C) (x y : X) :
    P.transport x y '' (C x : Set (V x)) = (C y : Set (V y)) := by
  calc
    P.transport x y '' (C x : Set (V x)) =
        ((C x).map
          (P.transport x y).toContinuousLinearEquiv.toContinuousLinearMap : Set (V y)) :=
      (DifferentialGeometry.Analysis.InnerProductSpace.ProperCone.coe_map_continuousLinearEquiv
        (C x) (P.transport x y).toContinuousLinearEquiv).symm
    _ = (C y : Set (V y)) := congrArg SetLike.coe (h x y)

theorem IsParallelProperConeFamily.transport_mem_iff
    {P : LinearIsometricTransport V} {C : ProperConeFamily V}
    (h : IsParallelProperConeFamily V P C) (x y : X) (v : V x) :
    P.transport x y v ∈ C y ↔ v ∈ C x := by
  rw [← h x y]
  rw [DifferentialGeometry.Analysis.InnerProductSpace.ProperCone.mem_map_continuousLinearEquiv_iff]
  simp

theorem IsParallelProperConeFamily.mapsTo_transport
    {P : LinearIsometricTransport V} {C : ProperConeFamily V}
    (h : IsParallelProperConeFamily V P C) (x y : X) :
    MapsTo (P.transport x y) (C x) (C y) := by
  intro v hv
  exact (h.transport_mem_iff V x y v).2 hv

theorem IsParallelProperConeFamily.innerDual
    [∀ x, CompleteSpace (V x)]
    {P : LinearIsometricTransport V} {C : ProperConeFamily V}
    (h : IsParallelProperConeFamily V P C) :
    IsParallelProperConeFamily V P (C.innerDual V) := by
  intro x y
  change (ProperCone.innerDual (C x : Set (V x))).map
      (P.transport x y).toContinuousLinearEquiv.toContinuousLinearMap =
    ProperCone.innerDual (C y : Set (V y))
  rw [← DifferentialGeometry.Analysis.InnerProductSpace.ProperCone.innerDual_map_linearIsometryEquiv]
  rw [h x y]

theorem IsParallelProperConeFamily.innerDualZeroFace_map_transport
    {P : LinearIsometricTransport V} {C : ProperConeFamily V}
    (h : IsParallelProperConeFamily V P C) (x y : X) (v : V x) :
    (ProperCone.innerDualZeroFace (C x) v).map
        (P.transport x y).toContinuousLinearEquiv.toContinuousLinearMap =
      ProperCone.innerDualZeroFace (C y) (P.transport x y v) := by
  rw [ProperCone.innerDualZeroFace_map_linearIsometryEquiv, h x y]

theorem IsParallelProperConeFamily.transport_mem_innerDualZeroFace_iff
    {P : LinearIsometricTransport V} {C : ProperConeFamily V}
    (h : IsParallelProperConeFamily V P C) (x y : X) (v w : V x) :
    P.transport x y w ∈
        ProperCone.innerDualZeroFace (C y) (P.transport x y v) ↔
      w ∈ ProperCone.innerDualZeroFace (C x) v := by
  rw [← h.innerDualZeroFace_map_transport V x y v]
  rw [ProperCone.mem_map_continuousLinearEquiv_iff]
  simp

theorem IsParallelProperConeFamily.dualZeroFace_map_transport
    {P : LinearIsometricTransport V} {C : ProperConeFamily V}
    (h : IsParallelProperConeFamily V P C) (x y : X)
    (phi : StrongDual ℝ (V x)) :
    (ProperCone.dualZeroFace (C x) phi).map
        (P.transport x y).toContinuousLinearEquiv.toContinuousLinearMap =
      ProperCone.dualZeroFace (C y)
        (phi.comp
          (P.transport x y).toContinuousLinearEquiv.symm.toContinuousLinearMap) := by
  rw [ProperCone.dualZeroFace_map_continuousLinearEquiv, h x y]

theorem IsParallelProperConeFamily.transport_mem_dualZeroFace_iff
    {P : LinearIsometricTransport V} {C : ProperConeFamily V}
    (h : IsParallelProperConeFamily V P C) (x y : X)
    (phi : StrongDual ℝ (V x)) (v : V x) :
    P.transport x y v ∈ ProperCone.dualZeroFace (C y)
        (phi.comp
          (P.transport x y).toContinuousLinearEquiv.symm.toContinuousLinearMap) ↔
      v ∈ ProperCone.dualZeroFace (C x) phi := by
  rw [← h.dualZeroFace_map_transport V x y phi]
  rw [ProperCone.mem_map_continuousLinearEquiv_iff]
  simp

end DifferentialGeometry.Geometry.Connection
end
-- ====== end DifferentialGeometry/Geometry/Connection/ParallelTransport/Cone/Invariant.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/ParallelTransport/Kernel.lean ======
section


set_option autoImplicit false

noncomputable section

namespace LinearEquiv

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]
  {source : V →ₗ[ℝ] V} {target : W →ₗ[ℝ] W}

private theorem map_ker_eq_ker_of_intertwining (e : V ≃ₗ[ℝ] W)
    (h : e.toLinearMap.comp source =
      target.comp e.toLinearMap) :
    Submodule.map e.toLinearMap source.ker = target.ker := by
  apply le_antisymm
  · rintro y ⟨v, hv, rfl⟩
    apply LinearMap.mem_ker.mpr
    have hz := congrArg (fun L : V →ₗ[ℝ] W => L v) h
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mem_ker.mp hv] at hz
    simpa using hz.symm
  · intro y hy
    let v : V := e.symm y
    have hv : source v = 0 := by
      apply e.injective
      have hmapv : e v = y := by simp [v]
      calc
        e (source v) = target (e v) := by
          simpa [LinearMap.comp_apply] using
            congrArg (fun L : V →ₗ[ℝ] W => L v) h
        _ = target y := by rw [hmapv]
        _ = 0 := LinearMap.mem_ker.mp hy
        _ = e 0 := by simp
    exact ⟨v, hv, by simp [v]⟩

private theorem map_range_eq_range_of_intertwining (e : V ≃ₗ[ℝ] W)
    (h : e.toLinearMap.comp source =
      target.comp e.toLinearMap) :
    Submodule.map e.toLinearMap source.range = target.range := by
  apply le_antisymm
  · rintro y ⟨v, ⟨z, rfl⟩, rfl⟩
    refine ⟨e z, ?_⟩
    have hz := congrArg (fun L : V →ₗ[ℝ] W => L z) h
    simpa [LinearMap.comp_apply] using hz.symm
  · intro y hy
    rcases hy with ⟨w, rfl⟩
    let z : V := e.symm w
    refine ⟨source z, ⟨z, rfl⟩, ?_⟩
    have hz := congrArg (fun L : V →ₗ[ℝ] W => L z) h
    simpa [z, LinearMap.comp_apply] using hz

end LinearEquiv

namespace DifferentialGeometry.Geometry.Connection

structure LinearIsometryKernelIntertwining
    (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (source : V →L[ℝ] V) (target : W →L[ℝ] W) where
  map : V ≃ₗᵢ[ℝ] W
  intertwining :
    map.toLinearMap.comp source.toLinearMap =
      target.toLinearMap.comp map.toLinearMap

namespace LinearIsometryKernelIntertwining

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {source : V →L[ℝ] V} {target : W →L[ℝ] W}

theorem map_ker_eq_ker (h : LinearIsometryKernelIntertwining V W source target) :
    Submodule.map h.map.toLinearMap source.ker = target.ker := by
  exact h.map.toLinearEquiv.map_ker_eq_ker_of_intertwining h.intertwining

theorem finrank_ker_eq (h : LinearIsometryKernelIntertwining V W source target) :
    Module.finrank ℝ source.ker = Module.finrank ℝ target.ker := by
  rw [← h.map_ker_eq_ker]
  exact (Submodule.equivMapOfInjective h.map.toLinearMap h.map.injective source.ker).finrank_eq

theorem map_range_eq_range (h : LinearIsometryKernelIntertwining V W source target) :
    Submodule.map h.map.toLinearMap source.range = target.range := by
  exact h.map.toLinearEquiv.map_range_eq_range_of_intertwining h.intertwining

end LinearIsometryKernelIntertwining

universe uX uF

variable {X : Type uX} (V : X → Type uF)
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]

def IsTransportInvariantSubmoduleFamily
    (P : LinearIsometricTransport V)
    (S : ∀ x, Submodule ℝ (V x)) : Prop :=
  ∀ x y, Submodule.map (P.transport x y).toLinearMap (S x) = S y

namespace IsTransportInvariantSubmoduleFamily

variable {P : LinearIsometricTransport V} {S : ∀ x, Submodule ℝ (V x)}

theorem map_transport (h : IsTransportInvariantSubmoduleFamily V P S) (x y : X) :
    Submodule.map (P.transport x y).toLinearMap (S x) = S y :=
  h x y

theorem transport_mem_iff (h : IsTransportInvariantSubmoduleFamily V P S)
    (x y : X) (v : V x) : P.transport x y v ∈ S y ↔ v ∈ S x := by
  rw [← h x y]
  constructor
  · rintro ⟨w, hw, hwy⟩
    have : w = v := by
      apply (P.transport x y).injective
      change P.transport x y w = P.transport x y v at hwy
      exact hwy
    simpa [this] using hw
  · intro hv
    exact ⟨v, hv, rfl⟩

theorem orthogonal (h : IsTransportInvariantSubmoduleFamily V P S) :
    IsTransportInvariantSubmoduleFamily V P
      (fun x => Submodule.orthogonal (S x)) := by
  intro x y
  calc
    Submodule.map (P.transport x y).toLinearMap
        (Submodule.orthogonal (S x)) =
      Submodule.orthogonal
        (Submodule.map (P.transport x y).toLinearMap (S x)) := by
          exact Submodule.map_orthogonal_equiv (S x) (P.transport x y)
    _ = Submodule.orthogonal (S y) :=
      congrArg Submodule.orthogonal (h x y)

theorem range_of_isSymmetric
    [∀ x, FiniteDimensional ℝ (V x)]
    {A : ∀ x, V x →L[ℝ] V x}
    (hker : IsTransportInvariantSubmoduleFamily V P (fun x => (A x).ker))
    (hA : ∀ x, (A x : V x →ₗ[ℝ] V x).IsSymmetric) :
    IsTransportInvariantSubmoduleFamily V P (fun x => (A x).range) := by
  have hrange (x : X) :
      (A x).range = Submodule.orthogonal (A x).ker := by
    rw [← (hA x).orthogonal_range]
    exact (A x).range.orthogonal_orthogonal.symm
  intro x y
  change Submodule.map (P.transport x y).toLinearMap (A x).range =
    (A y).range
  rw [hrange x, hrange y]
  exact orthogonal (V := V) hker x y

end IsTransportInvariantSubmoduleFamily

def IsTransportInvariantAlternatingSubmoduleFamily
    (P : LinearIsometricTransport V)
    (K : ∀ x, Submodule ℝ (V x [⋀^Fin 2]→ₗ[ℝ] ℝ)) : Prop :=
  ∀ x y,
    Submodule.map
      (AlternatingMap.domLCongr ℝ ℝ (Fin 2) ℝ
        (P.transport x y).toLinearEquiv).toLinearMap (K x) = K y

namespace IsTransportInvariantAlternatingSubmoduleFamily

variable {P : LinearIsometricTransport V}
  {K : ∀ x, Submodule ℝ (V x [⋀^Fin 2]→ₗ[ℝ] ℝ)}

theorem contractionAnnihilator
    (h : IsTransportInvariantAlternatingSubmoduleFamily V P K) :
    IsTransportInvariantSubmoduleFamily V P
      (fun x => AlternatingMap.contractionAnnihilator (K x)) := by
  intro x y
  have hback :
      Submodule.map
          (AlternatingMap.domLCongr ℝ ℝ (Fin 2) ℝ
            (P.transport x y).symm.toLinearEquiv).toLinearMap (K y) =
        K x := by
    simpa [P.transport_symm V x y] using h y x
  change Submodule.map (P.transport x y).toLinearMap
      (AlternatingMap.contractionAnnihilator (K x)) =
    AlternatingMap.contractionAnnihilator (K y)
  rw [← hback]
  exact AlternatingMap.map_contractionAnnihilator_compLinearEquiv
    (K y) (P.transport x y).toLinearEquiv

end IsTransportInvariantAlternatingSubmoduleFamily

def IsTransportInvariantContinuousAlternatingSubmoduleFamily
    (P : LinearIsometricTransport V)
    (K : ∀ x, Submodule ℝ (V x [⋀^Fin 2]→L[ℝ] ℝ)) : Prop :=
  ∀ x y,
    Submodule.map
      ((P.transport x y).toContinuousLinearEquiv.continuousAlternatingMapCongrLeft
        (ι := Fin 2)).toLinearMap (K x) = K y

namespace IsTransportInvariantContinuousAlternatingSubmoduleFamily

variable {P : LinearIsometricTransport V}
  {K : ∀ x, Submodule ℝ (V x [⋀^Fin 2]→L[ℝ] ℝ)}

theorem contractionAnnihilator
    (h : IsTransportInvariantContinuousAlternatingSubmoduleFamily V P K) :
    IsTransportInvariantSubmoduleFamily V P
      (fun x => ContinuousAlternatingMap.contractionAnnihilator (K x)) := by
  intro x y
  have hback :
      Submodule.map
          ((P.transport x y).symm.toContinuousLinearEquiv.continuousAlternatingMapCongrLeft
            (ι := Fin 2)).toLinearMap (K y) =
        K x := by
    simpa [P.transport_symm V x y] using h y x
  change Submodule.map (P.transport x y).toLinearMap
      (ContinuousAlternatingMap.contractionAnnihilator (K x)) =
    ContinuousAlternatingMap.contractionAnnihilator (K y)
  rw [← hback]
  exact ContinuousAlternatingMap.map_contractionAnnihilator_compContinuousLinearEquiv
    (K y) (P.transport x y).toContinuousLinearEquiv

end IsTransportInvariantContinuousAlternatingSubmoduleFamily

structure UhlenbeckKernelTransfer (base : X)
    (fixedOperator : V base →L[ℝ] V base)
    (physicalOperator : ∀ x, V x →L[ℝ] V x)
    (P : LinearIsometricTransport V) where
  baseIntertwining : ∀ x,
    (P.transport base x).toLinearMap.comp fixedOperator.toLinearMap =
      (physicalOperator x).toLinearMap.comp (P.transport base x).toLinearMap
  pathIntertwining : ∀ x y,
    (P.transport x y).toLinearMap.comp (physicalOperator x).toLinearMap =
      (physicalOperator y).toLinearMap.comp (P.transport x y).toLinearMap

namespace UhlenbeckKernelTransfer

variable {base : X} {fixedOperator : V base →L[ℝ] V base}
  {physicalOperator : ∀ x, V x →L[ℝ] V x} {P : LinearIsometricTransport V}

theorem fixed_kernel_transport (h : UhlenbeckKernelTransfer V base fixedOperator physicalOperator P)
    (x : X) :
    Submodule.map (P.transport base x).toLinearMap fixedOperator.ker =
      (physicalOperator x).ker := by
  exact (P.transport base x).toLinearEquiv.map_ker_eq_ker_of_intertwining
    (h.baseIntertwining x)

theorem physical_kernel_transport (h : UhlenbeckKernelTransfer V base fixedOperator physicalOperator P)
    (x y : X) :
    Submodule.map (P.transport x y).toLinearMap (physicalOperator x).ker =
      (physicalOperator y).ker := by
  exact (P.transport x y).toLinearEquiv.map_ker_eq_ker_of_intertwining
    (h.pathIntertwining x y)

theorem fixed_range_transport (h : UhlenbeckKernelTransfer V base fixedOperator physicalOperator P)
    (x : X) :
    Submodule.map (P.transport base x).toLinearMap fixedOperator.range =
      (physicalOperator x).range := by
  exact (P.transport base x).toLinearEquiv.map_range_eq_range_of_intertwining
    (h.baseIntertwining x)

theorem physical_range_transport (h : UhlenbeckKernelTransfer V base fixedOperator physicalOperator P)
    (x y : X) :
    Submodule.map (P.transport x y).toLinearMap (physicalOperator x).range =
      (physicalOperator y).range := by
  exact (P.transport x y).toLinearEquiv.map_range_eq_range_of_intertwining
    (h.pathIntertwining x y)

theorem physical_kernel_finrank_eq (h : UhlenbeckKernelTransfer V base fixedOperator physicalOperator P)
    (x : X) :
    Module.finrank ℝ fixedOperator.ker = Module.finrank ℝ (physicalOperator x).ker := by
  calc
    Module.finrank ℝ fixedOperator.ker =
        Module.finrank ℝ (Submodule.map (P.transport base x).toLinearMap fixedOperator.ker) := by
      exact (Submodule.equivMapOfInjective (P.transport base x).toLinearMap
        (P.transport base x).injective fixedOperator.ker).finrank_eq
    _ = Module.finrank ℝ (physicalOperator x).ker := by
      exact congrArg (fun S : Submodule ℝ (V x) => Module.finrank ℝ S)
        (fixed_kernel_transport (V := V) h x)

theorem physical_range_finrank_eq (h : UhlenbeckKernelTransfer V base fixedOperator physicalOperator P)
    (x : X) :
    Module.finrank ℝ fixedOperator.range =
      Module.finrank ℝ (physicalOperator x).range := by
  calc
    Module.finrank ℝ fixedOperator.range =
        Module.finrank ℝ (Submodule.map (P.transport base x).toLinearMap fixedOperator.range) := by
      exact (Submodule.equivMapOfInjective (P.transport base x).toLinearMap
        (P.transport base x).injective fixedOperator.range).finrank_eq
    _ = Module.finrank ℝ (physicalOperator x).range := by
      exact congrArg (fun S : Submodule ℝ (V x) => Module.finrank ℝ S)
        (fixed_range_transport (V := V) h x)

theorem physical_kernel_is_transport_invariant
    (h : UhlenbeckKernelTransfer V base fixedOperator physicalOperator P) :
    IsTransportInvariantSubmoduleFamily V P (fun x => (physicalOperator x).ker) := by
  intro x y
  exact physical_kernel_transport (V := V) h x y

theorem fixed_kernel_mem_iff_physical
    (h : UhlenbeckKernelTransfer V base fixedOperator physicalOperator P)
    (x : X) (v : V base) :
    P.transport base x v ∈ (physicalOperator x).ker ↔ v ∈ fixedOperator.ker := by
  constructor
  · intro hv
    have hv' : P.transport base x v ∈
        Submodule.map (P.transport base x).toLinearMap fixedOperator.ker := by
      rw [fixed_kernel_transport (V := V) h x]
      exact hv
    rcases hv' with ⟨w, hw, hwy⟩
    have : w = v := by
      apply (P.transport base x).injective
      change P.transport base x w = P.transport base x v at hwy
      exact hwy
    simpa [this] using hw
  · intro hv
    have hv' : P.transport base x v ∈
        Submodule.map (P.transport base x).toLinearMap fixedOperator.ker :=
      ⟨v, hv, rfl⟩
    rw [fixed_kernel_transport (V := V) h x] at hv'
    exact hv'

theorem fixed_range_mem_iff_physical
    (h : UhlenbeckKernelTransfer V base fixedOperator physicalOperator P)
    (x : X) (v : V base) :
    P.transport base x v ∈ (physicalOperator x).range ↔
      v ∈ fixedOperator.range := by
  constructor
  · intro hv
    have hv' : P.transport base x v ∈
        Submodule.map (P.transport base x).toLinearMap fixedOperator.range := by
      rw [fixed_range_transport (V := V) h x]
      exact hv
    rcases hv' with ⟨w, hw, hwy⟩
    have : w = v := by
      apply (P.transport base x).injective
      change P.transport base x w = P.transport base x v at hwy
      exact hwy
    simpa [this] using hw
  · intro hv
    have hv' : P.transport base x v ∈
        Submodule.map (P.transport base x).toLinearMap fixedOperator.range :=
      ⟨v, hv, rfl⟩
    rw [fixed_range_transport (V := V) h x] at hv'
    exact hv'

end UhlenbeckKernelTransfer

universe uE uH uM

section LeviCivitaParallel

open scoped Manifold ContDiff

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

attribute [local instance] DifferentialGeometry.seminormedAddCommGroupTangentSpace
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
attribute [local instance] DifferentialGeometry.normedSpaceTangentSpace

local instance tangentT2Space (x : M) : T2Space (TangentSpace I x) :=
  FiberBundle.t2Space E (TangentSpace I) x

local instance tangentFiberBundle :
    FiberBundle E (TangentSpace I : M → Type _) :=
  TangentSpace.fiberBundle (I := I) (M := M)

local instance tangentVectorBundle :
    VectorBundle ℝ E (TangentSpace I : M → Type _) :=
  TangentSpace.vectorBundle (I := I) (M := M)

local instance tangentSmoothVectorBundle :
    ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I := by
  have h : IsManifold I ∞ M := inferInstance
  have : IsManifold I (∞ + 1) M := h
  exact TangentBundle.contMDiffVectorBundle (I := I) (M := M)

def IsParallelSubmoduleFamily [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (S : ∀ x : M, Submodule ℝ (TangentSpace I x)) : Prop :=
  ∀ (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ)
    {a b : ℝ} (hab : a < b),
    Submodule.map
      (Riemannian.Variation.parallelTransportLinearEquivBetween
        (I := I) g γ hγ hab).toLinearMap (S (γ a)) = S (γ b)

namespace IsParallelSubmoduleFamily

theorem map_parallelTransportBetween [I.Boundaryless]
    {g : SmoothRiemannianMetric I M}
    {S : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (h : IsParallelSubmoduleFamily g S)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ)
    {a b : ℝ} (hab : a < b) :
    Submodule.map
      (Riemannian.Variation.parallelTransportLinearEquivBetween
        (I := I) g γ hγ hab).toLinearMap (S (γ a)) = S (γ b) :=
  h γ hγ hab

theorem parallelTransportBetween_mem_iff [I.Boundaryless]
    {g : SmoothRiemannianMetric I M}
    {S : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (h : IsParallelSubmoduleFamily g S)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ)
    {a b : ℝ} (hab : a < b) {v : TangentSpace I (γ a)} :
    Riemannian.Variation.parallelTransportLinearEquivBetween
        (I := I) g γ hγ hab v ∈ S (γ b) ↔ v ∈ S (γ a) := by
  rw [← h γ hγ hab]
  simp

theorem parallelTransportSectionOnIcc_mem [I.Boundaryless]
    {g : SmoothRiemannianMetric I M}
    {S : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (h : IsParallelSubmoduleFamily g S)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ)
    {L : ℝ} (hL : 0 < L) {v : TangentSpace I (γ 0)} (hv : v ∈ S (γ 0))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) L) :
    Riemannian.Variation.parallelTransportSectionOnIcc
        (I := I) g γ hγ hL v t ∈ S (γ t) := by
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simpa using hv
  · have hmem := (h.parallelTransportBetween_mem_iff hγ ht_pos).mpr hv
    rw [Riemannian.Variation.parallelTransportLinearEquivBetween_zero_apply] at hmem
    rw [Riemannian.Variation.parallelTransportSectionOnIcc_eq_of_mem
      (I := I) g γ hγ ht_pos hL v (t := t) ⟨ht.1, le_rfl⟩ ht] at hmem
    exact hmem

theorem orthogonal [I.Boundaryless]
    {g : SmoothRiemannianMetric I M}
    {S : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (h : IsParallelSubmoduleFamily g S) :
    IsParallelSubmoduleFamily g
      (fun x =>
        (Tensor0SBundle.tangentMetricData (I := I) g x).metric.orthogonal (S x)) := by
  intro γ hγ a b hab
  let e := Riemannian.Variation.parallelTransportLinearEquivBetween
    (I := I) g γ hγ hab
  calc
    Submodule.map e.toLinearMap
        ((Tensor0SBundle.tangentMetricData (I := I) g (γ a)).metric.orthogonal
          (S (γ a))) =
      (Tensor0SBundle.tangentMetricData (I := I) g (γ b)).metric.orthogonal
        (Submodule.map e.toLinearMap (S (γ a))) := by
          apply Tensor0SBundle.MetricFiberData.map_orthogonal_of_inner_eq
          intro v w
          rw [Tensor0SBundle.TangentMetricData.inner_eq,
            Tensor0SBundle.TangentMetricData.inner_eq]
          exact Riemannian.Variation.parallelTransportLinearEquivBetween_inner
            (I := I) g γ hγ hab v w
    _ = (Tensor0SBundle.tangentMetricData (I := I) g (γ b)).metric.orthogonal
        (S (γ b)) := by rw [h γ hγ hab]

end IsParallelSubmoduleFamily

def IsParallelContinuousAlternatingSubmoduleFamily [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (K : ∀ x : M,
      Submodule ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)) : Prop :=
  ∀ (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ)
    {a b : ℝ} (hab : a < b),
    let e := (Riemannian.Variation.parallelTransportLinearEquivBetween
      (I := I) g γ hγ hab).toContinuousLinearEquiv
    Submodule.map
      (e.continuousAlternatingMapCongrLeft (ι := Fin 2)).toLinearMap
        (K (γ a)) = K (γ b)

namespace IsParallelContinuousAlternatingSubmoduleFamily

theorem contractionAnnihilator [I.Boundaryless]
    {g : SmoothRiemannianMetric I M}
    {K : ∀ x : M,
      Submodule ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)}
    (h : IsParallelContinuousAlternatingSubmoduleFamily g K) :
    IsParallelSubmoduleFamily g
      (fun x => ContinuousAlternatingMap.contractionAnnihilator (K x)) := by
  intro γ hγ a b hab
  let e := (Riemannian.Variation.parallelTransportLinearEquivBetween
    (I := I) g γ hγ hab).toContinuousLinearEquiv
  change Submodule.map e.toLinearMap
      (ContinuousAlternatingMap.contractionAnnihilator (K (γ a))) =
    ContinuousAlternatingMap.contractionAnnihilator (K (γ b))
  exact ContinuousAlternatingMap.map_contractionAnnihilator_of_map_eq
    (K (γ a)) (K (γ b)) e (h γ hγ hab)

end IsParallelContinuousAlternatingSubmoduleFamily

theorem exists_smooth_parallel_contractionAnnihilator [I.Boundaryless]
    (hE : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    (K : ContMDiffVectorSubbundle
      (I := I) (F := E [⋀^Fin 2]→L[ℝ] ℝ)
      (V := fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
      (n := (∞ : WithTop ℕ∞)))
    (hK : K.rank = 1)
    (hparallel : IsParallelContinuousAlternatingSubmoduleFamily g K.fiber) :
    ∃ S : ContMDiffVectorSubbundle
        (I := I) (F := E) (V := TangentSpace I) (n := (∞ : WithTop ℕ∞)),
      S.rank = 1 ∧
      (∀ x, S.fiber x =
        ContinuousAlternatingMap.contractionAnnihilator (K.fiber x)) ∧
      IsParallelSubmoduleFamily g S.fiber := by
  obtain ⟨S, hSrank, hSfiber⟩ :=
    ContinuousAlternatingMap.exists_smooth_contractionAnnihilator
      (I := I) (M := M) (F := E) (V := TangentSpace I)
      (fiberBundle := tangentFiberBundle (I := I) (M := M))
      (vectorBundle := tangentVectorBundle (I := I) (M := M))
      (smoothVectorBundle := tangentSmoothVectorBundle (I := I) (M := M))
      hE K hK
  refine ⟨S, hSrank, hSfiber, ?_⟩
  intro γ hγ a b hab
  rw [hSfiber (γ a), hSfiber (γ b)]
  exact hparallel.contractionAnnihilator γ hγ hab

theorem exists_smooth_parallel_contractionAnnihilator_range [I.Boundaryless]
    (hE : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    (A : ∀ x : M,
      (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (hA : ContMDiff I
      (I.prod 𝓘(ℝ,
        (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun x => Bundle.TotalSpace.mk'
        ((E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin 2]→L[ℝ] ℝ) x (A x)))
    (hrange : ∀ x, Module.finrank ℝ (A x).range = 1)
    (hparallel : IsParallelContinuousAlternatingSubmoduleFamily
      g (fun x => (A x).range)) :
    ∃ S : ContMDiffVectorSubbundle
        (I := I) (F := E) (V := TangentSpace I) (n := (∞ : WithTop ℕ∞)),
      S.rank = 1 ∧
      (∀ x, S.fiber x =
        ContinuousAlternatingMap.contractionAnnihilator (A x).range) ∧
      IsParallelSubmoduleFamily g S.fiber := by
  let basis := Module.finBasis ℝ E
  let _ : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2) basis)
      |>.finiteDimensional_of_finite
  let R := ContMDiffVectorSubbundle.range A hA 1 hrange
  apply exists_smooth_parallel_contractionAnnihilator hE g R rfl
  intro γ hγ a b hab
  change Submodule.map
      (((Riemannian.Variation.parallelTransportLinearEquivBetween
        (I := I) g γ hγ hab).toContinuousLinearEquiv
          |>.continuousAlternatingMapCongrLeft (ι := Fin 2)).toLinearMap)
      (A (γ a)).range = (A (γ b)).range
  exact hparallel γ hγ hab

end LeviCivitaParallel

end DifferentialGeometry.Geometry.Connection


open Bundle Set
open scoped Manifold ContDiff

namespace ContMDiffVectorSubbundle

open DifferentialGeometry (SmoothRiemannianMetric)
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [I.Boundaryless]

theorem isParallelContinuousAlternatingSubmoduleFamily_of_covariantly_invariant
    (S : ContMDiffVectorSubbundle (I := I) (F := E [⋀^Fin 2]→L[ℝ] ℝ)
      (V := Bundle.continuousAlternatingMap ℝ (Fin 2) E (TangentSpace I : M → Type _) ℝ
        (Bundle.Trivial M ℝ)) (n := ∞))
    (g : SmoothRiemannianMetric I M)
    (hS : IsCovariantlyInvariantSubmoduleFamily (CovariantDerivative.alternating (LeviCivita g) 2) S.fiber) :
    IsParallelContinuousAlternatingSubmoduleFamily g S.fiber := by
  intro γ hγ a b hab
  exact S.map_parallelTransportLinearEquivBetween_alternating 2 g hS γ hγ hab

end ContMDiffVectorSubbundle
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/ParallelTransport/Kernel.lean ======
