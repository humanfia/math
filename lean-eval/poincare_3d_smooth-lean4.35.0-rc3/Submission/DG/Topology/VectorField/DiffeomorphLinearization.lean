-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/VectorField/Linearization.lean, DifferentialGeometry/Topology/VectorField/VerticalLinearization.lean, DifferentialGeometry/Topology/VectorField/DiffeomorphLinearization.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.VectorField.Pullback

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/VectorField/Linearization.lean ======
section


open Filter ContinuousLinearMap
open scoped Topology

namespace DifferentialGeometry.VectorField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem pullback_eq_zero_iff_of_isInvertible {f : E → F} (V : F → F) {x : E}
    (hinv : (fderiv 𝕜 f x).IsInvertible) :
    _root_.VectorField.pullback 𝕜 f V x = 0 ↔ V (f x) = 0 := by
  obtain ⟨e, he⟩ := hinv
  simp [_root_.VectorField.pullback, ← he]

variable [CompleteSpace E]

theorem fderiv_pullback_of_eq_zero {f : E → F} {V : F → F} {x : E}
    (hf : ContDiffAt 𝕜 2 f x) (hinv : (fderiv 𝕜 f x).IsInvertible)
    (hV : DifferentiableAt 𝕜 V (f x)) (hzero : V (f x) = 0) :
    fderiv 𝕜 (_root_.VectorField.pullback 𝕜 f V) x =
      (fderiv 𝕜 f x).inverse ∘L fderiv 𝕜 V (f x) ∘L fderiv 𝕜 f x := by
  obtain ⟨N, _, hNs, hN, _⟩ := exists_continuousLinearEquiv_fderiv_symm_eq hf hinv
  have hNx : (N x : E →L[𝕜] F) = fderiv 𝕜 f x := hN.self_of_nhds
  have heq : _root_.VectorField.pullback 𝕜 f V =ᶠ[𝓝 x]
      (fun y => (N y).symm (V (f y))) := by
    filter_upwards [hN] with y hy
    exact _root_.VectorField.pullback_eq_of_fderiv_eq hy V
  rw [heq.fderiv_eq]
  change fderiv 𝕜 (fun y => ((N y).symm : F →L[𝕜] E) ((V ∘ f) y)) x = _
  rw [fderiv_clm_apply (hNs.differentiableAt one_ne_zero)
    (hV.comp x (hf.differentiableAt two_ne_zero)),
    fderiv_comp x hV (hf.differentiableAt two_ne_zero)]
  simp [hzero, ← hNx]

theorem det_fderiv_pullback_of_eq_zero {f : E → F} {V : F → F} {x : E}
    (hf : ContDiffAt 𝕜 2 f x) (hinv : (fderiv 𝕜 f x).IsInvertible)
    (hV : DifferentiableAt 𝕜 V (f x)) (hzero : V (f x) = 0) :
    LinearMap.det (fderiv 𝕜 (_root_.VectorField.pullback 𝕜 f V) x).toLinearMap =
      LinearMap.det (fderiv 𝕜 V (f x)).toLinearMap := by
  rw [fderiv_pullback_of_eq_zero hf hinv hV hzero]
  obtain ⟨e, he⟩ := hinv
  rw [← he, ContinuousLinearMap.inverse_equiv]
  exact LinearMap.det_conj (fderiv 𝕜 V (f x)).toLinearMap e.symm.toLinearEquiv

end DifferentialGeometry.VectorField
end
-- ====== end DifferentialGeometry/Topology/VectorField/Linearization.lean ======

-- ====== begin DifferentialGeometry/Topology/VectorField/VerticalLinearization.lean ======
section


set_option autoImplicit false

open Bundle Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace DifferentialGeometry.VectorField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

section BundleMap

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

theorem mfderiv_tangentBundle {f : N → TangentBundle I M} {x : N}
    (hf : MDifferentiableAt J I.tangent f x) :
    mfderiv J I.tangent f x =
      (mfderiv J I (fun y => (f y).proj) x).prod
        (mfderiv J 𝓘(𝕜, E)
          (fun y => (trivializationAt E (TangentSpace I) (f x).proj (f y)).2) x) := by
  obtain ⟨hb, hv⟩ := (mdifferentiableAt_totalSpace I f).mp hf
  rw [← mfderiv_prodMk hb hv, hf.mfderiv, (hb.prodMk hv).mfderiv]
  congr 1

end BundleMap

theorem mfderiv_tangentBundle_proj_apply (p : TangentBundle I M)
    (w : TangentSpace I.tangent p) :
    mfderiv I.tangent I (Bundle.TotalSpace.proj : TangentBundle I M → M) p w = w.1 := by
  have hh := mfderiv_tangentBundle (I := I) (J := I.tangent)
    (f := id) (x := p) mdifferentiableAt_id
  rw [mfderiv_id] at hh
  have hval := congrArg (fun L : TangentSpace I.tangent p →L[𝕜]
      TangentSpace I.tangent p => (L w).1) hh
  exact hval.symm

def verticalLift (x : M) : TangentSpace I x →L[𝕜]
    TangentSpace I.tangent (zeroSection E (TangentSpace I) x) :=
  ContinuousLinearMap.inr 𝕜 (TangentSpace I x) (TangentSpace I x)

@[simp]
theorem verticalLift_apply (x : M) (v : TangentSpace I x) :
    verticalLift (I := I) x v = (0, v) := rfl

theorem mfderiv_tangentBundle_proj_verticalLift (x : M) (v : TangentSpace I x) :
    mfderiv I.tangent I (Bundle.TotalSpace.proj : TangentBundle I M → M)
      (zeroSection E (TangentSpace I) x) (verticalLift x v) = 0 := by
  rw [mfderiv_tangentBundle_proj_apply]
  rfl

theorem verticalLift_eq_mfderiv_fiberCurve (x : M) (v : TangentSpace I x) :
    verticalLift (I := I) x v =
      mfderiv 𝓘(𝕜, 𝕜) I.tangent
        (fun t : 𝕜 => (⟨x, t • v⟩ : TangentBundle I M)) 0 (1 : 𝕜) := by
  symm
  have heq : (fun t : 𝕜 =>
      (trivializationAt E (TangentSpace I) x (⟨x, t • v⟩ : TangentBundle I M)).2) =
      (fun t : 𝕜 => t • v) := by
    funext t
    change tangentCoordChange I x x x (t • v) = t • v
    exact tangentCoordChange_self (mem_extChartAt_source x)
  have hd : MDifferentiableAt 𝓘(𝕜, 𝕜) I.tangent
      (fun t : 𝕜 => (⟨x, t • v⟩ : TangentBundle I M)) 0 := by
    rw [mdifferentiableAt_totalSpace]
    refine ⟨mdifferentiableAt_const, ?_⟩
    rw [heq]
    exact mdifferentiableAt_id.smul mdifferentiableAt_const
  rw [mfderiv_tangentBundle hd]
  change ((mfderiv 𝓘(𝕜, 𝕜) I (fun _ : 𝕜 => x) 0) (1 : 𝕜),
    (mfderiv 𝓘(𝕜, 𝕜) 𝓘(𝕜, E) _ 0) (1 : 𝕜)) = _
  rw [heq]
  change ((mfderiv 𝓘(𝕜, 𝕜) I (fun _ : 𝕜 => x) 0) (1 : 𝕜),
    (mfderiv (M' := E) 𝓘(𝕜, 𝕜) 𝓘(𝕜, E) (fun t : 𝕜 => t • v : 𝕜 → E) 0) (1 : 𝕜)) = _
  rw [mfderiv_const]
  erw [mfderiv_eq_fderiv]
  let w : E := v
  change ((0 : E), (fderiv 𝕜 (fun t : 𝕜 => t • w) 0) 1) = (0, w)
  simp [fderiv_fun_smul]


theorem mfderiv_zeroSection_apply (x : M) (v : TangentSpace I x) :
    mfderiv I I.tangent (zeroSection E (TangentSpace I)) x v = (v, 0) := by
  exact congrArg (fun p : TangentBundle I.tangent (TangentBundle I M) => p.2)
    (TangentBundle.tangentMap_tangentBundle_pure (I := I) (⟨x, v⟩ : TangentBundle I M))

theorem mfderiv_section {V : ∀ x : M, TangentSpace I x} {x : M}
    (hV : MDifferentiableAt I I.tangent (fun y => (⟨y, V y⟩ : TangentBundle I M)) x) :
    mfderiv I I.tangent (fun y => (⟨y, V y⟩ : TangentBundle I M)) x =
      (ContinuousLinearMap.id 𝕜 (TangentSpace I x)).prod
        (mfderiv I 𝓘(𝕜, E)
          (fun y => (trivializationAt E (TangentSpace I) x ⟨y, V y⟩).2) x) := by
  rw [mfderiv_tangentBundle hV]
  congr 1
  exact mfderiv_id

theorem existsUnique_vertical_linearization {V : ∀ x : M, TangentSpace I x} {x : M}
    (hV : MDifferentiableAt I I.tangent (fun y => (⟨y, V y⟩ : TangentBundle I M)) x)
    (hzero : V x = 0) :
    ∃! L : TangentSpace I x →L[𝕜] TangentSpace I x,
      ∀ v : TangentSpace I x,
        tangentMap I I.tangent (fun y => (⟨y, V y⟩ : TangentBundle I M)) ⟨x, v⟩ =
          ⟨zeroSection E (TangentSpace I) x,
            mfderiv I I.tangent (zeroSection E (TangentSpace I)) x v + verticalLift x (L v)⟩ := by
  let L : TangentSpace I x →L[𝕜] TangentSpace I x :=
    mfderiv I 𝓘(𝕜, E) (fun y => (trivializationAt E (TangentSpace I) x ⟨y, V y⟩).2) x
  refine ⟨L, ?_, ?_⟩
  · intro v
    rw [tangentMap, mfderiv_section hV, mfderiv_zeroSection_apply]
    simp only [hzero, zeroSection, TotalSpace.mk.injEq, true_and]
    apply heq_of_eq
    change (v, L v) = (v + 0, 0 + L v)
    simp only [add_zero, zero_add]
  · intro K hK
    ext v
    have hh := congrArg (fun p : TangentBundle I.tangent (TangentBundle I M) => p.2.2) (hK v)
    rw [tangentMap, mfderiv_section hV, mfderiv_zeroSection_apply] at hh
    change L v = 0 + K v at hh
    simpa only [zero_add] using hh.symm

def linearizationAtZero {V : ∀ x : M, TangentSpace I x} {x : M}
    (hV : MDifferentiableAt I I.tangent (fun y => (⟨y, V y⟩ : TangentBundle I M)) x)
    (hzero : V x = 0) : TangentSpace I x →L[𝕜] TangentSpace I x :=
  (existsUnique_vertical_linearization hV hzero).exists.choose


theorem tangentMap_section_eq_linearizationAtZero
    {V : ∀ x : M, TangentSpace I x} {x : M}
    (hV : MDifferentiableAt I I.tangent (fun y => (⟨y, V y⟩ : TangentBundle I M)) x)
    (hzero : V x = 0) (v : TangentSpace I x) :
    tangentMap I I.tangent (fun y => (⟨y, V y⟩ : TangentBundle I M)) ⟨x, v⟩ =
      ⟨zeroSection E (TangentSpace I) x,
        mfderiv I I.tangent (zeroSection E (TangentSpace I)) x v +
          verticalLift x (linearizationAtZero hV hzero v)⟩ :=
  (existsUnique_vertical_linearization hV hzero).exists.choose_spec v

theorem linearizationAtZero_eq_mfderiv
    {V : ∀ x : M, TangentSpace I x} {x : M}
    (hV : MDifferentiableAt I I.tangent (fun y => (⟨y, V y⟩ : TangentBundle I M)) x)
    (hzero : V x = 0) :
    linearizationAtZero hV hzero =
      mfderiv I 𝓘(𝕜, E)
        (fun y => (trivializationAt E (TangentSpace I) x ⟨y, V y⟩).2) x := by
  ext v
  have hh := congrArg (fun p : TangentBundle I.tangent (TangentBundle I M) => p.2.2)
    (tangentMap_section_eq_linearizationAtZero hV hzero v)
  rw [tangentMap, mfderiv_section hV, mfderiv_zeroSection_apply] at hh
  change (mfderiv I 𝓘(𝕜, E)
    (fun y => (trivializationAt E (TangentSpace I) x ⟨y, V y⟩).2) x) v =
      (0 : TangentSpace I x) + linearizationAtZero hV hzero v at hh
  rw [zero_add] at hh
  exact hh.symm

theorem linearizationAtZero_congr_of_eventuallyEq
    {V W : ∀ x : M, TangentSpace I x} {x : M}
    (hV : MDifferentiableAt I I.tangent (fun y => (⟨y, V y⟩ : TangentBundle I M)) x)
    (hW : MDifferentiableAt I I.tangent (fun y => (⟨y, W y⟩ : TangentBundle I M)) x)
    (hVzero : V x = 0) (hWzero : W x = 0)
    (heq : (fun y => (⟨y, V y⟩ : TangentBundle I M)) =ᶠ[𝓝 x]
      (fun y => (⟨y, W y⟩ : TangentBundle I M))) :
    linearizationAtZero hV hVzero = linearizationAtZero hW hWzero := by
  rw [linearizationAtZero_eq_mfderiv, linearizationAtZero_eq_mfderiv]
  apply Filter.EventuallyEq.mfderiv_eq
  filter_upwards [heq] with y hy
  exact congrArg (fun p : TangentBundle I M =>
    (trivializationAt E (TangentSpace I) x p).2) hy

theorem linearizationAtZero_eq_fderivWithin
    {V : ∀ x : M, TangentSpace I x} {x : M}
    (hV : MDifferentiableAt I I.tangent (fun y => (⟨y, V y⟩ : TangentBundle I M)) x)
    (hzero : V x = 0) :
    linearizationAtZero hV hzero =
      fderivWithin 𝕜
        (fun z : E => (trivializationAt E (TangentSpace I) x
          (⟨(extChartAt I x).symm z, V ((extChartAt I x).symm z)⟩ : TangentBundle I M)).2)
        (range I) (extChartAt I x x) := by
  rw [linearizationAtZero_eq_mfderiv hV hzero]
  exact ((mdifferentiableAt_section I V).mp hV).mfderiv

theorem linearizationAtZero_modelSpace_eq_fderiv {V : E → E} {x : E}
    (hV : MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, E).tangent
      (fun y => (⟨y, V y⟩ : TangentBundle 𝓘(𝕜, E) E)) x) (hzero : V x = 0) :
    linearizationAtZero hV hzero = fderiv 𝕜 V x := by
  rw [linearizationAtZero_eq_fderivWithin hV hzero]
  simp only [mfld_simps, fderivWithin_univ]
  rfl

theorem fromTangentSpace_linearizationAtZero {V : E → E} {x : E}
    (hV : MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, E).tangent
      (fun y => (⟨y, V y⟩ : TangentBundle 𝓘(𝕜, E) E)) x) (hzero : V x = 0) :
    (NormedSpace.fromTangentSpace x).toContinuousLinearMap ∘L
      linearizationAtZero hV hzero ∘L
        (NormedSpace.fromTangentSpace x).symm.toContinuousLinearMap = fderiv 𝕜 V x := by
  rw [linearizationAtZero_modelSpace_eq_fderiv]
  ext v
  rfl

end DifferentialGeometry.VectorField
end
end
-- ====== end DifferentialGeometry/Topology/VectorField/VerticalLinearization.lean ======

-- ====== begin DifferentialGeometry/Topology/VectorField/DiffeomorphLinearization.lean ======
section


open Bundle Set
open scoped Manifold ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.VectorField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 2 N]

private theorem mdifferentiableAt_fiberCurve (x : M) (v : TangentSpace I x) :
    MDifferentiableAt 𝓘(𝕜, 𝕜) I.tangent
      (fun t : 𝕜 => (⟨x, t • v⟩ : TangentBundle I M)) 0 := by
  rw [mdifferentiableAt_totalSpace]
  refine ⟨mdifferentiableAt_const, ?_⟩
  have heq : (fun t : 𝕜 =>
      (trivializationAt E (TangentSpace I) x (⟨x, t • v⟩ : TangentBundle I M)).2) =
      (fun t : 𝕜 => t • v) := by
    funext t
    change tangentCoordChange I x x x (t • v) = t • v
    exact tangentCoordChange_self (mem_extChartAt_source x)
  rw [heq]
  exact mdifferentiableAt_id.smul mdifferentiableAt_const

theorem mfderiv_tangentMap_verticalLift {f : M → N} (hf : ContMDiff I J 2 f) (x : M) (v : TangentSpace I x) :
    mfderiv I.tangent J.tangent (tangentMap I J f)
      (zeroSection E (TangentSpace I) x) (verticalLift x v) =
      verticalLift (f x) (mfderiv I J f x v) := by
  have hTf : MDifferentiable I.tangent J.tangent (tangentMap I J f) :=
    (hf.contMDiff_tangentMap (m := 1) (by norm_num)).mdifferentiable one_ne_zero
  have heq : (tangentMap I J f ∘ (fun t : 𝕜 => (⟨x, t • v⟩ : TangentBundle I M))) =
      (fun t : 𝕜 => (⟨f x, t • mfderiv I J f x v⟩ : TangentBundle J N)) := by
    funext t
    simp [tangentMap, map_smul]
  have hh := mfderiv_comp_apply (I := 𝓘(𝕜, 𝕜)) (I' := I.tangent)
    (I'' := J.tangent) (x := (0 : 𝕜))
    (hTf (⟨x, 0 • v⟩ : TangentBundle I M)) (mdifferentiableAt_fiberCurve x v) (1 : 𝕜)
  rw [heq, ← verticalLift_eq_mfderiv_fiberCurve, ← verticalLift_eq_mfderiv_fiberCurve] at hh
  have hbase : (⟨x, (0 : 𝕜) • v⟩ : TangentBundle I M) = zeroSection E (TangentSpace I) x :=
    congrArg (fun w : TangentSpace I x => (⟨x, w⟩ : TangentBundle I M)) (zero_smul 𝕜 v)
  rw [hbase] at hh
  exact hh.symm

theorem mfderiv_tangentMap_zeroSection {f : M → N} (hf : ContMDiff I J 2 f) (x : M) (v : TangentSpace I x) :
    mfderiv I.tangent J.tangent (tangentMap I J f)
      (zeroSection E (TangentSpace I) x)
      (mfderiv I I.tangent (zeroSection E (TangentSpace I)) x v) =
    mfderiv J J.tangent (zeroSection F (TangentSpace J)) (f x) (mfderiv I J f x v) := by
  have hTf : MDifferentiable I.tangent J.tangent (tangentMap I J f) :=
    (hf.contMDiff_tangentMap (m := 1) (by norm_num)).mdifferentiable one_ne_zero
  have heq : tangentMap I J f ∘ zeroSection E (TangentSpace I) =
      zeroSection F (TangentSpace J) ∘ f := by
    funext y
    simp only [Function.comp_apply, tangentMap, zeroSection, TotalSpace.mk.injEq, heq_eq_eq, true_and]
    exact map_zero (mfderiv I J f y)
  have hh := mfderiv_comp_apply (I := I) (I' := I.tangent) (I'' := J.tangent)
    (x := x) (hTf _) (Bundle.mdifferentiableAt_zeroSection 𝕜 (TangentSpace I)) v
  rw [heq, mfderiv_comp_apply _ (Bundle.mdifferentiableAt_zeroSection 𝕜 (TangentSpace J))
    (hf.mdifferentiableAt (by norm_num))] at hh
  exact hh.symm

private theorem mfderiv_section_at_zero
    {V : ∀ x : M, TangentSpace I x} {x : M}
    (hV : MDifferentiableAt I I.tangent (fun y => (⟨y, V y⟩ : TangentBundle I M)) x)
    (hzero : V x = 0) (v : TangentSpace I x) :
    mfderiv I I.tangent (fun y => (⟨y, V y⟩ : TangentBundle I M)) x v =
      mfderiv I I.tangent (zeroSection E (TangentSpace I)) x v +
        verticalLift x (linearizationAtZero hV hzero v) :=
  congrArg (fun p : TangentBundle I.tangent (TangentBundle I M) => p.2)
    (tangentMap_section_eq_linearizationAtZero hV hzero v)

theorem linearizationAtZero_intertwining {f : M → N} (hf : ContMDiff I J 2 f)
    {V : ∀ x : M, TangentSpace I x} {W : ∀ y : N, TangentSpace J y} {x : M}
    (hV : MDifferentiableAt I I.tangent (fun y => (⟨y, V y⟩ : TangentBundle I M)) x)
    (hW : MDifferentiableAt J J.tangent (fun y => (⟨y, W y⟩ : TangentBundle J N)) (f x))
    (hVzero : V x = 0) (hWzero : W (f x) = 0)
    (hrelated : tangentMap I J f ∘ (fun y => (⟨y, V y⟩ : TangentBundle I M)) =
      (fun y => (⟨y, W y⟩ : TangentBundle J N)) ∘ f) :
    mfderiv I J f x ∘L linearizationAtZero hV hVzero =
      linearizationAtZero hW hWzero ∘L mfderiv I J f x := by
  have hTf : MDifferentiable I.tangent J.tangent (tangentMap I J f) :=
    (hf.contMDiff_tangentMap (m := 1) (by norm_num)).mdifferentiable one_ne_zero
  ext v
  have hh := mfderiv_comp_apply (I := I) (I' := I.tangent) (I'' := J.tangent)
    (x := x) (hTf _) hV v
  rw [hrelated, mfderiv_comp_apply _ hW (hf.mdifferentiableAt (by norm_num)),
    mfderiv_section_at_zero hW hWzero,
    mfderiv_section_at_zero hV hVzero] at hh
  have hbase : (⟨x, V x⟩ : TangentBundle I M) = zeroSection E (TangentSpace I) x :=
    congrArg (fun w : TangentSpace I x => (⟨x, w⟩ : TangentBundle I M)) hVzero
  rw [hbase, map_add, mfderiv_tangentMap_zeroSection hf,
    mfderiv_tangentMap_verticalLift hf] at hh
  rw [mfderiv_zeroSection_apply] at hh
  have hh' := congrArg (fun w : TangentSpace J.tangent
    (zeroSection F (TangentSpace J) (f x)) => w.2) hh
  change (0 : TangentSpace J (f x)) + linearizationAtZero hW hWzero (mfderiv I J f x v) =
    (0 : TangentSpace J (f x)) + mfderiv I J f x (linearizationAtZero hV hVzero v) at hh'
  rw [zero_add, zero_add] at hh'
  exact hh'.symm

omit [IsManifold I 2 M] [IsManifold J 2 N] in
private theorem mfderiv_diffeomorph_inverse_identities {n : ℕ∞ω}
    (f : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0) (x : M) :
    (mfderiv J I f.symm (f x) ∘L mfderiv I J f x =
      ContinuousLinearMap.id 𝕜 (TangentSpace I x)) ∧
    (mfderiv I J f x ∘L mfderiv J I f.symm (f x) =
      ContinuousLinearMap.id 𝕜 (TangentSpace J (f x))) := by
  have hleft : mfderiv J I f.symm (f x) ∘L mfderiv I J f x =
      ContinuousLinearMap.id 𝕜 (TangentSpace I x) := by
    rw [← mfderiv_comp _ (f.symm.mdifferentiable hn _) (f.mdifferentiable hn _)]
    have hh : (f.symm ∘ f : M → M) = id := by ext y; exact f.symm_apply_apply y
    rw [hh]
    exact mfderiv_id
  have hright : mfderiv I J f x ∘L mfderiv J I f.symm (f x) =
      ContinuousLinearMap.id 𝕜 (TangentSpace J (f x)) := by
    have hh := mfderiv_comp (f x) (f.mdifferentiable hn _) (f.symm.mdifferentiable hn _)
    have heq : (f ∘ f.symm : N → N) = id := by ext y; exact f.apply_symm_apply y
    rw [heq, mfderiv_id, f.symm_apply_apply] at hh
    exact hh.symm
  exact ⟨hleft, hright⟩

omit [IsManifold I 2 M] [IsManifold J 2 N] in
theorem isInvertible_mfderiv_diffeomorph {n : ℕ∞ω}
    (f : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0) (x : M) :
    (mfderiv I J f x).IsInvertible := by
  obtain ⟨hleft, hright⟩ := mfderiv_diffeomorph_inverse_identities f hn x
  exact ContinuousLinearMap.IsInvertible.of_inverse hright hleft

omit [IsManifold I 2 M] [IsManifold J 2 N] in
theorem inverse_mfderiv_diffeomorph {n : ℕ∞ω}
    (f : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0) (x : M) :
    (mfderiv I J f x).inverse = mfderiv J I f.symm (f x) := by
  obtain ⟨hleft, hright⟩ := mfderiv_diffeomorph_inverse_identities f hn x
  exact ContinuousLinearMap.inverse_eq hright hleft

omit [IsManifold I 2 M] [IsManifold J 2 N] in
theorem mpullback_diffeomorph_graph {n : ℕ∞ω}
    (f : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0) (V : ∀ y : N, TangentSpace J y) :
    (fun x => (⟨x, _root_.VectorField.mpullback I J f V x⟩ : TangentBundle I M)) =
      tangentMap J I f.symm ∘ (fun y => (⟨y, V y⟩ : TangentBundle J N)) ∘ f := by
  funext x
  simp only [Function.comp_apply, tangentMap, _root_.VectorField.mpullback,
    inverse_mfderiv_diffeomorph f hn x]
  apply TotalSpace.ext
  · exact (f.symm_apply_apply x).symm
  · rfl

theorem mdifferentiableAt_mpullback_diffeomorph {n : ℕ∞ω}
    (f : M ≃ₘ^n⟮I, J⟯ N) (hmn : 2 ≤ n)
    {V : ∀ y : N, TangentSpace J y} {x : M}
    (hV : MDifferentiableAt J J.tangent (fun y => (⟨y, V y⟩ : TangentBundle J N)) (f x)) :
    MDifferentiableAt I I.tangent
      (fun y => (⟨y, _root_.VectorField.mpullback I J f V y⟩ : TangentBundle I M)) x := by
  rw [mpullback_diffeomorph_graph f (ne_of_gt (lt_of_lt_of_le (by norm_num) hmn))]
  exact (((f.symm.contMDiff.of_le hmn).contMDiff_tangentMap (m := 1) (by norm_num)).mdifferentiableAt
    one_ne_zero).comp x (hV.comp x (f.mdifferentiable (ne_of_gt (lt_of_lt_of_le (by norm_num) hmn)) x))

omit [IsManifold I 2 M] [IsManifold J 2 N] in
theorem tangentMap_mpullback_diffeomorph {n : ℕ∞ω}
    (f : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0) (V : ∀ y : N, TangentSpace J y) :
    tangentMap I J f ∘
      (fun x => (⟨x, _root_.VectorField.mpullback I J f V x⟩ : TangentBundle I M)) =
      (fun y => (⟨y, V y⟩ : TangentBundle J N)) ∘ f := by
  funext x
  simp only [Function.comp_apply, tangentMap, _root_.VectorField.mpullback,
    TotalSpace.mk.injEq, heq_eq_eq, true_and]
  exact (isInvertible_mfderiv_diffeomorph f hn x).self_apply_inverse (V (f x))

omit [IsManifold I 2 M] [IsManifold J 2 N] in
theorem mpullback_diffeomorph_eq_zero_iff {n : ℕ∞ω}
    (f : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0) (V : ∀ y : N, TangentSpace J y) (x : M) :
    _root_.VectorField.mpullback I J f V x = 0 ↔ V (f x) = 0 := by
  change (mfderiv I J f x).inverse (V (f x)) = 0 ↔ V (f x) = 0
  constructor
  · intro hp
    have hh := (isInvertible_mfderiv_diffeomorph f hn x).self_apply_inverse (V (f x))
    rw [hp, map_zero] at hh
    exact hh.symm
  · intro hz
    rw [hz]
    exact map_zero _

theorem linearizationAtZero_mpullback_diffeomorph {n : ℕ∞ω}
    (f : M ≃ₘ^n⟮I, J⟯ N) (hmn : 2 ≤ n)
    {V : ∀ y : N, TangentSpace J y} {x : M}
    (hV : MDifferentiableAt J J.tangent (fun y => (⟨y, V y⟩ : TangentBundle J N)) (f x))
    (hzero : V (f x) = 0) :
    linearizationAtZero (mdifferentiableAt_mpullback_diffeomorph f hmn hV)
      ((mpullback_diffeomorph_eq_zero_iff f (ne_of_gt (lt_of_lt_of_le (by norm_num) hmn)) V x).mpr hzero) =
    (mfderiv I J f x).inverse ∘L linearizationAtZero hV hzero ∘L mfderiv I J f x := by
  have hP := mdifferentiableAt_mpullback_diffeomorph f hmn hV
  have hPzero := (mpullback_diffeomorph_eq_zero_iff f (ne_of_gt (lt_of_lt_of_le (by norm_num) hmn)) V x).mpr hzero
  have hh := linearizationAtZero_intertwining (f.contMDiff.of_le hmn) hP hV hPzero hzero
    (tangentMap_mpullback_diffeomorph f (ne_of_gt (lt_of_lt_of_le (by norm_num) hmn)) V)
  ext v
  have hh' := congrArg (fun A : TangentSpace I x →L[𝕜] TangentSpace J (f x) =>
    (mfderiv I J f x).inverse (A v)) hh
  change (mfderiv I J f x).inverse (mfderiv I J f x (linearizationAtZero hP hPzero v)) =
    (mfderiv I J f x).inverse (linearizationAtZero hV hzero (mfderiv I J f x v)) at hh'
  rw [(isInvertible_mfderiv_diffeomorph f (ne_of_gt (lt_of_lt_of_le (by norm_num) hmn)) x).inverse_apply_self] at hh'
  exact hh'

theorem det_linearizationAtZero_mpullback_diffeomorph {n : ℕ∞ω}
    (f : M ≃ₘ^n⟮I, J⟯ N) (hmn : 2 ≤ n)
    {V : ∀ y : N, TangentSpace J y} {x : M}
    (hV : MDifferentiableAt J J.tangent (fun y => (⟨y, V y⟩ : TangentBundle J N)) (f x))
    (hzero : V (f x) = 0) :
    LinearMap.det (linearizationAtZero (mdifferentiableAt_mpullback_diffeomorph f hmn hV)
      ((mpullback_diffeomorph_eq_zero_iff f (ne_of_gt (lt_of_lt_of_le (by norm_num) hmn)) V x).mpr hzero)).toLinearMap =
    LinearMap.det (linearizationAtZero hV hzero).toLinearMap := by
  rw [linearizationAtZero_mpullback_diffeomorph f hmn hV hzero]
  obtain ⟨e, he⟩ := isInvertible_mfderiv_diffeomorph f (ne_of_gt (lt_of_lt_of_le (by norm_num) hmn)) x
  rw [← he, ContinuousLinearMap.inverse_equiv]
  exact LinearMap.det_conj (linearizationAtZero hV hzero).toLinearMap e.symm.toLinearEquiv

end DifferentialGeometry.VectorField
end
end
-- ====== end DifferentialGeometry/Topology/VectorField/DiffeomorphLinearization.lean ======
