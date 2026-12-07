-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Elliptic/WithBoundary/InteriorSmoothBridge.lean, DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletH1Compl.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Elliptic.WithBoundary.InteriorVariational

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Elliptic/WithBoundary/InteriorSmoothBridge.lean ======
section


open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace WithBoundary

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open DifferentialGeometry.Geometry.Operator.WithBoundary

private local instance : MeasurableSpace (EuclideanSpace ℝ (Fin n)) :=
  borel _
private local instance : BorelSpace (EuclideanSpace ℝ (Fin n)) := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private abbrev I_half (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

variable [T2Space M] [CompactSpace M]

omit [CompactSpace M] in
def InteriorSmoothScalar.oneSubLaplacian
    {g : SmoothRiemannianMetric (I_half n) M}
    (u : InteriorSmoothScalar g) : InteriorSmoothScalar g where
  toFun := fun x => u.toFun x -
    ΔGWithBoundary (I := I_half n) g u.smooth u.interior_support x
  smooth := by
    refine contMDiff_of_tsupport fun x hx => ?_
    have hx' : x ∈ tsupport u.toFun := by
      rcases (tsupport_sub (f := u.toFun)
        (g := ΔGWithBoundary (I := I_half n) g u.smooth u.interior_support)) hx with
        hx | hx
      · exact hx
      · exact tsupport_Δ_g_with_boundary_subset
          (I := I_half n) g u.smooth u.interior_support hx
    have hΔ : ContMDiffAt (I_half n) 𝓘(ℝ, ℝ) ∞
        (ΔGWithBoundary (I := I_half n) g u.smooth u.interior_support) x :=
      ((Δ_g_with_boundary_contMDiffOn_interior
          (I := I_half n) g u.smooth u.interior_support)
        x (u.interior_support hx')).contMDiffAt
          ((I_half n).isOpen_interior (n := ∞) (by simp) |>.mem_nhds
            (u.interior_support hx'))
    exact u.smooth.contMDiffAt.sub hΔ
  interior_support := by
    refine (tsupport_sub (f := u.toFun)
      (g := ΔGWithBoundary (I := I_half n) g u.smooth u.interior_support)).trans ?_
    exact union_subset u.interior_support
      ((tsupport_Δ_g_with_boundary_subset
        (I := I_half n) g u.smooth u.interior_support).trans u.interior_support)

omit [CompactSpace M] in
@[simp] theorem InteriorSmoothScalar.oneSubLaplacian_toFun
    {g : SmoothRiemannianMetric (I_half n) M}
    (u : InteriorSmoothScalar g) (x : M) :
    u.oneSubLaplacian.toFun x = u.toFun x -
      ΔGWithBoundary (I := I_half n) g u.smooth u.interior_support x := rfl

omit [CompactSpace M] in
lemma InteriorSmoothScalar.oneSubLap_continuous
    {g : SmoothRiemannianMetric (I_half n) M} (u : InteriorSmoothScalar g) :
    Continuous (fun x : M =>
      u.toFun x - ΔGWithBoundary (I := I_half n) g u.smooth u.interior_support x) :=
  u.smooth.continuous.sub
    (Δ_g_with_boundary_continuous (I := I_half n) g u.smooth u.interior_support)

lemma InteriorSmoothScalar.oneSubLap_memLp
    {g : SmoothRiemannianMetric (I_half n) M} (u : InteriorSmoothScalar g) :
    MemLp (fun x : M =>
        u.toFun x - ΔGWithBoundary (I := I_half n) g u.smooth u.interior_support x)
      2 (riemannianVolumeMeasure (I := I_half n) (M := M) g) := by
  have : IsFiniteMeasureOnCompacts
      (riemannianVolumeMeasure (I := I_half n) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I_half n) (M := M) g
  exact u.oneSubLap_continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

noncomputable def InteriorSmoothScalar.oneSubLapClassicalLp
    {g : SmoothRiemannianMetric (I_half n) M} (u : InteriorSmoothScalar g) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I_half n) (M := M) g) :=
  u.oneSubLap_memLp.toLp _

theorem InteriorSmoothScalar.smoothToLpInterior_oneSubLaplacian
    {g : SmoothRiemannianMetric (I_half n) M} (u : InteriorSmoothScalar g) :
    smoothToLpInterior g u.oneSubLaplacian = u.oneSubLapClassicalLp := by
  apply Lp.ext
  exact (MemLp.coeFn_toLp u.oneSubLaplacian.memLp_two).trans
    (MemLp.coeFn_toLp u.oneSubLap_memLp).symm

theorem interiorSmoothScalarH1Inner_eq_integral_oneSubLap_mul
    {g : SmoothRiemannianMetric (I_half n) M}
    (u v : InteriorSmoothScalar g) :
    interiorSmoothScalarH1Inner u v =
      ∫ x, (u.toFun x - ΔGWithBoundary (I := I_half n) g u.smooth u.interior_support x)
        * v.toFun x
        ∂(riemannianVolumeMeasure (I := I_half n) (M := M) g) := by
  unfold interiorSmoothScalarH1Inner
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := I_half n) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I_half n) (M := M) g
  have hu_support : HasCompactSupport u.toFun := HasCompactSupport.of_compactSpace _
  have hv_support : HasCompactSupport v.toFun := HasCompactSupport.of_compactSpace _
  have hgreen :
      ∫ x, g.inner x (gradFun (I := I_half n) g v.toFun x)
            (gradFun (I := I_half n) g u.toFun x)
          ∂(riemannianVolumeMeasure (I := I_half n) (M := M) g) =
        -∫ x, v.toFun x * ΔGWithBoundary (I := I_half n) g u.smooth u.interior_support x
          ∂(riemannianVolumeMeasure (I := I_half n) (M := M) g) :=
    integral_inner_grad_eq_neg_integral_smul_laplacian_with_boundary
      (I := I_half n) g v.smooth u.smooth v.interior_support u.interior_support hu_support
  have hsymm :
      (∫ x, g.inner x (gradFun (I := I_half n) g u.toFun x)
            (gradFun (I := I_half n) g v.toFun x)
          ∂(riemannianVolumeMeasure (I := I_half n) (M := M) g)) =
      ∫ x, g.inner x (gradFun (I := I_half n) g v.toFun x)
            (gradFun (I := I_half n) g u.toFun x)
          ∂(riemannianVolumeMeasure (I := I_half n) (M := M) g) := by
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro x
    exact g.symm x _ _
  have hsec_eq : (fun x : M => g.inner x
        ((gradGWithBoundarySection
            (I := I_half n) g u.smooth u.interior_support :
          Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (I_half n) : M → Type _)⟯) x)
        ((gradGWithBoundarySection
            (I := I_half n) g v.smooth v.interior_support :
          Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (I_half n) : M → Type _)⟯) x)) =
      (fun x : M => g.inner x
        (gradFun (I := I_half n) g u.toFun x)
        (gradFun (I := I_half n) g v.toFun x)) := by
    funext x
    rfl
  rw [hsec_eq]
  rw [hsymm, hgreen]
  have hΔu_cont : Continuous
      (ΔGWithBoundary (I := I_half n) g u.smooth u.interior_support) :=
    Δ_g_with_boundary_continuous (I := I_half n) g u.smooth u.interior_support
  have hu_cont : Continuous u.toFun := u.smooth.continuous
  have hv_cont : Continuous v.toFun := v.smooth.continuous
  have h_uv : Integrable (fun x : M => u.toFun x * v.toFun x)
      (riemannianVolumeMeasure (I := I_half n) (M := M) g) :=
    (hu_cont.mul hv_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h_vΔu : Integrable
      (fun x : M => v.toFun x *
        ΔGWithBoundary (I := I_half n) g u.smooth u.interior_support x)
      (riemannianVolumeMeasure (I := I_half n) (M := M) g) :=
    (hv_cont.mul hΔu_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ x : M,
      (u.toFun x - ΔGWithBoundary (I := I_half n) g u.smooth u.interior_support x)
        * v.toFun x =
        u.toFun x * v.toFun x -
          v.toFun x * ΔGWithBoundary (I := I_half n) g u.smooth u.interior_support x := by
    intro x; ring
  rw [show (fun x : M =>
      (u.toFun x - ΔGWithBoundary (I := I_half n) g u.smooth u.interior_support x)
        * v.toFun x) =
      (fun x : M =>
        u.toFun x * v.toFun x -
          v.toFun x * ΔGWithBoundary (I := I_half n) g u.smooth u.interior_support x)
      from funext hpt]
  rw [integral_sub h_uv h_vΔu]
  ring

theorem interiorSmoothScalarH1Inner_eq_lpInner_oneSubLap
    {g : SmoothRiemannianMetric (I_half n) M} (u v : InteriorSmoothScalar g) :
    interiorSmoothScalarH1Inner u v =
      ⟪u.oneSubLapClassicalLp, smoothToLpInterior g v⟫_ℝ := by
  rw [interiorSmoothScalarH1Inner_eq_integral_oneSubLap_mul]
  rw [MeasureTheory.L2.inner_def
    (𝕜 := ℝ)]
  have hae_lhs : (u.oneSubLapClassicalLp :
      Lp ℝ 2 (riemannianVolumeMeasure (I := I_half n) (M := M) g)) =ᵐ[
      riemannianVolumeMeasure (I := I_half n) (M := M) g]
      (fun x : M =>
        u.toFun x - ΔGWithBoundary (I := I_half n) g u.smooth u.interior_support x) := by
    exact MemLp.coeFn_toLp u.oneSubLap_memLp
  have hae_rhs : (smoothToLpInterior g v :
      Lp ℝ 2 (riemannianVolumeMeasure (I := I_half n) (M := M) g)) =ᵐ[
      riemannianVolumeMeasure (I := I_half n) (M := M) g]
      v.toFun :=
    MemLp.coeFn_toLp v.memLp_two
  refine integral_congr_ae ?_
  filter_upwards [hae_lhs, hae_rhs] with x hl hr
  rw [hl, hr]
  show (u.toFun x - ΔGWithBoundary (I := I_half n) g u.smooth u.interior_support x) *
      v.toFun x = _
  rw [show @inner ℝ _ _
        (u.toFun x - ΔGWithBoundary (I := I_half n) g u.smooth u.interior_support x)
        (v.toFun x) =
      v.toFun x *
        (u.toFun x - ΔGWithBoundary (I := I_half n) g u.smooth u.interior_support x)
      from RCLike.inner_apply _ _]
  ring

lemma inner_smoothToH1ComplInterior_smoothToH1ComplInterior
    {g : SmoothRiemannianMetric (I_half n) M} (u v : InteriorSmoothScalar g) :
    ⟪smoothToH1ComplInterior g u, smoothToH1ComplInterior g v⟫_ℝ =
      interiorSmoothScalarH1Inner u v := by
  unfold smoothToH1ComplInterior
  change ⟪((u : H1ComplInterior g) : H1ComplInterior g),
        ((v : H1ComplInterior g) : H1ComplInterior g)⟫_ℝ =
      interiorSmoothScalarH1Inner u v
  rw [UniformSpace.Completion.inner_coe (𝕜 := ℝ) u v]
  rfl

lemma H1ComplInteriorBilin_smoothToH1ComplInterior_smoothToH1ComplInterior
    {g : SmoothRiemannianMetric (I_half n) M} (u v : InteriorSmoothScalar g) :
    H1ComplInteriorBilin g (smoothToH1ComplInterior g u) (smoothToH1ComplInterior g v) =
      interiorSmoothScalarH1Inner u v := by
  rw [H1ComplInteriorBilin_apply]
  exact inner_smoothToH1ComplInterior_smoothToH1ComplInterior u v

theorem interiorSmoothScalar_bilin_eq_lpFunctional_smooth
    {g : SmoothRiemannianMetric (I_half n) M}
    (u v : InteriorSmoothScalar g) :
    H1ComplInteriorBilin g (smoothToH1ComplInterior g u) (smoothToH1ComplInterior g v) =
      lpFunctionalCLMInterior g u.oneSubLapClassicalLp (smoothToH1ComplInterior g v) := by
  rw [H1ComplInteriorBilin_smoothToH1ComplInterior_smoothToH1ComplInterior,
    interiorSmoothScalarH1Inner_eq_lpInner_oneSubLap]
  rw [lpFunctionalCLMInterior_apply, H1ComplInteriorToLp_smoothToH1ComplInterior]
  exact real_inner_comm _ _

theorem denseRange_smoothToH1ComplInterior
    (g : SmoothRiemannianMetric (I_half n) M) :
    DenseRange (smoothToH1ComplInterior g) := by
  unfold smoothToH1ComplInterior
  rw [show (UniformSpace.Completion.toComplL :
      InteriorSmoothScalar g → H1ComplInterior g) =
      ((↑) : InteriorSmoothScalar g →
        UniformSpace.Completion (InteriorSmoothScalar g)) from
      UniformSpace.Completion.coe_toComplL]
  exact UniformSpace.Completion.denseRange_coe

theorem smoothToH1ComplInterior_bilin_eq_lpFunctional
    {g : SmoothRiemannianMetric (I_half n) M}
    (u : InteriorSmoothScalar g) (w : H1ComplInterior g) :
    H1ComplInteriorBilin g (smoothToH1ComplInterior g u) w =
      lpFunctionalCLMInterior g u.oneSubLapClassicalLp w := by
  let L : H1ComplInterior g → ℝ := fun w =>
    H1ComplInteriorBilin g (smoothToH1ComplInterior g u) w
  let R : H1ComplInterior g → ℝ := fun w =>
    lpFunctionalCLMInterior g u.oneSubLapClassicalLp w
  change L w = R w
  have hL_cont : Continuous L :=
    (H1ComplInteriorBilin g (smoothToH1ComplInterior g u)).continuous
  have hR_cont : Continuous R :=
    (lpFunctionalCLMInterior g u.oneSubLapClassicalLp).continuous
  have hLR_smooth :
      L ∘ (smoothToH1ComplInterior g) = R ∘ (smoothToH1ComplInterior g) := by
    funext v
    exact interiorSmoothScalar_bilin_eq_lpFunctional_smooth u v
  exact congrFun
    ((denseRange_smoothToH1ComplInterior g).equalizer hL_cont hR_cont hLR_smooth) w

theorem smoothToH1ComplInterior_eq_resolventInterior_oneSubLap
    {g : SmoothRiemannianMetric (I_half n) M}
    (u : InteriorSmoothScalar g) :
    smoothToH1ComplInterior g u =
      resolventInterior g u.oneSubLapClassicalLp := by
  apply ext_inner_right ℝ
  intro w
  rw [show ⟪smoothToH1ComplInterior g u, w⟫_ℝ =
        H1ComplInteriorBilin g (smoothToH1ComplInterior g u) w from rfl]
  rw [smoothToH1ComplInterior_bilin_eq_lpFunctional u w]
  rw [resolventInterior_inner_eq_lpFunctional]
  rw [lpFunctionalCLMInterior_apply]

end WithBoundary
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/WithBoundary/InteriorSmoothBridge.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletH1Compl.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace WithBoundary
namespace Dirichlet

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]

private abbrev I_half (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

variable [T2Space M] [CompactSpace M]

open DifferentialGeometry.Integral.Measure

abbrev SmoothScalarDirichlet (g : SmoothRiemannianMetric (I_half n) M) :=
  InteriorSmoothScalar g

abbrev H1ComplDirichlet (g : SmoothRiemannianMetric (I_half n) M) :=
  H1ComplInterior g

theorem H1ComplDirichlet_eq_completion (g : SmoothRiemannianMetric (I_half n) M) :
    H1ComplDirichlet g = UniformSpace.Completion (SmoothScalarDirichlet g) := rfl

noncomputable def smoothToH1ComplDirichlet
    (g : SmoothRiemannianMetric (I_half n) M) :
    SmoothScalarDirichlet g →L[ℝ] H1ComplDirichlet g :=
  smoothToH1ComplInterior g

theorem denseRange_smoothToH1ComplDirichlet
    (g : SmoothRiemannianMetric (I_half n) M) :
    DenseRange (smoothToH1ComplDirichlet g) := by
  change DenseRange (UniformSpace.Completion.toComplL :
      SmoothScalarDirichlet g →L[ℝ] H1ComplDirichlet g)
  rw [show (UniformSpace.Completion.toComplL :
      SmoothScalarDirichlet g → H1ComplDirichlet g) =
      ((↑) : SmoothScalarDirichlet g →
        UniformSpace.Completion (SmoothScalarDirichlet g)) from
      UniformSpace.Completion.coe_toComplL]
  exact UniformSpace.Completion.denseRange_coe

noncomputable def smoothToLpDirichlet (g : SmoothRiemannianMetric (I_half n) M) :
    SmoothScalarDirichlet g →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := I_half n) (M := M) g) :=
  smoothToLpInterior g

noncomputable def H1ComplDirichletToLp (g : SmoothRiemannianMetric (I_half n) M) :
    H1ComplDirichlet g →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := I_half n) (M := M) g) :=
  H1ComplInteriorToLp g

@[simp] lemma H1ComplDirichletToLp_smoothToH1ComplDirichlet
    (g : SmoothRiemannianMetric (I_half n) M)
    (f : SmoothScalarDirichlet g) :
    H1ComplDirichletToLp g (smoothToH1ComplDirichlet g f) =
      smoothToLpDirichlet g f :=
  H1ComplInteriorToLp_smoothToH1ComplInterior g f

noncomputable def resolventDirichlet
    (g : SmoothRiemannianMetric (I_half n) M) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I_half n) (M := M) g) →L[ℝ]
      H1ComplDirichlet g :=
  resolventInterior g

theorem resolventDirichlet_inner_eq_lpFunctional
    (g : SmoothRiemannianMetric (I_half n) M)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := I_half n) (M := M) g))
    (v : H1ComplDirichlet g) :
    ⟪resolventDirichlet g f, v⟫_ℝ = ⟪H1ComplDirichletToLp g v, f⟫_ℝ :=
  resolventInterior_inner_eq_lpFunctional g f v

theorem smoothToH1ComplDirichlet_eq_resolventDirichlet_oneSubLap
    {g : SmoothRiemannianMetric (I_half n) M}
    (u : SmoothScalarDirichlet g) :
    smoothToH1ComplDirichlet g u = resolventDirichlet g u.oneSubLapClassicalLp :=
  smoothToH1ComplInterior_eq_resolventInterior_oneSubLap u

theorem denseRange_resolventDirichlet
    (g : SmoothRiemannianMetric (I_half n) M) :
    DenseRange (resolventDirichlet g) := by
  apply Dense.mono _ (denseRange_smoothToH1ComplDirichlet g)
  rintro _ ⟨u, rfl⟩
  exact ⟨u.oneSubLapClassicalLp,
    smoothToH1ComplDirichlet_eq_resolventDirichlet_oneSubLap u |>.symm⟩

theorem H1ComplDirichletToLp_injective
    (g : SmoothRiemannianMetric (I_half n) M) :
    Function.Injective (H1ComplDirichletToLp g) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  apply (denseRange_resolventDirichlet g).eq_zero_of_inner_right ℝ
  intro f
  have h := resolventDirichlet_inner_eq_lpFunctional g f v
  rw [hv, inner_zero_left] at h
  exact h

end Dirichlet
end WithBoundary
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletH1Compl.lean ======
