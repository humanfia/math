-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Elliptic/Operator/SmoothDenseLp.lean, DifferentialGeometry/Analysis/Elliptic/Operator/Variational.lean, DifferentialGeometry/Analysis/Elliptic/Operator/SmoothBridge.lean, DifferentialGeometry/Analysis/Elliptic/Operator/VariationalLaplacian.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Geometry.Manifold.BumpFunction
import Submission.DG.Analysis.Elliptic.Regularity.LaplacianDomain.L2
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Dual
import Submission.DG.Analysis.Elliptic.Operator.DirichletForm
import Submission.DG.Geometry.Metric.PointwiseInner.Bounds
import Submission.DG.Geometry.Operator.Gradient.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Operator/SmoothDenseLp.lean ======
section



noncomputable section

open Bundle Manifold MeasureTheory Set Filter BoundedContinuousFunction
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace BoundedContinuousFunction

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

def SmoothScalar.toContinuousMap {g : SmoothRiemannianMetric I M}
    (f : SmoothScalar g) : C(M, ℝ) :=
  ⟨f.toFun, f.smooth.continuous⟩

omit [Module.Finite ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
@[simp] lemma SmoothScalar.toContinuousMap_apply {g : SmoothRiemannianMetric I M}
    (f : SmoothScalar g) (x : M) :
    f.toContinuousMap x = f.toFun x := rfl

omit [Module.Finite ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
@[simp] lemma SmoothScalar.toContinuousMap_zero {g : SmoothRiemannianMetric I M} :
    (0 : SmoothScalar g).toContinuousMap = (0 : C(M, ℝ)) := by
  ext x
  rfl

omit [Module.Finite ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
@[simp] lemma SmoothScalar.toContinuousMap_add {g : SmoothRiemannianMetric I M}
    (f h : SmoothScalar g) :
    (f + h).toContinuousMap = f.toContinuousMap + h.toContinuousMap := by
  ext x
  rfl

omit [Module.Finite ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
@[simp] lemma SmoothScalar.toContinuousMap_smul {g : SmoothRiemannianMetric I M}
    (c : ℝ) (f : SmoothScalar g) :
    (c • f).toContinuousMap = c • f.toContinuousMap := by
  ext x
  rfl

def SmoothScalar.one (g : SmoothRiemannianMetric I M) : SmoothScalar g where
  toFun := fun _ => (1 : ℝ)
  smooth := contMDiff_const

omit [Module.Finite ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
@[simp] lemma SmoothScalar.one_toFun (g : SmoothRiemannianMetric I M) :
    (SmoothScalar.one g).toFun = fun _ : M => (1 : ℝ) := rfl

def SmoothScalar.mul {g : SmoothRiemannianMetric I M} (f h : SmoothScalar g) :
    SmoothScalar g where
  toFun := fun x => f.toFun x * h.toFun x
  smooth := f.smooth.mul h.smooth

omit [Module.Finite ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
@[simp] lemma SmoothScalar.mul_toFun {g : SmoothRiemannianMetric I M}
    (f h : SmoothScalar g) :
    (SmoothScalar.mul f h).toFun = fun x => f.toFun x * h.toFun x := rfl

def SmoothScalar.imageInContinuousMap (g : SmoothRiemannianMetric I M) :
    Set C(M, ℝ) :=
  { φ : C(M, ℝ) | ∃ f : SmoothScalar g, f.toContinuousMap = φ }

def smoothScalarSubalgebra (g : SmoothRiemannianMetric I M) :
    Subalgebra ℝ C(M, ℝ) where
  carrier := SmoothScalar.imageInContinuousMap g
  mul_mem' := by
    rintro φ ψ ⟨f, hf⟩ ⟨h, hh⟩
    refine ⟨SmoothScalar.mul f h, ?_⟩
    ext x
    have h1 : φ x = f.toFun x := by rw [← hf]; rfl
    have h2 : ψ x = h.toFun x := by rw [← hh]; rfl
    change f.toFun x * h.toFun x = (φ * ψ) x
    rw [ContinuousMap.mul_apply, h1, h2]
  one_mem' := ⟨SmoothScalar.one g, by ext x; rfl⟩
  add_mem' := by
    rintro φ ψ ⟨f, hf⟩ ⟨h, hh⟩
    refine ⟨f + h, ?_⟩
    ext x
    have h1 : φ x = f.toFun x := by rw [← hf]; rfl
    have h2 : ψ x = h.toFun x := by rw [← hh]; rfl
    change f.toFun x + h.toFun x = (φ + ψ) x
    rw [ContinuousMap.add_apply, h1, h2]
  zero_mem' := ⟨(0 : SmoothScalar g), by ext x; rfl⟩
  algebraMap_mem' c := by
    refine ⟨c • SmoothScalar.one g, ?_⟩
    apply ContinuousMap.ext
    intro x
    change c * (1 : ℝ) = (algebraMap ℝ C(M, ℝ) c) x
    rw [mul_one, Algebra.algebraMap_eq_smul_one]
    change c = (c • (1 : C(M, ℝ))) x
    rw [ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one]

omit [Module.Finite ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
@[simp] lemma mem_smoothScalarSubalgebra_iff {g : SmoothRiemannianMetric I M}
    {φ : C(M, ℝ)} :
    φ ∈ smoothScalarSubalgebra (I := I) (M := M) g ↔
      ∃ f : SmoothScalar g, f.toContinuousMap = φ := Iff.rfl

omit [I.Boundaryless] [CompactSpace M] in
private lemma exists_smooth_separating
    (x y : M) (hxy : x ≠ y) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ f x = 1 ∧ f y = 0 := by
  classical
  have h_compl_open : IsOpen ({y}ᶜ : Set M) := isOpen_compl_singleton
  have h_x_in_compl : x ∈ ({y}ᶜ : Set M) := by
    intro hx
    rw [Set.mem_singleton_iff] at hx
    exact hxy hx
  have h_compl_mem : ({y}ᶜ : Set M) ∈ 𝓝 x :=
    h_compl_open.mem_nhds h_x_in_compl
  have hbasis := SmoothBumpFunction.nhds_basis_support (I := I) h_compl_mem
  obtain ⟨φ, hφ_tsupp⟩ := hbasis.ex_mem
  refine ⟨(φ : M → ℝ), φ.contMDiff, ?_, ?_⟩
  · exact φ.eq_one
  · by_contra hy
    have hy_support : y ∈ tsupport (φ : M → ℝ) := subset_tsupport _ hy
    have hy_in_compl : y ∈ ({y}ᶜ : Set M) := hφ_tsupp hy_support
    exact hy_in_compl rfl

omit [I.Boundaryless] [CompactSpace M] in
theorem smoothScalarSubalgebra_separatesPoints (g : SmoothRiemannianMetric I M) :
    (smoothScalarSubalgebra (I := I) (M := M) g).SeparatesPoints := by
  intro x y hxy
  obtain ⟨f, hf, hfx, hfy⟩ := exists_smooth_separating (I := I) (M := M) x y hxy
  refine ⟨f, ?_, ?_⟩
  · refine ⟨(⟨f, hf⟩ : SmoothScalar g).toContinuousMap, ?_, rfl⟩
    exact ⟨⟨f, hf⟩, rfl⟩
  · rw [hfx, hfy]
    exact one_ne_zero

omit [I.Boundaryless] in
theorem exists_smoothScalar_sup_close (g : SmoothRiemannianMetric I M)
    (φ : C(M, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : SmoothScalar g, ‖f.toContinuousMap - φ‖ < ε := by
  obtain ⟨g', hg'_lt⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
      (smoothScalarSubalgebra (I := I) (M := M) g)
      (smoothScalarSubalgebra_separatesPoints (I := I) (M := M) g) φ ε hε
  obtain ⟨f, hf⟩ := g'.2
  refine ⟨f, ?_⟩
  rw [hf]
  exact hg'_lt

omit [I.Boundaryless] [CompactSpace M] in
private lemma eLpNorm_two_le_of_norm_le [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (φ : M → ℝ) (hφ : Continuous φ) (K : ℝ)
    (hK : ∀ x, ‖φ x‖ ≤ K) :
    eLpNorm φ 2 (riemannianVolumeMeasure (I := I) (M := M) g) ≤
      (riemannianVolumeMeasure (I := I) (M := M) g
          (Set.univ : Set M)) ^ (2 : ℝ≥0∞).toReal⁻¹ *
        ENNReal.ofReal K := by
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  exact MeasureTheory.eLpNorm_le_of_ae_bound (μ := riemannianVolumeMeasure (I := I) (M := M) g)
    (f := φ) (C := K) hφ.aestronglyMeasurable (Filter.Eventually.of_forall hK)

omit [I.Boundaryless] in
private lemma eLpNorm_smooth_sub_bc_le
    (g : SmoothRiemannianMetric I M)
    (f : SmoothScalar g) (ψ : M →ᵇ ℝ) (δ : ℝ)
    (h_pt : ∀ x : M, ‖f.toFun x - ψ x‖ ≤ δ) :
    eLpNorm (fun x : M => f.toFun x - ψ x) 2
        (riemannianVolumeMeasure (I := I) (M := M) g) ≤
      (riemannianVolumeMeasure (I := I) (M := M) g) Set.univ ^
          ((2 : ℝ≥0∞).toReal⁻¹) * ENNReal.ofReal δ := by
  classical
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  have h_diff_cont : Continuous (fun x : M => f.toFun x - ψ x) :=
    f.smooth.continuous.sub ψ.continuous
  exact eLpNorm_two_le_of_norm_le (I := I) (M := M) g _ h_diff_cont δ h_pt

omit [T2Space M] [CompactSpace M] in
private lemma edist_toLp_eq_eLpNorm
    {μ : Measure M} (a b : M → ℝ) (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    edist (ha.toLp a) (hb.toLp b) = eLpNorm (fun x : M => a x - b x) 2 μ := by
  rw [Lp.edist_toLp_toLp]
  rfl

omit [I.Boundaryless] in
private lemma exists_smoothToLp_close_to_memLp
    (g : SmoothRiemannianMetric I M)
    [hμ_fin : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g)]
    [hμ_wreg : (riemannianVolumeMeasure (I := I) (M := M) g).WeaklyRegular]
    (h : M → ℝ) (h_mem : MemLp h 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ f : SmoothScalar g,
      edist (f.memLp_two.toLp f.toFun) (h_mem.toLp h) ≤ ε := by
  classical
  set μvol := riemannianVolumeMeasure (I := I) (M := M) g with hμvol_def
  have h2 : (ε / 2 : ℝ≥0∞) ≠ 0 := by
    rw [Ne, ENNReal.div_eq_zero_iff, not_or]
    exact ⟨hε, ENNReal.ofNat_ne_top⟩
  obtain ⟨ψ_bc, hψ_eLpNorm_le, _hψ_mem⟩ :=
    h_mem.exists_boundedContinuous_eLpNorm_sub_le (E := ℝ) (μ := μvol) (p := 2)
      ENNReal.ofNat_ne_top h2
  have h_finite : μvol Set.univ < ⊤ := IsFiniteMeasure.measure_univ_lt_top
  set Cμ_enn : ℝ≥0∞ := μvol Set.univ ^ ((2 : ℝ≥0∞).toReal⁻¹) with hCμ_enn_def
  have hCμ_enn_ne_top : Cμ_enn ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ ((2 : ℝ≥0∞).toReal⁻¹))
      h_finite.ne
  obtain ⟨δ_real, hδ_pos, hδ_bound⟩ :
      ∃ δ_real : ℝ, 0 < δ_real ∧ Cμ_enn * ENNReal.ofReal δ_real ≤ ε / 2 := by
    by_cases h_top : ε / 2 = ⊤
    · refine ⟨1, by norm_num, ?_⟩
      rw [h_top]; exact le_top
    · set Cμ : ℝ := Cμ_enn.toReal with hCμ_def
      have hCμ_nn : 0 ≤ Cμ := ENNReal.toReal_nonneg
      set δ_real : ℝ := (ε / 2).toReal / (Cμ + 1) with hδ_def
      have hε2_pos : 0 < (ε / 2).toReal := by
        rw [ENNReal.toReal_pos_iff]
        exact ⟨pos_iff_ne_zero.mpr h2, lt_top_iff_ne_top.mpr h_top⟩
      have hCμ1_pos : 0 < Cμ + 1 := by linarith
      have hδ_pos : 0 < δ_real := by positivity
      refine ⟨δ_real, hδ_pos, ?_⟩
      have hCμ_enn_eq : Cμ_enn = ENNReal.ofReal Cμ := by
        rw [hCμ_def, ENNReal.ofReal_toReal hCμ_enn_ne_top]
      rw [hCμ_enn_eq, ← ENNReal.ofReal_mul hCμ_nn]
      have hreal_le : Cμ * δ_real ≤ (ε / 2).toReal := by
        rw [hδ_def]
        rw [mul_comm Cμ ((ε / 2).toReal / (Cμ + 1))]
        rw [div_mul_eq_mul_div]
        rw [div_le_iff₀ hCμ1_pos]
        nlinarith
      calc ENNReal.ofReal (Cμ * δ_real)
          ≤ ENNReal.ofReal (ε / 2).toReal := ENNReal.ofReal_le_ofReal hreal_le
        _ = ε / 2 := ENNReal.ofReal_toReal h_top
  set ψ_cont : C(M, ℝ) := ψ_bc.toContinuousMap with hψ_cont_def
  obtain ⟨f_smooth, hf_close⟩ := exists_smoothScalar_sup_close (I := I) (M := M) g ψ_cont hδ_pos
  have h_pointwise_bound : ∀ x : M, ‖f_smooth.toFun x - ψ_bc x‖ ≤ δ_real := by
    intro x
    have heq : f_smooth.toFun x - ψ_bc x =
        (f_smooth.toContinuousMap - ψ_cont) x := rfl
    rw [heq]
    exact (norm_coe_le_norm _ x).trans hf_close.le
  have h_eLpNorm_diff :
      eLpNorm (fun x : M => f_smooth.toFun x - ψ_bc x) 2 μvol ≤
        Cμ_enn * ENNReal.ofReal δ_real :=
    eLpNorm_smooth_sub_bc_le (I := I) (M := M) g f_smooth ψ_bc δ_real h_pointwise_bound
  refine ⟨f_smooth, ?_⟩
  have hψ_mem : MemLp (ψ_bc : M → ℝ) 2 μvol := _hψ_mem
  have h1 :
      edist (f_smooth.memLp_two.toLp f_smooth.toFun)
          (hψ_mem.toLp (ψ_bc : M → ℝ)) ≤ ε / 2 := by
    rw [edist_toLp_eq_eLpNorm]
    exact le_trans h_eLpNorm_diff hδ_bound
  have h2_bound :
      edist (hψ_mem.toLp (ψ_bc : M → ℝ)) (h_mem.toLp h) ≤ ε / 2 := by
    rw [edist_toLp_eq_eLpNorm]
    rw [show (fun x : M => (ψ_bc : M → ℝ) x - h x) = -(fun x : M => h x - ψ_bc x) from
        funext fun x => by rw [Pi.neg_apply]; ring]
    rw [eLpNorm_neg]
    exact hψ_eLpNorm_le
  calc edist (f_smooth.memLp_two.toLp f_smooth.toFun) (h_mem.toLp h)
      ≤ edist (f_smooth.memLp_two.toLp f_smooth.toFun)
            (hψ_mem.toLp (ψ_bc : M → ℝ)) +
          edist (hψ_mem.toLp (ψ_bc : M → ℝ)) (h_mem.toLp h) :=
        edist_triangle _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2_bound
    _ = ε := ENNReal.add_halves _

theorem denseRange_smoothToLp (g : SmoothRiemannianMetric I M) :
    DenseRange (smoothToLp (I := I) (M := M) g) := by
  classical
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  have : (riemannianVolumeMeasure (I := I) (M := M) g).WeaklyRegular :=
    (riemannianVolumeMeasure_regular (I := I) (M := M) g).weaklyRegular
  intro v
  refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedEBall).2 fun ε hε ↦ ?_
  obtain ⟨f, hf⟩ := exists_smoothToLp_close_to_memLp (I := I) (M := M) g
    (v : M → ℝ) (Lp.memLp v) (ne_of_gt hε)
  refine ⟨smoothToLp (I := I) (M := M) g f, mem_range_self _, ?_⟩
  rw [Metric.mem_closedEBall]
  have h_smooth_eq : (smoothToLp (I := I) (M := M) g f : Lp ℝ 2 _) =
      f.memLp_two.toLp f.toFun := rfl
  rw [h_smooth_eq]
  have h_v_eq : v = (Lp.memLp v).toLp (v : M → ℝ) := (Lp.toLp_coeFn v _).symm
  conv_lhs => rw [show v = (Lp.memLp v).toLp (v : M → ℝ) from h_v_eq]
  exact hf

theorem denseRange_H1ComplToLp (g : SmoothRiemannianMetric I M) :
    DenseRange (H1ComplToLp (I := I) (M := M) g) := by
  refine Dense.mono ?_ (denseRange_smoothToLp (I := I) (M := M) g)
  rintro y ⟨u, hu⟩
  refine ⟨smoothToH1Compl (I := I) (M := M) g u, ?_⟩
  rw [H1ComplToLp_smoothToH1Compl]
  exact hu

end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Operator/SmoothDenseLp.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Operator/Variational.lean ======
section



noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

noncomputable def H1ComplBilin (g : SmoothRiemannianMetric I M) :
    H1Compl g →L[ℝ] H1Compl g →L[ℝ] ℝ :=
  innerSL ℝ

@[simp] lemma H1ComplBilin_apply (g : SmoothRiemannianMetric I M)
    (u v : H1Compl g) :
    H1ComplBilin (I := I) (M := M) g u v = ⟪u, v⟫_ℝ := rfl

lemma H1ComplBilin_isCoercive (g : SmoothRiemannianMetric I M) :
    IsCoercive (H1ComplBilin (I := I) (M := M) g) := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro u
  rw [one_mul]
  rw [show H1ComplBilin (I := I) (M := M) g u u = ⟪u, u⟫_ℝ from rfl]
  rw [real_inner_self_eq_norm_sq]
  ring_nf
  exact le_refl _

noncomputable def lpFunctionalCLM (g : SmoothRiemannianMetric I M) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) →L[ℝ]
      (H1Compl g →L[ℝ] ℝ) :=
  let applyL : (Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) →L[ℝ] ℝ) →L[ℝ]
      (H1Compl g →L[ℝ]
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) →L[ℝ]
        (H1Compl g →L[ℝ] ℝ) :=
    ContinuousLinearMap.compL ℝ (H1Compl g)
      (Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) ℝ
  ((applyL.flip) (H1ComplToLp (I := I) (M := M) g)).comp
    (innerSL ℝ : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) →L[ℝ] ℝ)

@[simp] lemma lpFunctionalCLM_apply (g : SmoothRiemannianMetric I M)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (v : H1Compl g) :
    lpFunctionalCLM (I := I) (M := M) g f v =
      ⟪H1ComplToLp (I := I) (M := M) g v, f⟫_ℝ := by
  change (innerSL ℝ f) (H1ComplToLp (I := I) (M := M) g v) =
    ⟪H1ComplToLp (I := I) (M := M) g v, f⟫_ℝ
  rw [innerSL_apply_apply]
  exact real_inner_comm (H1ComplToLp (I := I) (M := M) g v) f

noncomputable def H1ComplLaxMilgramEquiv (g : SmoothRiemannianMetric I M) :
    H1Compl g ≃L[ℝ] H1Compl g :=
  IsCoercive.continuousLinearEquivOfBilin
    (H1ComplBilin_isCoercive (I := I) (M := M) g)

@[simp] lemma H1ComplLaxMilgramEquiv_apply
    (g : SmoothRiemannianMetric I M) (u w : H1Compl g) :
    ⟪H1ComplLaxMilgramEquiv (I := I) (M := M) g u, w⟫_ℝ = ⟪u, w⟫_ℝ :=
  IsCoercive.continuousLinearEquivOfBilin_apply _ u w

noncomputable def H1ComplRieszRepr (g : SmoothRiemannianMetric I M) :
    (H1Compl g →L[ℝ] ℝ) →L[ℝ] H1Compl g :=
  LinearMap.mkContinuous
    { toFun := fun φ => (InnerProductSpace.toDual ℝ (H1Compl g)).symm φ
      map_add' := fun φ ψ => by
        exact (InnerProductSpace.toDual ℝ (H1Compl g)).symm.map_add φ ψ
      map_smul' := fun c φ => by
        change (InnerProductSpace.toDual ℝ (H1Compl g)).symm (c • φ) =
          c • (InnerProductSpace.toDual ℝ (H1Compl g)).symm φ
        rw [LinearIsometryEquiv.map_smulₛₗ
          (InnerProductSpace.toDual ℝ (H1Compl g)).symm c φ]
        rfl }
    1 (fun φ => by
      change ‖(InnerProductSpace.toDual ℝ (H1Compl g)).symm φ‖ ≤ 1 * ‖φ‖
      rw [one_mul]
      exact le_of_eq ((InnerProductSpace.toDual ℝ (H1Compl g)).symm.norm_map φ))

lemma H1ComplRieszRepr_inner (g : SmoothRiemannianMetric I M)
    (φ : H1Compl g →L[ℝ] ℝ) (w : H1Compl g) :
    ⟪H1ComplRieszRepr (I := I) (M := M) g φ, w⟫_ℝ = φ w := by
  change ⟪(InnerProductSpace.toDual ℝ (H1Compl g)).symm φ, w⟫_ℝ = φ w
  exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H1Compl g) (x := w) (y := φ)

noncomputable def resolvent (g : SmoothRiemannianMetric I M) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) →L[ℝ] H1Compl g :=
  (H1ComplRieszRepr (I := I) (M := M) g).comp
    (lpFunctionalCLM (I := I) (M := M) g)

theorem resolvent_inner_eq_lpFunctional
    (g : SmoothRiemannianMetric I M)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (v : H1Compl g) :
    ⟪resolvent (I := I) (M := M) g f, v⟫_ℝ =
      ⟪H1ComplToLp (I := I) (M := M) g v, f⟫_ℝ := by
  unfold resolvent
  rw [ContinuousLinearMap.comp_apply, H1ComplRieszRepr_inner,
    lpFunctionalCLM_apply]

theorem resolvent_bilin_eq_lpFunctional
    (g : SmoothRiemannianMetric I M)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (v : H1Compl g) :
    H1ComplBilin (I := I) (M := M) g
        (resolvent (I := I) (M := M) g f) v =
      ⟪H1ComplToLp (I := I) (M := M) g v, f⟫_ℝ := by
  rw [H1ComplBilin_apply]
  exact resolvent_inner_eq_lpFunctional (I := I) (M := M) g f v

end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Operator/Variational.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Operator/SmoothBridge.lean ======
section

open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold Topology ContDiff ENNReal NNReal Matrix BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Sobolev.IntrinsicH1Lp

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

noncomputable def SmoothScalar.oneSubLapClassical {g : SmoothRiemannianMetric I M}
    (u : SmoothScalar g) : SmoothScalar g where
  toFun := u.toFun - ΔG (I := I) g ⟨u.toFun, u.smooth⟩
  smooth := u.smooth.sub (Δ_g_contMDiff (I := I) g ⟨u.toFun, u.smooth⟩)

omit [CompactSpace M] in
noncomputable def SmoothScalar.laplacian {g : SmoothRiemannianMetric I M}
    (u : SmoothScalar g) : SmoothScalar g where
  toFun := ΔG (I := I) g ⟨u.toFun, u.smooth⟩
  smooth := Δ_g_contMDiff (I := I) g ⟨u.toFun, u.smooth⟩

omit [CompactSpace M] in
@[simp] lemma SmoothScalar.oneSubLapClassical_toFun
    {g : SmoothRiemannianMetric I M} (u : SmoothScalar g) :
    (u.oneSubLapClassical).toFun =
      u.toFun - ΔG (I := I) g ⟨u.toFun, u.smooth⟩ := rfl

omit [CompactSpace M] in
@[simp] lemma SmoothScalar.laplacian_toFun
    {g : SmoothRiemannianMetric I M} (u : SmoothScalar g) :
    u.laplacian.toFun = ΔG (I := I) g ⟨u.toFun, u.smooth⟩ := rfl

omit [CompactSpace M] in
@[simp] lemma SmoothScalar.sub_oneSubLapClassical
    {g : SmoothRiemannianMetric I M} (u : SmoothScalar g) :
    u - u.oneSubLapClassical = u.laplacian := by
  apply SmoothScalar.ext
  funext x
  simp [SmoothScalar.oneSubLapClassical_toFun]

theorem smoothScalarH1Inner_eq_integral_oneSubLap_mul
    {g : SmoothRiemannianMetric I M}
    (u v : SmoothScalar g) :
    smoothScalarH1Inner (I := I) (M := M) u v =
      ∫ x, (u.toFun x - ΔG (I := I) g ⟨u.toFun, u.smooth⟩ x) * v.toFun x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  unfold smoothScalarH1Inner
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  have hv_cs : HasCompactSupport v.toFun := HasCompactSupport.of_compactSpace _
  have hu_cs : HasCompactSupport u.toFun := HasCompactSupport.of_compactSpace _
  have hgreen :
      ∫ x, g.inner x ((gradG (I := I) g ⟨v.toFun, v.smooth⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
            ((gradG (I := I) g ⟨u.toFun, u.smooth⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        -∫ x, v.toFun x * ΔG (I := I) g ⟨u.toFun, u.smooth⟩ x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) :=
    green_first_integral_inner_grad_eq_neg_integral_smul_laplacian (I := I) g v.smooth u.smooth
      hu_cs
  have hsymm :
      (∫ x, g.inner x ((gradG (I := I) g ⟨u.toFun, u.smooth⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
            ((gradG (I := I) g ⟨v.toFun, v.smooth⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      ∫ x, g.inner x ((gradG (I := I) g ⟨v.toFun, v.smooth⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
            ((gradG (I := I) g ⟨u.toFun, u.smooth⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro x
    exact g.symm x _ _
  rw [hsymm, hgreen]
  have hΔu_cont : Continuous (ΔG (I := I) g ⟨u.toFun, u.smooth⟩) :=
    (Δ_g_contMDiff (I := I) g ⟨u.toFun, u.smooth⟩).continuous
  have hu_cont : Continuous u.toFun := u.smooth.continuous
  have hv_cont : Continuous v.toFun := v.smooth.continuous
  have h_uv : Integrable (fun x : M => u.toFun x * v.toFun x)
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    (hu_cont.mul hv_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h_vΔu : Integrable (fun x : M => v.toFun x * ΔG (I := I) g ⟨u.toFun, u.smooth⟩ x)
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    (hv_cont.mul hΔu_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ x : M,
      (u.toFun x - ΔG (I := I) g ⟨u.toFun, u.smooth⟩ x) * v.toFun x =
        u.toFun x * v.toFun x - v.toFun x * ΔG (I := I) g ⟨u.toFun, u.smooth⟩ x := by
    intro x; ring
  rw [show (fun x : M =>
      (u.toFun x - ΔG (I := I) g ⟨u.toFun, u.smooth⟩ x) * v.toFun x) =
      (fun x : M =>
        u.toFun x * v.toFun x - v.toFun x * ΔG (I := I) g ⟨u.toFun, u.smooth⟩ x) from
      funext hpt]
  rw [integral_sub h_uv h_vΔu]
  ring

theorem smoothScalarH1Inner_eq_lpInner_oneSubLap
    {g : SmoothRiemannianMetric I M} (u v : SmoothScalar g) :
    smoothScalarH1Inner (I := I) (M := M) u v =
      ⟪smoothToLp (I := I) (M := M) g u.oneSubLapClassical,
        smoothToLp (I := I) (M := M) g v⟫_ℝ := by
  rw [smoothScalarH1Inner_eq_integral_oneSubLap_mul]
  rw [L2.inner_def
    (smoothToLp (I := I) (M := M) g u.oneSubLapClassical)
    (smoothToLp (I := I) (M := M) g v)]
  have hae_lhs : (smoothToLp (I := I) (M := M) g u.oneSubLapClassical :
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) =ᵐ[
      riemannianVolumeMeasure (I := I) (M := M) g]
      u.oneSubLapClassical.toFun :=
    MemLp.coeFn_toLp u.oneSubLapClassical.memLp_two
  have hae_rhs : (smoothToLp (I := I) (M := M) g v :
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) =ᵐ[
      riemannianVolumeMeasure (I := I) (M := M) g]
      v.toFun :=
    MemLp.coeFn_toLp v.memLp_two
  refine integral_congr_ae ?_
  filter_upwards [hae_lhs, hae_rhs] with x hl hr
  rw [hl, hr]
  rw [SmoothScalar.oneSubLapClassical_toFun]
  change (u.toFun x - ΔG (I := I) g ⟨u.toFun, u.smooth⟩ x) * v.toFun x =
    @inner ℝ _ _ ((u.toFun - ΔG (I := I) g ⟨u.toFun, u.smooth⟩) x) (v.toFun x)
  rw [Pi.sub_apply]
  rw [show @inner ℝ _ _ (u.toFun x - ΔG (I := I) g ⟨u.toFun, u.smooth⟩ x) (v.toFun x) =
      v.toFun x * (u.toFun x - ΔG (I := I) g ⟨u.toFun, u.smooth⟩ x) from
      RCLike.inner_apply _ _]
  ring

lemma inner_smoothToH1Compl_smoothToH1Compl
    {g : SmoothRiemannianMetric I M} (u v : SmoothScalar g) :
    ⟪smoothToH1Compl (I := I) (M := M) g u,
        smoothToH1Compl (I := I) (M := M) g v⟫_ℝ =
      smoothScalarH1Inner (I := I) (M := M) u v := by
  unfold smoothToH1Compl
  change ⟪((u : H1Compl g) : H1Compl g),
        ((v : H1Compl g) : H1Compl g)⟫_ℝ =
      smoothScalarH1Inner (I := I) (M := M) u v
  rw [UniformSpace.Completion.inner_coe (𝕜 := ℝ) u v]
  rfl

lemma H1ComplBilin_smoothToH1Compl_smoothToH1Compl
    {g : SmoothRiemannianMetric I M} (u v : SmoothScalar g) :
    H1ComplBilin (I := I) (M := M) g
        (smoothToH1Compl (I := I) (M := M) g u)
        (smoothToH1Compl (I := I) (M := M) g v) =
      smoothScalarH1Inner (I := I) (M := M) u v := by
  rw [H1ComplBilin_apply]
  exact inner_smoothToH1Compl_smoothToH1Compl u v

theorem smoothScalar_bilin_eq_lpFunctional_smooth
    {g : SmoothRiemannianMetric I M}
    (u v : SmoothScalar g) :
    H1ComplBilin (I := I) (M := M) g
        (smoothToH1Compl (I := I) (M := M) g u)
        (smoothToH1Compl (I := I) (M := M) g v) =
      lpFunctionalCLM (I := I) (M := M) g
        (smoothToLp (I := I) (M := M) g u.oneSubLapClassical)
        (smoothToH1Compl (I := I) (M := M) g v) := by
  rw [H1ComplBilin_smoothToH1Compl_smoothToH1Compl,
    smoothScalarH1Inner_eq_lpInner_oneSubLap]
  rw [lpFunctionalCLM_apply, H1ComplToLp_smoothToH1Compl]
  exact real_inner_comm _ _

theorem denseRange_smoothToH1Compl (g : SmoothRiemannianMetric I M) :
    DenseRange (smoothToH1Compl (I := I) (M := M) g) := by
  unfold smoothToH1Compl
  rw [show (UniformSpace.Completion.toComplL : SmoothScalar g → H1Compl g) =
      ((↑) : SmoothScalar g → UniformSpace.Completion (SmoothScalar g)) from
      UniformSpace.Completion.coe_toComplL]
  exact UniformSpace.Completion.denseRange_coe

theorem smoothToH1Compl_bilin_eq_lpFunctional
    {g : SmoothRiemannianMetric I M}
    (u : SmoothScalar g) (w : H1Compl g) :
    H1ComplBilin (I := I) (M := M) g
        (smoothToH1Compl (I := I) (M := M) g u) w =
      lpFunctionalCLM (I := I) (M := M) g
        (smoothToLp (I := I) (M := M) g u.oneSubLapClassical) w := by
  let L : H1Compl g → ℝ := fun w =>
    H1ComplBilin (I := I) (M := M) g (smoothToH1Compl (I := I) (M := M) g u) w
  let R : H1Compl g → ℝ := fun w =>
    lpFunctionalCLM (I := I) (M := M) g
      (smoothToLp (I := I) (M := M) g u.oneSubLapClassical) w
  change L w = R w
  have hL_cont : Continuous L :=
    (H1ComplBilin (I := I) (M := M) g
      (smoothToH1Compl (I := I) (M := M) g u)).continuous
  have hR_cont : Continuous R :=
    (lpFunctionalCLM (I := I) (M := M) g
      (smoothToLp (I := I) (M := M) g u.oneSubLapClassical)).continuous
  have hLR_smooth :
      L ∘ (smoothToH1Compl (I := I) (M := M) g) =
        R ∘ (smoothToH1Compl (I := I) (M := M) g) := by
    funext v
    exact smoothScalar_bilin_eq_lpFunctional_smooth u v
  exact congrFun
    ((denseRange_smoothToH1Compl (I := I) (M := M) g).equalizer
      hL_cont hR_cont hLR_smooth) w

theorem smoothToH1Compl_eq_resolvent_oneSubLap
    {g : SmoothRiemannianMetric I M}
    (u : SmoothScalar g) :
    smoothToH1Compl (I := I) (M := M) g u =
      resolvent (I := I) (M := M) g
        (smoothToLp (I := I) (M := M) g u.oneSubLapClassical) := by
  apply ext_inner_right ℝ
  intro w
  rw [show ⟪smoothToH1Compl (I := I) (M := M) g u, w⟫_ℝ =
        H1ComplBilin (I := I) (M := M) g
          (smoothToH1Compl (I := I) (M := M) g u) w from rfl]
  rw [smoothToH1Compl_bilin_eq_lpFunctional u w]
  rw [resolvent_inner_eq_lpFunctional]
  rw [lpFunctionalCLM_apply]

theorem smoothToH1Compl_eq_resolvent_oneSubLap_of_function
    (g : SmoothRiemannianMetric I M)
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) :
    smoothToH1Compl (I := I) (M := M) g
        ⟨u, hu⟩ =
      resolvent (I := I) (M := M) g
        (smoothToLp (I := I) (M := M) g
          (⟨u, hu⟩ : SmoothScalar g).oneSubLapClassical) :=
  smoothToH1Compl_eq_resolvent_oneSubLap (I := I) (M := M) ⟨u, hu⟩

theorem resolvent_smoothToLp_oneSubLapClassical
    {g : SmoothRiemannianMetric I M} (u : SmoothScalar g) :
    resolvent (I := I) (M := M) g
        (smoothToLp (I := I) (M := M) g u.oneSubLapClassical) =
      smoothToH1Compl (I := I) (M := M) g u :=
  (smoothToH1Compl_eq_resolvent_oneSubLap (I := I) (M := M) u).symm

end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Operator/SmoothBridge.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Operator/VariationalLaplacian.lean ======
section



noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

theorem resolvent_injective (g : SmoothRiemannianMetric I M) :
    Function.Injective (resolvent (I := I) (M := M) g) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have h_orth : ∀ v : H1Compl g,
      ⟪H1ComplToLp (I := I) (M := M) g v, f⟫_ℝ = 0 := by
    intro v
    have h := resolvent_inner_eq_lpFunctional (I := I) (M := M) g f v
    rw [hf] at h
    rw [inner_zero_left] at h
    linarith
  have h_dense : DenseRange (H1ComplToLp (I := I) (M := M) g) :=
    denseRange_H1ComplToLp (I := I) (M := M) g
  have h_inner_zero : ∀ w : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g),
      (innerSL ℝ f) w = 0 := by
    intro w
    have h_eq_on_range :
        (fun y : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) =>
            (innerSL ℝ f) y) ∘ (H1ComplToLp (I := I) (M := M) g) =
        (fun _ : H1Compl g => (0 : ℝ)) := by
      funext v
      change ⟪f, H1ComplToLp (I := I) (M := M) g v⟫_ℝ = 0
      rw [real_inner_comm]
      exact h_orth v
    have h_func_eq :
        (fun y : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) =>
            (innerSL ℝ f) y) =
        (fun _ : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) => (0 : ℝ)) :=
      h_dense.equalizer (innerSL ℝ f).continuous continuous_const h_eq_on_range
    have := congrFun h_func_eq w
    exact this
  have h_self : ⟪f, f⟫_ℝ = 0 := by
    have := h_inner_zero f
    rwa [innerSL_apply_apply] at this
  rw [real_inner_self_eq_norm_sq] at h_self
  have h_norm_zero : ‖f‖ = 0 := by
    have h_pow_zero : ‖f‖ ^ 2 = 0 := h_self
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h_pow_zero
  exact norm_eq_zero.mp h_norm_zero

def laplacianDomain (g : SmoothRiemannianMetric I M) :
    Submodule ℝ (H1Compl g) :=
  LinearMap.range (resolvent (I := I) (M := M) g).toLinearMap

lemma laplacianDomain_mem_iff (g : SmoothRiemannianMetric I M) {u : H1Compl g} :
    u ∈ laplacianDomain (I := I) (M := M) g ↔
      ∃ f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g),
        u = resolvent (I := I) (M := M) g f := by
  unfold laplacianDomain
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨f, hf⟩; exact ⟨f, hf.symm⟩
  · rintro ⟨f, hf⟩; exact ⟨f, hf.symm⟩

def laplacianDomain.preimage (g : SmoothRiemannianMetric I M)
    (u : laplacianDomain (I := I) (M := M) g) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  Classical.choose ((laplacianDomain_mem_iff (I := I) (M := M) g).mp u.2)

@[simp] lemma resolvent_laplacianDomain_preimage_eq
    (g : SmoothRiemannianMetric I M)
    (u : laplacianDomain (I := I) (M := M) g) :
    resolvent (I := I) (M := M) g
        (laplacianDomain.preimage (I := I) (M := M) g u) =
      (u : H1Compl g) :=
  (Classical.choose_spec ((laplacianDomain_mem_iff (I := I) (M := M) g).mp u.2)).symm

lemma laplacianDomain_preimage_zero (g : SmoothRiemannianMetric I M) :
    laplacianDomain.preimage (I := I) (M := M) g
        (0 : laplacianDomain (I := I) (M := M) g) = 0 := by
  apply resolvent_injective (I := I) (M := M) g
  rw [resolvent_laplacianDomain_preimage_eq]
  rw [(resolvent (I := I) (M := M) g).map_zero]
  rfl

lemma laplacianDomain_preimage_add (g : SmoothRiemannianMetric I M)
    (u v : laplacianDomain (I := I) (M := M) g) :
    laplacianDomain.preimage (I := I) (M := M) g (u + v) =
      laplacianDomain.preimage (I := I) (M := M) g u +
      laplacianDomain.preimage (I := I) (M := M) g v := by
  apply resolvent_injective (I := I) (M := M) g
  rw [resolvent_laplacianDomain_preimage_eq]
  rw [(resolvent (I := I) (M := M) g).map_add]
  rw [resolvent_laplacianDomain_preimage_eq, resolvent_laplacianDomain_preimage_eq]
  rfl

lemma laplacianDomain_preimage_smul (g : SmoothRiemannianMetric I M)
    (c : ℝ) (u : laplacianDomain (I := I) (M := M) g) :
    laplacianDomain.preimage (I := I) (M := M) g (c • u) =
      c • laplacianDomain.preimage (I := I) (M := M) g u := by
  apply resolvent_injective (I := I) (M := M) g
  rw [resolvent_laplacianDomain_preimage_eq]
  rw [(resolvent (I := I) (M := M) g).map_smul]
  rw [resolvent_laplacianDomain_preimage_eq]
  rfl

def laplacianDomain.preimageLin (g : SmoothRiemannianMetric I M) :
    laplacianDomain (I := I) (M := M) g →ₗ[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) where
  toFun := laplacianDomain.preimage (I := I) (M := M) g
  map_add' := laplacianDomain_preimage_add (I := I) (M := M) g
  map_smul' c u := laplacianDomain_preimage_smul (I := I) (M := M) g c u

def laplacianOp (g : SmoothRiemannianMetric I M) :
    laplacianDomain (I := I) (M := M) g →ₗ[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  ((H1ComplToLp (I := I) (M := M) g).toLinearMap.comp
    (laplacianDomain (I := I) (M := M) g).subtype) -
  laplacianDomain.preimageLin (I := I) (M := M) g

@[simp] lemma laplacianOp_apply (g : SmoothRiemannianMetric I M)
    (u : laplacianDomain (I := I) (M := M) g) :
    laplacianOp (I := I) (M := M) g u =
      H1ComplToLp (I := I) (M := M) g (u : H1Compl g) -
        laplacianDomain.preimage (I := I) (M := M) g u := by
  unfold laplacianOp
  rw [LinearMap.sub_apply]
  rfl

theorem laplacianOp_resolvent (g : SmoothRiemannianMetric I M)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    laplacianOp (I := I) (M := M) g
        ⟨resolvent (I := I) (M := M) g f,
          (laplacianDomain_mem_iff (I := I) (M := M) g).mpr ⟨f, rfl⟩⟩ =
      H1ComplToLp (I := I) (M := M) g (resolvent (I := I) (M := M) g f) - f := by
  rw [laplacianOp_apply]
  have h_preimage_eq :
      laplacianDomain.preimage (I := I) (M := M) g
          ⟨resolvent (I := I) (M := M) g f,
            (laplacianDomain_mem_iff (I := I) (M := M) g).mpr ⟨f, rfl⟩⟩ = f := by
    apply resolvent_injective (I := I) (M := M) g
    rw [resolvent_laplacianDomain_preimage_eq]
  rw [h_preimage_eq]

lemma smoothToH1Compl_mem_laplacianDomain
    {g : SmoothRiemannianMetric I M} (u : SmoothScalar g) :
    smoothToH1Compl (I := I) (M := M) g u ∈
      laplacianDomain (I := I) (M := M) g := by
  rw [laplacianDomain_mem_iff]
  refine ⟨smoothToLp (I := I) (M := M) g u.oneSubLapClassical, ?_⟩
  exact smoothToH1Compl_eq_resolvent_oneSubLap (I := I) (M := M) u

theorem laplacianOp_smoothToH1Compl
    {g : SmoothRiemannianMetric I M} (u : SmoothScalar g) :
    laplacianOp (I := I) (M := M) g
        ⟨smoothToH1Compl (I := I) (M := M) g u,
          smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) u⟩ =
      smoothToLp (I := I) (M := M) g u -
        smoothToLp (I := I) (M := M) g u.oneSubLapClassical := by
  rw [show (⟨smoothToH1Compl (I := I) (M := M) g u,
        smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) u⟩ :
        laplacianDomain (I := I) (M := M) g) =
      ⟨resolvent (I := I) (M := M) g
        (smoothToLp (I := I) (M := M) g u.oneSubLapClassical),
        (laplacianDomain_mem_iff (I := I) (M := M) g).mpr
          ⟨smoothToLp (I := I) (M := M) g u.oneSubLapClassical, rfl⟩⟩ from ?_]
  · rw [laplacianOp_resolvent]
    have h_eq : resolvent (I := I) (M := M) g
          (smoothToLp (I := I) (M := M) g u.oneSubLapClassical) =
        smoothToH1Compl (I := I) (M := M) g u :=
      (smoothToH1Compl_eq_resolvent_oneSubLap (I := I) (M := M) u).symm
    rw [h_eq, H1ComplToLp_smoothToH1Compl]
  · apply Subtype.ext
    exact smoothToH1Compl_eq_resolvent_oneSubLap (I := I) (M := M) u

theorem laplacianOp_smoothToH1Compl_eq_smoothToLp_laplacian
    {g : SmoothRiemannianMetric I M} (u : SmoothScalar g) :
    laplacianOp (I := I) (M := M) g
        ⟨smoothToH1Compl (I := I) (M := M) g u,
          smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) u⟩ =
      smoothToLp (I := I) (M := M) g u.laplacian := by
  rw [laplacianOp_smoothToH1Compl]
  rw [← map_sub, SmoothScalar.sub_oneSubLapClassical]

private lemma h1Inner_eq_lpInner_with_preimage
    (g : SmoothRiemannianMetric I M)
    (u v : laplacianDomain (I := I) (M := M) g) :
    ⟪(u : H1Compl g), (v : H1Compl g)⟫_ℝ =
      ⟪H1ComplToLp (I := I) (M := M) g (v : H1Compl g),
        laplacianDomain.preimage (I := I) (M := M) g u⟫_ℝ := by
  have h_u_eq : (u : H1Compl g) = resolvent (I := I) (M := M) g
      (laplacianDomain.preimage (I := I) (M := M) g u) :=
    (resolvent_laplacianDomain_preimage_eq (I := I) (M := M) g u).symm
  rw [h_u_eq]
  exact resolvent_inner_eq_lpFunctional (I := I) (M := M) g
    (laplacianDomain.preimage (I := I) (M := M) g u) (v : H1Compl g)

private lemma lpInner_preimage_swap
    (g : SmoothRiemannianMetric I M)
    (u v : laplacianDomain (I := I) (M := M) g) :
    ⟪H1ComplToLp (I := I) (M := M) g (v : H1Compl g),
        laplacianDomain.preimage (I := I) (M := M) g u⟫_ℝ =
      ⟪H1ComplToLp (I := I) (M := M) g (u : H1Compl g),
        laplacianDomain.preimage (I := I) (M := M) g v⟫_ℝ := by
  rw [← h1Inner_eq_lpInner_with_preimage (I := I) (M := M) g u v]
  rw [← h1Inner_eq_lpInner_with_preimage (I := I) (M := M) g v u]
  exact real_inner_comm _ _

theorem laplacianOp_symmetric (g : SmoothRiemannianMetric I M)
    (u v : laplacianDomain (I := I) (M := M) g) :
    ⟪H1ComplToLp (I := I) (M := M) g (u : H1Compl g),
        laplacianOp (I := I) (M := M) g v⟫_ℝ =
      ⟪laplacianOp (I := I) (M := M) g u,
        H1ComplToLp (I := I) (M := M) g (v : H1Compl g)⟫_ℝ := by
  rw [laplacianOp_apply, laplacianOp_apply]
  rw [inner_sub_right, inner_sub_left]
  have h_swap := lpInner_preimage_swap (I := I) (M := M) g v u
  have h_swap_inner :
      ⟪H1ComplToLp (I := I) (M := M) g (u : H1Compl g),
          laplacianDomain.preimage (I := I) (M := M) g v⟫_ℝ =
        ⟪laplacianDomain.preimage (I := I) (M := M) g u,
          H1ComplToLp (I := I) (M := M) g (v : H1Compl g)⟫_ℝ := by
    rw [h_swap, real_inner_comm]
  linarith [h_swap_inner]

theorem h1Inner_symmetric_on_laplacianDomain
    (g : SmoothRiemannianMetric I M)
    (u v : laplacianDomain (I := I) (M := M) g) :
    ⟪(u : H1Compl g), (v : H1Compl g)⟫_ℝ =
      ⟪(v : H1Compl g), (u : H1Compl g)⟫_ℝ :=
  real_inner_comm _ _

end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Operator/VariationalLaplacian.lean ======
