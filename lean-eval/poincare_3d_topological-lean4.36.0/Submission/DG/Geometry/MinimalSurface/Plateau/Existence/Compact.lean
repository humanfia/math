-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/Measure/EmbeddedLimit.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/WeakCompactness.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Boundary/EmbeddedLoop.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/CompactMinimizer.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Existence/Compact.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Submission.DG.Analysis.Sobolev.Euclidean.Embedding.Rellich.Lipschitz
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.Composition
import Submission.DG.Analysis.Integration.Integral.IsometricDerivative
import Submission.DG.Geometry.Metric.NeighborhoodRetraction
import Submission.DG.Geometry.Metric.LoopEmbedding
import Submission.DG.Geometry.MinimalSurface.Plateau.SmoothTraceLift
import Submission.DG.Topology.Manifold.AddCircle.ParameterDerivative
import Submission.DG.Topology.Manifold.Quotient
import Submission.DG.Analysis.Calculus.Periodic.Derivative
import Submission.DG.Analysis.Calculus.SmoothExtension.BoundedDerivative
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.Normalization
import Submission.DG.Geometry.MinimalSurface.Plateau.Boundary.Compactness
import Submission.DG.Geometry.MinimalSurface.Plateau.Regularity.ClosedDiskExtension
import Submission.DG.Geometry.MinimalSurface.Plateau.Conformality
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.Attainment
import Submission.DG.Geometry.MinimalSurface.Plateau.DiskLocality
import Submission.DG.Geometry.MinimalSurface.Plateau.AreaMinimality

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/Measure/EmbeddedLimit.lean ======
section


noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace MeasureTheory

theorem exists_ae_eq_comp_of_ae_mem_range
    {X M F : Type*} [MeasurableSpace X] {μ : Measure X} [Nonempty M]
    (Φ : M → F) {v : X → F} (hv : ∀ᵐ x ∂μ, v x ∈ range Φ) :
    ∃ w : X → M, (fun x => Φ (w x)) =ᵐ[μ] v := by
  classical
  let w : X → M := fun x => if h : v x ∈ range Φ then Classical.choose h else Classical.arbitrary M
  refine ⟨w, ?_⟩
  filter_upwards [hv] with x hx
  simp only [w, dite_eq_left hx]
  exact Classical.choose_spec hx

theorem exists_tendsto_ae_of_inducing_ae_limit
    {X M F : Type*} [MeasurableSpace X] {μ : Measure X} [TopologicalSpace M]
    [TopologicalSpace F] [Nonempty M]
    (Φ : M → F) (hΦ : _root_.Topology.IsInducing Φ)
    (u : ℕ → X → M) {v : X → F}
    (hv : ∀ᵐ x ∂μ, v x ∈ range Φ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => Φ (u n x)) atTop (𝓝 (v x))) :
    ∃ w : X → M, (fun x => Φ (w x)) =ᵐ[μ] v ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (w x)) := by
  obtain ⟨w, hw⟩ := exists_ae_eq_comp_of_ae_mem_range Φ hv
  refine ⟨w, hw, ?_⟩
  filter_upwards [hw, hlim] with x hx hl
  apply hΦ.tendsto_nhds_iff.mpr
  simpa only [Function.comp_def, hx] using hl

theorem exists_aemeasurable_tendsto_ae_of_closed_embedding_ae_limit
    {X M F : Type*} [MeasurableSpace X] {μ : Measure X}
    [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F] [Nonempty M]
    (Φ : M → F) (hΦ : _root_.Topology.IsClosedEmbedding Φ)
    (u : ℕ → X → M) {v : X → F} (hvm : AEMeasurable v μ)
    (hv : ∀ᵐ x ∂μ, v x ∈ range Φ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => Φ (u n x)) atTop (𝓝 (v x))) :
    ∃ w : X → M, AEMeasurable w μ ∧ (fun x => Φ (w x)) =ᵐ[μ] v ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (w x)) := by
  obtain ⟨w, hw, hwl⟩ := exists_tendsto_ae_of_inducing_ae_limit Φ hΦ.isEmbedding.isInducing u hv hlim
  refine ⟨w, hΦ.measurableEmbedding.aemeasurable_comp_iff.mp ?_, hw, hwl⟩
  exact hvm.congr hw.symm

end MeasureTheory
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Measure/EmbeddedLimit.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/WeakCompactness.lean ======
section


noncomputable section

open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]

theorem exists_embedded_disk_weak_memW1p_subseq
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (u : ℕ → C(closedDisk, M))
    (hLip : ∀ n, ∃ K : ℝ≥0, ∀ x y,
      riemannianEDistOf g (u n x) (u n y) ≤ (K : ℝ≥0∞) * edist x y)
    {B : ℝ} (henergy : ∀ n,
      (∫ z in Metric.closedBall (0 : ℂ) 1,
        diskMapEnergyDensity g (diskExtension (u n)) z) ≤ B) :
    ∃ (m : ℕ) (Φ : M → EuclideanSpace ℝ (Fin m)),
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ ∧
      _root_.Topology.IsClosedEmbedding Φ ∧
      (∀ p, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) Φ p)) ∧
      ∃ (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
          (fun x => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) i)
          (Metric.ball 0 1))
        (φ : ℕ → ℕ) (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin m))
        (hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) (Metric.ball 0 1))
        (w : EuclideanSpace ℝ (Fin 2) → M),
        StrictMono φ ∧
        (∀ n i x j, (hs n i).weakGrad x j =
          fderiv ℝ (fun y => Φ (diskExtension (u n)
            (Complex.orthonormalBasisOneI.repr.symm y)) i) x (EuclideanSpace.single j 1)) ∧
        MemLp v 2 (volume.restrict (Metric.ball 0 1)) ∧
        Tendsto (fun n => eLpNorm (fun x =>
          Φ (diskExtension (u (φ n)) (Complex.orthonormalBasisOneI.repr.symm x)) - v x)
          2 (volume.restrict (Metric.ball 0 1))) atTop (𝓝 0) ∧
        (∀ᵐ x ∂volume.restrict (Metric.ball 0 1),
          Tendsto (fun n => Φ (diskExtension (u (φ n))
            (Complex.orthonormalBasisOneI.repr.symm x))) atTop (𝓝 (v x))) ∧
        (∀ᵐ x ∂volume.restrict (Metric.ball 0 1), v x ∈ range Φ) ∧
        @AEMeasurable (EuclideanSpace ℝ (Fin 2)) M (borel M) _ w
          (volume.restrict (Metric.ball 0 1)) ∧
        ((fun x => Φ (w x)) =ᵐ[volume.restrict (Metric.ball 0 1)] v) ∧
        (∀ᵐ x ∂volume.restrict (Metric.ball 0 1),
          Tendsto (fun n => diskExtension (u (φ n))
            (Complex.orthonormalBasisOneI.repr.symm x)) atTop (𝓝 (w x))) ∧
        ∀ i (z : Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict (Metric.ball 0 1))),
          Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs (φ n) i)) z) atTop
            (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hv i)) z)) := by
  obtain ⟨m, Φ, hΦ, hΦemb, hΦimm⟩ := exists_compact_smooth_embedding (E := E) (M := M)
  refine ⟨m, Φ, hΦ, hΦemb, hΦimm, ?_⟩
  choose K hK using hLip
  obtain ⟨C, _, hC⟩ := exists_integral_norm_fderiv_comp_diskExtension_sq_le g
    (hΦ.of_le (by simp))
  let e := Complex.orthonormalBasisOneI.repr.symm
  let f (n : ℕ) : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin m) :=
    (Φ ∘ diskExtension (u n)) ∘ e
  obtain ⟨D, hD⟩ := (isCompact_range hΦ.continuous).isBounded.exists_norm_le
  have hfun (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ‖f n x‖ ≤ D :=
    hD _ (mem_range_self (diskExtension (u n) (e x)))
  have hf (n : ℕ) : LipschitzWith (C * K n) (f n) := by
    simpa only [mul_one] using ((hC (u n) (K n) (hK n)).1.comp e.isometry.lipschitzWith)
  have hfi (n : ℕ) : IntegrableOn (fun x => ‖fderiv ℝ (f n) x‖ ^ 2)
      (Metric.closedBall 0 1) := by
    apply (integrableOn_const (C := ((C * K n : ℝ≥0) : ℝ) ^ 2)
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).measure_ne_top).mono'
      ((measurable_fderiv ℝ (f n)).norm.pow_const 2).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
        (norm_fderiv_le_of_lipschitz ℝ (hf n))
  have hbound (n : ℕ) : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖fderiv ℝ (f n) x‖ ^ 2) ≤ 4 * (C : ℝ) ^ 2 * B := by
    apply (setIntegral_mono_set (hfi n) (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall fun x hx => Metric.ball_subset_closedBall hx)).trans
    rw [show f n = (Φ ∘ diskExtension (u n)) ∘ e by rfl,
      e.integral_norm_fderiv_sq_comp_closedBall]
    exact ((hC (u n) (K n) (hK n)).2.2).trans
      (mul_le_mul_of_nonneg_left (henergy n) (by positivity))
  obtain ⟨hs, φ, v, hv, hφ, hrep, hvm, hL2, hae, hvS, hweak⟩ :=
    Analysis.Sobolev.exists_weak_memW1p_subseq_of_lipschitz_of_energy_bound
      f (fun n => C * K n) hf (fun n => Filter.Eventually.of_forall (hfun n))
      hbound hΦemb.isClosed_range (fun n => Filter.Eventually.of_forall fun x =>
        mem_range_self (diskExtension (u n) (e x)))
  let : Nonempty M := ⟨u 0 (diskRetraction 0)⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  obtain ⟨w, hwm, hw, hwlim⟩ :=
    MeasureTheory.exists_aemeasurable_tendsto_ae_of_closed_embedding_ae_limit Φ hΦemb
      (fun n x => diskExtension (u (φ n)) (e x)) hvm.aestronglyMeasurable.aemeasurable hvS hae
  exact ⟨hs, φ, v, hv, w, hφ, hrep, hvm, hL2, hae, hvS, hwm, hw, hwlim, hweak⟩

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/WeakCompactness.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Boundary/EmbeddedLoop.lean ======
section


noncomputable section

open Manifold Set Filter
open DifferentialGeometry.Topology
open scoped Manifold ContDiff NNReal Topology

namespace DifferentialGeometry.Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem contMDiff_loop_of_smooth_lift {γ : freeLoop M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => γ (t : loopCircle))) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ := by
  apply AddCircle.isLocalDiffeomorph_coe.contMDiff_of_comp_of_surjective
    QuotientAddGroup.mk_surjective
  exact hγ

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem exists_lipschitz_antilipschitz_embedded_loop
    {Φ : M → F} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ)
    (hΦemb : _root_.Topology.IsEmbedding Φ)
    (hΦimm : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) Φ p))
    {γ : freeLoop M} (hγ : IsSmoothEmbeddedLoop (E := E) γ) :
    ∃ K J : ℝ≥0,
      LipschitzWith K (fun t : ℝ => Φ (γ (t : loopCircle))) ∧
      AntilipschitzWith J (fun θ : loopCircle => Φ (γ θ)) := by
  let Γ : loopCircle → F := Φ ∘ γ
  have hΓ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ Γ :=
    hΦ.comp (contMDiff_loop_of_smooth_lift hγ.smooth)
  have hΓimm : ∀ θ, Function.Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) Γ θ) := by
    intro θ
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    have hγc := contMDiff_loop_of_smooth_lift hγ.smooth
    have hchain := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E))
      (I'' := 𝓘(ℝ, F)) (t : loopCircle)
      (hΦ.mdifferentiableAt (by simp)) (hγc.mdifferentiableAt (by simp))
    change Function.Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (Φ ∘ γ) (t : loopCircle))
    rw [hchain]
    apply (hΦimm _).comp
    have hlift : Function.Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
        (fun s : ℝ => γ (s : loopCircle)) t) :=
      realContinuousLinearMap_injective_of_one_ne_zero _ (hγ.immersed t)
    have hc := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, E)) t
      (hγc.mdifferentiableAt (x := (t : loopCircle)) (by simp))
      (AddCircle.contMDiff_coe.mdifferentiableAt (x := t) (by simp))
    change Function.Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
      (γ ∘ (fun s : ℝ => (s : loopCircle))) t) at hlift
    rw [hc] at hlift
    change Function.Injective ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (t : loopCircle)) ∘
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => (s : loopCircle)) t)) at hlift
    exact Function.Injective.of_comp_right hlift (AddCircle.bijective_mfderiv_coe t).2
  obtain ⟨J, hJ⟩ := exists_antilipschitzWith_of_smooth_loop_embedding
    hΓ (hΦemb.comp hγ.embedding) hΓimm
  have hΓreal : ContDiff ℝ ∞ (fun t : ℝ => Φ (γ (t : loopCircle))) :=
    (hΦ.comp hγ.smooth).contDiff
  have hp : Function.Periodic (fun t : ℝ => Φ (γ (t : loopCircle))) 1 := by
    intro t
    simp only [AddCircle.coe_add, AddCircle.coe_period, add_zero]
  obtain ⟨B, hB, hb⟩ := Analysis.exists_bound_of_continuous_unit_periodic
    (hΓreal.continuous_fderiv (by simp)) hp.fderiv
  refine ⟨⟨B, hB.le⟩, J, ?_, hJ⟩
  apply lipschitzWith_of_nnnorm_fderiv_le (hΓreal.differentiable (by simp))
  intro t
  exact_mod_cast hb t

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Boundary/EmbeddedLoop.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/CompactMinimizer.lean ======
section


noncomputable section

open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem exists_disk_energy_minimizer_of_compact
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : freeLoop M)
    (hγ : IsSmoothEmbeddedLoop (E := E) γ)
    (hfinite : (weaklyMonotoneDiskCompetitors g γ).Nonempty) :
    ∃ (q : C(closedDisk, M)) (τ : C(loopCircle, loopCircle)),
      IsWeaklyMonotoneOnce τ ∧ τ 0 = 0 ∧
      τ ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle) ∧
      τ ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle) ∧
      diskTrace q = γ.comp τ ∧ DiskSmoothInterior (E := E) q ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, diskMapTension g (diskExtension q) z = 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g (diskExtension q) z) ∧
      IntegrableOn (diskMapEnergyDensity g (diskExtension q)) (Metric.closedBall (0 : ℂ) 1) ∧
      riemannianDiskEnergy g q = sInf
        ((fun p : C(closedDisk, M) => riemannianDiskEnergy g p) ''
          weaklyMonotoneDiskCompetitors g γ) := by
  let : Nonempty M := ⟨γ 0⟩
  obtain ⟨u₀, σ₀, hu₀, hσ₀, ht₀, h00, h01, h02, hanti₀, hmin₀⟩ :=
    exists_three_point_normalized_disk_energy_minimizing_sequence g γ hfinite
      (p := 1 / 3) (q := 2 / 3) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨τ, φ₁, hφ₁, hτ, hτ0, hτ1, hτ2, _, htr₁⟩ :=
    exists_subseq_tendsto_diskTrace_of_normalized_energy_bound g γ hγ.embedding u₀
      (fun n => (hu₀ n).2) (fun n => hanti₀ (Nat.zero_le n))
      σ₀ hσ₀ ht₀ h00 h01 h02
  let u₁ := u₀ ∘ φ₁
  have hu₁ (n : ℕ) : u₁ n ∈ weaklyMonotoneDiskCompetitors g γ := hu₀ (φ₁ n)
  have hmin₁ := hmin₀.comp hφ₁.tendsto_atTop
  obtain ⟨m, Φ, hΦ, hΦemb, hΦimm, hs₀, φ₂, w, hw, _, hφ₂, hrep₀,
      _, hL2, hae, _, _, _, _, hweak⟩ :=
    exists_embedded_disk_weak_memW1p_subseq g u₁ (fun n => (hu₁ n).2)
      (fun n => hanti₀ (Nat.zero_le (φ₁ n)))
  let u := u₁ ∘ φ₂
  let σ := σ₀ ∘ φ₁ ∘ φ₂
  let hs (n : ℕ) (i : Fin m) := hs₀ (φ₂ n) i
  have hu (n : ℕ) : u n ∈ weaklyMonotoneDiskCompetitors g γ := hu₁ (φ₂ n)
  have hmin := hmin₁.comp hφ₂.tendsto_atTop
  have htraceLimit := htr₁.comp hφ₂.tendsto_atTop
  have hσ (n : ℕ) : IsWeaklyMonotoneOnce (σ n) := hσ₀ (φ₁ (φ₂ n))
  have ht (n : ℕ) : diskTrace (u n) = γ.comp (σ n) := ht₀ (φ₁ (φ₂ n))
  have hmarks (n : ℕ) : σ n 0 = 0 ∧
      σ n ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle) ∧
      σ n ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle) :=
    ⟨h00 _, h01 _, h02 _⟩
  have hlift (n : ℕ) := (hσ n).exists_monotone_lift_of_three_fixed_points
    (a := 1 / 3) (b := 2 / 3) (by norm_num) (by norm_num) (by norm_num)
    (hmarks n).1 (hmarks n).2.1 (hmarks n).2.2
  choose ψ₀ hψ₀ hψlift hψmono hψinc hψ0 hψ1 hψ2 using hlift
  let ψ (n : ℕ) : CircleDeg1Lift := ⟨⟨ψ₀ n, hψmono n⟩, hψinc n⟩
  have hψ (n : ℕ) : Continuous (ψ n) := hψ₀ n
  have hψtrace (n : ℕ) (t : ℝ) :
      u n (diskBoundary (t : loopCircle)) = γ ((ψ n t : ℝ) : loopCircle) := by
    have heq := congrArg (fun v : freeLoop M => v (t : loopCircle)) (ht n)
    change u n (diskBoundary (t : loopCircle)) = γ (σ n (t : loopCircle)) at heq
    exact heq.trans (congrArg γ (hψlift n t).symm)
  have hthird (n : ℕ) : ψ n (1 / 3 : ℝ) = ψ n 0 + 1 / 3 := by
    change ψ₀ n (1 / 3) = ψ₀ n 0 + 1 / 3
    rw [hψ0 n, hψ1 n, zero_add]
  have htwothird (n : ℕ) : ψ n (2 / 3 : ℝ) = ψ n 0 + 2 / 3 := by
    change ψ₀ n (2 / 3) = ψ₀ n 0 + 2 / 3
    rw [hψ0 n, hψ2 n, zero_add]
  have hrep (n : ℕ) (i : Fin m) (j : Fin 2) :
      (fun x => (hs n i).weakGrad x j) =ᵐ[volume.restrict (Metric.ball (0 : V) 1)]
      (fun x => fderiv ℝ (fun y => Φ (diskExtension (u n)
        (Complex.orthonormalBasisOneI.repr.symm y)) i) x (EuclideanSpace.single j 1)) :=
    Eventually.of_forall fun x => hrep₀ (φ₂ n) i x j
  obtain ⟨r, N, hN, hΦN, hr, hleft⟩ :=
    exists_smooth_neighborhood_retraction hΦ hΦemb.isEmbedding hΦimm
  obtain ⟨KΓ, J, hΓ, hInv⟩ := exists_lipschitz_antilipschitz_embedded_loop
    hΦ hΦemb.isEmbedding hΦimm hγ
  have hK : IsCompact (range Φ) := isCompact_range hΦ.continuous
  have hR : ContDiffOn ℝ ∞ (Φ ∘ r) N := (hΦ.comp_contMDiffOn hr).contDiffOn
  have hRmap : MapsTo (Φ ∘ r) N (range Φ) := fun _ _ => mem_range_self _
  have hRfix : ∀ y ∈ range Φ, (Φ ∘ r) y = y := by
    rintro _ ⟨p, rfl⟩
    exact congrArg Φ (hleft p)
  obtain ⟨U, T, C, hU, hKU, _, _, hT, _, hC, hCT, hmap, hfix⟩ :=
    Analysis.exists_contDiff_retraction_extension_fderiv_bound hK hN hΦN (Φ ∘ r) hR hRmap hRfix
  obtain ⟨η, hη, hηU⟩ := hK.exists_cthickening_subset_open hU hKU
  have htube (p) (hp : p ∈ range Φ) : Metric.closedBall p η ⊆ U := by
    intro y hy
    exact hηU (Metric.mem_cthickening_of_dist_le y p η (range Φ) hp hy)
  let LT : ℝ≥0 := ⟨C, hC⟩
  obtain ⟨v, hv, hvs, hrvs, hvw, hvK, _, hharm⟩ :=
    exists_smooth_harmonic_weak_representative_of_disk_energy_minimizing_sequence
      g hΦ hN hr hΦN hleft u hu hmin hs w hw hrep hL2 hae hweak
  obtain ⟨q, qF, hqF, hqint, hqtrace⟩ :=
    exists_closed_disk_extension_of_disk_energy_minimizing_sequence
      g hΦ hN hr hΦN hleft γ hΓ hInv hη htube T LT (hT.differentiable (by simp)) hCT hmap hfix
      u hu hmin ψ hψ hψtrace hthird htwothird w hs hw hrep hL2 hae hweak
      v hvs.continuousOn hvw τ htraceLimit
  have hq (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
      diskExtension q z = r (v (Complex.orthonormalBasisOneI.repr z)) :=
    (diskExtension_coe q ⟨z, Metric.ball_subset_closedBall hz⟩).trans (hqint z hz).2
  have hgerm (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
      diskExtension q =ᶠ[𝓝 z] (fun z => r (v (Complex.orthonormalBasisOneI.repr z))) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
    exact hq y hy
  have hqsm : DiskSmoothInterior (E := E) q := by
    have hcomp : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞
        (fun z => r (v (Complex.orthonormalBasisOneI.repr z))) (Metric.ball (0 : ℂ) 1) :=
      hrvs.comp
      Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffOn
      (by
        intro z hz
        change Complex.orthonormalBasisOneI.repr z ∈ Metric.ball (0 : V) 1
        rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
        simpa only [Metric.mem_ball, dist_zero_right] using hz)
    exact hcomp.congr (fun z hz => hq z hz)
  have hqh (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
      diskMapTension g (diskExtension q) z = 0 := by
    exact (diskMapTension_congr_of_eventuallyEq g (hgerm z hz)).trans (hharm z hz)
  have hfiniteq := (integrable_diskMapEnergyDensity_and_energy_eq_of_contDiffOn_representative
    g hN (hr.of_le (by simp)) hK hΦN q w hw v (hvs.of_le (by simp)) hvw hvK hq).1
  have heq := riemannianDiskEnergy_eq_inf_of_minimizing_sequence g hΦ hN hr hΦN hleft
    u hu hmin w hs hw hrep hweak hae v (hvs.of_le (by simp)) hvw hvK q hq
    hΓ τ hτ hτ0 hτ1 hτ2 hqtrace
  have hconf := diskMapConformalAt_of_minimizing_sequence g hΦ hN hr hΦN hleft
    u hu hmin w hs hw hrep hL2 hweak hae v hvs.continuousOn hvw hvK q hq
    hΓ τ hτ hτ0 hτ1 hτ2 hqtrace
  exact ⟨q, τ, hτ, hτ0, hτ1, hτ2, hqtrace, hqsm, hqh, hconf, hfiniteq, heq⟩

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/CompactMinimizer.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Existence/Compact.lean ======
section


noncomputable section

open Manifold Set
open DifferentialGeometry.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

theorem exists_morrey_disk_of_compact
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : freeLoop M)
    (hγ : IsSmoothEmbeddedLoop (E := E) γ)
    (hfinite : (weaklyMonotoneDiskCompetitors g γ).Nonempty) :
    ∃ q : C(closedDisk, M), IsMorreyDisk g γ q := by
  obtain ⟨q, τ, hτ, _, _, _, htrace, hsmooth, hharm, hconf, henergy, heq⟩ :=
    exists_disk_energy_minimizer_of_compact g γ hγ hfinite
  exact ⟨q, isMorreyDisk_of_energy_attainment g hγ.smooth hγ.immersed
    hsmooth hconf hharm henergy ⟨τ, hτ, htrace⟩ heq⟩

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Existence/Compact.lean ======
