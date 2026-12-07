-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/Measure/OpenCover.lean, DifferentialGeometry/Analysis/Integration/Measure/PartitionDensity.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/CoordinateTransition.lean, DifferentialGeometry/Topology/Homeomorph/SigmaCompact.lean, DifferentialGeometry/Geometry/Coordinates/Chart/CompactTransition.lean, DifferentialGeometry/Analysis/Sobolev/Manifold/ChartEnergy/Transition.lean, DifferentialGeometry/Analysis/Sobolev/Manifold/ChartEnergy/Density.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.PartitionOfUnity
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Submission.DG.Analysis.Sobolev.Euclidean.Composition
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Locality
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Analysis.Normed.Group.Bounded
import Submission.DG.Analysis.Sobolev.Euclidean.Density
import Submission.DG.Geometry.Metric.Pullback.Coefficients
import Submission.DG.External.DeGiorgi.SobolevSpace.Witnesses
import Submission.DG.Analysis.Integration.Lp.Bilinear

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/Measure/OpenCover.lean ======
section


section

set_option autoImplicit false

open Set MeasureTheory Metric

namespace MeasureTheory

theorem ae_restrict_of_ae_restrict_closedBall_subset
    {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    {μ : Measure X} {Ω : Set X} (hΩ : IsOpen Ω) {p : X → Prop}
    (hp : ∀ c : X, ∀ r : ℝ, closedBall c r ⊆ Ω → ∀ᵐ x ∂μ.restrict (ball c r), p x) :
    ∀ᵐ x ∂μ.restrict Ω, p x := by
  classical
  have hr : ∀ c : Ω, ∃ r > 0, closedBall (c : X) r ⊆ Ω := fun c =>
    Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds c.property)
  choose r hrpos hrsub using hr
  let U : Ω → Set X := fun c => ball c (r c)
  have hcover : Ω ⊆ ⋃ c, U c := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hrpos _)⟩
  obtain ⟨s, hs, hsc⟩ := (HereditarilyLindelofSpace.isLindelof Ω).elim_countable_subcover
    U (fun _ => isOpen_ball) hcover
  have hu : ∀ᵐ x ∂μ.restrict (⋃ c ∈ s, U c), p x :=
    (ae_restrict_biUnion_iff U hs p).mpr fun c _ => hp c (r c) (hrsub c)
  exact ae_restrict_of_ae_restrict_of_subset hsc hu

end MeasureTheory

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Measure/OpenCover.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Measure/PartitionDensity.lean ======
section


section

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace PartitionOfUnity

variable {ι M : Type*} [TopologicalSpace M]

theorem tsum_mul_eq_of_eq_on_support (ρ : PartitionOfUnity ι M univ)
    (x : M) (d : ι → ℝ) (a : ℝ) (hd : ∀ i, ρ i x ≠ 0 → d i = a) :
    (∑' i, ρ i x * d i) = a := by
  have hfin : (Function.support fun i => ρ i x * d i).Finite :=
    (ρ.locallyFinite.point_finite x).subset (Function.support_mul_subset_left _ _)
  rw [tsum_eq_finsum hfin]
  calc
    (∑ᶠ i, ρ i x * d i) = ∑ᶠ i, ρ i x * a := by
      apply finsum_congr
      intro i
      by_cases hi : ρ i x = 0
      · simp only [hi, zero_mul]
      · rw [hd i hi]
    _ = (∑ᶠ i, ρ i x) * a := (finsum_mul _ _).symm
    _ = a := by rw [ρ.sum_eq_one (mem_univ x), one_mul]

theorem tsum_mul_ae_eq_of_compatible
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [Countable ι]
    (ρ : PartitionOfUnity ι M univ) (v : α → M) (d : ι → α → ℝ)
    (hd : ∀ i j, ∀ᵐ x ∂μ, ρ i (v x) ≠ 0 → ρ j (v x) ≠ 0 → d i x = d j x) :
    ∀ᵐ x ∂μ, ∀ i, ρ i (v x) ≠ 0 → (∑' j, ρ j (v x) * d j x) = d i x := by
  have hall : ∀ᵐ x ∂μ, ∀ i j, ρ i (v x) ≠ 0 → ρ j (v x) ≠ 0 → d i x = d j x :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hd i)
  filter_upwards [hall] with x hx i hi
  exact ρ.tsum_mul_eq_of_eq_on_support (v x) (fun j => d j x) (d i x)
    (fun j hj => hx j i hj hi)

theorem tsum_mul_ae_eq_of_cross_compatible
    {α κ : Type*} [MeasurableSpace α] {μ : Measure α} [Countable ι] [Countable κ]
    (ρ : PartitionOfUnity ι M univ) (σ : PartitionOfUnity κ M univ)
    (v : α → M) (d : ι → α → ℝ) (e : κ → α → ℝ)
    (hde : ∀ i j, ∀ᵐ x ∂μ, ρ i (v x) ≠ 0 → σ j (v x) ≠ 0 → d i x = e j x) :
    (fun x => ∑' i, ρ i (v x) * d i x) =ᵐ[μ] (fun x => ∑' j, σ j (v x) * e j x) := by
  have hall : ∀ᵐ x ∂μ, ∀ i j, ρ i (v x) ≠ 0 → σ j (v x) ≠ 0 → d i x = e j x :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hde i)
  filter_upwards [hall] with x hx
  obtain ⟨i, hi⟩ := ρ.exists_pos (mem_univ (v x))
  obtain ⟨j, hj⟩ := σ.exists_pos (mem_univ (v x))
  have hleft := ρ.tsum_mul_eq_of_eq_on_support (v x) (fun k => d k x) (e j x)
    (fun k hk => hx k j hk hj.ne')
  have hright := σ.tsum_mul_eq_of_eq_on_support (v x) (fun k => e k x) (d i x)
    (fun k hk => (hx i k hi.ne' hk).symm)
  exact hleft.trans ((hx i j hi.ne' hj.ne').symm.trans hright.symm)

end PartitionOfUnity

namespace MeasureTheory

theorem integrable_tsum_of_summable_integral_norm
    {α ι : Type*} [MeasurableSpace α] [Countable ι] {μ : Measure α}
    (f : ι → α → ℝ) (hf : ∀ i, Integrable (f i) μ)
    (hs : Summable (fun i => ∫ x, ‖f i x‖ ∂μ)) :
    Integrable (fun x => ∑' i, f i x) μ := by
  let F : ι → Lp ℝ 1 μ := fun i => (hf i).toL1 (f i)
  have hnorm (i : ι) : ‖F i‖ = ∫ x, ‖f i x‖ ∂μ := by
    rw [show F i = (hf i).toL1 (f i) from rfl,
      Integrable.norm_toL1_eq_lintegral_enorm,
      integral_norm_eq_lintegral_enorm (hf i).aestronglyMeasurable]
  have hsum : ∑' i, ‖F i‖ₑ ≠ ⊤ :=
    tsum_enorm_ne_top_iff_summable_norm.mpr (by simpa only [hnorm] using hs)
  have heq : (fun x => (∑' i, F i) x) =ᵐ[μ] (fun x => ∑' i, f i x) := by
    filter_upwards [Lp.coeFn_tsum hsum, ae_all_iff.mpr (fun i => (hf i).coeFn_toL1)] with x hx hi
    rw [hx]
    exact tsum_congr fun i => hi i
  exact (memLp_one_iff_integrable.mp (Lp.memLp (∑' i, F i))).congr heq

end MeasureTheory

end

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Measure/PartitionDensity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/CoordinateTransition.lean ======
section


section

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Metric
open scoped ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "F" => EuclideanSpace ℝ ι
local notation "H" => EuclideanSpace ℝ κ

theorem weakGrad_ae_coordinate_transition_on_preimage
    {X : Type*} {Ω : Set E} (hΩ : IsOpen Ω)
    {P : X → F} {Q : X → H} {v : E → X} {s : Set X}
    (hP : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => P (v x) i) Ω)
    (hQ : ∀ k, DeGiorgi.MemW1pWitness 2 (fun x => Q (v x) k) Ω)
    (R : F → H) (hR : ContDiff ℝ 1 R) {C : ℝ}
    (hC : ∀ y, ‖fderiv ℝ R y‖ ≤ C)
    (htrans : ∀ p ∈ s, R (P p) = Q p)
    {c : E} {a : ℝ} (hball : closedBall c a ⊆ Ω) :
    ∀ᵐ x ∂(volume.restrict (ball c a)).restrict (v ⁻¹' s), ∀ j : Fin d,
      WithLp.toLp 2 (fun k => (hQ k).weakGrad x j) =
        fderiv ℝ R (P (v x)) (WithLp.toLp 2 (fun i => (hP i).weakGrad x j)) := by
  obtain ⟨hw, hrep⟩ := exists_memW1pWitnesses_comp_contDiff_on_ball
    hΩ hP R hR hC hball
  have hBΩ : ball c a ⊆ Ω := ball_subset_closedBall.trans hball
  have hlocal (k : κ) : (hw k).weakGrad =ᵐ[(volume.restrict (ball c a)).restrict (v ⁻¹' s)]
      (hQ k).weakGrad := by
    apply DeGiorgi.MemW1pWitness.weakGrad_ae_eq_restrict_of_eqOn isOpen_ball
      (hw k) (DeGiorgi.MemW1pWitness.restrict isOpen_ball hBΩ (hQ k))
    intro x hx
    exact congrArg (fun y : H => y k) (htrans (v x) hx)
  filter_upwards [ae_all_iff.mpr hlocal] with x hx j
  apply PiLp.ext
  intro k
  change (hQ k).weakGrad x j = _
  rw [← hx k, hrep k x j]

theorem gradient_quadratic_ae_coordinate_transition_on_preimage
    {X : Type*} [MeasurableSpace X] {Ω : Set E} (hΩ : IsOpen Ω)
    {P : X → F} {Q : X → H} {v : E → X} {s : Set X}
    (hv : AEMeasurable v (volume.restrict Ω)) (hs : MeasurableSet s)
    (hP : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => P (v x) i) Ω)
    (hQ : ∀ k, DeGiorgi.MemW1pWitness 2 (fun x => Q (v x) k) Ω)
    (R : F → H) (hR : ContDiff ℝ 1 R) {C : ℝ}
    (hC : ∀ y, ‖fderiv ℝ R y‖ ≤ C)
    (htrans : ∀ p ∈ s, R (P p) = Q p)
    (B : X → F →L[ℝ] F →L[ℝ] ℝ) (D : X → H →L[ℝ] H →L[ℝ] ℝ)
    (hmetric : ∀ p ∈ s, ∀ z : F,
      D p (fderiv ℝ R (P p) z) (fderiv ℝ R (P p) z) = B p z z)
    {c : E} {a : ℝ} (hball : closedBall c a ⊆ Ω) :
    ∀ᵐ x ∂(volume.restrict (ball c a)).restrict (v ⁻¹' s), ∀ j : Fin d,
      D (v x) (WithLp.toLp 2 (fun k => (hQ k).weakGrad x j))
        (WithLp.toLp 2 (fun k => (hQ k).weakGrad x j)) =
      B (v x) (WithLp.toLp 2 (fun i => (hP i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hP i).weakGrad x j)) := by
  have hgrad := weakGrad_ae_coordinate_transition_on_preimage
    hΩ hP hQ R hR hC htrans hball
  have hvm : AEMeasurable v (volume.restrict (ball c a)) :=
    hv.mono_measure (Measure.restrict_mono_set volume (ball_subset_closedBall.trans hball))
  filter_upwards [hgrad, ae_restrict_mem₀ (hvm.nullMeasurableSet_preimage hs)] with x hx hxs j
  rw [hx j]
  exact hmetric (v x) hxs _

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/CoordinateTransition.lean ======

-- ====== begin DifferentialGeometry/Topology/Homeomorph/SigmaCompact.lean ======
section


section

set_option autoImplicit false

open Set

namespace OpenPartialHomeomorph

theorem isSigmaCompact_of_isOpen_subset_target
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace X] [SecondCountableTopology X]
    (e : OpenPartialHomeomorph X Y) {s : Set Y} (hs : IsOpen s) (hsub : s ⊆ e.target) :
    IsSigmaCompact s := by
  let U : Set X := e.source ∩ e ⁻¹' s
  have hU : IsOpen U := e.isOpen_inter_preimage hs
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  have hSigma : IsSigmaCompact U := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  have himage : e '' U = s := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx.2
    · intro hy
      refine ⟨e.symm y, ⟨e.map_target (hsub hy), ?_⟩, e.right_inv (hsub hy)⟩
      change e (e.symm y) ∈ s
      rwa [e.right_inv (hsub hy)]
  rw [← himage]
  exact hSigma.image_of_continuousOn (e.continuousOn.mono inter_subset_left)

end OpenPartialHomeomorph

end
end
-- ====== end DifferentialGeometry/Topology/Homeomorph/SigmaCompact.lean ======

-- ====== begin DifferentialGeometry/Geometry/Coordinates/Chart/CompactTransition.lean ======
section


section

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

theorem exists_compactly_supported_chart_transition
    {m : ℕ} (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (ΦA ΦB : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    {K : Set M} (hK : IsCompact K) (hKA : K ⊆ ΦA.target) (hKB : K ⊆ ΦB.target) :
    ∃ R : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m),
      ContDiff ℝ ∞ R ∧ HasCompactSupport R ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖fderiv ℝ R y‖ ≤ C) ∧
      ∀ p ∈ K,
        R =ᶠ[𝓝 (L (ΦA.symm p))]
          (fun y => L (ΦB.symm (ΦA (L.symm y)))) ∧
        R (L (ΦA.symm p)) = L (ΦB.symm p) ∧
        fderiv ℝ R (L (ΦA.symm p)) =
          fderiv ℝ (fun y => L (ΦB.symm (ΦA (L.symm y)))) (L (ΦA.symm p)) := by
  let Ψ := ΦA.trans ΦB.symm
  let U : Set (EuclideanSpace ℝ (Fin m)) := L.symm ⁻¹' Ψ.source
  let T : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun y => L (ΦB.symm (ΦA (L.symm y)))
  let KA : Set (EuclideanSpace ℝ (Fin m)) := (fun p => L (ΦA.symm p)) '' K
  have hU : IsOpen U := Ψ.open_source.preimage L.symm.continuous
  have hKAcompact : IsCompact KA := hK.image_of_continuousOn
    (L.continuous.comp_continuousOn (ΦA.contMDiffOn_invFun.continuousOn.mono hKA))
  have hKAU : KA ⊆ U := by
    rintro y ⟨p, hp, rfl⟩
    change L.symm (L (ΦA.symm p)) ∈ ΦA.source ∩ ΦA ⁻¹' ΦB.target
    rw [L.symm_apply_apply]
    exact ⟨ΦA.toOpenPartialHomeomorph.map_target (hKA hp), by
      change ΦA (ΦA.symm p) ∈ ΦB.target
      rw [show ΦA (ΦA.symm p) = p from ΦA.toOpenPartialHomeomorph.right_inv (hKA hp)]
      exact hKB hp⟩
  have hΨ : ContDiffOn ℝ ∞ (fun z : E => ΦB.symm (ΦA z)) Ψ.source :=
    Ψ.contMDiffOn_toFun.contDiffOn
  have hT : ContDiffOn ℝ ∞ T U :=
    L.contDiff.comp_contDiffOn (hΨ.comp L.symm.contDiff.contDiffOn (fun _ hy => hy))
  obtain ⟨δ, η, hδ, _, hη, hηc, _, hηone, hηU⟩ :=
    Analysis.Sobolev.Euclidean.exists_smooth_cutoff_with_neighborhood hKAcompact hU hKAU
  let R : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun y => η y • T y
  have hR : ContDiff ℝ ∞ R := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport η
    · exact (hη.contDiffAt.smul (hT.contDiffAt (hU.mem_nhds (hηU hy))))
    · apply (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin m)))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      change η z • T z = 0
      simp only [hz, Pi.zero_apply, zero_smul]
  have hRc : HasCompactSupport R :=
    hηc.mono (Function.support_smul_subset_left η T)
  obtain ⟨C, hC⟩ := (hR.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hRc.fderiv ℝ)
  refine ⟨R, hR, hRc, ⟨max C 0, le_max_right _ _,
    fun y => (hC y).trans (le_max_left _ _)⟩, ?_⟩
  intro p hp
  have hpKA : L (ΦA.symm p) ∈ KA := ⟨p, hp, rfl⟩
  have heq : R =ᶠ[𝓝 (L (ΦA.symm p))] T := by
    filter_upwards [Metric.isOpen_thickening.mem_nhds
      (Metric.self_subset_thickening hδ KA hpKA)] with y hy
    change η y • T y = T y
    rw [hηone y (Metric.thickening_subset_cthickening δ KA hy), one_smul]
  refine ⟨heq, ?_, heq.fderiv_eq⟩
  rw [heq.eq_of_nhds]
  change L (ΦB.symm (ΦA (L.symm (L (ΦA.symm p))))) = L (ΦB.symm p)
  rw [L.symm_apply_apply, show ΦA (ΦA.symm p) = p from
    ΦA.toOpenPartialHomeomorph.right_inv (hKA hp)]

variable [IsManifold I ∞ M]

theorem pullbackMetricCoefficients_chart_transition
    {m : ℕ} (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (g : SmoothRiemannianMetric I M)
    (ΦA ΦB : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    {p : M} (hpA : p ∈ ΦA.target) (hpB : p ∈ ΦB.target)
    (z w : EuclideanSpace ℝ (Fin m)) :
    let T := fun y => L (ΦB.symm (ΦA (L.symm y)))
    pullbackMetricCoefficients g ΦB (ΦB.symm p)
      (L.symm (fderiv ℝ T (L (ΦA.symm p)) z))
      (L.symm (fderiv ℝ T (L (ΦA.symm p)) w)) =
        pullbackMetricCoefficients g ΦA (ΦA.symm p) (L.symm z) (L.symm w) := by
  let a := ΦA.symm p
  have ha : a ∈ ΦA.source := ΦA.toOpenPartialHomeomorph.map_target hpA
  have hap : ΦA a = p := ΦA.toOpenPartialHomeomorph.right_inv hpA
  have hA : MDifferentiableAt 𝓘(ℝ, E) I ΦA a := ΦA.mdifferentiableAt (by simp) ha
  have hB : MDifferentiableAt I 𝓘(ℝ, E) ΦB.symm (ΦA a) := by
    apply ΦB.symm.mdifferentiableAt (by simp)
    change ΦA a ∈ ΦB.target
    rwa [hap]
  have hS : DifferentiableAt ℝ (fun y => ΦB.symm (ΦA y)) a :=
    (hB.comp a hA).differentiableAt
  have hsA : HasFDerivAt (fun y => ΦB.symm (ΦA y))
      (fderiv ℝ (fun y => ΦB.symm (ΦA y)) a) (L.symm (L a)) := by
    simpa only [L.symm_apply_apply] using hS.hasFDerivAt
  have hcomp := L.hasFDerivAt.comp (L a) (hsA.comp (L a) L.symm.hasFDerivAt)
  have hlin : fderiv ℝ (fun y => L (ΦB.symm (ΦA (L.symm y)))) (L (ΦA.symm p)) =
      L.toContinuousLinearMap.comp ((fderiv ℝ (fun y => ΦB.symm (ΦA y)) a).comp
        L.symm.toContinuousLinearMap) := by
    simpa only [Function.comp_def, a] using hcomp.fderiv
  have hmetric := pullbackMetricCoefficients_fderiv_symm g ΦB hA
    (by rwa [hap]) (L.symm z) (L.symm w)
  change pullbackMetricCoefficients g ΦB (ΦB.symm (ΦA a))
      ((fderiv ℝ (fun y => ΦB.symm (ΦA y)) a) (L.symm z))
      ((fderiv ℝ (fun y => ΦB.symm (ΦA y)) a) (L.symm w)) =
        pullbackMetricCoefficients g ΦA a (L.symm z) (L.symm w) at hmetric
  rw [hap] at hmetric
  dsimp only
  rw [hlin]
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    L.symm_apply_apply] using hmetric

theorem exists_compactly_supported_chart_transition_pullback_metric
    {m : ℕ} (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (g : SmoothRiemannianMetric I M)
    (ΦA ΦB : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    {K : Set M} (hK : IsCompact K) (hKA : K ⊆ ΦA.target) (hKB : K ⊆ ΦB.target) :
    ∃ R : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m),
      ContDiff ℝ ∞ R ∧ HasCompactSupport R ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖fderiv ℝ R y‖ ≤ C) ∧
      ∀ p ∈ K, R (L (ΦA.symm p)) = L (ΦB.symm p) ∧
        ∀ z w : EuclideanSpace ℝ (Fin m),
          pullbackMetricCoefficients g ΦB (ΦB.symm p)
            (L.symm (fderiv ℝ R (L (ΦA.symm p)) z))
            (L.symm (fderiv ℝ R (L (ΦA.symm p)) w)) =
              pullbackMetricCoefficients g ΦA (ΦA.symm p) (L.symm z) (L.symm w) := by
  obtain ⟨R, hR, hRc, hC, heq⟩ :=
    exists_compactly_supported_chart_transition L ΦA ΦB hK hKA hKB
  refine ⟨R, hR, hRc, hC, fun p hp => ⟨(heq p hp).2.1, fun z w => ?_⟩⟩
  rw [(heq p hp).2.2]
  exact pullbackMetricCoefficients_chart_transition L g ΦA ΦB (hKA hp) (hKB hp) z w

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/Coordinates/Chart/CompactTransition.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Manifold/ChartEnergy/Transition.lean ======
section


section

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

theorem gradient_energy_ae_eq_on_compact_chart_overlap
    {d m : ℕ} (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (g : SmoothRiemannianMetric I M)
    (ΦA ΦB : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    {K : Set M} (hK : IsCompact K) (hKA : K ⊆ ΦA.target) (hKB : K ⊆ ΦB.target)
    {χA χB : M → ℝ} (hχA : ∀ p ∈ K, χA p = 1) (hχB : ∀ p ∈ K, χB p = 1)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {v : EuclideanSpace ℝ (Fin d) → M} (hv : AEMeasurable v (volume.restrict Ω))
    (hA : ∀ i : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χA (v x) • ΦA.symm (v x)) i) Ω)
    (hB : ∀ i : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χB (v x) • ΦB.symm (v x)) i) Ω)
    {c : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hball : closedBall c r ⊆ Ω) :
    ∀ᵐ x ∂(volume.restrict (ball c r)).restrict (v ⁻¹' K), ∀ j : Fin d,
      pullbackMetricCoefficients g ΦB (ΦB.symm (v x))
        (L.symm (WithLp.toLp 2 (fun i => (hB i).weakGrad x j)))
        (L.symm (WithLp.toLp 2 (fun i => (hB i).weakGrad x j))) =
      pullbackMetricCoefficients g ΦA (ΦA.symm (v x))
        (L.symm (WithLp.toLp 2 (fun i => (hA i).weakGrad x j)))
        (L.symm (WithLp.toLp 2 (fun i => (hA i).weakGrad x j))) := by
  let : NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  obtain ⟨R, hR, _, ⟨C, _, hC⟩, htrans⟩ :=
    exists_compactly_supported_chart_transition_pullback_metric L g ΦA ΦB hK hKA hKB
  let PA : M → EuclideanSpace ℝ (Fin m) := fun p => L (χA p • ΦA.symm p)
  let PB : M → EuclideanSpace ℝ (Fin m) := fun p => L (χB p • ΦB.symm p)
  let BA : M → EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := fun p =>
    (pullbackMetricCoefficients g ΦA (ΦA.symm p)).bilinearComp
      L.symm.toContinuousLinearMap L.symm.toContinuousLinearMap
  let BB : M → EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := fun p =>
    (pullbackMetricCoefficients g ΦB (ΦB.symm p)).bilinearComp
      L.symm.toContinuousLinearMap L.symm.toContinuousLinearMap
  have hvalue : ∀ p ∈ K, R (PA p) = PB p := by
    intro p hp
    simpa only [PA, PB, hχA p hp, hχB p hp, one_smul] using (htrans p hp).1
  have hmetric : ∀ p ∈ K, ∀ z : EuclideanSpace ℝ (Fin m),
      BB p (fderiv ℝ R (PA p) z) (fderiv ℝ R (PA p) z) = BA p z z := by
    intro p hp z
    simpa only [PA, BA, BB, ContinuousLinearMap.bilinearComp_apply,
      ContinuousLinearEquiv.coe_coe, hχA p hp, one_smul] using (htrans p hp).2 z z
  have h := Analysis.Sobolev.Euclidean.gradient_quadratic_ae_coordinate_transition_on_preimage
    (P := PA) (Q := PB) hΩ hv hK.measurableSet hA hB R
      (hR.of_le (by simp)) hC hvalue BA BB hmetric hball
  simpa only [BA, BB, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearEquiv.coe_coe] using h

end DifferentialGeometry.Geometry

end

end

section

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

theorem gradient_energy_ae_eq_restrict_compact_chart_overlap
    {d m : ℕ} (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (g : SmoothRiemannianMetric I M)
    (ΦA ΦB : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    {K : Set M} (hK : IsCompact K) (hKA : K ⊆ ΦA.target) (hKB : K ⊆ ΦB.target)
    {χA χB : M → ℝ} (hχA : ∀ p ∈ K, χA p = 1) (hχB : ∀ p ∈ K, χB p = 1)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {v : EuclideanSpace ℝ (Fin d) → M} (hv : AEMeasurable v (volume.restrict Ω))
    (hA : ∀ i : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χA (v x) • ΦA.symm (v x)) i) Ω)
    (hB : ∀ i : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χB (v x) • ΦB.symm (v x)) i) Ω)
    : ∀ᵐ x ∂(volume.restrict Ω).restrict (v ⁻¹' K), ∀ j : Fin d,
      pullbackMetricCoefficients g ΦB (ΦB.symm (v x))
        (L.symm (WithLp.toLp 2 (fun i => (hB i).weakGrad x j)))
        (L.symm (WithLp.toLp 2 (fun i => (hB i).weakGrad x j))) =
      pullbackMetricCoefficients g ΦA (ΦA.symm (v x))
        (L.symm (WithLp.toLp 2 (fun i => (hA i).weakGrad x j)))
        (L.symm (WithLp.toLp 2 (fun i => (hA i).weakGrad x j))) := by
  rw [← Measure.restrict_comm hΩ.measurableSet]
  apply ae_restrict_of_ae_restrict_closedBall_subset hΩ
  intro c r hball
  rw [Measure.restrict_comm measurableSet_ball]
  exact gradient_energy_ae_eq_on_compact_chart_overlap L g ΦA ΦB hK hKA hKB
    hχA hχB hΩ hv hA hB hball

end DifferentialGeometry.Geometry

end

end

section

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

theorem gradient_energy_ae_eq_restrict_open_chart_overlap
    {d m : ℕ} (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (g : SmoothRiemannianMetric I M)
    (ΦA ΦB : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    {O : Set M} (hO : IsOpen O) (hOA : O ⊆ ΦA.target) (hOB : O ⊆ ΦB.target)
    {χA χB : M → ℝ} (hχA : ∀ p ∈ O, χA p = 1) (hχB : ∀ p ∈ O, χB p = 1)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {v : EuclideanSpace ℝ (Fin d) → M} (hv : AEMeasurable v (volume.restrict Ω))
    (hA : ∀ i : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χA (v x) • ΦA.symm (v x)) i) Ω)
    (hB : ∀ i : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χB (v x) • ΦB.symm (v x)) i) Ω)
    : ∀ᵐ x ∂(volume.restrict Ω).restrict (v ⁻¹' O), ∀ j : Fin d,
      pullbackMetricCoefficients g ΦB (ΦB.symm (v x))
        (L.symm (WithLp.toLp 2 (fun i => (hB i).weakGrad x j)))
        (L.symm (WithLp.toLp 2 (fun i => (hB i).weakGrad x j))) =
      pullbackMetricCoefficients g ΦA (ΦA.symm (v x))
        (L.symm (WithLp.toLp 2 (fun i => (hA i).weakGrad x j)))
        (L.symm (WithLp.toLp 2 (fun i => (hA i).weakGrad x j))) := by
  let : FiniteDimensional ℝ E := L.symm.toLinearEquiv.finiteDimensional
  have hSigma : IsSigmaCompact O :=
    ΦA.toOpenPartialHomeomorph.isSigmaCompact_of_isOpen_subset_target hO hOA
  obtain ⟨K, hK, hcover⟩ := hSigma
  have hsub (n : ℕ) : K n ⊆ O := hcover ▸ subset_iUnion K n
  rw [← hcover, preimage_iUnion]
  apply (ae_restrict_iUnion_iff (fun n => v ⁻¹' K n) _).mpr
  intro n
  exact gradient_energy_ae_eq_restrict_compact_chart_overlap L g ΦA ΦB
    (hK n) ((hsub n).trans hOA) ((hsub n).trans hOB)
    (fun p hp => hχA p (hsub n hp)) (fun p hp => hχB p (hsub n hp))
    hΩ hv hA hB

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Manifold/ChartEnergy/Transition.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Manifold/ChartEnergy/Density.lean ======
section


section

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def weakChartEnergyDensity {d m : ℕ} (g : SmoothRiemannianMetric I M)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (χ : M → ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (v : EuclideanSpace ℝ (Fin d) → M)
    (h : ∀ k : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χ (v x) • Φ.symm (v x)) k) Ω)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin d, pullbackMetricCoefficients g Φ (Φ.symm (v x))
    (L.symm (WithLp.toLp 2 (fun k => (h k).weakGrad x j)))
    (L.symm (WithLp.toLp 2 (fun k => (h k).weakGrad x j)))

theorem weakChartEnergyDensity_nonneg {d m : ℕ} (g : SmoothRiemannianMetric I M)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (χ : M → ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (v : EuclideanSpace ℝ (Fin d) → M)
    (h : ∀ k : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χ (v x) • Φ.symm (v x)) k) Ω)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ weakChartEnergyDensity g L Φ χ v h x := by
  apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
  apply Finset.sum_nonneg
  intro j _
  exact (pullbackMetricCoefficients_isPosSemidef g Φ (Φ.symm (v x))).isNonneg.nonneg _

variable [T2Space M] [MeasurableSpace M] [BorelSpace M]

theorem weakChartEnergyDensity_ae_eq_on_open_overlap
    {d m : ℕ} (g : SmoothRiemannianMetric I M)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (ΦA ΦB : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    {O : Set M} (hO : IsOpen O) (hOA : O ⊆ ΦA.target) (hOB : O ⊆ ΦB.target)
    {χA χB : M → ℝ} (hχA : ∀ p ∈ O, χA p = 1) (hχB : ∀ p ∈ O, χB p = 1)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {v : EuclideanSpace ℝ (Fin d) → M} (hv : AEMeasurable v (volume.restrict Ω))
    (hA : ∀ k : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χA (v x) • ΦA.symm (v x)) k) Ω)
    (hB : ∀ k : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χB (v x) • ΦB.symm (v x)) k) Ω) :
    weakChartEnergyDensity g L ΦA χA v hA =ᵐ[(volume.restrict Ω).restrict (v ⁻¹' O)]
      weakChartEnergyDensity g L ΦB χB v hB := by
  have h := gradient_energy_ae_eq_restrict_open_chart_overlap L g ΦA ΦB
    hO hOA hOB hχA hχB hΩ hv hA hB
  filter_upwards [h] with x hx
  unfold weakChartEnergyDensity
  congr 1
  exact Finset.sum_congr rfl (fun j _ => (hx j).symm)

end DifferentialGeometry.Geometry

end

end

section

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]

theorem weighted_chart_energy_density_nonneg_integrable
    {d m : ℕ} (g : SmoothRiemannianMetric I M)
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (χ ρ : M → ℝ) (hρ : Continuous ρ) (hρc : HasCompactSupport ρ)
    (hρsupport : tsupport ρ ⊆ Φ.target) (hρnonneg : ∀ p, 0 ≤ ρ p)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d) → M}
    (hv : AEMeasurable v (volume.restrict Ω))
    (hw : ∀ k : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χ (v x) • Φ.symm (v x)) k) Ω) :
    let G (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :=
      WithLp.toLp 2 (fun k => (hw k).weakGrad x j)
    let B (p : M) : EuclideanSpace ℝ (Fin m) →L[ℝ]
        EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
      (ρ p • pullbackMetricCoefficients g Φ (Φ.symm p)).bilinearComp
        L.symm.toContinuousLinearMap L.symm.toContinuousLinearMap
    let e (x : EuclideanSpace ℝ (Fin d)) := (1 / 2 : ℝ) * ∑ j : Fin d,
      B (v x) (G j x) (G j x)
    (∀ x, 0 ≤ e x) ∧
      (∀ j : Fin d, Integrable (fun x => B (v x) (G j x) (G j x)) (volume.restrict Ω)) ∧
      Integrable e (volume.restrict Ω) ∧
      (∫ x in Ω, e x) = (1 / 2 : ℝ) * ∑ j : Fin d, ∫ x in Ω,
        B (v x) (G j x) (G j x) := by
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let G (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun k => (hw k).weakGrad x j)
  let Q (p : M) : E →L[ℝ] E →L[ℝ] ℝ :=
    ρ p • pullbackMetricCoefficients g Φ (Φ.symm p)
  let B (p : M) : EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    (Q p).bilinearComp L.symm.toContinuousLinearMap L.symm.toContinuousLinearMap
  let e (x : EuclideanSpace ℝ (Fin d)) := (1 / 2 : ℝ) * ∑ j : Fin d,
    B (v x) (G j x) (G j x)
  have hQOn : ContinuousOn (fun p => pullbackMetricCoefficients g Φ (Φ.symm p)) Φ.target :=
    ((contDiffOn_pullback_metric_coefficients g Φ.open_source
      Φ.contMDiffOn_toFun).contMDiffOn.comp Φ.contMDiffOn_invFun
        (fun p hp => Φ.toOpenPartialHomeomorph.map_target hp)).continuousOn
  have hQ : Continuous Q := by
    refine continuous_of_tsupport fun p hp => ?_
    have hpTarget : p ∈ Φ.target := hρsupport (tsupport_smul_subset_left ρ
      (fun p => pullbackMetricCoefficients g Φ (Φ.symm p)) hp)
    exact hρ.continuousAt.smul (hQOn.continuousAt (Φ.open_target.mem_nhds hpTarget))
  have hQc : HasCompactSupport Q := hρc.mono (Function.support_smul_subset_left ρ
    (fun p => pullbackMetricCoefficients g Φ (Φ.symm p)))
  obtain ⟨C, hC⟩ := hQ.bounded_above_of_compact_support hQc
  have hG (j : Fin d) : MemLp (G j) 2 (volume.restrict Ω) :=
    MemLp.of_eval_piLp fun k => (hw k).weakGrad_component_memLp j
  have hGL (j : Fin d) : MemLp (fun x => L.symm (G j x)) 2 (volume.restrict Ω) :=
    L.symm.toContinuousLinearMap.comp_memLp' (hG j)
  have hQapply (a b : E) : AEStronglyMeasurable (fun x => Q (v x) a b)
      (volume.restrict Ω) :=
    ((hQ.clm_apply continuous_const |>.clm_apply continuous_const).measurable.comp_aemeasurable
      hv).aestronglyMeasurable
  have hcolumn (j : Fin d) : Integrable (fun x => B (v x) (G j x) (G j x))
      (volume.restrict Ω) := by
    exact integrable_bilinear_of_apply_aestronglyMeasurable (fun x => Q (v x)) hQapply
      (Eventually.of_forall fun x => hC (v x)) (hGL j) (hGL j)
  have hnonneg (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ e x := by
    apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    apply Finset.sum_nonneg
    intro j _
    change 0 ≤ ρ (v x) * pullbackMetricCoefficients g Φ (Φ.symm (v x))
      (L.symm (G j x)) (L.symm (G j x))
    exact mul_nonneg (hρnonneg (v x))
      ((pullbackMetricCoefficients_isPosSemidef g Φ (Φ.symm (v x))).isNonneg.nonneg _)
  have he : Integrable e (volume.restrict Ω) :=
    (integrable_finsetSum Finset.univ (fun j _ => hcolumn j)).const_mul (1 / 2 : ℝ)
  refine ⟨hnonneg, hcolumn, he, ?_⟩
  change (∫ x in Ω, (1 / 2 : ℝ) * ∑ j : Fin d, B (v x) (G j x) (G j x)) = _
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun j _ => hcolumn j)]

end DifferentialGeometry.Geometry

end

end

section

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M]

theorem weakChartEnergyDensity_ae_eq_on_weight_overlap
    {d m : ℕ} (g : SmoothRiemannianMetric I M)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (ΦA ΦB : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (χA χB : M → ℝ) (ρ σ : C(M, ℝ))
    (hρ : tsupport ρ ⊆ interior {p | χA p = 1} ∩ ΦA.target)
    (hσ : tsupport σ ⊆ interior {p | χB p = 1} ∩ ΦB.target)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {v : EuclideanSpace ℝ (Fin d) → M} (hv : AEMeasurable v (volume.restrict Ω))
    (hA : ∀ k : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χA (v x) • ΦA.symm (v x)) k) Ω)
    (hB : ∀ k : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χB (v x) • ΦB.symm (v x)) k) Ω) :
    ∀ᵐ x ∂volume.restrict Ω, ρ (v x) ≠ 0 → σ (v x) ≠ 0 →
      weakChartEnergyDensity g L ΦA χA v hA x = weakChartEnergyDensity g L ΦB χB v hB x := by
  let O : Set M := Function.support ρ ∩ Function.support σ
  have hO : IsOpen O := (isOpen_ne_fun ρ.continuous continuous_const).inter
    (isOpen_ne_fun σ.continuous continuous_const)
  have ha : ∀ p ∈ O, χA p = 1 := by
    intro p hp
    exact (interior_subset : interior {p : M | χA p = 1} ⊆ _) (hρ (subset_closure hp.1)).1
  have hb : ∀ p ∈ O, χB p = 1 := by
    intro p hp
    exact (interior_subset : interior {p : M | χB p = 1} ⊆ _) (hσ (subset_closure hp.2)).1
  have h := weakChartEnergyDensity_ae_eq_on_open_overlap g L ΦA ΦB hO
    (fun _ hp => (hρ (subset_closure hp.1)).2)
    (fun _ hp => (hσ (subset_closure hp.2)).2) ha hb hΩ hv hA hB
  filter_upwards [ae_imp_of_ae_restrict h] with x hx hρx hσx
  exact hx ⟨hρx, hσx⟩

variable {d m : ℕ} {ι : Type*}

def chartPartitionEnergyDensity
    (g : SmoothRiemannianMetric I M) (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (Φ : ι → PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (χ : ι → M → ℝ)
    (ρ : PartitionOfUnity ι M univ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (v : EuclideanSpace ℝ (Fin d) → M)
    (h : ∀ i, ∀ k : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χ i (v x) • (Φ i).symm (v x)) k) Ω)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑' i, ρ i (v x) * weakChartEnergyDensity g L (Φ i) (χ i) v (h i) x

theorem chartPartitionEnergyDensity_ae_eq_on_weight_support [Countable ι]
    (g : SmoothRiemannianMetric I M) (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (Φ : ι → PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (χ : ι → M → ℝ)
    (ρ : PartitionOfUnity ι M univ)
    (hρ : ∀ i, tsupport (ρ i : M → ℝ) ⊆ interior {p | χ i p = 1} ∩ (Φ i).target)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {v : EuclideanSpace ℝ (Fin d) → M} (hv : AEMeasurable v (volume.restrict Ω))
    (h : ∀ i, ∀ k : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χ i (v x) • (Φ i).symm (v x)) k) Ω) :
    ∀ᵐ x ∂volume.restrict Ω, ∀ i, ρ i (v x) ≠ 0 →
      chartPartitionEnergyDensity g L Φ χ ρ v h x =
        weakChartEnergyDensity g L (Φ i) (χ i) v (h i) x := by
  exact ρ.tsum_mul_ae_eq_of_compatible v
    (fun i => weakChartEnergyDensity g L (Φ i) (χ i) v (h i))
    (fun i j => weakChartEnergyDensity_ae_eq_on_weight_overlap g L
      (Φ i) (Φ j) (χ i) (χ j) (ρ i) (ρ j) (hρ i) (hρ j) hΩ hv (h i) (h j))

theorem chartPartitionEnergyDensity_ae_eq [Countable ι]
    {κ : Type*} [Countable κ]
    (g : SmoothRiemannianMetric I M) (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (Φ : ι → PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (χ : ι → M → ℝ)
    (ρ : PartitionOfUnity ι M univ)
    (Ψ : κ → PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (η : κ → M → ℝ)
    (σ : PartitionOfUnity κ M univ)
    (hρ : ∀ i, tsupport (ρ i : M → ℝ) ⊆ interior {p | χ i p = 1} ∩ (Φ i).target)
    (hσ : ∀ j, tsupport (σ j : M → ℝ) ⊆ interior {p | η j p = 1} ∩ (Ψ j).target)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {v : EuclideanSpace ℝ (Fin d) → M} (hv : AEMeasurable v (volume.restrict Ω))
    (h : ∀ i, ∀ k : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χ i (v x) • (Φ i).symm (v x)) k) Ω)
    (h' : ∀ j, ∀ k : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (η j (v x) • (Ψ j).symm (v x)) k) Ω) :
    chartPartitionEnergyDensity g L Φ χ ρ v h =ᵐ[volume.restrict Ω]
      chartPartitionEnergyDensity g L Ψ η σ v h' := by
  exact ρ.tsum_mul_ae_eq_of_cross_compatible σ v
    (fun i => weakChartEnergyDensity g L (Φ i) (χ i) v (h i))
    (fun j => weakChartEnergyDensity g L (Ψ j) (η j) v (h' j))
    (fun i j => weakChartEnergyDensity_ae_eq_on_weight_overlap g L
      (Φ i) (Ψ j) (χ i) (η j) (ρ i) (σ j) (hρ i) (hσ j) hΩ hv (h i) (h' j))

omit [T2Space M] in
theorem integrable_weighted_weakChartEnergyDensity
    (g : SmoothRiemannianMetric I M) (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (χ : M → ℝ) (ρ : C(M, ℝ))
    (hρc : HasCompactSupport (ρ : M → ℝ)) (hρ : tsupport ρ ⊆ Φ.target)
    (hρ0 : ∀ p, 0 ≤ ρ p)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {v : EuclideanSpace ℝ (Fin d) → M} (hv : AEMeasurable v (volume.restrict Ω))
    (h : ∀ k : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χ (v x) • Φ.symm (v x)) k) Ω) :
    Integrable (fun x => ρ (v x) * weakChartEnergyDensity g L Φ χ v h x)
      (volume.restrict Ω) := by
  have hi := (weighted_chart_energy_density_nonneg_integrable
    g Φ L χ ρ ρ.continuous hρc hρ hρ0 hv h).2.2.1
  convert hi using 1
  funext x
  simp only [weakChartEnergyDensity, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearEquiv.coe_coe, smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum]
  ring

omit [T2Space M] in
theorem integrable_chartPartitionEnergyDensity [Countable ι]
    (g : SmoothRiemannianMetric I M) (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (Φ : ι → PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (χ : ι → M → ℝ)
    (ρ : PartitionOfUnity ι M univ)
    (hρc : ∀ i, HasCompactSupport (ρ i : M → ℝ))
    (hρ : ∀ i, tsupport (ρ i : M → ℝ) ⊆ (Φ i).target)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {v : EuclideanSpace ℝ (Fin d) → M} (hv : AEMeasurable v (volume.restrict Ω))
    (h : ∀ i, ∀ k : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χ i (v x) • (Φ i).symm (v x)) k) Ω)
    (hs : Summable (fun i => ∫ x in Ω,
      ρ i (v x) * weakChartEnergyDensity g L (Φ i) (χ i) v (h i) x)) :
    Integrable (chartPartitionEnergyDensity g L Φ χ ρ v h) (volume.restrict Ω) ∧
      (∫ x in Ω, chartPartitionEnergyDensity g L Φ χ ρ v h x) =
        ∑' i, ∫ x in Ω, ρ i (v x) * weakChartEnergyDensity g L (Φ i) (χ i) v (h i) x := by
  let f : ι → EuclideanSpace ℝ (Fin d) → ℝ := fun i x =>
    ρ i (v x) * weakChartEnergyDensity g L (Φ i) (χ i) v (h i) x
  have hfi (i : ι) : Integrable (f i) (volume.restrict Ω) :=
    integrable_weighted_weakChartEnergyDensity g L (Φ i) (χ i) (ρ i)
      (hρc i) (hρ i) (ρ.nonneg i) hv (h i)
  have hf0 (i : ι) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ f i x :=
    mul_nonneg (ρ.nonneg i _) (weakChartEnergyDensity_nonneg g L (Φ i) (χ i) v (h i) x)
  have hsum : Summable (fun i => ∫ x in Ω, ‖f i x‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hf0 _ _)] using hs
  exact ⟨integrable_tsum_of_summable_integral_norm f hfi hsum,
    (integral_tsum_of_summable_integral_norm hfi hsum).symm⟩

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Manifold/ChartEnergy/Density.lean ======
