-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/PartitionDerivative.lean, DifferentialGeometry/Geometry/Metric/LipschitzApproximation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Submission.DG.Geometry.Operator.Gradient.NormSquared
import Submission.DG.Geometry.Metric.PointwiseInner.Bounds

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/PartitionDerivative.lean ======
section


open Set Filter Topology
open scoped ContDiff Manifold BigOperators

namespace DifferentialGeometry.Topology.Manifold

variable {ι E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}

private theorem sum_differentiable_derivative (s : Finset ι) {f : ι → M → ℝ} {x : M}
    (hf : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ) (f i) x) :
    MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ∑ i ∈ s, f i y) x ∧
      mvfderiv I (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, mvfderiv I (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using And.intro mdifferentiableAt_const (mvfderiv_const (I := I) (0 : ℝ))
  | insert i s hi ih =>
    obtain ⟨hd, he⟩ := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    have hi' := hf i (Finset.mem_insert_self i s)
    constructor
    · convert! hi'.add hd using 1
      funext y
      simp only [Finset.sum_insert hi, Pi.add_apply]
    · simp only [Finset.sum_insert hi]
      rw [mvfderiv_fun_add hi' hd, he]

private theorem mvfderiv_eq_zero_of_eventually_zero {f : M → ℝ} {x : M}
    (hf : f =ᶠ[𝓝 x] fun _ ↦ 0) : mvfderiv I f x = 0 := by
  ext v
  change (show ℝ from mfderiv I 𝓘(ℝ) f x v) = 0
  rw [hf.mfderiv_eq, mfderiv_const]
  rfl

private theorem weighted_differentiable_derivative
    (ρ : SmoothPartitionOfUnity ι I M) (g : ι → M → ℝ) (i : ι) (x : M)
    (hg : x ∈ tsupport (ρ i) → MDifferentiableAt I 𝓘(ℝ) (g i) x) :
    MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ρ i y * g i y) x ∧
    ∀ v : TangentSpace I x,
      mvfderiv I (fun y ↦ ρ i y * g i y) x v =
        ρ i x * mvfderiv I (g i) x v + g i x * mvfderiv I (ρ i) x v := by
  by_cases hx : x ∈ tsupport (ρ i)
  · have hρ := (ρ i).contMDiff.mdifferentiable (by simp) x
    refine ⟨hρ.mul (hg hx), ?_⟩
    intro v
    rw [mvfderiv_fun_mul hρ (hg hx)]
    simp
  · have hρzero := notMem_tsupport_iff_eventuallyEq.mp hx
    have hprod : (fun y ↦ ρ i y * g i y) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hρzero] with y hy
      simp only [hy, Pi.zero_apply, zero_mul]
    refine ⟨mdifferentiableAt_const.congr_of_eventuallyEq hprod, ?_⟩
    intro v
    rw [mvfderiv_eq_zero_of_eventually_zero hprod,
      mvfderiv_eq_zero_of_eventually_zero hρzero, image_eq_zero_of_notMem_tsupport hx]
    simp

theorem mvfderiv_partition_finsum
    (ρ : SmoothPartitionOfUnity ι I M) (g : ι → M → ℝ) (x : M)
    (hg : ∀ i, x ∈ tsupport (ρ i) → MDifferentiableAt I 𝓘(ℝ) (g i) x)
    (v : TangentSpace I x) (c : ℝ) :
    mvfderiv I (fun y ↦ ∑ᶠ i, ρ i y * g i y) x v =
      (∑ᶠ i, ρ i x * mvfderiv I (g i) x v) +
      ∑ᶠ i, mvfderiv I (ρ i) x v * (g i x - c) := by
  classical
  let t := ρ.fintsupport x
  have hρ (i : ι) : MDifferentiableAt I 𝓘(ℝ) (ρ i) x :=
    (ρ i).contMDiff.mdifferentiable (by simp) x
  have heq : (fun y ↦ ∑ᶠ i, ρ i y * g i y) =ᶠ[𝓝 x]
      (fun y ↦ ∑ i ∈ t, ρ i y * g i y) := by
    filter_upwards [ρ.eventually_fintsupport_subset x] with y hy
    apply finsum_eq_sum_of_support_subset
    intro i hi
    apply hy
    rw [ρ.mem_fintsupport_iff]
    exact subset_tsupport (ρ i) (mul_ne_zero_iff.mp hi).1
  have hsum : (fun y ↦ ∑ i ∈ t, ρ i y) =ᶠ[𝓝 x] (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [ρ.eventually_finsupport_subset x] with y hy
    exact ρ.sum_finsupport' y (mem_univ y) hy
  have hcancel : ∑ i ∈ t, mvfderiv I (ρ i) x v = 0 := by
    have h := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L v)
      (sum_differentiable_derivative t (fun i _ ↦ hρ i)).2
    have hz : mvfderiv I (fun y ↦ ∑ i ∈ t, ρ i y) x v = 0 := by
      change (show ℝ from mfderiv I 𝓘(ℝ) (fun y ↦ ∑ i ∈ t, ρ i y) x v) = 0
      rw [hsum.mfderiv_eq, mfderiv_const]
      rfl
    simpa only [hz, sum_apply] using h.symm
  have hmain : Function.support (fun i ↦ ρ i x * mvfderiv I (g i) x v) ⊆ t := by
    intro i hi
    change i ∈ ρ.fintsupport x
    rw [ρ.mem_fintsupport_iff]
    exact subset_tsupport (ρ i) (mul_ne_zero_iff.mp hi).1
  have herror : Function.support (fun i ↦ mvfderiv I (ρ i) x v * (g i x - c)) ⊆ t := by
    intro i hi
    by_contra hit
    have hx : x ∉ tsupport (ρ i) := by
      change i ∉ ρ.fintsupport x at hit
      rw [ρ.mem_fintsupport_iff] at hit
      exact hit
    have hz := mvfderiv_eq_zero_of_eventually_zero (I := I)
      (notMem_tsupport_iff_eventuallyEq.mp hx)
    exact hi (by simp only [hz, zero_apply, zero_mul])
  have hderiv : mvfderiv I (fun y ↦ ∑ᶠ i, ρ i y * g i y) x =
      mvfderiv I (fun y ↦ ∑ i ∈ t, ρ i y * g i y) x := by
    ext w
    change (show ℝ from mfderiv I 𝓘(ℝ) (fun y ↦ ∑ᶠ i, ρ i y * g i y) x w) = _
    rw [heq.mfderiv_eq]
    rfl
  rw [hderiv, (sum_differentiable_derivative t
    (fun i _ ↦ (weighted_differentiable_derivative ρ g i x (hg i)).1)).2,
    sum_apply]
  simp_rw [(weighted_differentiable_derivative ρ g _ x (hg _)).2 v]
  rw [finsum_eq_sum_of_support_subset _ hmain, finsum_eq_sum_of_support_subset _ herror,
    Finset.sum_add_distrib]
  congr 1
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hcancel, zero_mul, sub_zero]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem abs_mvfderiv_partition_finsum_le
    (ρ : SmoothPartitionOfUnity ι I M) (g : ι → M → ℝ) (x : M)
    (hg : ∀ i, x ∈ tsupport (ρ i) → MDifferentiableAt I 𝓘(ℝ) (g i) x)
    (v : TangentSpace I x) (c L : ℝ)
    (hbound : ∀ i, ρ i x ≠ 0 → |mvfderiv I (g i) x v| ≤ L) :
    |mvfderiv I (fun y ↦ ∑ᶠ i, ρ i y * g i y) x v| ≤ L +
      ∑ i ∈ ρ.fintsupport x, |mvfderiv I (ρ i) x v| * |g i x - c| := by
  classical
  let t := ρ.fintsupport x
  have hweights : ∑ i ∈ t, ρ i x = 1 :=
    ρ.sum_finsupport' x (mem_univ x) (ρ.finsupport_subset_fintsupport x)
  have hmain : Function.support (fun i ↦ ρ i x * mvfderiv I (g i) x v) ⊆ t := by
    intro i hi
    change i ∈ ρ.fintsupport x
    rw [ρ.mem_fintsupport_iff]
    exact subset_tsupport (ρ i) (mul_ne_zero_iff.mp hi).1
  have herror : Function.support (fun i ↦ mvfderiv I (ρ i) x v * (g i x - c)) ⊆ t := by
    intro i hi
    by_contra hit
    have hx : x ∉ tsupport (ρ i) := by
      change i ∉ ρ.fintsupport x at hit
      rw [ρ.mem_fintsupport_iff] at hit
      exact hit
    have hz := mvfderiv_eq_zero_of_eventually_zero (I := I)
      (notMem_tsupport_iff_eventuallyEq.mp hx)
    exact hi (by simp only [hz, zero_apply, zero_mul])
  have hmainBound : |∑ᶠ i, ρ i x * mvfderiv I (g i) x v| ≤ L := by
    rw [finsum_eq_sum_of_support_subset _ hmain]
    calc
      _ ≤ ∑ i ∈ t, |ρ i x * mvfderiv I (g i) x v| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ t, ρ i x * L := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul, abs_of_nonneg (ρ.nonneg i x)]
        by_cases hz : ρ i x = 0
        · simp only [hz, zero_mul, le_refl]
        · exact mul_le_mul_of_nonneg_left (hbound i hz) (ρ.nonneg i x)
      _ = L := by rw [← Finset.sum_mul, hweights, one_mul]
  have herrorBound : |∑ᶠ i, mvfderiv I (ρ i) x v * (g i x - c)| ≤
      ∑ i ∈ t, |mvfderiv I (ρ i) x v| * |g i x - c| := by
    rw [finsum_eq_sum_of_support_subset _ herror]
    simpa only [abs_mul] using
      Finset.abs_sum_le_sum_abs (fun i ↦ mvfderiv I (ρ i) x v * (g i x - c)) t
  rw [mvfderiv_partition_finsum ρ g x hg v c]
  exact (abs_add_le _ _).trans (add_le_add hmainBound herrorBound)

theorem mvfderiv_partition_sum [Fintype ι]
    (ρ : SmoothPartitionOfUnity ι I M) (g : ι → M → ℝ) (x : M)
    (hg : ∀ i, x ∈ tsupport (ρ i) → MDifferentiableAt I 𝓘(ℝ) (g i) x)
    (v : TangentSpace I x) (c : ℝ) :
    mvfderiv I (fun y ↦ ∑ i, ρ i y * g i y) x v =
      (∑ i, ρ i x * mvfderiv I (g i) x v) +
      ∑ i, mvfderiv I (ρ i) x v * (g i x - c) := by
  simpa only [finsum_eq_sum_of_fintype] using mvfderiv_partition_finsum ρ g x hg v c

theorem mvfderiv_partition_sum_pos_of_error_lt [Fintype ι]
    (ρ : SmoothPartitionOfUnity ι I M) (g : ι → M → ℝ) (x : M)
    (hg : ∀ i, x ∈ tsupport (ρ i) → MDifferentiableAt I 𝓘(ℝ) (g i) x)
    (v : TangentSpace I x) (c κ : ℝ)
    (hmain : ∀ i, ρ i x ≠ 0 → κ ≤ mvfderiv I (g i) x v)
    (herror : (∑ i, |mvfderiv I (ρ i) x v| * |g i x - c|) < κ) :
    0 < mvfderiv I (fun y ↦ ∑ i, ρ i y * g i y) x v := by
  have hsum : ∑ i, ρ i x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ x)
  have hmain' : κ ≤ ∑ i, ρ i x * mvfderiv I (g i) x v := by
    calc
      κ = (∑ i, ρ i x) * κ := by rw [hsum, one_mul]
      _ = ∑ i, ρ i x * κ := Finset.sum_mul ..
      _ ≤ _ := Finset.sum_le_sum (by
        intro i _
        by_cases hi : ρ i x = 0
        · simp only [hi, zero_mul, le_refl]
        · exact mul_le_mul_of_nonneg_left (hmain i hi) (ρ.nonneg i x))
  have herr : |∑ i, mvfderiv I (ρ i) x v * (g i x - c)| ≤
      ∑ i, |mvfderiv I (ρ i) x v| * |g i x - c| := by
    simpa only [abs_mul] using
      Finset.abs_sum_le_sum_abs (fun i ↦ mvfderiv I (ρ i) x v * (g i x - c)) Finset.univ
  rw [mvfderiv_partition_sum ρ g x hg v c]
  have h := neg_abs_le (∑ i, mvfderiv I (ρ i) x v * (g i x - c))
  linarith

theorem mfderiv_partition_sum_ne_zero_of_error_lt [Fintype ι]
    (ρ : SmoothPartitionOfUnity ι I M) (g : ι → M → ℝ) (x : M)
    (hg : ∀ i, x ∈ tsupport (ρ i) → MDifferentiableAt I 𝓘(ℝ) (g i) x)
    (v : TangentSpace I x) (c κ : ℝ)
    (hmain : ∀ i, ρ i x ≠ 0 → κ ≤ mvfderiv I (g i) x v)
    (herror : (∑ i, |mvfderiv I (ρ i) x v| * |g i x - c|) < κ) :
    mfderiv I 𝓘(ℝ) (fun y ↦ ∑ i, ρ i y * g i y) x ≠ 0 := by
  intro hzero
  have hpos := mvfderiv_partition_sum_pos_of_error_lt ρ g x hg v c κ hmain herror
  simp [mvfderiv, hzero] at hpos

end DifferentialGeometry.Topology.Manifold
end
-- ====== end DifferentialGeometry/Topology/Manifold/PartitionDerivative.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/LipschitzApproximation.lean ======
section


noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold BigOperators

namespace DifferentialGeometry.Geometry.Operator

variable {ι E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]

omit [I.Boundaryless] in
private theorem support_sqrt_normGradSqFun_subset (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) :
    Function.support (fun x => Real.sqrt (normGradSqFun g f x)) ⊆ tsupport f := by
  intro x hx
  by_contra hn
  have hzero : f =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    notMem_tsupport_iff_eventuallyEq.mp hn
  have hz : mfderiv I 𝓘(ℝ) f x = 0 := by
    ext v
    change (show ℝ from mfderiv I 𝓘(ℝ) f x v) = 0
    rw [hzero.mfderiv_eq, mfderiv_const]
    rfl
  have hg := gradFun_eq_zero_of_mfderiv_eq_zero g f hz
  apply hx
  simp only [normGradSqFun_def, hg, map_zero,
    Real.sqrt_zero]

omit [I.Boundaryless] in
private theorem abs_mvfderiv_le_normGrad (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (x : M) (v : TangentSpace I x) :
    |mvfderiv I f x v| ≤ Real.sqrt (normGradSqFun g f x) *
      Real.sqrt (g.inner x v v) := by
  rw [mvfderiv_real_eq_mfderiv, ← inner_gradFun g f x v]
  exact DifferentialGeometry.SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic g x _ v

private theorem continuous_partition_gradient_sum
    (g : SmoothRiemannianMetric I M) (ρ : SmoothPartitionOfUnity ι I M) :
    Continuous (fun x => ∑ᶠ i, Real.sqrt (normGradSqFun g (ρ i) x)) := by
  apply continuous_finsum
  · intro i
    exact (normGradSqFun_continuous g (ρ i).contMDiff).sqrt
  · exact ρ.locallyFinite.closure.subset
      (fun i => support_sqrt_normGradSqFun_subset g (ρ i))

private theorem exists_positive_le_on_isCompact
    {f : M → ℝ} (hf : Continuous f) (hpos : ∀ x, 0 < f x)
    {K : Set M} (hK : IsCompact K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, ε ≤ f x := by
  by_cases hne : K.Nonempty
  · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
    exact ⟨f x, hpos x, hmin⟩
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x hx
    exact (hne ⟨x, hx⟩).elim


theorem exists_contMDiff_approx_with_mvfderiv_bound_of_local
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (L : ℝ)
    (hlocal : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ δ : ℝ, 0 < δ → ∃ u : M → ℝ,
        ContMDiffOn I 𝓘(ℝ) ∞ u U ∧
        (∀ y ∈ U, |u y - f y| ≤ δ) ∧
        ∀ y ∈ U, ∀ v : TangentSpace I y,
          |mvfderiv I u y v| ≤ L * Real.sqrt (g.inner y v v))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ F ∧
      (∀ x, |F x - f x| ≤ ε) ∧
      ∀ x, ∀ v : TangentSpace I x,
        |mvfderiv I F x v| ≤ (L + 1) * Real.sqrt (g.inner x v v) := by
  classical
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : RegularSpace M := inferInstance
  choose U hU hxU hloc using hlocal
  have href (x : M) : ∃ V : Set M, IsOpen V ∧ x ∈ V ∧
      closure V ⊆ U x ∧ IsCompact (closure V) := by
    obtain ⟨V, hVo, hxV, hVU, hVc⟩ :=
      exists_open_between_and_isCompact_closure isCompact_singleton (hU x)
        (singleton_subset_iff.mpr (hxU x))
    exact ⟨V, hVo, hxV (mem_singleton x), hVU, hVc⟩
  choose V hVo hxV hVU hVc using href
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ V hVo
    (fun x _ => mem_iUnion.mpr ⟨x, hxV x⟩)
  let B : M → ℝ := fun x => ∑ᶠ i, Real.sqrt (normGradSqFun g (ρ i) x)
  have hBcont : Continuous B := continuous_partition_gradient_sum g ρ
  have hBpos (x : M) : 0 ≤ B x := finsum_nonneg (fun _ => Real.sqrt_nonneg _)
  let θ : M → ℝ := fun x => min ε (1 / (1 + B x))
  have hθcont : Continuous θ := continuous_const.min
    ((continuous_const (y := (1 : ℝ))).div ((continuous_const (y := (1 : ℝ))).add hBcont) (fun x => by linarith [hBpos x]))
  have hθpos (x : M) : 0 < θ x := lt_min hε (one_div_pos.mpr (by linarith [hBpos x]))
  have hθeps (x : M) : θ x ≤ ε := min_le_left _ _
  have hθB (x : M) : B x * θ x ≤ 1 := by
    have h := (le_div_iff₀ (show 0 < 1 + B x by linarith [hBpos x])).mp
      (min_le_right ε (1 / (1 + B x)))
    change θ x * (1 + B x) ≤ 1 at h
    nlinarith [hθpos x]
  have hδ (i : M) : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ closure (V i), δ ≤ θ x :=
    exists_positive_le_on_isCompact hθcont hθpos (hVc i)
  choose δ hδpos hδbound using hδ
  choose u hu happ hdu using fun i => hloc i (δ i) (hδpos i)
  have hsub (i : M) : tsupport (ρ i) ⊆ U i :=
    fun x hx => hVU i (subset_closure (hρ i hx))
  let F : M → ℝ := fun x => ∑ᶠ i, ρ i x * u i x
  have hFs : ContMDiff I 𝓘(ℝ) ∞ F := by
    exact ρ.contMDiff_finsum_smul (fun i x hx =>
      (hu i).contMDiffAt ((hU i).mem_nhds (hsub i hx)))
  refine ⟨F, hFs, ?_, ?_⟩
  · intro x
    have hball : F x ∈ Metric.closedBall (f x) ε := by
      apply ρ.finsum_smul_mem_convex (mem_univ x) _ (convex_closedBall _ _)
      intro i hi
      have hxs : x ∈ tsupport (ρ i) := subset_tsupport _ hi
      have herror : |u i x - f x| ≤ ε :=
        (happ i x (hsub i hxs)).trans ((hδbound i x (subset_closure (hρ i hxs))).trans (hθeps x))
      simpa only [Metric.mem_closedBall, Real.dist_eq] using herror
    simpa only [Metric.mem_closedBall, Real.dist_eq] using hball
  · intro x v
    have hnorm := Real.sqrt_nonneg (g.inner x v v)
    have hs (i : M) (hi : i ∈ ρ.fintsupport x) : x ∈ tsupport (ρ i) :=
      (ρ.mem_fintsupport_iff x i).mp hi
    have hsum : (∑ i ∈ ρ.fintsupport x, Real.sqrt (normGradSqFun g (ρ i) x)) = B x := by
      symm
      apply finsum_eq_sum_of_support_subset
      intro i hi
      exact (ρ.mem_fintsupport_iff x i).mpr (support_sqrt_normGradSqFun_subset g (ρ i) hi)
    have herr : (∑ i ∈ ρ.fintsupport x,
        |mvfderiv I (ρ i) x v| * |u i x - f x|) ≤ Real.sqrt (g.inner x v v) := by
      calc
        _ ≤ ∑ i ∈ ρ.fintsupport x,
            (Real.sqrt (normGradSqFun g (ρ i) x) * Real.sqrt (g.inner x v v)) * θ x := by
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_mul (abs_mvfderiv_le_normGrad g (ρ i) x v)
            ((happ i x (hsub i (hs i hi))).trans
              (hδbound i x (subset_closure (hρ i (hs i hi)))))
            (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hnorm)
        _ = B x * θ x * Real.sqrt (g.inner x v v) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, hsum]
          ring
        _ ≤ Real.sqrt (g.inner x v v) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (hθB x) hnorm
    have hd := DifferentialGeometry.Topology.Manifold.abs_mvfderiv_partition_finsum_le
      ρ u x (fun i hx => ((hu i).contMDiffAt ((hU i).mem_nhds (hsub i hx))).mdifferentiableAt (by simp))
      v (f x) (L * Real.sqrt (g.inner x v v))
      (fun i hi => hdu i x (hsub i (subset_tsupport _ hi)) v)
    change |mvfderiv I F x v| ≤ _ at hd
    linarith

end DifferentialGeometry.Geometry.Operator
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/LipschitzApproximation.lean ======
