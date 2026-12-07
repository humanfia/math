-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/CompleteMetricExists.lean, DifferentialGeometry/Geometry/Comparison/DistanceHessianLowerBound.lean, DifferentialGeometry/Geometry/Comparison/DistanceHessianLocal.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Submission.DG.Geometry.Connection.LocalFrameRegularity
import Submission.DG.Geometry.Metric.Construction.CompactPerturbationCompleteness
import Submission.DG.Geometry.Metric.Comparison.DistanceScaling
import Submission.DG.Geometry.Comparison.Distance.Hessian
import Submission.DG.Geometry.Comparison.RadialHessianLowerBound
import Submission.DG.Geometry.Curvature.Naturality.OpenRestriction

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/CompleteMetricExists.lean ======
section


set_option autoImplicit false

noncomputable section

universe u uE uH

open Bundle Manifold MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology

open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]



namespace Geometry


def addGradSqForm (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  g.inner x + (mvfderiv (I := I) f x).smulRight (mvfderiv (I := I) f x)

omit [FiniteDimensional ℝ E] in
lemma addGradSqForm_apply (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M)
    (v w : TangentSpace I x) :
    addGradSqForm (I := I) g f x v w =
      g.inner x v w + mvfderiv (I := I) f x v * mvfderiv (I := I) f x w := by
  simp only [addGradSqForm, ContinuousLinearMap.smulRight_apply, add_apply, smul_apply,
    smul_eq_mul]

omit [FiniteDimensional ℝ E] in
lemma addGradSqForm_symm (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M)
    (v w : TangentSpace I x) :
    addGradSqForm (I := I) g f x v w = addGradSqForm (I := I) g f x w v := by
  rw [addGradSqForm_apply, addGradSqForm_apply, g.symm x v w, mul_comm]

omit [FiniteDimensional ℝ E] in
lemma addGradSqForm_pos (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M)
    (v : TangentSpace I x) (hv : v ≠ 0) :
    0 < addGradSqForm (I := I) g f x v v := by
  rw [addGradSqForm_apply]
  have h1 := g.pos x v hv
  have h2 : 0 ≤ mvfderiv (I := I) f x v * mvfderiv (I := I) f x v := mul_self_nonneg _
  linarith

lemma addGradSqForm_coeff_contMDiffOn (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x₀ : M) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun x => addGradSqForm (I := I) g f x
        (frameVec (I := I) x₀ i x) (frameVec (I := I) x₀ j x))
      (trivializationAt E (TangentSpace I) x₀).baseSet := by
  have hrw : (fun x : M => addGradSqForm (I := I) g f x
        (frameVec (I := I) x₀ i x) (frameVec (I := I) x₀ j x))
      = fun x : M => g.inner x (frameVec (I := I) x₀ i x) (frameVec (I := I) x₀ j x)
          + mvfderiv (I := I) f x (frameVec (I := I) x₀ i x)
            * mvfderiv (I := I) f x (frameVec (I := I) x₀ j x) := by
    funext x
    exact addGradSqForm_apply (I := I) g f x _ _
  rw [hrw]
  intro x hx
  have hfri := frameVec_cmdiffAt (I := I) x₀ i hx
  have hfrj := frameVec_cmdiffAt (I := I) x₀ j hx
  have hg : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y : M => g.inner y (frameVec (I := I) x₀ i y) (frameVec (I := I) x₀ j y)) x :=
    CovariantDerivative.metric_inner_contMDiffAt (I := I) g hfri hfrj le_rfl
  have hdi : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y : M => mvfderiv (I := I) f y (frameVec (I := I) x₀ i y)) x :=
    mvfderiv_apply_contMDiffAt_of_section (I := I) hf.contMDiffAt hfri
  have hdj : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y : M => mvfderiv (I := I) f y (frameVec (I := I) x₀ j y)) x :=
    mvfderiv_apply_contMDiffAt_of_section (I := I) hf.contMDiffAt hfrj
  exact (hg.add (hdi.mul hdj)).contMDiffWithinAt

end Geometry

open Geometry

def SmoothRiemannianMetric.addGradSq (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) : SmoothRiemannianMetric I M :=
  (smoothMetric_of_localCoeff (I := I) (addGradSqForm (I := I) g f)
    (fun x v w => addGradSqForm_symm (I := I) g f x v w)
    (fun x v hv => addGradSqForm_pos (I := I) g f x v hv)
    (fun x₀ i j => addGradSqForm_coeff_contMDiffOn (I := I) g f hf x₀ i j)).choose

theorem SmoothRiemannianMetric.addGradSq_inner (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) (v w : TangentSpace I x) :
    (g.addGradSq f hf).inner x v w =
      g.inner x v w + mvfderiv (I := I) f x v * mvfderiv (I := I) f x w := by
  rw [show (g.addGradSq f hf).inner x v w = addGradSqForm (I := I) g f x v w from
      (smoothMetric_of_localCoeff (I := I) (addGradSqForm (I := I) g f)
        (fun x v w => addGradSqForm_symm (I := I) g f x v w)
        (fun x v hv => addGradSqForm_pos (I := I) g f x v hv)
        (fun x₀ i j =>
          addGradSqForm_coeff_contMDiffOn (I := I) g f hf x₀ i j)).choose_spec x v w]
  exact addGradSqForm_apply (I := I) g f x v w

theorem SmoothRiemannianMetric.le_addGradSq_inner (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) (v : TangentSpace I x) :
    g.inner x v v ≤ (g.addGradSq f hf).inner x v v := by
  rw [SmoothRiemannianMetric.addGradSq_inner]
  linarith [mul_self_nonneg (mvfderiv (I := I) f x v)]

theorem SmoothRiemannianMetric.sq_mvfderiv_le_addGradSq_inner
    (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) (v : TangentSpace I x) :
    mvfderiv (I := I) f x v * mvfderiv (I := I) f x v ≤ (g.addGradSq f hf).inner x v v := by
  rw [SmoothRiemannianMetric.addGradSq_inner]
  have : 0 ≤ g.inner x v v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (g.pos x v hv).le
  linarith

section SigmaCompact

variable [SigmaCompactSpace M] [T2Space M]



theorem exists_contMDiff_of_compact_family
    (A : ℕ → Set M) (hAc : ∀ n, IsCompact (A n))
    (hAsub : ∀ n, A n ⊆ interior (A (n + 1)))
    (hAnhds : ∀ x : M, ∃ n, A n ∈ 𝓝 x) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x ∈ A 0, f x = 0) ∧ ∀ (m : ℕ) (x : M), x ∉ A m → (m : ℝ) ≤ f x := by
  classical
  have hstep : ∀ n : ℕ, A n ⊆ A (n + 1) := fun n => (hAsub n).trans interior_subset
  have hmono : Monotone A := monotone_nat_of_le_succ hstep
  have hbump : ∀ n : ℕ, ∃ c : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ c ∧
      (∀ x ∈ A n, c x = 1) ∧ (∀ x, x ∉ interior (A (n + 1)) → c x = 0) ∧
      ∀ x, c x ∈ Icc (0 : ℝ) 1 := by
    intro n
    have hdisj : Disjoint ((interior (A (n + 1)))ᶜ) (A n) := by
      rw [Set.disjoint_compl_left_iff_subset]
      exact hAsub n
    obtain ⟨c, hc0, hc1, hcI⟩ :=
      exists_contMDiffMap_zero_one_of_isClosed I (n := (⊤ : ℕ∞))
        isOpen_interior.isClosed_compl (hAc n).isClosed hdisj
    exact ⟨fun x => c x, c.contMDiff, fun x hx => by simpa using hc1 hx,
      fun x hx => by simpa using hc0 hx, hcI⟩
  choose c hcsmooth hcone hczero hcIcc using hbump
  have hunonneg : ∀ (n : ℕ) (x : M), 0 ≤ 1 - c n x := by
    intro n x
    linarith [(hcIcc n x).2]
  have huzero : ∀ (n : ℕ) (x : M), x ∈ A n → 1 - c n x = 0 := by
    intro n x hx
    rw [hcone n x hx, sub_self]
  have hsupp : ∀ (m : ℕ) (x : M), x ∈ A m →
      Function.support (fun n : ℕ => 1 - c n x) ⊆ (Finset.range m : Finset ℕ) := by
    intro m x hx n hn
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hle
    exact hn (huzero n x (hmono (not_lt.mp hle) hx))
  have hfeq : ∀ (m : ℕ) (x : M), x ∈ A m →
      (∑ᶠ n : ℕ, (1 - c n x)) = ∑ n ∈ Finset.range m, (1 - c n x) :=
    fun m x hx => finsum_eq_sum_of_support_subset _ (hsupp m x hx)
  refine ⟨fun x => ∑ᶠ n : ℕ, (1 - c n x), ?_, ?_, ?_, ?_⟩
  · intro x₀
    obtain ⟨m, hm⟩ := hAnhds x₀
    have heq : (fun x : M => ∑ᶠ n : ℕ, (1 - c n x)) =ᶠ[𝓝 x₀]
        fun x : M => ∑ n ∈ Finset.range m, (1 - c n x) := by
      filter_upwards [hm] with x hx using hfeq m x hx
    refine ContMDiffAt.congr_of_eventuallyEq ?_ heq
    exact ContMDiffAt.sum fun n _ => contMDiffAt_const.sub (hcsmooth n).contMDiffAt
  · intro x
    obtain ⟨m, hm⟩ := hAnhds x
    change (0 : ℝ) ≤ ∑ᶠ n : ℕ, (1 - c n x)
    rw [hfeq m x (mem_of_mem_nhds hm)]
    exact Finset.sum_nonneg fun n _ => hunonneg n x
  · intro x hx
    change (∑ᶠ n : ℕ, (1 - c n x)) = 0
    rw [hfeq 0 x hx, Finset.range_zero, Finset.sum_empty]
  · intro m x hx
    obtain ⟨p, hp⟩ := hAnhds x
    have hxN : x ∈ A (max p m) := hmono (le_max_left p m) (mem_of_mem_nhds hp)
    change (m : ℝ) ≤ ∑ᶠ n : ℕ, (1 - c n x)
    rw [hfeq (max p m) x hxN]
    have hone : ∀ n ∈ Finset.range m, 1 - c n x = (1 : ℝ) := by
      intro n hn
      have hnot : x ∉ interior (A (n + 1)) := by
        intro hmem
        exact hx (hmono (Nat.succ_le_of_lt (Finset.mem_range.mp hn)) (interior_subset hmem))
      rw [hczero n x hnot, sub_zero]
    calc (m : ℝ) = ∑ n ∈ Finset.range m, (1 - c n x) := by
          rw [Finset.sum_congr rfl hone]
          simp
      _ ≤ ∑ n ∈ Finset.range (max p m), (1 - c n x) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (le_max_right p m)) fun n _ _ => hunonneg n x

theorem exists_contMDiff_properFun_eqZero_of_isCompact
    (K : Set M) (hK : IsCompact K) :
    ∃ (f : M → ℝ) (W : Set M), ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ IsOpen W ∧ K ⊆ W ∧
      (∀ x ∈ W, f x = 0) ∧ (∀ x, 0 ≤ f x) ∧
      ∀ c : ℝ, IsCompact {x : M | f x ≤ c} := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  let Kex : CompactExhaustion M := CompactExhaustion.choice M
  obtain ⟨n₀, hn₀⟩ := Kex.exists_superset_of_isCompact hK
  have hAc : ∀ n : ℕ, IsCompact (Kex (n + n₀ + 1)) := fun n => Kex.isCompact _
  have hAsub : ∀ n : ℕ, Kex (n + n₀ + 1) ⊆ interior (Kex (n + 1 + n₀ + 1)) := by
    intro n
    have hidx : n + 1 + n₀ + 1 = n + n₀ + 1 + 1 := by omega
    rw [hidx]
    exact Kex.subset_interior_succ _
  have hAnhds : ∀ x : M, ∃ n : ℕ, Kex (n + n₀ + 1) ∈ 𝓝 x := by
    intro x
    obtain ⟨m, hm⟩ := Kex.exists_mem_nhds x
    exact ⟨m, Filter.mem_of_superset hm (Kex.subset (by omega))⟩
  obtain ⟨f, hfsmooth, hfnonneg, hfzero, hflow⟩ :=
    exists_contMDiff_of_compact_family (I := I) (fun n : ℕ => Kex (n + n₀ + 1)) hAc hAsub hAnhds
  refine ⟨f, interior (Kex (0 + n₀ + 1)), hfsmooth, isOpen_interior, ?_, ?_, hfnonneg, ?_⟩
  · have h0 : 0 + n₀ + 1 = n₀ + 1 := by omega
    rw [h0]
    exact hn₀.trans (Kex.subset_interior_succ n₀)
  · exact fun x hx => hfzero x (interior_subset hx)
  · intro c
    have hclosed : IsClosed {x : M | f x ≤ c} :=
      isClosed_le hfsmooth.continuous continuous_const
    refine (hAc (⌈c⌉₊ + 1)).of_isClosed_subset hclosed ?_
    intro x hx
    by_contra hmem
    have hlow := hflow (⌈c⌉₊ + 1) x hmem
    have hce : c ≤ (⌈c⌉₊ : ℝ) := Nat.le_ceil c
    simp only [Set.mem_ofPred_eq] at hx
    push_cast at hlow
    linarith



omit [FiniteDimensional ℝ E] [SigmaCompactSpace M] [T2Space M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem ofReal_abs_sub_le_riemannianEDistOf
    (h : SmoothRiemannianMetric I M) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hbound : ∀ (x : M) (v : TangentSpace I x),
      mvfderiv (I := I) f x v * mvfderiv (I := I) f x v ≤ h.inner x v v)
    (x y : M) :
    ENNReal.ofReal |f x - f y| ≤ riemannianEDistOf (I := I) h x y := by
  let : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨h.toRiemannianMetric⟩
  have henorm : ∀ (z : M) (v : TangentSpace I z),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (h.inner z v v)) := by
    intro z v
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    congr 2
  have hptwise : ∀ (z : M) (v : TangentSpace I z),
      ENNReal.ofReal |mvfderiv (I := I) f z v| ≤ ‖v‖ₑ := by
    intro z v
    rw [henorm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    have := hbound z v
    nlinarith [this]
  have key : ∀ γ : ℝ → M, CMDiff[Set.Icc (0 : ℝ) 1] 1 γ →
      ENNReal.ofReal |f (γ 0) - f (γ 1)| ≤ pathELength I γ 0 1 := by
    intro γ hγ
    rcases eq_or_ne (pathELength I γ 0 1) ⊤ with hLtop | hLtop
    · rw [hLtop]
      exact le_top
    have hLform : pathELength I γ 0 1
        = ∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) I γ t 1‖ₑ :=
      pathELength_eq_lintegral_mfderiv_Ioo
    have hucont : ContinuousOn (fun t : ℝ => f (γ t)) (Set.Icc 0 1) :=
      hf.continuous.comp_continuousOn hγ.continuousOn
    have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => f (γ s))
          (mvfderiv (I := I) f (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)) t := by
      intro t ht
      have hmem : Set.Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
      have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
        ((hγ.mdifferentiableOn one_ne_zero) t
          (Set.Ioo_subset_Icc_self ht)).mdifferentiableAt hmem
      have hfd : MDifferentiableAt I 𝓘(ℝ, ℝ) f (γ t) := hf.mdifferentiable (by simp) (γ t)
      have hcomp : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => f (γ s)) t :=
        hfd.comp t hγd
      have hdiff : DifferentiableAt ℝ (fun s : ℝ => f (γ s)) t :=
        mdifferentiableAt_iff_differentiableAt.mp hcomp
      have hval : deriv (fun s : ℝ => f (γ s)) t
          = mvfderiv (I := I) f (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) := by
        have h := mfderiv_comp t hfd hγd
        rw [mfderiv_eq_fderiv] at h
        have hv := congrArg (fun D => NormedSpace.fromTangentSpace (𝕜 := ℝ) (f (γ t))
          (D ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm (1 : ℝ)))) h
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.apply_symm_apply, fderiv_apply_one_eq_deriv] using! hv
      have := hdiff.hasDerivAt
      rwa [hval] at this
    have hderivval : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        deriv (fun s : ℝ => f (γ s)) t
          = mvfderiv (I := I) f (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) :=
      fun t ht => (hderiv t ht).deriv
    have hbdd : ∫⁻ t in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal |deriv (fun s : ℝ => f (γ s)) t| ≤ pathELength I γ 0 1 := by
      rw [hLform]
      refine MeasureTheory.setLIntegral_mono_ae' measurableSet_Ioo ?_
      filter_upwards with t ht
      rw [hderivval t ht]
      exact hptwise _ _
    have hint : MeasureTheory.IntegrableOn (deriv fun s : ℝ => f (γ s))
        (Set.Ioo (0 : ℝ) 1) := by
      refine ⟨(measurable_deriv (fun s : ℝ => f (γ s))).aestronglyMeasurable.restrict, ?_⟩
      rw [MeasureTheory.hasFiniteIntegral_iff_enorm]
      calc ∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖deriv (fun s : ℝ => f (γ s)) t‖ₑ
          = ∫⁻ t in Set.Ioo (0 : ℝ) 1,
              ENNReal.ofReal |deriv (fun s : ℝ => f (γ s)) t| := by
            refine MeasureTheory.lintegral_congr fun t => ?_
            rw [Real.enorm_eq_ofReal_abs]
        _ ≤ pathELength I γ 0 1 := hbdd
        _ < ⊤ := hLtop.lt_top
    have hIint : IntervalIntegrable (deriv fun s : ℝ => f (γ s)) MeasureTheory.volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      exact hint
    have hderivWithin : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivWithinAt (fun s : ℝ => f (γ s))
          (deriv (fun s : ℝ => f (γ s)) t) (Set.Ioi t) t := by
      intro t ht
      have h1 := (hderiv t ht).hasDerivWithinAt (s := Set.Ioi t)
      rwa [← hderivval t ht] at h1
    have hftc : ∫ t in (0 : ℝ)..1, deriv (fun s : ℝ => f (γ s)) t = f (γ 1) - f (γ 0) :=
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hucont
        hderivWithin hIint
    have habs : |f (γ 1) - f (γ 0)|
        ≤ ∫ t in (0 : ℝ)..1, |deriv (fun s : ℝ => f (γ s)) t| := by
      rw [← hftc]
      exact intervalIntegral.abs_integral_le_integral_abs zero_le_one
    have hconv : ENNReal.ofReal (∫ t in (0 : ℝ)..1, |deriv (fun s : ℝ => f (γ s)) t|)
        = ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal |deriv (fun s : ℝ => f (γ s)) t| := by
      rw [intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint.abs
        (Filter.Eventually.of_forall fun t => abs_nonneg _)
    calc ENNReal.ofReal |f (γ 0) - f (γ 1)|
        = ENNReal.ofReal |f (γ 1) - f (γ 0)| := by rw [abs_sub_comm]
      _ ≤ ENNReal.ofReal (∫ t in (0 : ℝ)..1, |deriv (fun s : ℝ => f (γ s)) t|) :=
          ENNReal.ofReal_le_ofReal habs
      _ = ∫⁻ t in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal |deriv (fun s : ℝ => f (γ s)) t| := hconv
      _ ≤ pathELength I γ 0 1 := hbdd
  by_contra hcon
  have hlt : Manifold.riemannianEDist I x y < ENNReal.ofReal |f x - f y| := not_le.mp hcon
  obtain ⟨γ, hγ0, hγ1, hγC, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hlt
  have hkey := key γ hγC
  rw [hγ0, hγ1] at hkey
  exact absurd (hkey.trans_lt hlen) (lt_irrefl _)



attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem RiemannianMetricComplete.of_properFun
    {h : SmoothRiemannianMetric I M} {f : M → ℝ}
    (hcpt : ∀ c : ℝ, IsCompact {x : M | f x ≤ c})
    (hlip : ∀ x y : M, ENNReal.ofReal |f x - f y| ≤ riemannianEDistOf (I := I) h x y) :
    RiemannianMetricComplete (I := I) h := by
  let : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  refine ⟨?_⟩
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨h.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨h.inner, h.contMDiff.continuous, by intro x v w; rfl⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  refine EMetric.complete_of_cauchySeq_tendsto (γ := M) fun s hs => ?_
  have hed : ∀ a b : M, edist a b = riemannianEDistOf (I := I) h a b := fun _ _ => rfl
  obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.mp hs 1 (by norm_num)
  have hmem : ∀ n : ℕ, s (n + N) ∈ {z : M | f z ≤ f (s N) + 1} := by
    intro n
    have h1 : edist (s N) (s (n + N)) < 1 := hN N le_rfl (n + N) (by omega)
    rw [hed] at h1
    have h3 : |f (s N) - f (s (n + N))| < 1 :=
      ENNReal.ofReal_lt_one.mp ((hlip (s N) (s (n + N))).trans_lt h1)
    have h4 := abs_lt.mp h3
    simp only [Set.mem_ofPred_eq]
    linarith [h4.1]
  obtain ⟨z, -, hz⟩ :=
    cauchySeq_tendsto_of_isComplete (hcpt (f (s N) + 1)).isComplete hmem
      (hs.comp_tendsto (Filter.tendsto_add_atTop_nat N))
  exact ⟨z, (Filter.tendsto_add_atTop_iff_nat N).mp hz⟩



theorem exists_riemannianMetricComplete_eqOn_of_isCompact
    (g : SmoothRiemannianMetric I M) {K : Set M} (hK : IsCompact K) :
    ∃ (g' : SmoothRiemannianMetric I M) (W : Set M),
      RiemannianMetricComplete (I := I) g' ∧ IsOpen W ∧ K ⊆ W ∧
      (∀ x ∈ W, g'.inner x = g.inner x) ∧
      (∀ x : M, ∀ v : TangentSpace I x, g.inner x v v ≤ g'.inner x v v) := by
  obtain ⟨f, W, hfsmooth, hWopen, hKW, hfW, -, hfcpt⟩ :=
    exists_contMDiff_properFun_eqZero_of_isCompact (I := I) K hK
  have hdW : ∀ x ∈ W, ∀ v : TangentSpace I x, mvfderiv (I := I) f x v = 0 := by
    intro x hx v
    have heq : f =ᶠ[𝓝 x] fun _ : M => (0 : ℝ) := by
      filter_upwards [hWopen.mem_nhds hx] with z hz using hfW z hz
    have hmf : mfderiv I 𝓘(ℝ, ℝ) f x = 0 := by
      simpa only [mfderiv_const, ContinuousLinearMap.comp_zero] using
        (heq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ)))
    rw [mvfderiv_real_eq_mfderiv I f x v, hmf]
    exact map_zero _
  refine ⟨g.addGradSq f hfsmooth, W, ?_, hWopen, hKW, ?_, ?_⟩
  · refine RiemannianMetricComplete.of_properFun (I := I) (f := f) hfcpt ?_
    refine ofReal_abs_sub_le_riemannianEDistOf (I := I) _ f hfsmooth ?_
    exact fun x v => g.sq_mvfderiv_le_addGradSq_inner f hfsmooth x v
  · intro x hx
    ext v w
    rw [SmoothRiemannianMetric.addGradSq_inner, hdW x hx v, hdW x hx w]
    ring
  · intro x v
    exact g.le_addGradSq_inner f hfsmooth x v

end SigmaCompact

end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Metric/CompleteMetricExists.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/DistanceHessianLowerBound.lean ======
section


open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Topology
open scoped ContDiff ENNReal Manifold

namespace DifferentialGeometry

open Geometry.Riemannian
open Geometry.Riemannian.Exponential
open Geometry.Riemannian.HopfRinow
open Geometry.Riemannian.Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem calabiDist_hess_support_on_of_sectional_lower_bound
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {K : Real} (hK : K ≤ 0)
    (hsec : Geometry.Riemannian.SectionalBoundedBelow (I := I) g K)
    {O x : M} (hOx : O ≠ x)
    (hfin : riemannianEDist I O x ≠ (⊤ : ENNReal)) :
    let r := (riemannianEDist I O x).toReal
    ∃ rho : M → Real, ∃ U : Set M,
      IsOpen U ∧
      x ∈ U ∧
      ContMDiffOn I 𝓘(Real, Real) ∞ rho U ∧
      rho x = r ∧
      (∀ᶠ y in nhds x, (riemannianEDist I O y).toReal ≤ rho y) ∧
      g.inner x
          (gradientFun (I := I) g rho x)
          (gradientFun (I := I) g rho x) = 1 ∧
      ∀ Y : TangentSpace I x,
        hessFun (I := I) g rho x Y Y ≤
          (2 / r + Real.sqrt (-K)) * g.inner x Y Y := by
  dsimp only
  let r : Real := (riemannianEDist I O x).toReal
  have hdist_ne : riemannianEDist I O x ≠ 0 := by
    intro hzero
    exact hOx (riemannianEDist_eq_zero_imp_eq (I := I) O x hzero)
  have hr : 0 < r := ENNReal.toReal_pos hdist_ne hfin
  have hq2 : Real.sqrt (-K) ^ 2 = -K := Real.sq_sqrt (by linarith)
  have hcoef :
      -(((Module.finrank Real E - 1 : Nat) : Real) * Real.sqrt (-K) ^ 2) =
        ((Module.finrank Real E - 1 : Nat) : Real) * K := by
    rw [hq2]
    ring
  have hRic : Geometry.Riemannian.BonnetMyers.RicciBoundedBelow (I := I) g
      (-(((Module.finrank Real E - 1 : Nat) : Real) * Real.sqrt (-K) ^ 2)) := by
    rw [hcoef]
    exact Geometry.Riemannian.ricciLower_of_sectionalBoundedBelow (I := I) g hsec
  obtain ⟨tail, _hrho_inf, hrho_x, hupper, _hrho_ev, _hrho_grad,
      hgrad_norm, _hlap⟩ :=
    exists_calabiData (I := I) g hEnorm (Real.sqrt (-K))
      (Real.sqrt_nonneg _) hRic hOx hfin
  let rho : M → Real := fun y =>
    tail.initialLength + branchRadius (I := I) g tail.branch y
  have hrad_x :
      branchRadius (I := I) g tail.branch x = tail.terminalLength := by
    calc
      branchRadius (I := I) g tail.branch x =
          branchRadius (I := I) g tail.branch
            (expMapIntrinsic (I := I) g hEnorm tail.splitPoint tail.endpointVector) :=
        congrArg (branchRadius (I := I) g tail.branch) tail.exp_eq.symm
      _ = Real.sqrt (g.inner tail.splitPoint tail.endpointVector tail.endpointVector) :=
        branchRadius_exp (I := I) tail.branch tail.source_mem
      _ = tail.terminalLength := tail.endpointVector_norm
  have hpx_upper :
      riemannianEDist I tail.splitPoint x ≤ ENNReal.ofReal tail.terminalLength := by
    have h := tail.branch.edist_le_radius tail.target_mem
    rw [hrad_x] at h
    exact h
  have hfull : riemannianEDist I O x = ENNReal.ofReal r := by
    dsimp only [r]
    exact (ENNReal.ofReal_toReal hfin).symm
  have hsplit :
      ENNReal.ofReal r =
        ENNReal.ofReal tail.initialLength + ENNReal.ofReal tail.terminalLength := by
    rw [← ENNReal.ofReal_add tail.initialLength_nonneg tail.terminalLength_pos.le, tail.length_sum]
  have hpx_lower :
      ENNReal.ofReal tail.terminalLength ≤ riemannianEDist I tail.splitPoint x := by
    apply (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp
    calc
      ENNReal.ofReal tail.initialLength + ENNReal.ofReal tail.terminalLength =
          ENNReal.ofReal r := hsplit.symm
      _ = riemannianEDist I O x := hfull.symm
      _ ≤ riemannianEDist I O tail.splitPoint + riemannianEDist I tail.splitPoint x :=
        riemannianEDist_triangle
      _ = ENNReal.ofReal tail.initialLength + riemannianEDist I tail.splitPoint x := by
        rw [tail.initial_edist]
  have hpx :
      riemannianEDist I tail.splitPoint x = ENNReal.ofReal tail.terminalLength :=
    le_antisymm hpx_upper hpx_lower
  have hu_sq : g.inner tail.splitPoint tail.endpointVector tail.endpointVector = tail.terminalLength ^ 2 := by
    have hsq := Real.sq_sqrt
      (gInner_self_nonneg (I := I) g tail.splitPoint tail.endpointVector)
    rw [tail.endpointVector_norm] at hsq
    exact hsq.symm
  let e : TangentSpace I tail.splitPoint := tail.terminalLength⁻¹ • tail.endpointVector
  have he_unit : g.inner tail.splitPoint e e = 1 := by
    dsimp only [e]
    rw [gInner_smul_self (I := I) g tail.splitPoint, hu_sq]
    field_simp [tail.terminalLength_pos.ne']
  have hscale : tail.terminalLength • e = tail.endpointVector := by
    dsimp only [e]
    rw [smul_smul, mul_inv_cancel₀ tail.terminalLength_pos.ne', one_smul]
  let gamma : Real → M :=
    intrinsicGeodesic (I := I) g hEnorm tail.splitPoint e
  have hend : gamma tail.terminalLength = x := by
    dsimp only [gamma]
    rw [← intrinsicGeodesic_smul (I := I) g hEnorm tail.splitPoint e tail.terminalLength,
      hscale, ← expMapIntrinsic_def]
    exact tail.exp_eq
  have hmin : ∀ eta : Real → M,
      ContMDiffOn 𝓘(Real, Real) I 1 eta (Set.Icc 0 tail.terminalLength) →
      eta 0 = tail.splitPoint → eta tail.terminalLength = gamma tail.terminalLength →
      arcLength (I := I) g gamma 0 tail.terminalLength ≤
        arcLength (I := I) g eta 0 tail.terminalLength := by
    intro eta heta heta0 hetaell
    have heta_end : eta tail.terminalLength = x := hetaell.trans hend
    have heta_nonneg : 0 ≤ arcLength (I := I) g eta 0 tail.terminalLength := by
      unfold arcLength
      exact intervalIntegral.integral_nonneg tail.terminalLength_pos.le
        (fun _ _ => Real.sqrt_nonneg _)
    have hed :
        riemannianEDist I (eta 0) (eta tail.terminalLength) ≤
          ENNReal.ofReal (arcLength (I := I) g eta 0 tail.terminalLength) :=
      Geometry.Riemannian.Geodesic.riemannianEDist_le_arcLength
        (I := I) g tail.terminalLength_pos.le heta
        (fun t _ => hEnorm (eta t) _)
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
    have hell_le : tail.terminalLength ≤ arcLength (I := I) g eta 0 tail.terminalLength := by
      rw [heta0, heta_end, hpx, ENNReal.toReal_ofReal tail.terminalLength_pos.le,
        ENNReal.toReal_ofReal heta_nonneg] at hreal
      exact hreal
    dsimp only [gamma]
    rw [arcLength_radial (I := I) g hEnorm tail.splitPoint e,
      he_unit, Real.sqrt_one, sub_zero, mul_one]
    exact hell_le
  have hsrc :
      tangentSpaceModelContinuousLinearEquiv (I := I) tail.splitPoint
          (tail.terminalLength • e) ∈ tail.branch.hom.source := by
    rw [hscale]
    with_unfolding_all exact tail.source_mem
  have hsec_tail : ∀ t ∈ Set.Icc (0 : Real) tail.terminalLength,
      Geometry.Riemannian.SectionalBoundedBelowAt (I := I) g (gamma t) K := by
    intro t _
    exact hsec (gamma t)
  have hend' :
      intrinsicGeodesic (I := I) g hEnorm tail.splitPoint (tail.terminalLength • e) 1 = x := by
    rw [hscale, ← expMapIntrinsic_def]
    exact tail.exp_eq
  have hcomp :=
    Geometry.Riemannian.branchHess_le_of_minimizing_of_sectional_lower_bound
      (I := I) g hEnorm tail.splitPoint e tail.terminalLength K tail.branch hK tail.terminalLength_pos he_unit
        hsrc hmin hsec_tail
  rw [hend'] at hcomp
  obtain ⟨U, hUopen, hxU, hbrU⟩ :=
    branchRadius_open (I := I) tail.branch tail.source_mem
      (Real.sqrt_pos.mp (tail.endpointVector_norm.symm ▸ tail.terminalLength_pos))
  rw [tail.exp_eq] at hxU
  have hhess := hessFun_add_const (I := I) g tail.initialLength hUopen hbrU hxU
  refine ⟨rho, U, hUopen, hxU, contMDiffOn_const.add hbrU,
    hrho_x, hupper, hgrad_norm, ?_⟩
  intro Y
  have htail_bound :
      hessFun (I := I) g rho x Y Y ≤
        Geometry.Riemannian.modelRadialLogDeriv K tail.terminalLength * g.inner x Y Y := by
    change hessFun (I := I) g
        (fun y => tail.initialLength + branchRadius (I := I) g tail.branch y) x Y Y ≤ _
    rw [show hessFun (I := I) g
        (fun y => tail.initialLength + branchRadius (I := I) g tail.branch y) x =
          hessFun (I := I) g (branchRadius (I := I) g tail.branch) x from hhess]
    exact hcomp Y
  refine htail_bound.trans ?_
  have hnorm : 0 ≤ g.inner x Y Y := gInner_self_nonneg (I := I) g x Y
  have hmodel :=
    Geometry.Riemannian.modelRadialLogDeriv_le hK tail.terminalLength_pos
  have hell : 1 / tail.terminalLength ≤ 2 / r := by
    rw [div_le_div_iff₀ tail.terminalLength_pos hr]
    linarith [tail.half_le_terminalLength]
  exact mul_le_mul_of_nonneg_right (by linarith) hnorm

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem calabiDist_hess_support_of_sectional_lower_bound
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {K : Real} (hK : K ≤ 0)
    (hsec : Geometry.Riemannian.SectionalBoundedBelow (I := I) g K)
    {O x : M} (hOx : O ≠ x)
    (hfin : riemannianEDist I O x ≠ (⊤ : ENNReal)) :
    let r := (riemannianEDist I O x).toReal
    ∃ rho : M → Real,
      ContMDiffAt I 𝓘(Real, Real) ∞ rho x ∧
      rho x = r ∧
      (∀ᶠ y in nhds x, (riemannianEDist I O y).toReal ≤ rho y) ∧
      g.inner x
          (gradientFun (I := I) g rho x)
          (gradientFun (I := I) g rho x) = 1 ∧
      ∀ Y : TangentSpace I x,
        hessFun (I := I) g rho x Y Y ≤
          (2 / r + Real.sqrt (-K)) * g.inner x Y Y := by
  dsimp only
  obtain ⟨rho, U, hU, hxU, hrho, hvalue, hupper, hgrad, hhess⟩ :=
    calabiDist_hess_support_on_of_sectional_lower_bound
      (I := I) (M := M) g hEnorm hK hsec hOx hfin
  exact ⟨rho, hrho.contMDiffAt (hU.mem_nhds hxU), hvalue, hupper,
    hgrad, hhess⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem calabiDist_hess_support_of_sectional_lower_bound_of_complete_metric
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    {K : Real} (hK : K ≤ 0)
    (hsec : Geometry.Riemannian.SectionalBoundedBelow (I := I) g K)
    {O x : M} (hOx : O ≠ x)
    (hfin : riemannianEDistOf (I := I) g O x ≠ (⊤ : ENNReal)) :
    letI : IsManifold I 1 M :=
      IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
        (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    letI : TopologicalSpace.MetrizableSpace M :=
      Manifold.metrizableSpace I M
    letI : T3Space M := inferInstance
    letI : RiemannianBundle (fun y : M => TangentSpace I y) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
      ⟨⟨g.inner, g.contMDiff.continuous, by intro y v w; rfl⟩⟩
    letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    letI : PseudoEMetricSpace M := inferInstance
    letI : CompleteSpace M := hcomplete.complete
    let r := (riemannianEDist I O x).toReal
    ∃ rho : M → Real,
      ContMDiffAt I 𝓘(Real, Real) ∞ rho x ∧
      rho x = r ∧
      (∀ᶠ y in nhds x, (riemannianEDist I O y).toReal ≤ rho y) ∧
      g.inner x
          (gradientFun (I := I) g rho x)
          (gradientFun (I := I) g rho x) = 1 ∧
      ∀ Y : TangentSpace I x,
        hessFun (I := I) g rho x Y Y ≤
          (2 / r + Real.sqrt (-K)) * g.inner x Y Y := by
  let _ : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let _ : TopologicalSpace.MetrizableSpace M :=
    Manifold.metrizableSpace I M
  let _ : T3Space M := inferInstance
  let _ : RiemannianBundle (fun y : M => TangentSpace I y) :=
    ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro y v w; rfl⟩⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let _ : PseudoEMetricSpace M := inferInstance
  let _ : CompleteSpace M := hcomplete.complete
  have hEnorm : IsMetricNorm (I := I) (M := M) g := by
    intro y v
    exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g y v
  have hfin' : riemannianEDist I O x ≠ (⊤ : ENNReal) := by
    simpa [riemannianEDistOf] using hfin
  exact calabiDist_hess_support_of_sectional_lower_bound
    (I := I) (M := M) g hEnorm hK hsec hOx hfin'

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem calabiDist_hess_support_on_of_sectional_lower_bound_zero
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ y : M, metricRm04At (I := I) g y ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    {O x : M} (hOx : O ≠ x)
    (hfin : riemannianEDist I O x ≠ (⊤ : ENNReal)) :
    let r := (riemannianEDist I O x).toReal
    ∃ rho : M → Real, ∃ U : Set M,
      IsOpen U ∧
      x ∈ U ∧
      ContMDiffOn I 𝓘(Real, Real) ∞ rho U ∧
      rho x = r ∧
      (∀ᶠ y in nhds x, (riemannianEDist I O y).toReal ≤ rho y) ∧
      g.inner x
          (gradientFun (I := I) g rho x)
          (gradientFun (I := I) g rho x) = 1 ∧
      ∀ Y : TangentSpace I x,
        hessFun (I := I) g rho x Y Y ≤ 2 * g.inner x Y Y / r := by
  dsimp only
  obtain ⟨rho, U, hUopen, hxU, hrho, hvalue, hupper, hgrad, hhess⟩ :=
    calabiDist_hess_support_on_of_sectional_lower_bound
      (I := I) (M := M) g hEnorm (K := 0) le_rfl
      (fun y => (Geometry.Riemannian.sectionalBoundedBelowAt_zero_iff
        (I := I) g y).2 (hsec y)) hOx hfin
  refine ⟨rho, U, hUopen, hxU, hrho, hvalue, hupper, hgrad, ?_⟩
  intro Y
  have h := hhess Y
  rwa [neg_zero, Real.sqrt_zero, add_zero, div_mul_eq_mul_div] at h

end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/DistanceHessianLowerBound.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/DistanceHessianLocal.lean ======
section


open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold

namespace DifferentialGeometry

open Geometry.Riemannian
open Geometry.Riemannian.Exponential
open Geometry.Riemannian.HopfRinow
open Geometry.Riemannian.Variation
open Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
theorem gradientFun_congr_metric (g g' : SmoothRiemannianMetric I M)
    (f : M → Real) {x : M} (heq : g'.inner x = g.inner x) :
    gradientFun (I := I) g' f x = gradientFun (I := I) g f x := by
  refine SmoothRiemannianMetric.eq_of_inner_eq_gen g (fun ζ => ?_)
  calc
    g.inner x (gradientFun (I := I) g' f x) ζ =
        g'.inner x (gradientFun (I := I) g' f x) ζ := by rw [heq]
    _ = mvfderiv (I := I) f x ζ := inner_gradientFun (I := I) g' f x ζ
    _ = g.inner x (gradientFun (I := I) g f x) ζ :=
      (inner_gradientFun (I := I) g f x ζ).symm

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
theorem chartChristoffel_congr_metric (g g' : SmoothRiemannianMetric I M)
    {W : Set M} (hW : IsOpen W) (heq : ∀ z ∈ W, g'.inner z = g.inner z)
    {x : M} (hx : x ∈ W) (i j k : Fin (Module.finrank Real E)) :
    chartChristoffel (I := I) g' x i j k (extChartAt I x x) =
      chartChristoffel (I := I) g x i j k (extChartAt I x x) := by
  classical
  have hsymm : (extChartAt I x).symm (extChartAt I x x) = x := extChartAt_to_inv x
  have hnhds : (extChartAt I x).symm ⁻¹' W ∈ 𝓝 (extChartAt I x x) := by
    refine (continuousAt_extChartAt_symm x).preimage_mem_nhds ?_
    rw [hsymm]
    exact hW.mem_nhds hx
  have hgram : ∀ l m : Fin (Module.finrank Real E),
      chartGramOnE (I := I) g' x l m =ᶠ[𝓝 (extChartAt I x x)]
        chartGramOnE (I := I) g x l m := by
    intro l m
    filter_upwards [hnhds] with y hy
    change chartGramMatrix (I := I) g' x ((extChartAt I x).symm y) l m =
      chartGramMatrix (I := I) g x ((extChartAt I x).symm y) l m
    rw [chartGramMatrix_apply, chartGramMatrix_apply, heq _ hy]
  have hpartial : ∀ l m n : Fin (Module.finrank Real E),
      partialDeriv (E := E) n (chartGramOnE (I := I) g' x l m) (extChartAt I x x) =
        partialDeriv (E := E) n (chartGramOnE (I := I) g x l m) (extChartAt I x x) := by
    intro l m n
    unfold partialDeriv
    rw [(hgram l m).fderiv_eq]
  have hinv :
      chartInvGramMatrix (I := I) g' x ((extChartAt I x).symm (extChartAt I x x)) =
        chartInvGramMatrix (I := I) g x ((extChartAt I x).symm (extChartAt I x x)) := by
    rw [hsymm]
    unfold chartInvGramMatrix
    congr 1
    ext a b
    rw [chartGramMatrix_apply, chartGramMatrix_apply, heq _ hx]
  rw [chartChristoffel_def, chartChristoffel_def, hinv]
  simp only [hpartial]

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
theorem hessFun_apply_congr_metric (g g' : SmoothRiemannianMetric I M)
    {W : Set M} (hW : IsOpen W) (heq : ∀ z ∈ W, g'.inner z = g.inner z)
    (f : M → Real) {x : M} (hx : x ∈ W) (v w : TangentSpace I x) :
    hessFun (I := I) g' f x v w = hessFun (I := I) g f x v w := by
  classical
  rw [hessFun_apply, hessFun_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [chartHessianTensor_def, chartHessianTensor_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [chartChristoffel_congr_metric (I := I) g g' hW heq hx i j k]

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] in
theorem metricRm04StandardAt_congr_metric (g g' : SmoothRiemannianMetric I M)
    {W : Set M} (hW : IsOpen W) (heq : ∀ z ∈ W, g'.inner z = g.inner z)
    {x : M} (hx : x ∈ W) (X Y Z V : TangentSpace I x) :
    metricRm04StandardAt (I := I) (M := M) g' x X Y Z V =
      metricRm04StandardAt (I := I) (M := M) g x X Y Z V := by
  classical
  have _hSCH : SecondCountableTopology H := I.secondCountableTopology
  have _hSCM : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact H M
  have _hLCM : LocallyCompactSpace M :=
    Manifold.locallyCompact_of_finiteDimensional (M := M) I
  let U : TopologicalSpace.Opens M := ⟨W, hW⟩
  have _hLCU : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let _ : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let _ : IsManifold I 1 U :=
    IsManifold.of_le (I := I) (M := U) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let xU : U := ⟨x, hx⟩
  have hres : g'.restrictOpen (I := I) U = g.restrictOpen (I := I) U := by
    refine SmoothRiemannianMetric.ext_inner (fun z v w => ?_)
    rw [SmoothRiemannianMetric.restrictOpen_inner,
      SmoothRiemannianMetric.restrictOpen_inner, heq (z : M) z.2]
  have h1 := Geometry.Curvature.metricRm04StandardAt_restrictOpen (I := I) g' U xU X Y Z V
  have h2 := Geometry.Curvature.metricRm04StandardAt_restrictOpen (I := I) g U xU X Y Z V
  rw [hres] at h1
  have h3 := h1.symm.trans h2
  simp only [mfderiv_subtype_val] at h3
  exact h3

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] in
theorem sectionalBoundedBelowAt_congr_metric (g g' : SmoothRiemannianMetric I M)
    {W : Set M} (hW : IsOpen W) (heq : ∀ z ∈ W, g'.inner z = g.inner z)
    {y : M} (hy : y ∈ W) {K : Real} :
    Geometry.Riemannian.SectionalBoundedBelowAt (I := I) g' y K ↔
      Geometry.Riemannian.SectionalBoundedBelowAt (I := I) g y K := by
  have hinner := heq y hy
  constructor
  · intro h v w
    have hv := h v w
    rwa [hinner, metricRm04StandardAt_congr_metric (I := I) g g' hW heq hy v w w v] at hv
  · intro h v w
    have hv := h v w
    rwa [← hinner, ← metricRm04StandardAt_congr_metric (I := I) g g' hW heq hy v w w v] at hv



attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
def metricPathELength (g : SmoothRiemannianMetric I M)
    (γ : Real → M) (a b : Real) : ℝ≥0∞ :=
  letI : RiemannianBundle (fun z : M => TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  Manifold.pathELength I γ a b

omit [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem metricPathELength_eq (g : SmoothRiemannianMetric I M)
    (γ : Real → M) (a b : Real) :
    metricPathELength (I := I) g γ a b =
      ∫⁻ t in Set.Ioo a b, ENNReal.ofReal (Real.sqrt
        (g.inner (γ t) (mfderiv% γ t 1) (mfderiv% γ t 1))) := by
  let _ : RiemannianBundle (fun z : M => TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  change Manifold.pathELength I γ a b = _
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
  refine lintegral_congr fun t => ?_
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  congr 2

omit [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem metricPathELength_congr (g g' : SmoothRiemannianMetric I M)
    {γ : Real → M} {a b : Real}
    (h : ∀ t ∈ Set.Ioo a b, g'.inner (γ t) = g.inner (γ t)) :
    metricPathELength (I := I) g' γ a b = metricPathELength (I := I) g γ a b := by
  rw [metricPathELength_eq, metricPathELength_eq]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  rw [h t ht]

omit [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem metricPathELength_mono (g : SmoothRiemannianMetric I M)
    (γ : Real → M) {a b a' b' : Real} (ha : a' ≤ a) (hb : b ≤ b') :
    metricPathELength (I := I) g γ a b ≤ metricPathELength (I := I) g γ a' b' := by
  let _ : RiemannianBundle (fun z : M => TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  exact Manifold.pathELength_mono ha hb

omit [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem edistOf_le_metricPathELength (g : SmoothRiemannianMetric I M)
    {γ : Real → M} {a b : Real} (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(Real, Real) I 1 γ (Set.Icc a b)) :
    riemannianEDistOf (I := I) g (γ a) (γ b) ≤
      metricPathELength (I := I) g γ a b := by
  let _ : RiemannianBundle (fun z : M => TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  change Manifold.riemannianEDist I (γ a) (γ b) ≤ Manifold.pathELength I γ a b
  exact Manifold.riemannianEDist_le_pathELength hγ rfl rfl hab

omit [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_lt_of_edistOf_lt (g : SmoothRiemannianMetric I M)
    {x y : M} {r : ℝ≥0∞} (hr : riemannianEDistOf (I := I) g x y < r) :
    ∃ γ : Real → M, γ 0 = x ∧ γ 1 = y ∧
      ContMDiffOn 𝓘(Real, Real) I 1 γ (Set.Icc 0 1) ∧
      metricPathELength (I := I) g γ 0 1 < r := by
  let _ : RiemannianBundle (fun z : M => TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  exact Manifold.exists_lt_of_riemannianEDist_lt hr

omit [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem riemannianEDistOf_eq_of_eqOn_ball (g g' : SmoothRiemannianMetric I M)
    {W : Set M} {p : M} {R : Real}
    (hballW : {z : M | riemannianEDistOf (I := I) g p z ≤ ENNReal.ofReal R} ⊆ W)
    (heqW : ∀ z ∈ W, g'.inner z = g.inner z)
    (hle : ∀ (z : M) (v : TangentSpace I z), g.inner z v v ≤ g'.inner z v v)
    {y : M} (hy : riemannianEDistOf (I := I) g p y < ENNReal.ofReal R) :
    riemannianEDistOf (I := I) g' p y = riemannianEDistOf (I := I) g p y := by
  refine le_antisymm ?_ (edistOf_mono (I := I) g g' (fun z v => hle z v) p y)
  by_contra hcon
  obtain ⟨c, hc1, hc2⟩ := exists_between (lt_min (not_le.mp hcon) hy)
  have hcR : c < ENNReal.ofReal R := hc2.trans_le (min_le_right _ _)
  have hcd : c < riemannianEDistOf (I := I) g' p y := hc2.trans_le (min_le_left _ _)
  obtain ⟨γ, hγ0, hγ1, hγC1, hlen⟩ := exists_lt_of_edistOf_lt (I := I) g hc1
  have hmem : ∀ s ∈ Set.Icc (0 : Real) 1, γ s ∈ W := by
    intro s hs
    refine hballW ?_
    change riemannianEDistOf (I := I) g p (γ s) ≤ ENNReal.ofReal R
    have h1 : riemannianEDistOf (I := I) g (γ 0) (γ s) ≤
        metricPathELength (I := I) g γ 0 s :=
      edistOf_le_metricPathELength (I := I) g hs.1
        (hγC1.mono (Set.Icc_subset_Icc le_rfl hs.2))
    have h2 : metricPathELength (I := I) g γ 0 s ≤ metricPathELength (I := I) g γ 0 1 :=
      metricPathELength_mono (I := I) g γ le_rfl hs.2
    rw [hγ0] at h1
    exact ((h1.trans h2).trans hlen.le).trans hcR.le
  have hlen' : metricPathELength (I := I) g' γ 0 1 = metricPathELength (I := I) g γ 0 1 :=
    metricPathELength_congr (I := I) g g'
      (fun t ht => heqW _ (hmem t ⟨ht.1.le, ht.2.le⟩))
  have hbound : riemannianEDistOf (I := I) g' p y ≤
      metricPathELength (I := I) g' γ 0 1 := by
    have h := edistOf_le_metricPathELength (I := I) g' (by norm_num : (0 : Real) ≤ 1) hγC1
    rwa [hγ0, hγ1] at h
  exact absurd ((hbound.trans hlen'.le).trans_lt hlen) (not_lt.mpr hcd.le)



attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem calabiDist_hess_support_on_of_sectional_lower_bound_lt
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {K : Real} (hK : K ≤ 0) {O x : M} {R : Real}
    (hsec : ∀ y : M, riemannianEDist I O y < ENNReal.ofReal R →
      Geometry.Riemannian.SectionalBoundedBelowAt (I := I) g y K)
    (hOx : O ≠ x)
    (hfin : riemannianEDist I O x ≠ (⊤ : ENNReal))
    (hR : (riemannianEDist I O x).toReal < R) :
    let r := (riemannianEDist I O x).toReal
    ∃ rho : M → Real, ∃ U : Set M,
      IsOpen U ∧
      x ∈ U ∧
      ContMDiffOn I 𝓘(Real, Real) ∞ rho U ∧
      rho x = r ∧
      (∀ᶠ y in nhds x, (riemannianEDist I O y).toReal ≤ rho y) ∧
      g.inner x
          (gradientFun (I := I) g rho x)
          (gradientFun (I := I) g rho x) = 1 ∧
      ∀ Y : TangentSpace I x,
        hessFun (I := I) g rho x Y Y ≤
          (2 / r + Real.sqrt (-K)) * g.inner x Y Y := by
  dsimp only
  let r : Real := (riemannianEDist I O x).toReal
  have hdist_ne : riemannianEDist I O x ≠ 0 := by
    intro hzero
    exact hOx (riemannianEDist_eq_zero_imp_eq (I := I) O x hzero)
  have hr : 0 < r := ENNReal.toReal_pos hdist_ne hfin
  have hR0 : 0 < R := hr.trans hR
  have hq2 : Real.sqrt (-K) ^ 2 = -K := Real.sq_sqrt (by linarith)
  have hcoef :
      -(((Module.finrank Real E - 1 : Nat) : Real) * Real.sqrt (-K) ^ 2) =
        ((Module.finrank Real E - 1 : Nat) : Real) * K := by
    rw [hq2]
    ring
  have hRicBall : 0 < Module.finrank Real E - 1 →
      ∀ y ∈ Metric.eball O (ENNReal.ofReal R),
        ∀ w : TangentSpace I y,
          -(((Module.finrank Real E - 1 : Nat) : Real) * Real.sqrt (-K) ^ 2) *
              g.inner y w w ≤ ricciTensor (I := I) g y w w := by
    intro _ y hy w
    rw [hcoef]
    refine Geometry.Riemannian.ricci_lower_of_sectionalBoundedBelowAt (I := I) g y ?_ w
    refine hsec y ?_
    rw [@Metric.mem_eball' M PseudoEMetricSpace.toUniformSpace.toTopologicalSpace inferInstance] at hy
    rwa [IsRiemannianManifold.out (I := I) O y] at hy
  obtain ⟨tail, hreach, _hrho_inf, hrho_x, hupper, _hrho_ev, _hrho_grad,
      hgrad_norm, _hlap⟩ :=
    exists_calabiData_lt (I := I) g hEnorm (Real.sqrt (-K))
      (Real.sqrt_nonneg _) hRicBall hOx hfin hR
  let rho : M → Real := fun y =>
    tail.initialLength + branchRadius (I := I) g tail.branch y
  have hrad_x :
      branchRadius (I := I) g tail.branch x = tail.terminalLength := by
    calc
      branchRadius (I := I) g tail.branch x =
          branchRadius (I := I) g tail.branch
            (expMapIntrinsic (I := I) g hEnorm tail.splitPoint tail.endpointVector) :=
        congrArg (branchRadius (I := I) g tail.branch) tail.exp_eq.symm
      _ = Real.sqrt (g.inner tail.splitPoint tail.endpointVector tail.endpointVector) :=
        branchRadius_exp (I := I) tail.branch tail.source_mem
      _ = tail.terminalLength := tail.endpointVector_norm
  have hpx_upper :
      riemannianEDist I tail.splitPoint x ≤ ENNReal.ofReal tail.terminalLength := by
    have h := tail.branch.edist_le_radius tail.target_mem
    rw [hrad_x] at h
    exact h
  have hfull : riemannianEDist I O x = ENNReal.ofReal r := by
    dsimp only [r]
    exact (ENNReal.ofReal_toReal hfin).symm
  have hsplit :
      ENNReal.ofReal r =
        ENNReal.ofReal tail.initialLength + ENNReal.ofReal tail.terminalLength := by
    rw [← ENNReal.ofReal_add tail.initialLength_nonneg tail.terminalLength_pos.le, tail.length_sum]
  have hpx_lower :
      ENNReal.ofReal tail.terminalLength ≤ riemannianEDist I tail.splitPoint x := by
    apply (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp
    calc
      ENNReal.ofReal tail.initialLength + ENNReal.ofReal tail.terminalLength =
          ENNReal.ofReal r := hsplit.symm
      _ = riemannianEDist I O x := hfull.symm
      _ ≤ riemannianEDist I O tail.splitPoint + riemannianEDist I tail.splitPoint x :=
        riemannianEDist_triangle
      _ = ENNReal.ofReal tail.initialLength + riemannianEDist I tail.splitPoint x := by
        rw [tail.initial_edist]
  have hpx :
      riemannianEDist I tail.splitPoint x = ENNReal.ofReal tail.terminalLength :=
    le_antisymm hpx_upper hpx_lower
  have hu_sq : g.inner tail.splitPoint tail.endpointVector tail.endpointVector = tail.terminalLength ^ 2 := by
    have hsq := Real.sq_sqrt
      (gInner_self_nonneg (I := I) g tail.splitPoint tail.endpointVector)
    rw [tail.endpointVector_norm] at hsq
    exact hsq.symm
  let e : TangentSpace I tail.splitPoint := tail.terminalLength⁻¹ • tail.endpointVector
  have he_unit : g.inner tail.splitPoint e e = 1 := by
    dsimp only [e]
    rw [gInner_smul_self (I := I) g tail.splitPoint, hu_sq]
    field_simp [tail.terminalLength_pos.ne']
  have hscale : tail.terminalLength • e = tail.endpointVector := by
    dsimp only [e]
    rw [smul_smul, mul_inv_cancel₀ tail.terminalLength_pos.ne', one_smul]
  let gamma : Real → M :=
    intrinsicGeodesic (I := I) g hEnorm tail.splitPoint e
  have hend : gamma tail.terminalLength = x := by
    dsimp only [gamma]
    rw [← intrinsicGeodesic_smul (I := I) g hEnorm tail.splitPoint e tail.terminalLength,
      hscale, ← expMapIntrinsic_def]
    exact tail.exp_eq
  have hmin : ∀ eta : Real → M,
      ContMDiffOn 𝓘(Real, Real) I 1 eta (Set.Icc 0 tail.terminalLength) →
      eta 0 = tail.splitPoint → eta tail.terminalLength = gamma tail.terminalLength →
      arcLength (I := I) g gamma 0 tail.terminalLength ≤
        arcLength (I := I) g eta 0 tail.terminalLength := by
    intro eta heta heta0 hetaell
    have heta_end : eta tail.terminalLength = x := hetaell.trans hend
    have heta_nonneg : 0 ≤ arcLength (I := I) g eta 0 tail.terminalLength := by
      unfold arcLength
      exact intervalIntegral.integral_nonneg tail.terminalLength_pos.le
        (fun _ _ => Real.sqrt_nonneg _)
    have hed :
        riemannianEDist I (eta 0) (eta tail.terminalLength) ≤
          ENNReal.ofReal (arcLength (I := I) g eta 0 tail.terminalLength) :=
      Geometry.Riemannian.Geodesic.riemannianEDist_le_arcLength
        (I := I) g tail.terminalLength_pos.le heta
        (fun t _ => hEnorm (eta t) _)
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
    have hell_le : tail.terminalLength ≤ arcLength (I := I) g eta 0 tail.terminalLength := by
      rw [heta0, heta_end, hpx, ENNReal.toReal_ofReal tail.terminalLength_pos.le,
        ENNReal.toReal_ofReal heta_nonneg] at hreal
      exact hreal
    dsimp only [gamma]
    rw [arcLength_radial (I := I) g hEnorm tail.splitPoint e,
      he_unit, Real.sqrt_one, sub_zero, mul_one]
    exact hell_le
  have hsrc :
      tangentSpaceModelContinuousLinearEquiv (I := I) tail.splitPoint
          (tail.terminalLength • e) ∈ tail.branch.hom.source := by
    rw [hscale]
    with_unfolding_all exact tail.source_mem
  have hsec_tail : ∀ t ∈ Set.Icc (0 : Real) tail.terminalLength,
      Geometry.Riemannian.SectionalBoundedBelowAt (I := I) g (gamma t) K := by
    intro t ht
    refine hsec (gamma t) ?_
    have hgeo :=
      intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm tail.splitPoint e
        (s := (0 : Real)) (t := t) ht.1
    rw [intrinsicGeodesic_zero (I := I) g hEnorm tail.splitPoint e, he_unit,
      Real.sqrt_one, one_mul, sub_zero] at hgeo
    calc
      riemannianEDist I O (gamma t) ≤
          riemannianEDist I O tail.splitPoint + riemannianEDist I tail.splitPoint (gamma t) :=
        riemannianEDist_triangle
      _ ≤ ENNReal.ofReal tail.initialLength + ENNReal.ofReal t :=
        add_le_add tail.initial_edist.le hgeo
      _ = ENNReal.ofReal (tail.initialLength + t) :=
        (ENNReal.ofReal_add tail.initialLength_nonneg ht.1).symm
      _ < ENNReal.ofReal R := by
        refine (ENNReal.ofReal_lt_ofReal_iff hR0).2 ?_
        have hsplit' := tail.length_sum
        have hrR : r < R := hR
        linarith [ht.2]
  have hend' :
      intrinsicGeodesic (I := I) g hEnorm tail.splitPoint (tail.terminalLength • e) 1 = x := by
    rw [hscale, ← expMapIntrinsic_def]
    exact tail.exp_eq
  have hcomp :=
    Geometry.Riemannian.branchHess_le_of_minimizing_of_sectional_lower_bound
      (I := I) g hEnorm tail.splitPoint e tail.terminalLength K tail.branch hK tail.terminalLength_pos he_unit
        hsrc hmin hsec_tail
  rw [hend'] at hcomp
  obtain ⟨U, hUopen, hxU, hbrU⟩ :=
    branchRadius_open (I := I) tail.branch tail.source_mem
      (Real.sqrt_pos.mp (tail.endpointVector_norm.symm ▸ tail.terminalLength_pos))
  rw [tail.exp_eq] at hxU
  have hhess := hessFun_add_const (I := I) g tail.initialLength hUopen hbrU hxU
  refine ⟨rho, U, hUopen, hxU, contMDiffOn_const.add hbrU,
    hrho_x, hupper, hgrad_norm, ?_⟩
  intro Y
  have htail_bound :
      hessFun (I := I) g rho x Y Y ≤
        Geometry.Riemannian.modelRadialLogDeriv K tail.terminalLength * g.inner x Y Y := by
    change hessFun (I := I) g
        (fun y => tail.initialLength + branchRadius (I := I) g tail.branch y) x Y Y ≤ _
    rw [show hessFun (I := I) g
        (fun y => tail.initialLength + branchRadius (I := I) g tail.branch y) x =
          hessFun (I := I) g (branchRadius (I := I) g tail.branch) x from hhess]
    exact hcomp Y
  refine htail_bound.trans ?_
  have hnorm : 0 ≤ g.inner x Y Y := gInner_self_nonneg (I := I) g x Y
  have hmodel :=
    Geometry.Riemannian.modelRadialLogDeriv_le hK tail.terminalLength_pos
  have hell : 1 / tail.terminalLength ≤ 2 / r := by
    rw [div_le_div_iff₀ tail.terminalLength_pos hr]
    linarith [tail.half_le_terminalLength]
  exact mul_le_mul_of_nonneg_right (by linarith) hnorm



attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem calabiDist_hess_support_on_of_sectional_lower_bound_of_auxiliary_complete_metric
    (g g' : SmoothRiemannianMetric I M) {W : Set M} {p : M} {R : Real}
    (hcomplete : RiemannianMetricComplete (I := I) g')
    (hWopen : IsOpen W)
    (hballW : {z : M | riemannianEDistOf (I := I) g p z ≤ ENNReal.ofReal R} ⊆ W)
    (heqW : ∀ z ∈ W, g'.inner z = g.inner z)
    (hle : ∀ (z : M) (v : TangentSpace I z), g.inner z v v ≤ g'.inner z v v)
    {K : Real} (hK : K ≤ 0)
    (hsec : ∀ y : M, riemannianEDistOf (I := I) g p y ≤ ENNReal.ofReal R →
      Geometry.Riemannian.SectionalBoundedBelowAt (I := I) g y K)
    {x : M} (hpx : p ≠ x)
    (hx : riemannianEDistOf (I := I) g p x < ENNReal.ofReal R) :
    ∃ rho : M → Real, ∃ U : Set M,
      IsOpen U ∧
      x ∈ U ∧
      ContMDiffOn I 𝓘(Real, Real) ∞ rho U ∧
      rho x = (riemannianEDistOf (I := I) g p x).toReal ∧
      (∀ᶠ y in nhds x, (riemannianEDistOf (I := I) g p y).toReal ≤ rho y) ∧
      g.inner x
          (gradientFun (I := I) g rho x)
          (gradientFun (I := I) g rho x) = 1 ∧
      ∀ Y : TangentSpace I x,
        hessFun (I := I) g rho x Y Y ≤
          (2 / rho x + Real.sqrt (-K)) * g.inner x Y Y := by
  classical
  let _ : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let _ : T3Space M := inferInstance
  let _ : RiemannianBundle (fun y : M => TangentSpace I y) :=
    ⟨g'.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    ⟨⟨g'.inner, g'.contMDiff.continuous, by intro y v w; rfl⟩⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let _ : PseudoEMetricSpace M := inferInstance
  let _ : CompleteSpace M := hcomplete.complete
  have hEnorm : IsMetricNorm (I := I) (M := M) g' := by
    intro y v
    exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g' y v
  have hdist' : ∀ y z : M,
      riemannianEDistOf (I := I) g' y z = riemannianEDist I y z :=
    fun y z => riemannianEDistOf_eq_riemannianEDist (I := I) g' hEnorm y z
  have hxW : x ∈ W := hballW hx.le
  have hmono : ∀ y : M,
      riemannianEDistOf (I := I) g p y ≤ riemannianEDist I p y := by
    intro y
    rw [← hdist' p y]
    exact edistOf_mono (I := I) g g' (fun z v => hle z v) p y
  have hdx : riemannianEDist I p x = riemannianEDistOf (I := I) g p x := by
    rw [← hdist' p x]
    exact riemannianEDistOf_eq_of_eqOn_ball (I := I) g g' hballW heqW hle hx
  have hfin : riemannianEDist I p x ≠ (⊤ : ENNReal) := by
    rw [hdx]
    exact (hx.trans_le le_top).ne
  have hRlt : (riemannianEDist I p x).toReal < R := by
    rw [hdx]
    exact ENNReal.toReal_lt_of_lt_ofReal hx
  have hsec' : ∀ y : M, riemannianEDist I p y < ENNReal.ofReal R →
      Geometry.Riemannian.SectionalBoundedBelowAt (I := I) g' y K := by
    intro y hy
    have hy' : riemannianEDistOf (I := I) g p y ≤ ENNReal.ofReal R :=
      (hmono y).trans hy.le
    exact (sectionalBoundedBelowAt_congr_metric (I := I) g g' hWopen heqW
      (hballW hy')).2 (hsec y hy')
  obtain ⟨rho, U, hUopen, hxU, hrhoOn, hvalue, hupper, hgrad, hhess⟩ :=
    calabiDist_hess_support_on_of_sectional_lower_bound_lt (I := I) (M := M)
      g' hEnorm hK hsec' hpx hfin hRlt
  have hvalue' : rho x = (riemannianEDistOf (I := I) g p x).toReal := by
    rw [hvalue, hdx]
  have hgx : g'.inner x = g.inner x := heqW x hxW
  refine ⟨rho, U ∩ W, hUopen.inter hWopen, ⟨hxU, hxW⟩,
    hrhoOn.mono Set.inter_subset_left, hvalue', ?_, ?_, ?_⟩
  · have hfinite : ∀ᶠ y in nhds x, riemannianEDist I p y ≠ (⊤ : ENNReal) := by
      filter_upwards [Metric.eball_mem_nhds x (by norm_num : (0 : ℝ≥0∞) < 1)] with y hy
      rw [Metric.mem_eball'] at hy
      rw [← IsRiemannianManifold.out (I := I) p y]
      refine ne_top_of_le_ne_top ?_ (edist_triangle p x y)
      refine ENNReal.add_ne_top.mpr ⟨?_, (hy.trans_le le_top).ne⟩
      rw [IsRiemannianManifold.out (I := I) p x]
      exact hfin
    filter_upwards [hupper, hfinite] with y hy1 hy2
    exact (ENNReal.toReal_mono hy2 (hmono y)).trans hy1
  · have hgr : gradientFun (I := I) g' rho x = gradientFun (I := I) g rho x :=
      gradientFun_congr_metric (I := I) g g' rho hgx
    rw [← hgr, ← hgx]
    exact hgrad
  · intro Y
    have hbound := hhess Y
    rw [hessFun_apply_congr_metric (I := I) g g' hWopen heqW rho hxW Y Y] at hbound
    rw [hvalue', ← hdx, ← hgx]
    exact hbound

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem calabiDist_hess_support_on_of_sectional_lower_bound_of_isCompact_closedBall
    (g : SmoothRiemannianMetric I M) {p : M} {R : Real}
    (hball : IsCompact {y : M | riemannianEDistOf (I := I) g p y ≤ ENNReal.ofReal R})
    {K : Real} (hK : K ≤ 0)
    (hsec : ∀ y : M, riemannianEDistOf (I := I) g p y ≤ ENNReal.ofReal R →
      Geometry.Riemannian.SectionalBoundedBelowAt (I := I) g y K)
    {x : M} (hpx : p ≠ x)
    (hx : riemannianEDistOf (I := I) g p x < ENNReal.ofReal R) :
    ∃ rho : M → Real, ∃ U : Set M,
      IsOpen U ∧
      x ∈ U ∧
      ContMDiffOn I 𝓘(Real, Real) ∞ rho U ∧
      rho x = (riemannianEDistOf (I := I) g p x).toReal ∧
      (∀ᶠ y in nhds x, (riemannianEDistOf (I := I) g p y).toReal ≤ rho y) ∧
      g.inner x
          (gradientFun (I := I) g rho x)
          (gradientFun (I := I) g rho x) = 1 ∧
      ∀ Y : TangentSpace I x,
        hessFun (I := I) g rho x Y Y ≤
          (2 / rho x + Real.sqrt (-K)) * g.inner x Y Y := by
  obtain ⟨g', W, hcomplete, hWopen, hballW, heqW, hle⟩ :=
    exists_riemannianMetricComplete_eqOn_of_isCompact (I := I) g hball
  exact calabiDist_hess_support_on_of_sectional_lower_bound_of_auxiliary_complete_metric
    (I := I) g g' hcomplete hWopen hballW heqW hle hK hsec hpx hx

end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/DistanceHessianLocal.lean ======
