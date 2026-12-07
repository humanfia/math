-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/LocalizedEigenvalue.lean, DifferentialGeometry/Geometry/Curvature/DimensionThree/HamiltonIvey/EndomorphismReaction.lean, DifferentialGeometry/Analysis/Parabolic/Operator/Logarithmic.lean, DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/LogarithmicBarrier.lean, DifferentialGeometry/Analysis/Parabolic/CurvatureOperatorLocalized.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Parabolic.MaximumPrinciple.EndomorphismScalarization
import Submission.DG.Analysis.Parabolic.MaximumPrinciple.FirstContact
import Submission.DG.Analysis.InnerProductSpace.SpectralBounds
import Submission.DG.Geometry.Connection.NormalSection
import Submission.DG.Geometry.Curvature.DimensionThree.CurvatureReactionAlgebra
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Submission.DG.Analysis.Parabolic.MaximumPrinciple.Scalar.Weak
import Submission.DG.Geometry.Operator.Hessian.Trace.Realization
import Submission.DG.Analysis.Parabolic.MaximumPrinciple.TraceScalarization

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/LocalizedEigenvalue.lean ======
section


noncomputable section

open Bundle CovariantDerivative Filter Set
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology InnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [T2Space M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

private theorem exists_unit_minimum_eigenvector {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (A : W →L[ℝ] W) (hA : A.toLinearMap.IsSymmetric)
    (hneg : (⨅ v : {v : W // v ≠ 0}, A.rayleighQuotient v) < 0) :
    ∃ v : W, ‖v‖ = 1 ∧
      A v = (⨅ w : {w : W // w ≠ 0}, A.rayleighQuotient w) • v := by
  have : Nontrivial (W) := by
    rcases subsingleton_or_nontrivial (W) with h | h
    · let : IsEmpty {v : W // v ≠ 0} := ⟨fun v => v.property (Subsingleton.elim _ _)⟩
      simp only [iInf, Set.range_eq_empty, Real.sInf_empty] at hneg
      exact (lt_irrefl 0 hneg).elim
    · exact h
  have hdim := Module.finrank_pos (R := ℝ) (M := W)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hdim)
  let v := hA.eigenvectorBasis hn (Fin.last n)
  refine ⟨v, (hA.eigenvectorBasis hn).orthonormal.norm_eq_one _, ?_⟩
  rw [hA.iInf_rayleighQuotient_eq_eigenvalues_last hn]
  exact hA.apply_eigenvectorBasis hn (Fin.last n)


theorem exists_cutoff_negative_minimum_eigenvalue_lower_support
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible)
    {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M => V x →L[ℝ] V x)⟯)
    (x : M) (hx : I.IsInteriorPoint x)
    (X : ℝ → (y : M) → TangentSpace I y)
    (hGconn : G.connection t = LeviCivita (I := I) (G.metric t))
    (hAt : DifferentiableWithinAt ℝ (fun q => A q x) (Icc 0 T) t)
    (hA : (A t x).toLinearMap.IsSymmetric)
    (hneg : (⨅ v : {v : V x // v ≠ 0}, (A t x).rayleighQuotient v) < 0)
    (χ φ : ℝ → M → ℝ)
    (hφχ : ∀ᶠ p in 𝓝[Icc 0 T ×ˢ (Set.univ : Set M)] (t, x),
      0 ≤ φ p.1 p.2 ∧ φ p.1 p.2 ≤ χ p.1 p.2)
    (hφeq : φ t x = χ t x)
    (hφtime : DifferentiableWithinAt ℝ (fun q => φ q x) (Icc 0 T) t)
    (hφspace : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ t) y)
    (hφgrad : MDiffAt (T% fun y : M => gradientFun (I := I) (G.metric t) (φ t) y) x) :
    ∃ v : Cₛ^∞⟮I; F, V⟯,
      let ν := ⨅ w : {w : V x // w ≠ 0}, (A t x).rayleighQuotient w
      let q : ℝ → M → ℝ := fun s y => inner ℝ (A s y (v y)) (v y)
      let ψ : ℝ → M → ℝ := fun s y => -(φ s y * q s y)
      cov v x = 0 ∧
      (∀ᶠ y in 𝓝 x, ‖v y‖ = 1) ∧
      A t x (v x) = ν • v x ∧
      ψ t x = χ t x * max (-ν) 0 ∧
      (∀ᶠ p in 𝓝[Icc 0 T ×ˢ (Set.univ : Set M)] (t, x),
        ψ p.1 p.2 ≤ χ p.1 p.2 * max (-(⨅ w : {w : V p.2 // w ≠ 0},
          (A p.1 p.2).rayleighQuotient w)) 0) ∧
      DifferentiableWithinAt ℝ (fun s => ψ s x) (Icc 0 T) t ∧
      (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (ψ t) y) ∧
      MDiffAt (T% fun y : M => gradientFun (I := I) (G.metric t) (ψ t) y) x ∧
      parabolicOperatorWithDrift (I := I) G T X ψ t x =
        -φ t x * inner ℝ
          ((derivWithin (fun s => A s x) (Icc 0 T) t -
            rawBundleEndomorphismConnLap (I := I) (G.metric t) cov (fun y => A t y) x -
            HomConnectionGen.homBundleCovariantDerivativeGen I M F V F V cov cov
              (fun y => A t y) x (X t x)) (v x)) (v x) -
        ν * parabolicOperatorWithDrift (I := I) G T X φ t x +
        2 * (G.metric t).inner x (gradientAt (I := I) G t (φ t) x)
          (gradientAt (I := I) G t (q t) x) := by
  let : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
  obtain ⟨v₀, hv₀, heig⟩ := exists_unit_minimum_eigenvector (A t x) hA hneg
  have horth : Orthonormal ℝ (fun _ : Fin 1 => v₀) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subsingleton.elim _ _
    simp only [hij, ↓reduceIte, real_inner_self_eq_norm_sq, hv₀, one_pow]
  obtain ⟨U, hU, hxU, vs, hvs, hvsx, hvscov⟩ :=
    exists_orthonormal_normal_sections cov hcov x (fun _ : Fin 1 => v₀) horth
  let v := vs 0
  let ν := ⨅ w : {w : V x // w ≠ 0}, (A t x).rayleighQuotient w
  let q : ℝ → M → ℝ := fun s y => inner ℝ (A s y (v y)) (v y)
  let ψ : ℝ → M → ℝ := fun s y => -(φ s y * q s y)
  have hunit : ∀ᶠ y in 𝓝 x, ‖v y‖ = 1 := by
    filter_upwards [hU.mem_nhds hxU] with y hy
    exact (hvs y hy).norm_eq_one 0
  have hvx : v x = v₀ := hvsx 0
  have hvnorm : ‖v x‖ = 1 := by rw [hvx]; exact hv₀
  have heigen : A t x (v x) = ν • v x := by rw [hvx]; exact heig
  have hqx : q t x = ν := by
    simp only [q, heigen, real_inner_smul_left, real_inner_self_eq_norm_sq, hvnorm,
      one_pow, mul_one]
  have hqtime : DifferentiableWithinAt ℝ (fun s => q s x) (Icc 0 T) t :=
    (hAt.clm_apply (differentiableWithinAt_const (c := v x))).inner ℝ
      (differentiableWithinAt_const (c := v x))
  have hqsmooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ (q t) :=
    (ContMDiff.clm_bundle_apply (b := id) (A t).contMDiff v.contMDiff).inner_bundle
      v.contMDiff
  have hqspace (y : M) : MDifferentiableAt I 𝓘(ℝ, ℝ) (q t) y :=
    hqsmooth.mdifferentiableAt (by simp)
  have hqgrad : MDiffAt (T% fun y : M => gradientFun (I := I) (G.metric t) (q t) y) x :=
    (gradientFun_smooth (I := I) (G.metric t) hqsmooth).mdifferentiableAt (by simp)
  have hprodspace : ∀ᶠ y in 𝓝 x,
      MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => φ t y * q t y) y := by
    filter_upwards [hφspace] with y hy
    exact hy.mul (hqspace y)
  have hprodgrad : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (G.metric t) (fun z => φ t z * q t z) y) x := by
    have heq : (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (fun z => φ t z * q t z) y) =ᶠ[𝓝 x]
        (T% fun y : M => φ t y • gradientFun (I := I) (G.metric t) (q t) y +
          q t y • gradientFun (I := I) (G.metric t) (φ t) y) := by
      filter_upwards [hφspace] with y hy
      exact congrArg (fun z => (⟨y, z⟩ : TotalSpace E (TangentSpace I : M → Type _)))
        (gradientFun_mul (I := I) (G.metric t) hy (hqspace y))
    exact (mdifferentiableAt_add_section
      (hφspace.self_of_nhds.smul_section hqgrad)
      ((hqspace x).smul_section hφgrad)).congr_of_eventuallyEq heq
  refine ⟨v, hvscov 0, hunit, heigen, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change -(φ t x * q t x) = _
    rw [hqx, hφeq, max_eq_left (neg_nonneg.mpr hneg.le)]
    ring
  · have hunit' : ∀ᶠ p in 𝓝[Icc 0 T ×ˢ (Set.univ : Set M)] (t, x), ‖v p.2‖ = 1 :=
      ((continuous_snd.continuousAt : ContinuousAt (fun p : ℝ × M => p.2) (t, x)).eventually
        hunit).filter_mono inf_le_left
    filter_upwards [hunit', hφχ] with p hp hφp
    have hvne : v p.2 ≠ 0 := norm_ne_zero_iff.mp (hp.trans_ne one_ne_zero)
    have hray := (A p.1 p.2).iInf_rayleighQuotient_le hvne
    have hquot : (A p.1 p.2).rayleighQuotient (v p.2) = q p.1 p.2 := by
      simp only [ContinuousLinearMap.rayleighQuotient,
        ContinuousLinearMap.reApplyInnerSelf_apply, hp, one_pow, div_one,
        RCLike.re_to_real, q]
    rw [hquot] at hray
    have hmax : -(q p.1 p.2) ≤ max (-(⨅ w : {w : V p.2 // w ≠ 0},
        (A p.1 p.2).rayleighQuotient w)) 0 :=
      (neg_le_neg hray).trans (le_max_left _ _)
    change -(φ p.1 p.2 * q p.1 p.2) ≤ _
    calc
      _ = φ p.1 p.2 * (-q p.1 p.2) := by ring
      _ ≤ φ p.1 p.2 * max (-(⨅ w : {w : V p.2 // w ≠ 0},
          (A p.1 p.2).rayleighQuotient w)) 0 := mul_le_mul_of_nonneg_left hmax hφp.1
      _ ≤ _ := mul_le_mul_of_nonneg_right hφp.2 (le_max_right _ _)
  · exact (hφtime.mul hqtime).neg
  · filter_upwards [hφspace] with y hy
    exact (hy.mul (hqspace y)).neg
  · have heq : (T% fun y : M => gradientFun (I := I) (G.metric t) (ψ t) y) =ᶠ[𝓝 x]
        (T% fun y : M => (-1 : ℝ) •
          gradientFun (I := I) (G.metric t) (fun z => φ t z * q t z) y) := by
      filter_upwards [hprodspace] with y hy
      apply congrArg (fun z => (⟨y, z⟩ : TotalSpace E (TangentSpace I : M → Type _)))
      have hfun : ψ t = (-1 : ℝ) • (fun z => φ t z * q t z) := by
        funext z
        simp only [ψ, Pi.smul_apply, smul_eq_mul, neg_one_mul]
      rw [hfun]
      exact gradientFun_const_smul (I := I) (G.metric t) (-1 : ℝ) hy
    exact (hprodgrad.smul_const_section (a := (-1 : ℝ))).congr_of_eventuallyEq heq
  · have hmul := parabolic_mul_nhds (I := I) (G := G) T X φ q t x hφtime
      hqtime hφspace (Eventually.of_forall hqspace) hφgrad hqgrad
    have hnegop := parabolic_smul_nhds (I := I) (G := G) T X (-1)
      (fun s y => φ s y * q s y) t x hprodspace hprodgrad
    have hunitInner : ∀ᶠ y in 𝓝 x, inner ℝ (v y) (v y) = 1 := by
      filter_upwards [hunit] with y hy
      simp only [real_inner_self_eq_norm_sq, hy, one_pow]
    have hscalar := parabolicOperatorWithDrift_inner_endomorphism_apply_of_normal_eigenvector
      (I := I) G cov hcov hT ht A v x hx X hGconn hAt hA heigen (hvscov 0) hunitInner
    change parabolicOperatorWithDrift (I := I) G T X q t x = _ at hscalar
    have hψ : (fun s y => (-1 : ℝ) * (φ s y * q s y)) = ψ := by
      funext s y
      simp only [ψ, neg_one_mul]
    change parabolicOperatorWithDrift (I := I) G T X
      (fun s y => (-1 : ℝ) * (φ s y * q s y)) t x =
        -1 * parabolicOperatorWithDrift (I := I) G T X (fun s y => φ s y * q s y) t x at hnegop
    rw [hψ, hmul, hscalar, hqx] at hnegop
    change parabolicOperatorWithDrift (I := I) G T X ψ t x = _
    rw [hnegop]
    ring

theorem exists_cutoff_negative_minimum_eigenvalue_parabolic_inequality_at_spacetime_max
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible)
    {t : ℝ} (ht : 0 < t)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M => V x →L[ℝ] V x)⟯)
    (x : M) (hx : I.IsInteriorPoint x)
    (X : ℝ → (y : M) → TangentSpace I y)
    (hGconn : G.connection t = LeviCivita (I := I) (G.metric t))
    (hAt : DifferentiableWithinAt ℝ (fun q => A q x) (Icc 0 t) t)
    (hA : (A t x).toLinearMap.IsSymmetric)
    (hneg : (⨅ v : {v : V x // v ≠ 0}, (A t x).rayleighQuotient v) < 0)
    (χ φ : ℝ → M → ℝ)
    (hφχ : ∀ᶠ p in 𝓝[Icc 0 t ×ˢ (Set.univ : Set M)] (t, x),
      0 ≤ φ p.1 p.2 ∧ φ p.1 p.2 ≤ χ p.1 p.2)
    (hφeq : φ t x = χ t x)
    (hφtime : DifferentiableWithinAt ℝ (fun q => φ q x) (Icc 0 t) t)
    (hφspace : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ t) y)
    (hφgrad : MDiffAt (T% fun y : M => gradientFun (I := I) (G.metric t) (φ t) y) x)
    (hmax : IsLocalMaxOn (fun p : ℝ × M => χ p.1 p.2 *
      max (-(⨅ w : {w : V p.2 // w ≠ 0}, (A p.1 p.2).rayleighQuotient w)) 0)
      (Icc 0 t ×ˢ (Set.univ : Set M)) (t, x)) :
    ∃ v : Cₛ^∞⟮I; F, V⟯,
      let ν := ⨅ w : {w : V x // w ≠ 0}, (A t x).rayleighQuotient w
      cov v x = 0 ∧
      (∀ᶠ y in 𝓝 x, ‖v y‖ = 1) ∧
      A t x (v x) = ν • v x ∧
      φ t x ^ 2 * inner ℝ
          ((derivWithin (fun s => A s x) (Icc 0 t) t -
            rawBundleEndomorphismConnLap (I := I) (G.metric t) cov (fun y => A t y) x -
            HomConnectionGen.homBundleCovariantDerivativeGen I M F V F V cov cov
              (fun y => A t y) x (X t x)) (v x)) (v x) +
        ν * φ t x * parabolicOperatorWithDrift (I := I) G t X φ t x +
        2 * ν * (G.metric t).inner x (gradientAt (I := I) G t (φ t) x)
          (gradientAt (I := I) G t (φ t) x) ≤ 0 := by
  obtain ⟨v, hnormal, hunit, heigen, hcontact, hsupport, htime, hspace, hgrad, hevol⟩ :=
    exists_cutoff_negative_minimum_eigenvalue_lower_support
      (I := I) G cov hcov ht ⟨ht.le, le_rfl⟩ A x hx X hGconn hAt hA hneg
      χ φ hφχ hφeq hφtime hφspace hφgrad
  let ν := ⨅ w : {w : V x // w ≠ 0}, (A t x).rayleighQuotient w
  let q : ℝ → M → ℝ := fun s y => inner ℝ (A s y (v y)) (v y)
  let ψ : ℝ → M → ℝ := fun s y => -(φ s y * q s y)
  have hψmax : IsLocalMaxOn (fun p : ℝ × M => ψ p.1 p.2)
      (Icc 0 t ×ˢ (Set.univ : Set M)) (t, x) := by
    change ∀ᶠ p in 𝓝[Icc 0 t ×ˢ (Set.univ : Set M)] (t, x), ψ p.1 p.2 ≤ ψ t x
    filter_upwards [hmax, hsupport] with p hp hsupp
    exact hsupp.trans (hp.trans_eq hcontact.symm)
  have hL := derivWithin_sub_heatOperatorWithDrift_nonneg_at_spacetime_max
    (I := I) G X ht hψmax hx hspace hgrad
  change 0 ≤ parabolicOperatorWithDrift (I := I) G t X ψ t x at hL
  change parabolicOperatorWithDrift (I := I) G t X ψ t x = _ at hevol
  rw [hevol] at hL
  have hqx : q t x = ν := by
    simp only [q, heigen, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hunit.self_of_nhds, one_pow, mul_one]
    rfl
  have hqspace : MDifferentiableAt I 𝓘(ℝ, ℝ) (q t) x :=
    ((ContMDiff.clm_bundle_apply (b := id) (A t).contMDiff v.contMDiff).inner_bundle
      v.contMDiff).mdifferentiableAt (by simp)
  have hprodmin : IsLocalMin (fun y => φ t y * q t y) x := by
    have hspacemax : IsLocalMax (ψ t) x := by
      rw [← isLocalMaxOn_univ_iff]
      exact hψmax.comp_continuousOn
        (s := Set.univ) (g := fun y : M ↦ (t, y))
        (by intro y hy; exact ⟨⟨ht.le, le_rfl⟩, hy⟩)
        (continuous_const.prodMk continuous_id).continuousOn (Set.mem_univ x)
    simpa only [ψ, neg_neg] using hspacemax.neg
  have hzero := gradientFun_eq_zero_at_spatial_min_of_isInteriorPoint
    (I := I) (G.metric t) hprodmin hx (hφspace.self_of_nhds.mul hqspace)
  rw [gradientFun_mul (I := I) (G.metric t) hφspace.self_of_nhds hqspace, hqx] at hzero
  have hcross := congrArg (fun w => (G.metric t).inner x
    (gradientAt (I := I) G t (φ t) x) w) hzero
  simp only [map_add, map_smul, map_zero, smul_eq_mul] at hcross
  have hφnonneg := (hφχ.self_of_nhdsWithin ⟨⟨ht.le, le_rfl⟩, mem_univ x⟩).1
  have hscaled := mul_nonneg hφnonneg hL
  refine ⟨v, hnormal, hunit, heigen, ?_⟩
  change φ t x * (G.metric t).inner x (gradientAt (I := I) G t (φ t) x)
    (gradientAt (I := I) G t (q t) x) +
    ν * (G.metric t).inner x (gradientAt (I := I) G t (φ t) x)
      (gradientAt (I := I) G t (φ t) x) = 0 at hcross
  nlinarith [hscaled]

private theorem mul_log_tangent_lower_bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * Real.log x + (Real.log x + 1) * (y - x) ≤ y * Real.log y := by
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
  have hmul := mul_le_mul_of_nonneg_left h hy.le
  rw [Real.log_div hy.ne' hx.ne', inv_div] at hmul
  have hcancel : y * (1 - x / y) = y - x := by field_simp
  rw [hcancel] at hmul
  nlinarith

private theorem cutoff_logarithmic_defect_le_of_support
    {r q Q φ χ c : ℝ} (hφ : 0 < φ) (hφχ : φ ≤ χ) (hq : 0 < q) (hqQ : q ≤ Q)
    (hslope : 0 ≤ Real.log (φ * q) + c + 1)
    (hr : r ≤ (Real.log (φ * q) + c + 1) * q) :
    χ * r - (χ * Q) * (Real.log (χ * Q) + c) ≤
      φ * r - (φ * q) * (Real.log (φ * q) + c) := by
  have hχ : 0 < χ := hφ.trans_le hφχ
  have hQ : 0 < Q := hq.trans_le hqQ
  have htangent := mul_log_tangent_lower_bound (mul_pos hφ hq) (mul_pos hχ hQ)
  have hfirst := mul_nonneg (sub_nonneg.mpr hφχ) (sub_nonneg.mpr hr)
  have hsecond := mul_nonneg (mul_nonneg hχ.le hslope) (sub_nonneg.mpr hqQ)
  nlinarith

private theorem eventually_cutoff_logarithmic_defect_le_of_support
    {α : Type*} {l : Filter α} {r q Q φ χ c : α → ℝ} {r₀ q₀ φ₀ c₀ : ℝ}
    (hr : Tendsto r l (𝓝 r₀)) (hq : Tendsto q l (𝓝 q₀))
    (hφ : Tendsto φ l (𝓝 φ₀)) (hc : Tendsto c l (𝓝 c₀))
    (hφ₀ : 0 < φ₀) (hq₀ : 0 < q₀)
    (hslope : 0 < Real.log (φ₀ * q₀) + c₀ + 1)
    (hboundary : r₀ = q₀ * (Real.log (φ₀ * q₀) + c₀))
    (hφχ : ∀ᶠ z in l, φ z ≤ χ z) (hqQ : ∀ᶠ z in l, q z ≤ Q z) :
    ∀ᶠ z in l,
      χ z * r z - (χ z * Q z) * (Real.log (χ z * Q z) + c z) ≤
        φ z * r z - (φ z * q z) * (Real.log (φ z * q z) + c z) := by
  have hprod : Tendsto (fun z => φ z * q z) l (𝓝 (φ₀ * q₀)) := hφ.mul hq
  have hlog : Tendsto (fun z => Real.log (φ z * q z)) l (𝓝 (Real.log (φ₀ * q₀))) :=
    (Real.continuousAt_log (mul_pos hφ₀ hq₀).ne').tendsto.comp hprod
  have hsl := (hlog.add hc).add_const 1
  have hgap : Tendsto (fun z => (Real.log (φ z * q z) + c z + 1) * q z - r z) l
      (𝓝 ((Real.log (φ₀ * q₀) + c₀ + 1) * q₀ - r₀)) := (hsl.mul hq).sub hr
  have hgap₀ : 0 < (Real.log (φ₀ * q₀) + c₀ + 1) * q₀ - r₀ := by
    rw [hboundary]
    nlinarith
  filter_upwards [hφ.eventually (Ioi_mem_nhds hφ₀), hq.eventually (Ioi_mem_nhds hq₀),
    hsl.eventually (Ioi_mem_nhds hslope), hgap.eventually (Ioi_mem_nhds hgap₀), hφχ, hqQ]
      with z hφz hqz hsz hrz hφχz hqQz
  exact cutoff_logarithmic_defect_le_of_support hφz hφχz hqz hqQz hsz.le
    (by linarith)


theorem exists_cutoff_logarithmic_minimum_eigenvalue_upper_support
    (cov : CovariantDerivative I F V)
    (hcov : cov.IsMetricCompatible)
    {J : Set ℝ} {t : ℝ} (ht : t ∈ J)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M => V x →L[ℝ] V x)⟯)
    (x : M) (hAt : ContinuousWithinAt (fun s => A s x) J t)
    (hA : (A t x).toLinearMap.IsSymmetric)
    (hneg : (⨅ w : {w : V x // w ≠ 0}, (A t x).rayleighQuotient w) < 0)
    (r χ φ : ℝ → M → ℝ) (c : ℝ → ℝ)
    (hrtime : ContinuousWithinAt (fun s => r s x) J t)
    (hrspace : ContinuousAt (r t) x)
    (hφtime : ContinuousWithinAt (fun s => φ s x) J t)
    (hφspace : ContinuousAt (φ t) x)
    (hctime : ContinuousWithinAt c J t)
    (hφχ : ∀ᶠ p in 𝓝[J ×ˢ (Set.univ : Set M)] (t, x),
      φ p.1 p.2 ≤ χ p.1 p.2)
    (hφeq : φ t x = χ t x) (hχpos : 0 < χ t x)
    (hslope : 0 < Real.log (χ t x * (-(⨅ w : {w : V x // w ≠ 0},
      (A t x).rayleighQuotient w))) + c t + 1)
    (hboundary : r t x = (-(⨅ w : {w : V x // w ≠ 0}, (A t x).rayleighQuotient w)) *
      (Real.log (χ t x * (-(⨅ w : {w : V x // w ≠ 0},
        (A t x).rayleighQuotient w))) + c t)) :
    ∃ v : Cₛ^∞⟮I; F, V⟯,
      let ν := ⨅ w : {w : V x // w ≠ 0}, (A t x).rayleighQuotient w
      let q : ℝ → M → ℝ := fun s y => -inner ℝ (A s y (v y)) (v y)
      let Q : ℝ → M → ℝ := fun s y =>
        max (-(⨅ w : {w : V y // w ≠ 0}, (A s y).rayleighQuotient w)) 0
      let ψ : ℝ → M → ℝ := fun s y => φ s y * r s y -
        (φ s y * q s y) * (Real.log (φ s y * q s y) + c s)
      let θ : ℝ → M → ℝ := fun s y => χ s y * r s y -
        (χ s y * Q s y) * (Real.log (χ s y * Q s y) + c s)
      cov v x = 0 ∧ (∀ᶠ y in 𝓝 x, ‖v y‖ = 1) ∧ A t x (v x) = ν • v x ∧
      ψ t x = θ t x ∧
      (∀ᶠ s in 𝓝[J] t, θ s x ≤ ψ s x) ∧
      (∀ᶠ y in 𝓝 x, θ t y ≤ ψ t y) := by
  let : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
  obtain ⟨v₀, hv₀, heig⟩ := exists_unit_minimum_eigenvector (A t x) hA hneg
  have horth : Orthonormal ℝ (fun _ : Fin 1 => v₀) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subsingleton.elim _ _
    simp only [hij, ↓reduceIte, real_inner_self_eq_norm_sq, hv₀, one_pow]
  obtain ⟨U, hU, hxU, vs, hvs, hvsx, hvscov⟩ :=
    exists_orthonormal_normal_sections cov hcov x (fun _ : Fin 1 => v₀) horth
  let v := vs 0
  let ν := ⨅ w : {w : V x // w ≠ 0}, (A t x).rayleighQuotient w
  let q : ℝ → M → ℝ := fun s y => -inner ℝ (A s y (v y)) (v y)
  let Q : ℝ → M → ℝ := fun s y =>
    max (-(⨅ w : {w : V y // w ≠ 0}, (A s y).rayleighQuotient w)) 0
  have hunit : ∀ᶠ y in 𝓝 x, ‖v y‖ = 1 := by
    filter_upwards [hU.mem_nhds hxU] with y hy
    exact (hvs y hy).norm_eq_one 0
  have hvx : v x = v₀ := hvsx 0
  have hvnorm : ‖v x‖ = 1 := by rw [hvx]; exact hv₀
  have heigen : A t x (v x) = ν • v x := by rw [hvx]; exact heig
  have hqx : q t x = -ν := by
    simp only [q, heigen, real_inner_smul_left, real_inner_self_eq_norm_sq, hvnorm,
      one_pow, mul_one]
  have hQx : Q t x = -ν := max_eq_left (neg_nonneg.mpr hneg.le)
  have hqtime : ContinuousWithinAt (fun s => q s x) J t :=
    ((hAt.clm_apply continuousWithinAt_const).inner continuousWithinAt_const).neg
  have hqspace : ContinuousAt (q t) x :=
    (((ContMDiff.clm_bundle_apply (b := id) (A t).contMDiff v.contMDiff).inner_bundle
      v.contMDiff).neg).continuous.continuousAt
  have hqbound : ∀ᶠ y in 𝓝 x, ∀ s, q s y ≤ Q s y := by
    filter_upwards [hunit] with y hy s
    have hvne : v y ≠ 0 := norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)
    have hray := (A s y).iInf_rayleighQuotient_le hvne
    have hquot : (A s y).rayleighQuotient (v y) = -q s y := by
      simp only [ContinuousLinearMap.rayleighQuotient,
        ContinuousLinearMap.reApplyInnerSelf_apply, hy, one_pow, div_one,
        RCLike.re_to_real, q, neg_neg]
    rw [hquot] at hray
    simpa only [q, Q, neg_neg] using (neg_le_neg hray).trans (le_max_left _ _)
  have htm : Tendsto (fun s : ℝ => (s, x)) (𝓝[J] t)
      (𝓝[J ×ˢ (Set.univ : Set M)] (t, x)) := by
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    exact Tendsto.prodMk tendsto_id tendsto_const_nhds
  have hxm : Tendsto (fun y : M => (t, y)) (𝓝 x)
      (𝓝[J ×ˢ (Set.univ : Set M)] (t, x)) := by
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    exact Tendsto.prodMk (tendsto_const_nhdsWithin ht) tendsto_id
  have hφpos : 0 < φ t x := hφeq.symm ▸ hχpos
  have hqpos : 0 < q t x := by rw [hqx]; exact neg_pos.mpr hneg
  have hsl : 0 < Real.log (φ t x * q t x) + c t + 1 := by
    rw [hφeq, hqx]
    exact hslope
  have hbd : r t x = q t x * (Real.log (φ t x * q t x) + c t) := by
    rw [hφeq, hqx]
    exact hboundary
  refine ⟨v, hvscov 0, hunit, heigen, ?_, ?_, ?_⟩
  · dsimp only
    rw [show -inner ℝ (A t x (v x)) (v x) = -ν from hqx,
      show max (-ν) 0 = -ν from hQx, hφeq]
  · exact eventually_cutoff_logarithmic_defect_le_of_support
      hrtime hqtime hφtime hctime hφpos hqpos hsl hbd
      (htm.eventually hφχ)
      (Eventually.of_forall (hqbound.self_of_nhds))
  · exact eventually_cutoff_logarithmic_defect_le_of_support
      hrspace hqspace hφspace continuousAt_const hφpos hqpos hsl hbd
      (hxm.eventually hφχ) (hqbound.mono fun _ h => h t)

end DifferentialGeometry.Analysis.Parabolic
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/LocalizedEigenvalue.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/DimensionThree/HamiltonIvey/EndomorphismReaction.lean ======
section


noncomputable section
open scoped BigOperators InnerProductSpace
namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

theorem hamilton_ivey_reaction_inner_ge_at_logarithmic_boundary
    (hdim : Module.finrank ℝ V = 3) (A : V →L[ℝ] V)
    (hA : A.toLinearMap.IsSymmetric) {v : V} {c : ℝ}
    (hunit : ‖v‖ = 1)
    (heigen : A v = (hA.eigenvalues hdim 2) • v)
    (hneg : (hA.eigenvalues hdim 2) < 0)
    (hboundary : LinearMap.trace ℝ V A.toLinearMap =
      (-(hA.eigenvalues hdim 2)) * (c - 1)) :
    (hA.eigenvalues hdim 2) ^ 2 ≤
      LinearMap.trace ℝ V (curvatureOperatorReactionEndomorphism3 A.toLinearMap) +
        c * inner ℝ (curvatureOperatorReactionEndomorphism3 A.toLinearMap v) v := by
  have h21 : hA.eigenvalues hdim 1 ≤ hA.eigenvalues hdim 0 :=
    hA.eigenvalues_antitone hdim (by decide : (0 : Fin 3) ≤ 1)
  have h32 : hA.eigenvalues hdim 2 ≤ hA.eigenvalues hdim 1 :=
    hA.eigenvalues_antitone hdim (by decide : (1 : Fin 3) ≤ 2)
  have hb : sectionalSum3 (hA.eigenvalues hdim 0) (hA.eigenvalues hdim 1)
      (hA.eigenvalues hdim 2) = (-hA.eigenvalues hdim 2) * (c - 1) := by
    rw [hA.trace_eq_sum_eigenvalues hdim] at hboundary
    simpa only [Fin.sum_univ_three, sectionalSum3, RCLike.ofReal_real_eq_id, id_eq] using hboundary
  have hcore := hamilton_ivey_reaction_ge_at_logarithmic_boundary h21 h32 hneg hb
  rw [trace_curvatureOperatorReactionEndomorphism3_eq_eigenvalues hdim A.toLinearMap hA,
    curvatureOperatorReactionEndomorphism3_apply_of_eigenvalues_last hdim A.toLinearMap hA heigen]
  simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, hunit, one_pow, mul_one]
  dsimp only [reactionSectionalSum3, reactionPinchHeight3,
    DifferentialGeometry.Dim3Reaction.sectionalReaction12,
    DifferentialGeometry.Dim3Reaction.sectionalReaction13,
    DifferentialGeometry.Dim3Reaction.sectionalReaction23] at hcore
  nlinarith only [hcore]

end DifferentialGeometry.Geometry.Curvature.DimensionThree
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/DimensionThree/HamiltonIvey/EndomorphismReaction.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Operator/Logarithmic.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Parabolic

open Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem parabolic_comp_of_eventually_differentiable
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (T : ℝ) (X : ℝ → (x : M) → TangentSpace I x)
    {φ : ℝ → ℝ} (u : ℝ → M → ℝ) (t : ℝ) (x : M)
    (hφ : ∀ᶠ z in 𝓝 (u t x), DifferentiableAt ℝ φ z)
    (hφ' : DifferentiableAt ℝ (deriv φ) (u t x))
    (hu_time : DifferentiableWithinAt ℝ (fun s => u s x) (Icc 0 T) t)
    (hu_space : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) y)
    (hu_grad : MDiffAt (T% fun y : M => gradientFun (I := I) (G.metric t) (u t) y) x) :
    parabolicOperatorWithDrift (I := I) G T X (fun s y => φ (u s y)) t x =
      deriv φ (u t x) * parabolicOperatorWithDrift (I := I) G T X u t x -
        deriv (deriv φ) (u t x) * (G.metric t).inner x
          (gradientAt (I := I) G t (u t) x) (gradientAt (I := I) G t (u t) x) := by
  have htime : derivWithin (fun s => φ (u s x)) (Icc 0 T) t =
      deriv φ (u t x) * derivWithin (fun s => u s x) (Icc 0 T) t := by
    have hcomp := derivWithin_comp (x := t)
      (h := fun s => u s x) (h₂ := φ) (s := Icc 0 T) (s' := Set.univ)
      hφ.self_of_nhds.differentiableWithinAt hu_time (Set.mapsTo_univ _ _)
    rw [derivWithin_univ] at hcomp
    exact hcomp
  have hlap := laplacian_comp_of_eventually_differentiable (I := I)
    (G.connection t) (G.metric t) hφ hφ' hu_space hu_grad
  have hgrad := gradientFun_comp (I := I) (G.metric t) hφ.self_of_nhds
    hu_space.self_of_nhds
  unfold parabolicOperatorWithDrift heatOperatorWithDrift laplacianAt driftTerm gradientAt
  rw [htime, hlap, hgrad]
  simp only [map_smul, smul_eq_mul]
  ring

theorem parabolic_log_at
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (T : ℝ) (X : ℝ → (x : M) → TangentSpace I x)
    (u : ℝ → M → ℝ) (t : ℝ) (x : M) (hu : u t x ≠ 0)
    (hu_time : DifferentiableWithinAt ℝ (fun s => u s x) (Icc 0 T) t)
    (hu_space : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) y)
    (hu_grad : MDiffAt (T% fun y : M => gradientFun (I := I) (G.metric t) (u t) y) x) :
    parabolicOperatorWithDrift (I := I) G T X (fun s y => Real.log (u s y)) t x =
      (u t x)⁻¹ * parabolicOperatorWithDrift (I := I) G T X u t x +
        (u t x ^ 2)⁻¹ * (G.metric t).inner x
          (gradientAt (I := I) G t (u t) x) (gradientAt (I := I) G t (u t) x) := by
  have hlog : ∀ᶠ z in 𝓝 (u t x), DifferentiableAt ℝ Real.log z := by
    filter_upwards [eventually_ne_nhds hu] with z hz
    exact Real.differentiableAt_log hz
  have hlog' : DifferentiableAt ℝ (deriv Real.log) (u t x) := by
    simpa only [Real.deriv_log'] using (differentiableAt_inv (𝕜 := ℝ) hu)
  rw [parabolic_comp_of_eventually_differentiable (I := I) G T X u t x hlog hlog'
    hu_time hu_space hu_grad]
  rw [Real.deriv_log', deriv_inv]
  simp only [sub_eq_add_neg, neg_mul, neg_neg]

theorem parabolic_mul_log_at
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (T : ℝ) (X : ℝ → (x : M) → TangentSpace I x)
    (u : ℝ → M → ℝ) (t : ℝ) (x : M) (hu : u t x ≠ 0)
    (hu_time : DifferentiableWithinAt ℝ (fun s => u s x) (Icc 0 T) t)
    (hu_space : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) y)
    (hu_grad : MDiffAt (T% fun y : M => gradientFun (I := I) (G.metric t) (u t) y) x) :
    parabolicOperatorWithDrift (I := I) G T X (fun s y => u s y * Real.log (u s y)) t x =
      (Real.log (u t x) + 1) * parabolicOperatorWithDrift (I := I) G T X u t x -
        (u t x)⁻¹ * (G.metric t).inner x
          (gradientAt (I := I) G t (u t) x) (gradientAt (I := I) G t (u t) x) := by
  have hφ : ∀ᶠ z in 𝓝 (u t x), DifferentiableAt ℝ (fun z => z * Real.log z) z := by
    filter_upwards [eventually_ne_nhds hu] with z hz
    exact (Real.hasDerivAt_mul_log hz).differentiableAt
  have heq : deriv (fun z => z * Real.log z) =ᶠ[𝓝 (u t x)] (fun z => Real.log z + 1) := by
    filter_upwards [eventually_ne_nhds hu] with z hz
    exact Real.deriv_mul_log hz
  have hφ' : DifferentiableAt ℝ (deriv (fun z => z * Real.log z)) (u t x) :=
    ((Real.differentiableAt_log hu).add_const 1).congr_of_eventuallyEq heq
  rw [parabolic_comp_of_eventually_differentiable G T X u t x hφ hφ'
    hu_time hu_space hu_grad, Real.deriv_mul_log hu]
  rw [show deriv (deriv (fun z => z * Real.log z)) (u t x) = (u t x)⁻¹ from
    Real.deriv2_mul_log (u t x)]

theorem parabolic_sub_mul_log_at
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (T : ℝ) (X : ℝ → (x : M) → TangentSpace I x)
    (u v : ℝ → M → ℝ) (t : ℝ) (x : M) (hv : v t x ≠ 0)
    (hu_time : DifferentiableWithinAt ℝ (fun s => u s x) (Icc 0 T) t)
    (hv_time : DifferentiableWithinAt ℝ (fun s => v s x) (Icc 0 T) t)
    (hu_space : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) y)
    (hv_space : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (v t) y)
    (hu_grad : MDiffAt (T% fun y : M => gradientFun (I := I) (G.metric t) (u t) y) x)
    (hv_grad : MDiffAt (T% fun y : M => gradientFun (I := I) (G.metric t) (v t) y) x) :
    parabolicOperatorWithDrift (I := I) G T X
        (fun s y => u s y - v s y * Real.log (v s y)) t x =
      parabolicOperatorWithDrift (I := I) G T X u t x -
        (Real.log (v t x) + 1) * parabolicOperatorWithDrift (I := I) G T X v t x +
          (v t x)⁻¹ * (G.metric t).inner x
            (gradientAt (I := I) G t (v t) x) (gradientAt (I := I) G t (v t) x) := by
  have hnear : ∀ᶠ y in 𝓝 x, v t y ≠ 0 :=
    hv_space.self_of_nhds.continuousAt.eventually_ne hv
  have hlogspace : ∀ᶠ y in 𝓝 x,
      MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z => v t z * Real.log (v t z)) y := by
    filter_upwards [hv_space, hnear] with y hy hne
    exact (Real.hasDerivAt_mul_log hne).differentiableAt.mdifferentiableAt.comp y hy
  have hloggrad : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (G.metric t) (fun z => v t z * Real.log (v t z)) y) x := by
    have hc : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => Real.log (v t y) + 1) x :=
      ((Real.differentiableAt_log hv).mdifferentiableAt.comp x
        hv_space.self_of_nhds).add mdifferentiableAt_const
    refine (hc.smul_section hv_grad).congr_of_eventuallyEq ?_
    filter_upwards [hv_space, hnear] with y hy hne
    apply congrArg (fun w => (⟨y, w⟩ : TotalSpace E (TangentSpace I : M → Type _)))
    rw [gradientFun_comp (I := I) (G.metric t)
      (Real.hasDerivAt_mul_log hne).differentiableAt hy, Real.deriv_mul_log hne]
    rfl
  have hlogtime : DifferentiableWithinAt ℝ
      (fun s => v s x * Real.log (v s x)) (Icc 0 T) t :=
    hv_time.mul (hv_time.log hv)
  rw [parabolic_sub_nhds (G := G) T X u (fun s y => v s y * Real.log (v s y)) t x
    hu_time hlogtime
    hu_space hlogspace hu_grad hloggrad,
    parabolic_mul_log_at G T X v t x hv hv_time hv_space hv_grad]
  ring

theorem parabolic_mul_log_add_time_at
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (T : ℝ) (X : ℝ → (x : M) → TangentSpace I x)
    (u : ℝ → M → ℝ) (c : ℝ → ℝ) (t : ℝ) (x : M) (hu : u t x ≠ 0)
    (hu_time : DifferentiableWithinAt ℝ (fun s => u s x) (Icc 0 T) t)
    (hc_time : DifferentiableWithinAt ℝ c (Icc 0 T) t)
    (hu_space : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) y)
    (hu_grad : MDiffAt (T% fun y : M => gradientFun (I := I) (G.metric t) (u t) y) x) :
    parabolicOperatorWithDrift (I := I) G T X
        (fun s y => u s y * (Real.log (u s y) + c s)) t x =
      (Real.log (u t x) + c t + 1) * parabolicOperatorWithDrift (I := I) G T X u t x +
        derivWithin c (Icc 0 T) t * u t x -
          (u t x)⁻¹ * (G.metric t).inner x
            (gradientAt (I := I) G t (u t) x) (gradientAt (I := I) G t (u t) x) := by
  let φ : ℝ → ℝ := fun z => z * (Real.log z + c t)
  have hderiv (z : ℝ) (hz : z ≠ 0) :
      HasDerivAt φ (Real.log z + c t + 1) z := by
    have h := (hasDerivAt_id z).mul ((Real.hasDerivAt_log hz).add_const (c t))
    simpa only [φ, id_eq, one_mul, mul_inv_cancel₀ hz] using! h
  have hφ : ∀ᶠ z in 𝓝 (u t x), DifferentiableAt ℝ φ z := by
    filter_upwards [eventually_ne_nhds hu] with z hz
    exact (hderiv z hz).differentiableAt
  have heq : deriv φ =ᶠ[𝓝 (u t x)] (fun z => Real.log z + c t + 1) := by
    filter_upwards [eventually_ne_nhds hu] with z hz
    exact (hderiv z hz).deriv
  have hφ' : DifferentiableAt ℝ (deriv φ) (u t x) :=
    (((Real.differentiableAt_log hu).add_const (c t)).add_const 1).congr_of_eventuallyEq heq
  have hsecond : deriv (deriv φ) (u t x) = (u t x)⁻¹ := by
    rw [heq.deriv_eq]
    exact (((Real.hasDerivAt_log hu).add_const (c t)).add_const 1).deriv
  have hstatic := parabolic_comp_of_eventually_differentiable G T X u t x hφ hφ'
    hu_time hu_space hu_grad
  rw [(hderiv _ hu).deriv, hsecond] at hstatic
  have hlogtime := hu_time.log hu
  have hdynt : DifferentiableWithinAt ℝ (fun s => Real.log (u s x) + c s) (Icc 0 T) t :=
    hlogtime.add hc_time
  have hfixt : DifferentiableWithinAt ℝ (fun s => Real.log (u s x) + c t) (Icc 0 T) t :=
    hlogtime.add_const (c t)
  have htime :
      derivWithin (fun s => u s x * (Real.log (u s x) + c s)) (Icc 0 T) t =
        derivWithin (fun s => φ (u s x)) (Icc 0 T) t +
          derivWithin c (Icc 0 T) t * u t x := by
    dsimp only [φ]
    rw [derivWithin_fun_mul hu_time hdynt,
      derivWithin_fun_mul hu_time hfixt,
      derivWithin_fun_add hlogtime hc_time,
      derivWithin_add_const (c t)]
    ring
  unfold parabolicOperatorWithDrift at hstatic ⊢
  rw [htime]
  dsimp only [φ] at hstatic
  linarith

theorem parabolic_sub_mul_log_add_time_at
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (T : ℝ) (X : ℝ → (x : M) → TangentSpace I x)
    (u v : ℝ → M → ℝ) (c : ℝ → ℝ) (t : ℝ) (x : M) (hv : v t x ≠ 0)
    (hu_time : DifferentiableWithinAt ℝ (fun s => u s x) (Icc 0 T) t)
    (hv_time : DifferentiableWithinAt ℝ (fun s => v s x) (Icc 0 T) t)
    (hc_time : DifferentiableWithinAt ℝ c (Icc 0 T) t)
    (hu_space : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) y)
    (hv_space : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (v t) y)
    (hu_grad : MDiffAt (T% fun y : M => gradientFun (I := I) (G.metric t) (u t) y) x)
    (hv_grad : MDiffAt (T% fun y : M => gradientFun (I := I) (G.metric t) (v t) y) x) :
    parabolicOperatorWithDrift (I := I) G T X
        (fun s y => u s y - v s y * (Real.log (v s y) + c s)) t x =
      parabolicOperatorWithDrift (I := I) G T X u t x -
        (Real.log (v t x) + c t + 1) * parabolicOperatorWithDrift (I := I) G T X v t x - derivWithin c (Icc 0 T) t * v t x +
          (v t x)⁻¹ * (G.metric t).inner x
            (gradientAt (I := I) G t (v t) x) (gradientAt (I := I) G t (v t) x) := by
  have hnear : ∀ᶠ y in 𝓝 x, v t y ≠ 0 :=
    hv_space.self_of_nhds.continuousAt.eventually_ne hv
  have hlogspace : ∀ᶠ y in 𝓝 x,
      MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z => v t z * (Real.log (v t z) + c t)) y := by
    filter_upwards [hv_space, hnear] with y hy hne
    exact hy.mul (((Real.differentiableAt_log hne).mdifferentiableAt.comp y hy).add
      mdifferentiableAt_const)
  have hloggrad : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (G.metric t) (fun z => v t z * (Real.log (v t z) + c t)) y) x := by
    have hc : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => Real.log (v t y) + c t + 1) x :=
      ((Real.differentiableAt_log hv).mdifferentiableAt.comp x
        hv_space.self_of_nhds).add mdifferentiableAt_const |>.add mdifferentiableAt_const
    refine (hc.smul_section hv_grad).congr_of_eventuallyEq ?_
    filter_upwards [hv_space, hnear] with y hy hne
    apply congrArg (fun w => (⟨y, w⟩ : TotalSpace E (TangentSpace I : M → Type _)))
    have hd : HasDerivAt (fun z : ℝ => z * (Real.log z + c t))
        (Real.log (v t y) + c t + 1) (v t y) := by
      simpa only [id_eq, one_mul, mul_inv_cancel₀ hne] using!
        (hasDerivAt_id (v t y)).mul ((Real.hasDerivAt_log hne).add_const (c t))
    rw [gradientFun_comp (I := I) (G.metric t) hd.differentiableAt hy, hd.deriv]
    rfl
  have hlogtime : DifferentiableWithinAt ℝ
      (fun s => v s x * (Real.log (v s x) + c s)) (Icc 0 T) t :=
    hv_time.mul ((hv_time.log hv).add hc_time)
  rw [parabolic_sub_nhds (G := G) T X u (fun s y => v s y * (Real.log (v s y) + c s)) t x
    hu_time hlogtime
    hu_space hlogspace hu_grad hloggrad,
    parabolic_mul_log_add_time_at G T X v c t x hv hv_time hc_time hv_space hv_grad]
  ring

end DifferentialGeometry.Analysis.Parabolic
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Operator/Logarithmic.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/LogarithmicBarrier.lean ======
section


noncomputable section

open Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem cutoff_logarithmic_reaction_bound_at_time_and_space_min
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (X : ℝ → (x : M) → TangentSpace I x)
    (r q φ : ℝ → M → ℝ) (c : ℝ → ℝ)
    {t : ℝ} (ht : 0 < t) (x : M) (hx : I.IsInteriorPoint x)
    (hrtime : DifferentiableWithinAt ℝ (fun s => r s x) (Icc 0 t) t)
    (hqtime : DifferentiableWithinAt ℝ (fun s => q s x) (Icc 0 t) t)
    (hφtime : DifferentiableWithinAt ℝ (fun s => φ s x) (Icc 0 t) t)
    (hctime : DifferentiableWithinAt ℝ c (Icc 0 t) t)
    (hrspace : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (r t) y)
    (hqspace : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (q t) y)
    (hφspace : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ t) y)
    (hrgrad : MDiffAt (T% fun y => gradientFun (I := I) (G.metric t) (r t) y) x)
    (hqgrad : MDiffAt (T% fun y => gradientFun (I := I) (G.metric t) (q t) y) x)
    (hφgrad : MDiffAt (T% fun y => gradientFun (I := I) (G.metric t) (φ t) y) x)
    (hφpos : 0 < φ t x) (hqpos : 0 < q t x)
    (hboundary : r t x = q t x * (Real.log (φ t x * q t x) + c t))
    (htimemin : IsLocalMinOn
      (fun s => φ s x * r s x - (φ s x * q s x) * (Real.log (φ s x * q s x) + c s))
      (Icc 0 t) t)
    (hspacemin : IsLocalMin
      (fun y => φ t y * r t y - (φ t y * q t y) * (Real.log (φ t y * q t y) + c t)) x)
    {κ δ ε : ℝ}
    (hreaction : κ * q t x ^ 2 ≤ parabolicOperatorWithDrift (I := I) G t X r t x -
      (Real.log (φ t x * q t x) + c t + 1) * parabolicOperatorWithDrift (I := I) G t X q t x)
    (hφpar : parabolicOperatorWithDrift (I := I) G t X φ t x ≤ δ)
    (hφsq : (G.metric t).inner x
      (gradientAt (I := I) G t (φ t) x) (gradientAt (I := I) G t (φ t) x) ≤ ε * φ t x) :
    κ * φ t x * q t x ≤ δ + 2 * ε + φ t x * derivWithin c (Icc 0 t) t := by
  let u : ℝ → M → ℝ := fun s y => φ s y * r s y
  let v : ℝ → M → ℝ := fun s y => φ s y * q s y
  let ψ : ℝ → M → ℝ := fun s y => u s y - v s y * (Real.log (v s y) + c s)
  have hu_time : DifferentiableWithinAt ℝ (fun s => u s x) (Icc 0 t) t := hφtime.mul hrtime
  have hv_time : DifferentiableWithinAt ℝ (fun s => v s x) (Icc 0 t) t := hφtime.mul hqtime
  have hu_space : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) y := by
    filter_upwards [hφspace, hrspace] with y hφy hry
    exact hφy.mul hry
  have hv_space : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (v t) y := by
    filter_upwards [hφspace, hqspace] with y hφy hqy
    exact hφy.mul hqy
  have hu_grad : MDiffAt (T% fun y => gradientFun (I := I) (G.metric t) (u t) y) x :=
    mdifferentiableAt_gradientFun_mul (G.metric t) hφspace hrspace hφgrad hrgrad
  have hv_grad : MDiffAt (T% fun y => gradientFun (I := I) (G.metric t) (v t) y) x :=
    mdifferentiableAt_gradientFun_mul (G.metric t) hφspace hqspace hφgrad hqgrad
  have hvpos : 0 < v t x := mul_pos hφpos hqpos
  have hvnear : ∀ᶠ y in 𝓝 x, v t y ≠ 0 :=
    hv_space.self_of_nhds.continuousAt.eventually_ne hvpos.ne'
  let l : M → ℝ := fun y => v t y * (Real.log (v t y) + c t)
  let b : ℝ := Real.log (v t x) + c t + 1
  have hldiff : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) l y := by
    filter_upwards [hv_space, hvnear] with y hyv hyne
    exact hyv.mul (((Real.differentiableAt_log hyne).mdifferentiableAt.comp y hyv).add
      mdifferentiableAt_const)
  have hderiv (z : ℝ) (hz : z ≠ 0) : HasDerivAt (fun w : ℝ => w * (Real.log w + c t))
      (Real.log z + c t + 1) z := by
    simpa only [id_eq, one_mul, mul_inv_cancel₀ hz] using!
      (hasDerivAt_id z).mul ((Real.hasDerivAt_log hz).add_const (c t))
  have hlgrad : MDiffAt (T% fun y => gradientFun (I := I) (G.metric t) l y) x := by
    have hcoeff : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => Real.log (v t y) + c t + 1) x :=
      ((Real.differentiableAt_log hvpos.ne').mdifferentiableAt.comp x
        hv_space.self_of_nhds).add mdifferentiableAt_const |>.add mdifferentiableAt_const
    refine (hcoeff.smul_section hv_grad).congr_of_eventuallyEq ?_
    filter_upwards [hv_space, hvnear] with y hyv hyne
    apply congrArg (fun w => (⟨y, w⟩ : TotalSpace E (TangentSpace I : M → Type _)))
    rw [gradientFun_comp (G.metric t) (hderiv _ hyne).differentiableAt hyv,
      (hderiv _ hyne).deriv]
    rfl
  have hψspace : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (ψ t) y := by
    filter_upwards [hu_space, hldiff] with y huy hly
    exact huy.sub hly
  have hψgrad : MDiffAt (T% fun y => gradientFun (I := I) (G.metric t) (ψ t) y) x := by
    refine (mdifferentiableAt_sub_section hu_grad hlgrad).congr_of_eventuallyEq ?_
    filter_upwards [hu_space, hldiff] with y huy hly
    exact congrArg (fun w => (⟨y, w⟩ : TotalSpace E (TangentSpace I : M → Type _)))
      (gradientFun_sub (G.metric t) huy hly)
  have hP : parabolicOperatorWithDrift (I := I) G t X ψ t x ≤ 0 :=
    derivWithin_sub_heatOperatorWithDrift_nonpos_at_time_and_space_min G X ht
      htimemin hspacemin hx hψspace hψgrad
  have hPeq := parabolic_sub_mul_log_add_time_at G t X u v c t x hvpos.ne'
    hu_time hv_time hctime hu_space hv_space hu_grad hv_grad
  change parabolicOperatorWithDrift (I := I) G t X ψ t x = _ at hPeq
  rw [parabolic_mul_nhds (G := G) t X φ r t x hφtime hrtime hφspace hrspace hφgrad hrgrad,
    parabolic_mul_nhds (G := G) t X φ q t x hφtime hqtime hφspace hqspace hφgrad hqgrad] at hPeq
  have hzero := gradientFun_eq_zero_at_spatial_min_of_isInteriorPoint
    (G.metric t) hspacemin hx hψspace.self_of_nhds
  rw [gradientFun_sub (G.metric t) hu_space.self_of_nhds hldiff.self_of_nhds,
    gradientFun_comp (G.metric t) (hderiv _ hvpos.ne').differentiableAt hv_space.self_of_nhds,
    (hderiv _ hvpos.ne').deriv,
    gradientFun_mul (G.metric t) hφspace.self_of_nhds hrspace.self_of_nhds,
    gradientFun_mul (G.metric t) hφspace.self_of_nhds hqspace.self_of_nhds] at hzero
  have hcross := congrArg (fun w => (G.metric t).inner x
    (gradientAt (I := I) G t (φ t) x) w) hzero
  simp only [map_sub, map_add, map_smul, map_zero, smul_eq_mul] at hcross
  let D := (G.metric t).inner x (gradientAt (I := I) G t (φ t) x)
    (gradientAt (I := I) G t (φ t) x)
  let N := (G.metric t).inner x (gradientAt (I := I) G t (v t) x)
    (gradientAt (I := I) G t (v t) x)
  have hN : 0 ≤ N := by
    rcases eq_or_ne (gradientAt (I := I) G t (v t) x) 0 with hzero | hne
    · dsimp only [N]
      rw [hzero]
      simp
    · exact ((G.metric t).pos x _ hne).le
  have hNscale : 0 ≤ φ t x * ((v t x)⁻¹ * N) :=
    mul_nonneg hφpos.le (mul_nonneg (inv_nonneg.mpr hvpos.le) hN)
  have hscaled := mul_le_mul_of_nonneg_left hreaction (sq_nonneg (φ t x))
  have hPscaled := mul_nonpos_of_nonneg_of_nonpos hφpos.le hP
  have hδ := mul_le_mul_of_nonneg_left hφpar (mul_pos hφpos hqpos).le
  have hε := mul_le_mul_of_nonneg_left hφsq (mul_pos (by norm_num : (0 : ℝ) < 2) hqpos).le
  have hbd : r t x = q t x * (b - 1) := by dsimp only [b, v]; linarith [hboundary]
  have hcross' : φ t x * (G.metric t).inner x
      (gradientAt (I := I) G t (φ t) x) (gradientAt (I := I) G t (r t) x) -
      b * φ t x * (G.metric t).inner x
        (gradientAt (I := I) G t (φ t) x) (gradientAt (I := I) G t (q t) x) = q t x * D := by
    change φ t x * _ + r t x * D - b * (φ t x * _ + q t x * D) = 0 at hcross
    simp only [gradientAt] at *
    rw [hbd] at hcross
    nlinarith only [hcross]
  have hcore : φ t x * q t x *
      (κ * φ t x * q t x - δ - 2 * ε - φ t x * derivWithin c (Icc 0 t) t) ≤ 0 := by
    change parabolicOperatorWithDrift (I := I) G t X ψ t x =
      φ t x * _ + r t x * _ - 2 * _ - b * (φ t x * _ + q t x * _ - 2 * _) -
      derivWithin c (Icc 0 t) t * (φ t x * q t x) + (v t x)⁻¹ * N at hPeq
    rw [hbd] at hPeq
    nlinarith [hscaled, hPscaled, hNscale, hδ, hε, hcross']
  have hcore' := nonpos_of_mul_nonpos_right hcore (mul_pos hφpos hqpos)
  linarith


end DifferentialGeometry.Analysis.Parabolic
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/LogarithmicBarrier.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/CurvatureOperatorLocalized.lean ======
section


noncomputable section

open Bundle CovariantDerivative Filter Set
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology InnerProductSpace

open DifferentialGeometry.Geometry.Curvature.DimensionThree
namespace DifferentialGeometry.Analysis.Parabolic

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

private theorem curvatureOperatorReactionEndomorphism3_apply_of_least_eigenvector
    (hdim : Module.finrank ℝ V = 3) (A : V →L[ℝ] V)
    (hA : A.toLinearMap.IsSymmetric) {v : V}
    (hv : A v = (⨅ w : {w : V // w ≠ 0}, A.rayleighQuotient w) • v) :
    curvatureOperatorReactionEndomorphism3 A.toLinearMap v =
      ((⨅ w : {w : V // w ≠ 0}, A.rayleighQuotient w) ^ 2 +
        hA.eigenvalues hdim 0 * hA.eigenvalues hdim 1) • v := by
  have hmin := hA.iInf_rayleighQuotient_eq_eigenvalues_last (n := 2) hdim
  have he : Fin.last 2 = (2 : Fin 3) := rfl
  rw [he] at hmin
  rw [hmin] at hv ⊢
  exact curvatureOperatorReactionEndomorphism3_apply_of_eigenvalues_last hdim A.toLinearMap hA hv

private theorem curvatureOperatorReactionEndomorphism3_inner_of_least_eigenvector
    (hdim : Module.finrank ℝ V = 3) (A : V →L[ℝ] V)
    (hA : A.toLinearMap.IsSymmetric) {v : V} (hunit : ‖v‖ = 1)
    (hv : A v = (⨅ w : {w : V // w ≠ 0}, A.rayleighQuotient w) • v) :
    inner ℝ (curvatureOperatorReactionEndomorphism3 A.toLinearMap v) v =
      (⨅ w : {w : V // w ≠ 0}, A.rayleighQuotient w) ^ 2 +
        hA.eigenvalues hdim 0 * hA.eigenvalues hdim 1 := by
  rw [curvatureOperatorReactionEndomorphism3_apply_of_least_eigenvector hdim A hA hv]
  simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, hunit, one_pow, mul_one]

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [T2Space M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

theorem cutoff_negative_minimum_eigenvalue_reaction_inequality_at_spacetime_max
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible)
    {t : ℝ} (ht : 0 < t)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M => V x →L[ℝ] V x)⟯)
    (x : M) (hx : I.IsInteriorPoint x)
    (X : ℝ → (y : M) → TangentSpace I y)
    (hGconn : G.connection t = LeviCivita (I := I) (G.metric t))
    (hdim : Module.finrank ℝ (V x) = 3)
    (hPDE : letI : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
      HasDerivWithinAt (fun s => A s x)
        (rawBundleEndomorphismConnLap (I := I) (G.metric t) cov (fun y => A t y) x +
          HomConnectionGen.homBundleCovariantDerivativeGen I M F V F V cov cov
            (fun y => A t y) x (X t x) +
          (curvatureOperatorReactionEndomorphism3 (A t x).toLinearMap).toContinuousLinearMap)
        (Icc 0 t) t)
    (hA : (A t x).toLinearMap.IsSymmetric)
    (hneg : (⨅ v : {v : V x // v ≠ 0}, (A t x).rayleighQuotient v) < 0)
    (χ φ : ℝ → M → ℝ)
    (hφχ : ∀ᶠ p in 𝓝[Icc 0 t ×ˢ (Set.univ : Set M)] (t, x),
      0 ≤ φ p.1 p.2 ∧ φ p.1 p.2 ≤ χ p.1 p.2)
    (hφeq : φ t x = χ t x)
    (hφtime : DifferentiableWithinAt ℝ (fun q => φ q x) (Icc 0 t) t)
    (hφspace : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ t) y)
    (hφgrad : MDiffAt (T% fun y : M => gradientFun (I := I) (G.metric t) (φ t) y) x)
    (hmax : IsLocalMaxOn (fun p : ℝ × M => χ p.1 p.2 *
      max (-(⨅ w : {w : V p.2 // w ≠ 0}, (A p.1 p.2).rayleighQuotient w)) 0)
      (Icc 0 t ×ˢ (Set.univ : Set M)) (t, x)) :
    letI : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
    let ν := ⨅ w : {w : V x // w ≠ 0}, (A t x).rayleighQuotient w
    φ t x ^ 2 * (ν ^ 2 + hA.eigenvalues hdim 0 * hA.eigenvalues hdim 1) +
      ν * φ t x * parabolicOperatorWithDrift (I := I) G t X φ t x +
      2 * ν * (G.metric t).inner x (gradientAt (I := I) G t (φ t) x)
        (gradientAt (I := I) G t (φ t) x) ≤ 0 := by
  let : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
  obtain ⟨v, _, hunit, heigen, hineq⟩ :=
    exists_cutoff_negative_minimum_eigenvalue_parabolic_inequality_at_spacetime_max
      (I := I) G cov hcov ht A x hx X hGconn hPDE.differentiableWithinAt hA hneg
      χ φ hφχ hφeq hφtime hφspace hφgrad hmax
  have hder := hPDE.derivWithin ((uniqueDiffOn_Icc ht).uniqueDiffWithinAt ⟨ht.le, le_rfl⟩)
  rw [hder] at hineq
  have hres :
      rawBundleEndomorphismConnLap (I := I) (G.metric t) cov (fun y => A t y) x +
          HomConnectionGen.homBundleCovariantDerivativeGen I M F V F V cov cov
            (fun y => A t y) x (X t x) +
          (curvatureOperatorReactionEndomorphism3 (A t x).toLinearMap).toContinuousLinearMap -
        rawBundleEndomorphismConnLap (I := I) (G.metric t) cov (fun y => A t y) x -
        HomConnectionGen.homBundleCovariantDerivativeGen I M F V F V cov cov
          (fun y => A t y) x (X t x) =
      (curvatureOperatorReactionEndomorphism3 (A t x).toLinearMap).toContinuousLinearMap := by
    abel
  rw [hres] at hineq
  have hreact := curvatureOperatorReactionEndomorphism3_inner_of_least_eigenvector
    hdim (A t x) hA hunit.self_of_nhds heigen
  change inner ℝ
    ((curvatureOperatorReactionEndomorphism3 (A t x).toLinearMap).toContinuousLinearMap
      (v x)) (v x) = _ at hreact
  rw [hreact] at hineq
  exact hineq


theorem hamilton_ivey_scalar_reaction_ge_at_logarithmic_boundary
    [BoundarylessManifold I M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible)
    {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M => V x →L[ℝ] V x)⟯)
    (v : Cₛ^∞⟮I; F, V⟯) (x : M)
    (X : ℝ → (y : M) → TangentSpace I y)
    (hGconn : G.connection t = LeviCivita (I := I) (G.metric t))
    (hdim : Module.finrank ℝ (V x) = 3)
    (hPDE : letI : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
      HasDerivWithinAt (fun s => A s x)
        (rawBundleEndomorphismConnLap (I := I) (G.metric t) cov (fun y => A t y) x +
          HomConnectionGen.homBundleCovariantDerivativeGen I M F V F V cov cov
            (fun y => A t y) x (X t x) +
          (curvatureOperatorReactionEndomorphism3 (A t x).toLinearMap).toContinuousLinearMap)
        (Icc 0 T) t)
    (hA : (A t x).toLinearMap.IsSymmetric)
    (heigen : A t x (v x) =
      (⨅ w : {w : V x // w ≠ 0}, (A t x).rayleighQuotient w) • v x)
    (hv : cov v x = 0) (hunit : ∀ᶠ y in 𝓝 x, ‖v y‖ = 1)
    (hneg : (⨅ w : {w : V x // w ≠ 0}, (A t x).rayleighQuotient w) < 0)
    {b : ℝ}
    (hboundary : LinearMap.trace ℝ (V x) (A t x).toLinearMap =
      (-(⨅ w : {w : V x // w ≠ 0}, (A t x).rayleighQuotient w)) * (b - 1)) :
    (⨅ w : {w : V x // w ≠ 0}, (A t x).rayleighQuotient w) ^ 2 ≤
      parabolicOperatorWithDrift (I := I) G T X
        (fun s y => LinearMap.trace ℝ (V y) (A s y).toLinearMap) t x -
      b * parabolicOperatorWithDrift (I := I) G T X
        (fun s y => -inner ℝ (A s y (v y)) (v y)) t x := by
  let : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
  let Q := (curvatureOperatorReactionEndomorphism3 (A t x).toLinearMap).toContinuousLinearMap
  have hder := hPDE.derivWithin ((uniqueDiffOn_Icc hT).uniqueDiffWithinAt ht)
  have hres : derivWithin (fun s => A s x) (Icc 0 T) t -
      rawBundleEndomorphismConnLap (I := I) (G.metric t) cov (fun y => A t y) x -
      HomConnectionGen.homBundleCovariantDerivativeGen I M F V F V cov cov
        (fun y => A t y) x (X t x) = Q := by
    rw [hder]
    change _ + _ + Q - _ - _ = Q
    abel
  have htrace := parabolicOperatorWithDrift_trace G cov hcov inferInstance hT ht A x X
    hGconn hPDE.differentiableWithinAt
  rw [hres] at htrace
  have hunit' : ∀ᶠ y in 𝓝 x, inner ℝ (v y) (v y) = 1 := by
    filter_upwards [hunit] with y hy
    simp only [real_inner_self_eq_norm_sq, hy, one_pow]
  have hinner := parabolicOperatorWithDrift_inner_endomorphism_apply_of_normal_eigenvector
    G cov hcov hT ht A v x BoundarylessManifold.isInteriorPoint X hGconn hPDE.differentiableWithinAt hA heigen hv hunit'
  rw [hres] at hinner
  have hutime : DifferentiableWithinAt ℝ
      (fun s => inner ℝ (A s x (v x)) (v x)) (Icc 0 T) t :=
    (hPDE.differentiableWithinAt.clm_apply (differentiableWithinAt_const (v x))).inner ℝ
      (differentiableWithinAt_const (v x))
  have huspace : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun y => inner ℝ (A t y (v y)) (v y)) :=
    (ContMDiff.clm_bundle_apply (b := id) (A t).contMDiff v.contMDiff).inner_bundle v.contMDiff
  have hnegP := parabolic_neg G T X (fun s y => inner ℝ (A s y (v y)) (v y)) t x hutime
    (fun y => huspace.mdifferentiableAt (by simp))
    ((gradientFun_smooth (G.metric t) huspace).mdifferentiableAt (by simp))
  rw [htrace, hnegP, hinner]
  have hmin : (⨅ w : {w : V x // w ≠ 0}, (A t x).rayleighQuotient w) =
      hA.eigenvalues hdim 2 := hA.iInf_rayleighQuotient_eq_eigenvalues_last (n := 2) hdim
  have halg := hamilton_ivey_reaction_inner_ge_at_logarithmic_boundary
    hdim (A t x) hA hunit.self_of_nhds
      (hmin ▸ heigen) (hmin ▸ hneg) (hmin ▸ hboundary)
  rw [← hmin] at halg
  change _ ≤ LinearMap.trace ℝ (V x) Q.toLinearMap + b * inner ℝ (Q (v x)) (v x) at halg
  linarith


theorem cutoff_hamilton_ivey_bound_at_time_and_space_min
    [BoundarylessManifold I M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible)
    {t : ℝ} (ht : 0 < t)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M => V x →L[ℝ] V x)⟯)
    (x : M) (X : ℝ → (y : M) → TangentSpace I y)
    (hGconn : G.connection t = LeviCivita (I := I) (G.metric t))
    (hdim : Module.finrank ℝ (V x) = 3)
    (hPDE : letI : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
      HasDerivWithinAt (fun s => A s x)
        (rawBundleEndomorphismConnLap (I := I) (G.metric t) cov (fun y => A t y) x +
          HomConnectionGen.homBundleCovariantDerivativeGen I M F V F V cov cov
            (fun y => A t y) x (X t x) +
          (curvatureOperatorReactionEndomorphism3 (A t x).toLinearMap).toContinuousLinearMap)
        (Icc 0 t) t)
    (hA : (A t x).toLinearMap.IsSymmetric)
    (hneg : (⨅ w : {w : V x // w ≠ 0}, (A t x).rayleighQuotient w) < 0)
    (χ φ : ℝ → M → ℝ) (c : ℝ → ℝ)
    (hφχ : ∀ᶠ p in 𝓝[Icc 0 t ×ˢ (Set.univ : Set M)] (t, x), φ p.1 p.2 ≤ χ p.1 p.2)
    (hφeq : φ t x = χ t x) (hχpos : 0 < χ t x)
    (hφtime : DifferentiableWithinAt ℝ (fun s => φ s x) (Icc 0 t) t)
    (hφspace : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ t) y)
    (hφgrad : MDiffAt (T% fun y => gradientFun (I := I) (G.metric t) (φ t) y) x)
    (hctime : DifferentiableWithinAt ℝ c (Icc 0 t) t)
    (hslope : 0 < Real.log (χ t x * (-(⨅ w : {w : V x // w ≠ 0},
      (A t x).rayleighQuotient w))) + c t + 1)
    (hboundary : LinearMap.trace ℝ (V x) (A t x).toLinearMap =
      (-(⨅ w : {w : V x // w ≠ 0}, (A t x).rayleighQuotient w)) *
        (Real.log (χ t x * (-(⨅ w : {w : V x // w ≠ 0},
          (A t x).rayleighQuotient w))) + c t))
    (htimemin : IsLocalMinOn (fun s =>
      χ s x * LinearMap.trace ℝ (V x) (A s x).toLinearMap -
      (χ s x * max (-(⨅ w : {w : V x // w ≠ 0}, (A s x).rayleighQuotient w)) 0) *
        (Real.log (χ s x * max (-(⨅ w : {w : V x // w ≠ 0},
          (A s x).rayleighQuotient w)) 0) + c s)) (Icc 0 t) t)
    (hspacemin : IsLocalMin (fun y =>
      χ t y * LinearMap.trace ℝ (V y) (A t y).toLinearMap -
      (χ t y * max (-(⨅ w : {w : V y // w ≠ 0}, (A t y).rayleighQuotient w)) 0) *
        (Real.log (χ t y * max (-(⨅ w : {w : V y // w ≠ 0},
          (A t y).rayleighQuotient w)) 0) + c t)) x)
    {δ ε : ℝ}
    (hφpar : parabolicOperatorWithDrift (I := I) G t X φ t x ≤ δ)
    (hφsq : (G.metric t).inner x
      (gradientAt (I := I) G t (φ t) x) (gradientAt (I := I) G t (φ t) x) ≤ ε * φ t x) :
    φ t x * (-(⨅ w : {w : V x // w ≠ 0}, (A t x).rayleighQuotient w)) ≤
      δ + 2 * ε + φ t x * derivWithin c (Icc 0 t) t := by
  let : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
  let r : ℝ → M → ℝ := fun s y => LinearMap.trace ℝ (V y) (A s y).toLinearMap
  let L₀ : (V x →L[ℝ] V x) →ₗ[ℝ] ℝ :=
    { toFun := fun B => LinearMap.trace ℝ (V x) B.toLinearMap
      map_add' := by intro B C; simp
      map_smul' := by intro a B; simp }
  let L : (V x →L[ℝ] V x) →L[ℝ] ℝ := L₀.toContinuousLinearMap
  have hrtime : DifferentiableWithinAt ℝ (fun s => r s x) (Icc 0 t) t :=
    (L.hasFDerivAt.comp_hasDerivWithinAt t hPDE).differentiableWithinAt
  have hrsmooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ (r t) :=
    contMDiff_linearMap_trace (fun y => A t y) (A t).contMDiff
  obtain ⟨v, hv, hunit, heigen, heq, hsuptime, hsupspace⟩ :=
    exists_cutoff_logarithmic_minimum_eigenvalue_upper_support cov hcov
      (show t ∈ Icc 0 t from ⟨ht.le, le_rfl⟩) A x hPDE.continuousWithinAt hA hneg r χ φ c
      hrtime.continuousWithinAt hrsmooth.continuous.continuousAt hφtime.continuousWithinAt
      hφspace.self_of_nhds.continuousAt hctime.continuousWithinAt hφχ hφeq hχpos hslope hboundary
  let q : ℝ → M → ℝ := fun s y => -inner ℝ (A s y (v y)) (v y)
  have hqeq : q t x = -(⨅ w : {w : V x // w ≠ 0}, (A t x).rayleighQuotient w) := by
    simp only [q, heigen, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hunit.self_of_nhds, one_pow, mul_one]
  have hqtime : DifferentiableWithinAt ℝ (fun s => q s x) (Icc 0 t) t :=
    ((hPDE.differentiableWithinAt.clm_apply (differentiableWithinAt_const (v x))).inner ℝ
      (differentiableWithinAt_const (v x))).neg
  have hqsmooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ (q t) :=
    ((ContMDiff.clm_bundle_apply (b := id) (A t).contMDiff v.contMDiff).inner_bundle v.contMDiff).neg
  have hφpos : 0 < φ t x := by rw [hφeq]; exact hχpos
  have hqpos : 0 < q t x := by rw [hqeq]; exact neg_pos.mpr hneg
  have hb : r t x = q t x * (Real.log (φ t x * q t x) + c t) := by
    rw [hqeq, hφeq]
    exact hboundary
  have htime : IsLocalMinOn
      (fun s => φ s x * r s x - (φ s x * q s x) * (Real.log (φ s x * q s x) + c s))
      (Icc 0 t) t := by
    filter_upwards [htimemin, hsuptime] with s hs hsup
    exact heq.trans_le (hs.trans hsup)
  have hspace : IsLocalMin
      (fun y => φ t y * r t y - (φ t y * q t y) * (Real.log (φ t y * q t y) + c t)) x := by
    filter_upwards [hspacemin, hsupspace] with y hy hsup
    exact heq.trans_le (hy.trans hsup)
  have hreact := hamilton_ivey_scalar_reaction_ge_at_logarithmic_boundary G cov hcov ht
    (show t ∈ Icc 0 t from ⟨ht.le, le_rfl⟩) A v x X hGconn hdim hPDE hA heigen hv hunit hneg
    (b := Real.log (φ t x * q t x) + c t + 1) (by rw [← hqeq]; dsimp only [r] at hb; linarith [hb])
  have hreaction : (1 : ℝ) * q t x ^ 2 ≤ parabolicOperatorWithDrift (I := I) G t X r t x -
      (Real.log (φ t x * q t x) + c t + 1) * parabolicOperatorWithDrift (I := I) G t X q t x := by
    change _ ≤ _ - _ * parabolicOperatorWithDrift (I := I) G t X q t x at hreact
    rw [hqeq] at hreact ⊢
    simpa only [one_mul, neg_sq] using hreact
  have hbound := cutoff_logarithmic_reaction_bound_at_time_and_space_min G X r q φ c ht x
    BoundarylessManifold.isInteriorPoint hrtime hqtime hφtime hctime
    (Eventually.of_forall fun y => hrsmooth.mdifferentiableAt (by simp))
    (Eventually.of_forall fun y => hqsmooth.mdifferentiableAt (by simp)) hφspace
    ((gradientFun_smooth (G.metric t) hrsmooth).mdifferentiableAt (by simp))
    ((gradientFun_smooth (G.metric t) hqsmooth).mdifferentiableAt (by simp)) hφgrad
    hφpos hqpos hb htime hspace hreaction hφpar hφsq
  simpa only [one_mul, hqeq] using hbound

end DifferentialGeometry.Analysis.Parabolic
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/CurvatureOperatorLocalized.lean ======
