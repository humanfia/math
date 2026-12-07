-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Elliptic/EndomorphismKernel.lean, DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/KernelTimeConstancy.lean, DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/KernelRigidity.lean, DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/PositiveSystem.lean, DifferentialGeometry/Analysis/Parabolic/CurvatureOperatorRank.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Connection.Laplacian.VectorBundle
import Submission.DG.Analysis.Spectral.LowerKyFan
import Submission.DG.Analysis.ODE.Flow.LinearODE.Solution
import Submission.DG.Bundle.ContinuousLinearMapSection.Spacetime
import Submission.DG.Bundle.SmoothSubbundle.Kernel
import Submission.DG.Analysis.Parabolic.MaximumPrinciple.RankSpreading
import Submission.DG.Geometry.Curvature.DimensionThree.CurvatureOperatorRankRigidity
import Submission.DG.Geometry.Connection.ChartFrame.RicciIdentitySmoothFrame
import Submission.DG.Geometry.Curvature.DimensionThree.CurvatureReactionRegularity
import Submission.DG.Geometry.Curvature.DimensionThree.CurvatureReactionPositivity
import Submission.DG.Bundle.HomNorm
import Submission.DG.Geometry.Metric.BundleContinuity
import Submission.DG.Analysis.Spectral.BundleLowerKyFan

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Elliptic/EndomorphismKernel.lean ======
section


noncomputable section

open Bundle CovariantDerivative
open scoped Manifold ContDiff BigOperators Topology InnerProductSpace

namespace DifferentialGeometry.Analysis.Elliptic

open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I 1 F V]

theorem kernel_isCovariantlyInvariant_of_laplacian_add_drift_nonpos_on_kernel
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible)
    (A : Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M => V x →L[ℝ] V x)⟯)
    (hA : ∀ x, (A x).IsPositive) (Z : ∀ x, TangentSpace I x)
    (hlap : ∀ x v, A x v = 0 →
      inner ℝ ((rawBundleEndomorphismConnLap g cov (fun y => A y) x +
        HomConnectionGen.homBundleCovariantDerivativeGen
          I M F V F V cov cov (fun y => A y) x (Z x)) v) v ≤ 0) :
    IsCovariantlyInvariantSubmoduleFamily cov (fun x => (A x).ker) := by
  let _ : ∀ x, FiniteDimensional ℝ (V x) :=
    fun x => VectorBundle.finiteDimensional ℝ F V x
  intro w U hU hw x hx Y
  have hwzero : ∀ y ∈ U, A y (w y) = 0 :=
    fun y hy => LinearMap.mem_ker.mp (hw y hy)
  have hidentity := inner_rawBundleEndomorphismConnLap_apply_of_eventually_mem_ker
    g cov hcov A (fun y => (hA y).toLinearMap.isSymmetric) w hU hx hwzero
  have hnonpos := hlap x (w x) (hwzero x hx)
  have hdrift :=
    HomConnectionGen.inner_homBundleCovariantDerivativeGen_apply_of_eventually_mem_ker
      cov A (fun y => (hA y).toLinearMap.isSymmetric) w hU hx hwzero (Z x)
  simp only [add_apply, inner_add_left, hidentity, hdrift, add_zero] at hnonpos
  let e : Fin (Module.finrank ℝ E) → TangentSpace I x :=
    fun i => smoothOrthoFrame (I := I) g x i x
  have hterm (i : Fin (Module.finrank ℝ E)) :
      0 ≤ inner ℝ (A x (cov (fun y => w y) x (e i))) (cov (fun y => w y) x (e i)) :=
    (hA x).inner_nonneg_left _
  have hsum : ∑ i, inner ℝ (A x (cov (fun y => w y) x (e i)))
      (cov (fun y => w y) x (e i)) = 0 := by
    apply le_antisymm
    · dsimp only [e]
      linarith
    · exact Finset.sum_nonneg fun i _ => hterm i
  have hall := (Fintype.sum_eq_zero_iff_of_nonneg hterm).mp hsum
  have hmain (i : Fin (Module.finrank ℝ E)) : cov (fun y => w y) x (e i) ∈ (A x).ker :=
    LinearMap.mem_ker.mpr (((hA x).toLinearMap.inner_apply_self_eq_zero_iff _).mp
      (congrFun hall i))
  by_cases hdim : Module.finrank ℝ E = 0
  · have hY : Y = 0 :=
      (finrank_zero_iff_forall_zero.mp (show
        Module.finrank ℝ (TangentSpace I x) = 0 by exact hdim)) Y
    rw [hY, map_zero]
    exact Submodule.zero_mem _
  let _ : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  let P : Submodule ℝ (TangentSpace I x) :=
    (A x).ker.comap (cov (fun y => w y) x).toLinearMap
  have he : ⊤ ≤ Submodule.span ℝ (Set.range e) :=
    (smoothOrtho_isLocal (I := I) g x).generating
      (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
  have hrange : Set.range e ⊆ P := by
    rintro Z ⟨i, rfl⟩
    exact hmain i
  exact (Submodule.span_le.mpr hrange) (he Submodule.mem_top)

end DifferentialGeometry.Analysis.Elliptic
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/EndomorphismKernel.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/KernelTimeConstancy.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Set
open scoped InnerProductSpace Manifold ContDiff Topology

theorem ContinuousLinearMap.ker_and_range_eq_on_Ioo_of_contDiffOn_spacetime_kernel_frame_deriv_annihilation
    {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle 1 F V I]
    {ι : Type*} [Finite ι]
    {A : ℝ → (x : M) → V x →L[ℝ] V x}
    {w : ι → (p : ℝ × M) → V p.2}
    {U : Set (ℝ × M)} (hU : IsOpen U)
    (hw : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) 1
      (fun p => TotalSpace.mk' F p (w i p) : ℝ × M →
        TotalSpace F ((ContMDiffMap.snd :
          C^1⟮𝓘(ℝ, ℝ).prod I, ℝ × M; I, M⟯) *ᵖ V)) U)
    {x : M} {a b : ℝ} (hslice : ∀ t ∈ Ioo a b, (t, x) ∈ U)
    (hA : ContDiffOn ℝ 1 (fun t => A t x) (Ioo a b))
    (hli : ∀ t ∈ Ioo a b, LinearIndependent ℝ (fun i => w i (t, x)))
    (hker : ∀ t ∈ Ioo a b,
      Submodule.span ℝ (Set.range fun i => w i (t, x)) = (A t x).ker)
    (hann : ∀ t ∈ Ioo a b, ∀ v, v ∈ (A t x).ker →
      deriv (fun q => A q x) t v = 0)
    (hsymm : ∀ t ∈ Ioo a b, (A t x).toLinearMap.IsSymmetric)
    {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    (A s x).ker = (A t x).ker ∧ (A s x).range = (A t x).range := by
  let _ := VectorBundle.finiteDimensional ℝ F V x
  apply ContinuousLinearMap.ker_and_range_eq_on_Ioo_of_contDiffOn_kernel_frame_deriv_annihilation
    (A := fun q => A q x) (w := fun i q => w i (q, x))
  · exact hA
  · intro i
    exact contDiffOn_fixed_spatial_of_contMDiffOn_pullback_section
      (I := I) (F := F) (V := V) (w := w i) hU (hw i) hslice
  · exact hli
  · exact hker
  · exact hann
  · exact hsymm
  · exact hs
  · exact ht

theorem ContinuousLinearMap.ker_and_range_eq_on_Ioo_of_contMDiffOn_constant_finrank_deriv_annihilation
    {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle 1 F V I]
    {A : ℝ → (x : M) → V x →L[ℝ] V x} {a b : ℝ}
    (hA_space : ContMDiffOnSpacetimeEndomorphism
      (I := I) (F := F) (V := V) (n := 1) A
      (Ioo a b ×ˢ (Set.univ : Set M)))
    (hA_time : ∀ x, ContDiffOn ℝ 1 (fun t => A t x) (Ioo a b))
    (k : ℕ) (hker_rank : ∀ t ∈ Ioo a b, ∀ x,
      Module.finrank ℝ (A t x).ker = k)
    (hann : ∀ t ∈ Ioo a b, ∀ x v, v ∈ (A t x).ker →
      deriv (fun q => A q x) t v = 0)
    (hsymm : ∀ t ∈ Ioo a b, ∀ x,
      (A t x).toLinearMap.IsSymmetric)
    {x : M} {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    (A s x).ker = (A t x).ker ∧ (A s x).range = (A t x).range := by
  let c : C^1⟮𝓘(ℝ, ℝ).prod I, ℝ × M; I, M⟯ := ContMDiffMap.snd
  let _ : TopologicalSpace (TotalSpace F (fun p : ℝ × M => V p.2)) := by
    change TopologicalSpace (TotalSpace F (c *ᵖ V)); infer_instance
  let _ : FiberBundle F (fun p : ℝ × M => V p.2) := by
    change FiberBundle F (c *ᵖ V); infer_instance
  let _ : VectorBundle ℝ F (fun p : ℝ × M => V p.2) := by
    change VectorBundle ℝ F (c *ᵖ V); infer_instance
  let _ : ContMDiffVectorBundle 1 F (fun p : ℝ × M => V p.2)
      (𝓘(ℝ, ℝ).prod I) := by
    change ContMDiffVectorBundle 1 F (c *ᵖ V) (𝓘(ℝ, ℝ).prod I); infer_instance
  have hA_space' : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F →L[ℝ] F)) 1
      (fun p => TotalSpace.mk' (F →L[ℝ] F) p (A p.1 p.2) :
        ℝ × M → TotalSpace (F →L[ℝ] F)
          (fun p => V p.2 →L[ℝ] V p.2))
      (Ioo a b ×ˢ (Set.univ : Set M)) := by
    simpa only [ContMDiffOnSpacetimeEndomorphism] using hA_space
  have hlocal : IsLocallyConstant (fun u : Ioo a b =>
      ((A u x).ker, (A u x).range)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro u
    obtain ⟨U, w, hU, huU, hUW, hw⟩ :=
      ContMDiffVectorSubbundle.exists_kernel_frameOn
        (I := 𝓘(ℝ, ℝ).prod I) (F₁ := F) (F₂ := F)
        (V₁ := fun p : ℝ × M => V p.2)
        (V₂ := fun p : ℝ × M => V p.2)
        (fun p : ℝ × M => A p.1 p.2)
        (Ioo a b ×ˢ (Set.univ : Set M))
        (isOpen_Ioo.prod isOpen_univ) hA_space' k
        (fun p hp => hker_rank p.1 hp.1 p.2)
        ((u : ℝ), x) ⟨u.property, Set.mem_univ x⟩
    have hpreimage_open : IsOpen ((fun q : ℝ => (q, x)) ⁻¹' U) :=
      hU.preimage (continuous_id.prodMk continuous_const)
    have hu_preimage : (u : ℝ) ∈ (fun q : ℝ => (q, x)) ⁻¹' U := huU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      (hpreimage_open.mem_nhds hu_preimage)
    have hinterval : Ioo ((u : ℝ) - ε) ((u : ℝ) + ε) ⊆
        (fun q : ℝ => (q, x)) ⁻¹' U := by
      simpa only [← Real.ball_eq_Ioo] using hball
    have hinterval_global : Ioo ((u : ℝ) - ε) ((u : ℝ) + ε) ⊆ Ioo a b := by
      intro q hq
      exact (hUW (hinterval hq)).1
    have hu_local : (u : ℝ) ∈ Ioo ((u : ℝ) - ε) ((u : ℝ) + ε) := by
      constructor <;> linarith
    have hbridge {q : ℝ}
        (hq : q ∈ Ioo ((u : ℝ) - ε) ((u : ℝ) + ε)) :
        (A q x).ker = (A u x).ker ∧ (A q x).range = (A u x).range := by
      apply ContinuousLinearMap.ker_and_range_eq_on_Ioo_of_contDiffOn_spacetime_kernel_frame_deriv_annihilation
        (I := I) (F := F) (V := V) (A := A) (w := w) hU
      · exact hw.contMDiffOn
      · exact hinterval
      · exact (hA_time x).mono hinterval_global
      · intro τ hτ
        exact hw.linearIndependent (hinterval hτ)
      · intro τ hτ
        exact hw.spans (hinterval hτ)
      · intro τ hτ v hv
        exact hann τ (hinterval_global hτ) x v hv
      · intro τ hτ
        exact hsymm τ (hinterval_global hτ) x
      · exact hq
      · exact hu_local
    have hlocal_nhds : Subtype.val ⁻¹'
        Ioo ((u : ℝ) - ε) ((u : ℝ) + ε) ∈ 𝓝 u :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds hu_local)
    filter_upwards [hlocal_nhds] with v hv
    exact Prod.ext (hbridge hv).1 (hbridge hv).2
  let hpre : PreconnectedSpace (Ioo a b) :=
    Subtype.preconnectedSpace isPreconnected_Ioo
  have hpair := hlocal.apply_eq_of_isPreconnected
    (@isPreconnected_univ _ _ hpre)
    (x := ⟨s, hs⟩) (y := ⟨t, ht⟩) trivial trivial
  exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/KernelTimeConstancy.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/KernelRigidity.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle CovariantDerivative Filter
open scoped Manifold ContDiff Topology InnerProductSpace BigOperators

namespace PositiveSystem

open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I 1 F V]

private theorem kernel_covariantDerivatives_mem_and_reaction_inner_eq_zero
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M => V x →L[ℝ] V x)⟯)
    {t : ℝ} {x : M}
    (hA : ∀ y, (A t y : V y →ₗ[ℝ] V y).IsSymmetric)
    (hApos : (A t x).IsPositive)
    (Z : TangentSpace I x) (w : Cₛ^∞⟮I; F, V⟯)
    (B : V x →L[ℝ] V x) (hB : 0 ≤ inner ℝ (B (w x)) (w x))
    {U : Set M} (hU : IsOpen U) (hxU : x ∈ U)
    (hw : ∀ y ∈ U, A t y (w y) = 0)
    (htime : inner ℝ (deriv (fun s => A s x) t (w x)) (w x) = 0)
    (hevolution :
      deriv (fun s => A s x) t =
        rawBundleEndomorphismConnLap (I := I) g cov (fun y => A t y) x +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V cov cov (fun y => A t y) x Z + B) :
    (∀ i : Fin (Module.finrank ℝ E),
      cov (fun y => w y) x (smoothOrthoFrame (I := I) g x i x) ∈
        (A t x).ker) ∧
      inner ℝ (B (w x)) (w x) = 0 := by
  have hdrift :
      inner ℝ
          ((HomConnectionGen.homBundleCovariantDerivativeGen
              I M F V F V cov cov (fun y => A t y) x Z) (w x))
          (w x) = 0 :=
    HomConnectionGen.inner_homBundleCovariantDerivativeGen_apply_of_eventually_mem_ker
      cov (A t) hA w hU hxU hw Z
  have hlap :=
    inner_rawBundleEndomorphismConnLap_apply_of_eventually_mem_ker
      g cov hcov (A t) hA w hU hxU hw
  have heval := congrArg
    (fun Q : V x →L[ℝ] V x => inner ℝ (Q (w x)) (w x)) hevolution
  simp only [add_apply, inner_add_left] at heval
  rw [htime, hlap, hdrift] at heval
  simp only [add_zero] at heval
  have hidentity :
      2 * ∑ i : Fin (Module.finrank ℝ E),
          inner ℝ
            (A t x (cov (fun y => w y) x
              (smoothOrthoFrame (I := I) g x i x)))
            (cov (fun y => w y) x
              (smoothOrthoFrame (I := I) g x i x)) +
        inner ℝ (B (w x)) (w x) = 0 := by
    linarith
  exact kernel_derivatives_mem_and_reaction_inner_eq_zero
    hApos
    (fun i => cov (fun y => w y) x
      (smoothOrthoFrame (I := I) g x i x))
    (w x) hB hidentity

theorem kernel_isCovariantlyInvariant_of_deriv_inner_eq_zero
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M => V x →L[ℝ] V x)⟯)
    {t : ℝ}
    (hApos : ∀ x, (A t x).IsPositive)
    (Z : ∀ x, TangentSpace I x) (B : ∀ x, V x →L[ℝ] V x)
    (htime : ∀ x v, A t x v = 0 →
      inner ℝ (deriv (fun s => A s x) t v) v = 0)
    (hB : ∀ x v, A t x v = 0 → 0 ≤ inner ℝ (B x v) v)
    (hevolution : ∀ x,
      deriv (fun s => A s x) t =
        rawBundleEndomorphismConnLap (I := I) g cov (fun y => A t y) x +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V cov cov (fun y => A t y) x (Z x) + B x) :
    IsCovariantlyInvariantSubmoduleFamily cov (fun x => (A t x).ker) := by
  apply DifferentialGeometry.Analysis.Elliptic.kernel_isCovariantlyInvariant_of_laplacian_add_drift_nonpos_on_kernel
    g cov hcov (A t) hApos Z
  intro x v hv
  have heval := congrArg (fun Q : V x →L[ℝ] V x => inner ℝ (Q v) v) (hevolution x)
  simp only [add_apply, inner_add_left] at heval
  rw [htime x v hv] at heval
  have hn := hB x v hv
  simp only [add_apply, inner_add_left]
  linarith

theorem local_kernel_section_covariantDerivative_mem_and_reaction_inner_eq_zero
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M => V x →L[ℝ] V x)⟯)
    {t : ℝ} {x : M}
    (hA : ∀ y, (A t y : V y →ₗ[ℝ] V y).IsSymmetric)
    (hApos : (A t x).IsPositive)
    (Z : TangentSpace I x) (B : V x →L[ℝ] V x)
    (w : (p : ℝ × M) → V p.2) {U : Set (ℝ × M)}
    (hU : IsOpen U) (htxU : (t, x) ∈ U)
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) ∞
      (fun p => TotalSpace.mk' F p (w p) : ℝ × M →
        TotalSpace F ((ContMDiffMap.snd :
          C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; I, M⟯) *ᵖ V)) U)
    (hwker : ∀ p ∈ U, A p.1 p.2 (w p) = 0)
    (hAt : DifferentiableAt ℝ (fun s => A s x) t)
    (hB : 0 ≤ inner ℝ (B (w (t, x))) (w (t, x)))
    (hevolution :
      deriv (fun s => A s x) t =
        rawBundleEndomorphismConnLap (I := I) g cov (fun y => A t y) x +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V cov cov (fun y => A t y) x Z + B) :
    (∀ Y : TangentSpace I x,
      cov (fun y => w (t, y)) x Y ∈ (A t x).ker) ∧
      inner ℝ (B (w (t, x))) (w (t, x)) = 0 := by
  let S : Set M := (fun y : M => (t, y)) ⁻¹' U
  have hS : IsOpen S := hU.preimage (continuous_const.prodMk continuous_id)
  have hxS : x ∈ S := htxU
  have hwslice : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => TotalSpace.mk' F y (w (t, y))) S :=
    contMDiffOn_fixed_time_of_contMDiffOn_pullback_section hw
      (fun y hy => hy)
  obtain ⟨w', hw'⟩ := exists_contMDiffSection_eqOn_nhd
    (I := I) (F := F) (V := V) (n := (⊤ : ℕ∞))
    (s := fun _ : Unit => fun y => w (t, y))
    (u := S) (fun _ => hwslice) hS hxS
  let w₀ : Cₛ^∞⟮I; F, V⟯ := w' ()
  have hw₀eq : ∀ᶠ y in 𝓝 x, w₀ y = w (t, y) := by
    filter_upwards [hw'] with y hy
    exact hy ()
  obtain ⟨O, hOSub, hO, hxO⟩ := mem_nhds_iff.mp hw₀eq
  let W := O ∩ S
  have hW : IsOpen W := hO.inter hS
  have hxW : x ∈ W := ⟨hxO, hxS⟩
  have hw₀ker : ∀ y ∈ W, A t y (w₀ y) = 0 := by
    intro y hy
    rw [hOSub hy.1]
    exact hwker (t, y) hy.2
  let J : Set ℝ := (fun s : ℝ => (s, x)) ⁻¹' U
  have hJ : IsOpen J := hU.preimage (continuous_id.prodMk continuous_const)
  have htJ : t ∈ J := htxU
  have hwtime : ContDiffOn ℝ ∞ (fun s : ℝ => (show V x from w (s, x))) J :=
    contDiffOn_fixed_spatial_of_contMDiffOn_pullback_section hU hw
      (fun s hs => hs)
  have hv : DifferentiableAt ℝ (fun s : ℝ => (show V x from w (s, x))) t :=
    (hwtime.contDiffAt (hJ.mem_nhds htJ)).differentiableAt (by simp)
  have hvker : ∀ᶠ s in 𝓝 t, A s x (w (s, x)) = 0 := by
    filter_upwards [hJ.mem_nhds htJ] with s hs
    exact hwker (s, x) hs
  have hv_eq : w (t, x) = w₀ x := (hw₀eq.self_of_nhds).symm
  have hB' : 0 ≤ inner ℝ (B (w₀ x)) (w₀ x) := by
    rwa [← hv_eq]
  have htime := inner_deriv_apply_eq_zero_of_eventually_mem_ker
    hAt hv hvker (hA x)
  rw [hv_eq] at htime
  have hmain := kernel_covariantDerivatives_mem_and_reaction_inner_eq_zero
    g cov hcov A hA hApos Z w₀ B hB' hW hxW hw₀ker htime hevolution
  have hcovEq : cov (fun y => w₀ y) x = cov (fun y => w (t, y)) x := by
    have hlocalDiff : MDiffAt (T% fun y : M => w (t, y)) x :=
      ((hwslice x hxS).contMDiffAt (hS.mem_nhds hxS)).mdifferentiableAt (by simp)
    exact cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      w₀.mdifferentiableAt hlocalDiff Filter.univ_mem hw₀eq
  constructor
  · intro Y
    by_cases hdim : Module.finrank ℝ E = 0
    · have hY : Y = 0 :=
        (finrank_zero_iff_forall_zero.mp (show
          Module.finrank ℝ (TangentSpace I x) = 0 by exact hdim)) Y
      rw [hY, map_zero]
      exact Submodule.zero_mem _
    let _ : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
    let e : Fin (Module.finrank ℝ E) → TangentSpace I x :=
      fun i => smoothOrthoFrame (I := I) g x i x
    let P : Submodule ℝ (TangentSpace I x) :=
      (A t x).ker.comap (cov (fun y => w (t, y)) x).toLinearMap
    have he : ⊤ ≤ Submodule.span ℝ (Set.range e) :=
      (smoothOrtho_isLocal (I := I) g x).generating
        (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
    have hrange : Set.range e ⊆ P := by
      intro Z hZ
      obtain ⟨i, rfl⟩ := hZ
      change cov (fun y => w (t, y)) x (e i) ∈ (A t x).ker
      rw [← hcovEq]
      exact hmain.1 i
    have hspan : Submodule.span ℝ (Set.range e) ≤ P :=
      Submodule.span_le.mpr hrange
    exact hspan (he Submodule.mem_top)
  · simpa only [hv_eq] using hmain.2

private theorem exists_local_kernel_frame_covariantDerivative_mem_and_reaction_inner_eq_zero
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M => V x →L[ℝ] V x)⟯)
    {W : Set (ℝ × M)} (hW : IsOpen W)
    (hAspace : ContMDiffOnSpacetimeEndomorphism
      (I := I) (F := F) (V := V) (n := ∞)
      (fun t x => A t x) W)
    (k : ℕ) (hker : ∀ p ∈ W, Module.finrank ℝ (A p.1 p.2).ker = k)
    {t : ℝ} {x : M} (htxW : (t, x) ∈ W)
    (hA : ∀ y, (A t y : V y →ₗ[ℝ] V y).IsSymmetric)
    (hApos : (A t x).IsPositive)
    (Z : TangentSpace I x) (B : V x →L[ℝ] V x)
    (hAt : DifferentiableAt ℝ (fun s => A s x) t)
    (hB : ∀ v, A t x v = 0 → 0 ≤ inner ℝ (B v) v)
    (hevolution :
      deriv (fun s => A s x) t =
        rawBundleEndomorphismConnLap (I := I) g cov (fun y => A t y) x +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V cov cov (fun y => A t y) x Z + B) :
    ∃ (U : Set (ℝ × M)) (w : Fin k → (p : ℝ × M) → V p.2),
      IsOpen U ∧ (t, x) ∈ U ∧ U ⊆ W ∧
      (∀ p ∈ U, LinearIndependent ℝ (w · p)) ∧
      (∀ p ∈ U,
        Submodule.span ℝ (Set.range (w · p)) = (A p.1 p.2).ker) ∧
      (∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I)
        ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) ∞
        (fun p => TotalSpace.mk' F p (w i p) : ℝ × M →
          TotalSpace F ((ContMDiffMap.snd :
            C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; I, M⟯) *ᵖ V)) U) ∧
      ∀ i,
        (∀ Y : TangentSpace I x,
          cov (fun y => w i (t, y)) x Y ∈ (A t x).ker) ∧
        inner ℝ (B (w i (t, x))) (w i (t, x)) = 0 := by
  let c : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; I, M⟯ := ContMDiffMap.snd
  let _ : TopologicalSpace (TotalSpace F (fun p : ℝ × M => V p.2)) := by
    change TopologicalSpace (TotalSpace F (c *ᵖ V)); infer_instance
  let _ : FiberBundle F (fun p : ℝ × M => V p.2) := by
    change FiberBundle F (c *ᵖ V); infer_instance
  let _ : VectorBundle ℝ F (fun p : ℝ × M => V p.2) := by
    change VectorBundle ℝ F (c *ᵖ V); infer_instance
  let _ : ContMDiffVectorBundle ∞ F (fun p : ℝ × M => V p.2)
      (𝓘(ℝ, ℝ).prod I) := by
    change ContMDiffVectorBundle ∞ F (c *ᵖ V) (𝓘(ℝ, ℝ).prod I); infer_instance
  have hAspace' : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun p => TotalSpace.mk' (F →L[ℝ] F) p (A p.1 p.2) :
        ℝ × M → TotalSpace (F →L[ℝ] F)
          (fun p => V p.2 →L[ℝ] V p.2)) W := by
    simpa only [ContMDiffOnSpacetimeEndomorphism] using hAspace
  obtain ⟨U, w, hU, htxU, hUW, hw⟩ :=
    ContMDiffVectorSubbundle.exists_kernel_frameOn
      (I := 𝓘(ℝ, ℝ).prod I) (F₁ := F) (F₂ := F)
      (V₁ := fun p : ℝ × M => V p.2)
      (V₂ := fun p : ℝ × M => V p.2)
      (fun p : ℝ × M => A p.1 p.2) W hW hAspace' k hker
      (t, x) htxW
  refine ⟨U, w, hU, htxU, hUW, ?_, ?_, ?_, ?_⟩
  · exact fun p hp => hw.linearIndependent hp
  · exact fun p hp => hw.spans hp
  · exact hw.contMDiffOn
  · intro i
    have hwker : ∀ p ∈ U, A p.1 p.2 (w i p) = 0 := by
      intro p hp
      apply LinearMap.mem_ker.mp
      rw [← hw.spans hp]
      exact Submodule.subset_span (Set.mem_range_self i)
    exact local_kernel_section_covariantDerivative_mem_and_reaction_inner_eq_zero
      g cov hcov A hA hApos Z B (w i) hU htxU (hw.contMDiffOn i)
      hwker hAt (hB _ (hwker (t, x) htxU)) hevolution

theorem kernel_reaction_inner_eq_zero_of_constant_rank
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M => V x →L[ℝ] V x)⟯)
    {W : Set (ℝ × M)} (hW : IsOpen W)
    (hAspace : ContMDiffOnSpacetimeEndomorphism
      (I := I) (F := F) (V := V) (n := ∞)
      (fun t x => A t x) W)
    (k : ℕ) (hker : ∀ p ∈ W, Module.finrank ℝ (A p.1 p.2).ker = k)
    {t : ℝ} {x : M} (htxW : (t, x) ∈ W)
    (hA : ∀ y, (A t y : V y →ₗ[ℝ] V y).IsSymmetric)
    (hApos : (A t x).IsPositive)
    (Z : TangentSpace I x) (B : V x →L[ℝ] V x)
    (hAt : DifferentiableAt ℝ (fun s => A s x) t)
    (hB : ∀ v, A t x v = 0 → 0 ≤ inner ℝ (B v) v)
    (hevolution :
      deriv (fun s => A s x) t =
        rawBundleEndomorphismConnLap (I := I) g cov (fun y => A t y) x +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V cov cov (fun y => A t y) x Z + B) :
    ∀ v, A t x v = 0 → inner ℝ (B v) v = 0 := by
  let c : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; I, M⟯ := ContMDiffMap.snd
  let _ : TopologicalSpace (TotalSpace F (fun p : ℝ × M => V p.2)) := by
    change TopologicalSpace (TotalSpace F (c *ᵖ V)); infer_instance
  let _ : FiberBundle F (fun p : ℝ × M => V p.2) := by
    change FiberBundle F (c *ᵖ V); infer_instance
  let _ : VectorBundle ℝ F (fun p : ℝ × M => V p.2) := by
    change VectorBundle ℝ F (c *ᵖ V); infer_instance
  let _ : ContMDiffVectorBundle ∞ F (fun p : ℝ × M => V p.2)
      (𝓘(ℝ, ℝ).prod I) := by
    change ContMDiffVectorBundle ∞ F (c *ᵖ V) (𝓘(ℝ, ℝ).prod I); infer_instance
  obtain ⟨U, w, hU, htxU, _, _, hwspan, hwsmooth, _⟩ :=
    exists_local_kernel_frame_covariantDerivative_mem_and_reaction_inner_eq_zero
      g cov hcov A hW hAspace k hker htxW hA hApos Z B hAt hB hevolution
  intro v hv
  have hvspan : v ∈ Submodule.span ℝ (Set.range (w · (t, x))) := by
    rw [hwspan (t, x) htxU]
    exact LinearMap.mem_ker.mpr hv
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hvspan
  let z : (p : ℝ × M) → V p.2 := fun p => ∑ i, a i • w i p
  have hzsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) ∞
      (fun p => TotalSpace.mk' F p (z p) : ℝ × M →
        TotalSpace F (fun p : ℝ × M => V p.2)) U := by
    refine ContMDiffOn.sum_section (V := fun p : ℝ × M => V p.2)
      (s := Finset.univ) ?_
    intro i hi
    have hwi : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
        ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) ∞
        (fun p => TotalSpace.mk' F p (w i p) : ℝ × M →
          TotalSpace F (fun p : ℝ × M => V p.2)) U := hwsmooth i
    exact hwi.const_smul_section
  have hzker : ∀ p ∈ U, A p.1 p.2 (z p) = 0 := by
    intro p hp
    change A p.1 p.2 (∑ i, a i • w i p) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [map_smul]
    have hiKer : w i p ∈ (A p.1 p.2).ker := by
      rw [← hwspan p hp]
      exact Submodule.subset_span (Set.mem_range_self i)
    have hiZero := LinearMap.mem_ker.mp hiKer
    change A p.1 p.2 (w i p) = 0 at hiZero
    rw [hiZero, smul_zero]
  have hzpoint : z (t, x) = v := ha
  have hzrigid :=
    local_kernel_section_covariantDerivative_mem_and_reaction_inner_eq_zero
      g cov hcov A hA hApos Z B z hU htxU hzsmooth hzker hAt
      (hB _ (hzker (t, x) htxU)) hevolution
  simpa only [hzpoint] using hzrigid.2

theorem kernel_isCovariantlyInvariant_of_constant_rank
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M => V x →L[ℝ] V x)⟯)
    {W : Set (ℝ × M)} (hW : IsOpen W)
    (hAspace : ContMDiffOnSpacetimeEndomorphism
      (I := I) (F := F) (V := V) (n := ∞)
      (fun t x => A t x) W)
    (k : ℕ) (hker : ∀ p ∈ W, Module.finrank ℝ (A p.1 p.2).ker = k)
    {t : ℝ} (htW : ∀ x, (t, x) ∈ W)
    (hA : ∀ x, (A t x : V x →ₗ[ℝ] V x).IsSymmetric)
    (hApos : ∀ x, (A t x).IsPositive)
    (Z : ∀ x, TangentSpace I x) (B : ∀ x, V x →L[ℝ] V x)
    (hAt : ∀ x, DifferentiableAt ℝ (fun s => A s x) t)
    (hB : ∀ x v, A t x v = 0 → 0 ≤ inner ℝ (B x v) v)
    (hevolution : ∀ x,
      deriv (fun s => A s x) t =
        rawBundleEndomorphismConnLap (I := I) g cov (fun y => A t y) x +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V cov cov (fun y => A t y) x (Z x) + B x) :
    IsCovariantlyInvariantSubmoduleFamily cov (fun x => (A t x).ker) := by
  have hderivKer : ∀ (x : M) (Y : TangentSpace I x) (v : V x),
      v ∈ (A t x).ker →
        (HomConnectionGen.homBundleCovariantDerivativeGen
          I M F V F V cov cov (fun y => A t y) x Y) v = 0 := by
    intro x Y v hv
    obtain ⟨U, w, hU, htxU, _, _, hwspan, hwsmooth, hwderiv⟩ :=
      exists_local_kernel_frame_covariantDerivative_mem_and_reaction_inner_eq_zero
        g cov hcov A hW hAspace k hker (htW x) hA (hApos x)
          (Z x) (B x) (hAt x) (hB x) (hevolution x)
    have hvspan : v ∈ Submodule.span ℝ (Set.range (w · (t, x))) := by
      rw [hwspan (t, x) htxU]
      exact hv
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hvspan
    rw [← ha, map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [map_smul]
    suffices (HomConnectionGen.homBundleCovariantDerivativeGen
        I M F V F V cov cov (fun y => A t y) x Y) (w i (t, x)) = 0 by
      rw [this, smul_zero]
    let S : Set M := (fun y : M => (t, y)) ⁻¹' U
    have hS : IsOpen S := hU.preimage (continuous_const.prodMk continuous_id)
    have hxS : x ∈ S := htxU
    have hwslice : ContMDiffOn I (I.prod (modelWithCornersSelf ℝ F)) ∞
        (fun y => TotalSpace.mk' F y (w i (t, y))) S :=
      contMDiffOn_fixed_time_of_contMDiffOn_pullback_section (hwsmooth i)
        (fun y hy => hy)
    obtain ⟨w', hw'⟩ := exists_contMDiffSection_eqOn_nhd
      (I := I) (F := F) (V := V) (n := (⊤ : ℕ∞))
      (s := fun _ : Unit => fun y => w i (t, y))
      (u := S) (fun _ => hwslice) hS hxS
    let w₀ : Cₛ^∞⟮I; F, V⟯ := w' ()
    have hw₀eq : ∀ᶠ y in nhds x, w₀ y = w i (t, y) := by
      filter_upwards [hw'] with y hy
      exact hy ()
    obtain ⟨O, hOSub, hO, hxO⟩ := mem_nhds_iff.mp hw₀eq
    let Q := O ∩ S
    have hQ : IsOpen Q := hO.inter hS
    have hxQ : x ∈ Q := ⟨hxO, hxS⟩
    have hw₀ker : ∀ y ∈ Q, A t y (w₀ y) = 0 := by
      intro y hy
      rw [hOSub hy.1]
      apply LinearMap.mem_ker.mp
      rw [← hwspan (t, y) hy.2]
      exact Submodule.subset_span (Set.mem_range_self i)
    have hcovEq : cov (fun y => w₀ y) x = cov (fun y => w i (t, y)) x := by
      have hlocalDiff : MDiffAt (T% fun y : M => w i (t, y)) x :=
        ((hwslice x hxS).contMDiffAt (hS.mem_nhds hxS)).mdifferentiableAt (by simp)
      exact cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        w₀.mdifferentiableAt hlocalDiff Filter.univ_mem hw₀eq
    have happly :=
      HomConnectionGen.homBundleCovariantDerivativeGen_apply_of_eventually_mem_ker
        cov (A t) w₀ hQ hxQ hw₀ker Y
    have hcovmem : cov (fun y => w₀ y) x Y ∈ (A t x).ker := by
      rw [hcovEq]
      exact (hwderiv i).1 Y
    have hcovzero : A t x (cov (w₀ : (y : M) → V y) x Y) = 0 :=
      LinearMap.mem_ker.mp hcovmem
    rw [hcovzero, neg_zero] at happly
    simpa only [hw₀eq.self_of_nhds] using happly
  intro s U hU hs x hx Y
  have hsKer : ∀ y ∈ U, A t y (s y) = 0 := by
    intro y hy
    exact LinearMap.mem_ker.mp (hs y hy)
  have happly :=
    HomConnectionGen.homBundleCovariantDerivativeGen_apply_of_eventually_mem_ker
      cov (A t) s hU hx hsKer Y
  have hzero := hderivKer x Y (s x) (hs x hx)
  rw [hzero] at happly
  apply LinearMap.mem_ker.mpr
  exact neg_eq_zero.mp happly.symm

omit [IsContMDiffRiemannianBundle I 1 F V] in
theorem kernel_motion_of_isCovariantlyInvariant
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞]
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M => V x →L[ℝ] V x)⟯)
    (S : ∀ x, Submodule ℝ (V x))
    {t : ℝ}
    (hS : IsCovariantlyInvariantSubmoduleFamily cov S)
    (hSker : ∀ y, S y = (A t y).ker)
    (hAk : ∀ y v, v ∈ S y → A t y v = 0)
    (w : (p : ℝ × M) → V p.2) {U : Set (ℝ × M)}
    (hU : IsOpen U) {x : M} (htxU : (t, x) ∈ U)
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) ∞
      (fun p => TotalSpace.mk' F p (w p) : ℝ × M →
        TotalSpace F ((ContMDiffMap.snd :
          C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; I, M⟯) *ᵖ V)) U)
    (hwker : ∀ p ∈ U, A p.1 p.2 (w p) = 0)
    (hAt : DifferentiableAt ℝ (fun s => A s x) t)
    (Z : TangentSpace I x) (B : V x →L[ℝ] V x)
    (hevolution :
      deriv (fun s => A s x) t =
        rawBundleEndomorphismConnLap (I := I) g cov (fun y => A t y) x +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V cov cov (fun y => A t y) x Z + B) :
    A t x (deriv (fun s => w (s, x)) t) = -B (w (t, x)) ∧
      deriv (fun s => A s x) t (w (t, x)) = B (w (t, x)) := by
  let Sx : Set M := (fun y : M => (t, y)) ⁻¹' U
  have hSx : IsOpen Sx := hU.preimage (continuous_const.prodMk continuous_id)
  have hxSx : x ∈ Sx := htxU
  have hwslice : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => TotalSpace.mk' F y (w (t, y)) : M → TotalSpace F V) Sx :=
    contMDiffOn_fixed_time_of_contMDiffOn_pullback_section hw
      (fun y hy => hy)
  obtain ⟨w₀, hw₀⟩ := exists_contMDiffSection_eqOn_nhd
    (I := I) (F := F) (V := V) (n := (⊤ : ℕ∞))
    (s := fun _ : Unit => fun y => w (t, y))
    (u := Sx) (fun _ => hwslice) hSx hxSx
  let w₁ : Cₛ^∞⟮I; F, V⟯ := w₀ ()
  have hw₁eq : ∀ᶠ y in 𝓝 x, w₁ y = w (t, y) := by
    filter_upwards [hw₀] with y hy
    exact hy ()
  obtain ⟨O, hOSub, hO, hxO⟩ := mem_nhds_iff.mp hw₁eq
  let U₁ := O ∩ Sx
  have hU₁ : IsOpen U₁ := hO.inter hSx
  have hxU₁ : x ∈ U₁ := ⟨hxO, hxSx⟩
  have hw₁ker : ∀ y ∈ U₁, w₁ y ∈ S y := by
    intro y hy
    have hyzero : A t y (w₁ y) = 0 := by
      rw [hOSub hy.1]
      exact hwker (t, y) hy.2
    rw [hSker y]
    exact LinearMap.mem_ker.mpr hyzero
  have hLapw : rawBundleConnLap (I := I) g cov (fun y => w₁ y) x ∈ S x :=
    rawBundleConnLap_mem_of_isCovariantlyInvariant g cov S hS w₁ hU₁ hxU₁ hw₁ker
  have hAlapw : A t x
      (rawBundleConnLap (I := I) g cov (fun y => w₁ y) x) = 0 :=
    hAk x _ hLapw
  have hAw : ∀ y ∈ U₁, A t y (w₁ y) = 0 := by
    intro y hy
    exact hAk y (w₁ y) (hw₁ker y hy)
  have hLapA : rawBundleEndomorphismConnLap (I := I) g cov
      (fun y => A t y) x (w₁ x) = 0 :=
    rawBundleEndomorphismConnLap_apply_eq_zero_of_isCovariantlyInvariant
      g cov (A := A t) w₁ S hS hAk hU₁ hxU₁ hw₁ker
  have hdrift :
      (HomConnectionGen.homBundleCovariantDerivativeGen
          I M F V F V cov cov (A t) x
          Z) (w₁ x) = 0 := by
    rw [HomConnectionGen.homBundleCovariantDerivativeGen_apply_of_eventually_mem_ker
      cov (A t) w₁ hU₁ hxU₁ hAw]
    have hcovwS : cov (fun y => w₁ y) x Z ∈ S x :=
      hS.covariantDerivative_mem w₁ hU₁ hw₁ker hxU₁ Z
    have hAcov : A t x (cov (fun y => w₁ y) x Z) = 0 :=
      hAk x _ hcovwS
    rw [hAcov]
    simp
  have hwtime0 := contDiffOn_fixed_spatial_of_contMDiffOn_pullback_section
      (w := w) (x := x) (s := (fun s : ℝ => (s, x)) ⁻¹' U) hU hw
      (fun s hs => hs)
  have hwtime : ContDiffOn ℝ ∞
      (fun s : ℝ => (show V x from w (s, x)))
      ((fun s : ℝ => (s, x)) ⁻¹' U) := by
    simpa [Set.preimage] using hwtime0
  have htJ : t ∈ (fun s : ℝ => (s, x)) ⁻¹' U := htxU
  have hwderiv : DifferentiableAt ℝ
      (fun s : ℝ => (show V x from w (s, x))) t :=
    (hwtime.contDiffAt
      ((hU.preimage (continuous_id.prodMk continuous_const)).mem_nhds htxU)
      |>.differentiableAt (by simp))
  have hzero : ∀ᶠ s in 𝓝 t, A s x (w (s, x)) = 0 := by
    filter_upwards [((hU.preimage (continuous_id.prodMk continuous_const)).mem_nhds htxU)]
      with s hs
    exact hwker (s, x) hs
  have hprod := hasDerivAt_apply_eq_zero_of_eventually_eq_zero
    hAt.hasDerivAt hwderiv.hasDerivAt hzero
  have hw₀eq : w₁ x = w (t, x) := hw₁eq.self_of_nhds
  have hderivA : deriv (fun s => A s x) t (w (t, x)) = B (w (t, x)) := by
    have hev := congrArg (fun Q : V x →L[ℝ] V x => Q (w (t, x))) hevolution
    rw [← hw₀eq] at hev
    have hev' : deriv (fun s => A s x) t (w₁ x) = B (w₁ x) := by
      simpa only [map_add, add_apply, hLapA, hdrift, zero_apply, zero_add,
        add_zero] using hev
    simpa only [hw₀eq] using hev'
  constructor
  · rw [← hw₀eq]
    have hprod' := hprod
    rw [hderivA] at hprod'
    simpa only [hw₀eq] using eq_neg_of_add_eq_zero_right hprod'
  · exact hderivA

end PositiveSystem
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/KernelRigidity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/PositiveSystem.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle CovariantDerivative Set
open scoped Manifold ContDiff Topology InnerProductSpace

namespace PositiveSystem

open DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

theorem kernel_rigidity_of_constant_range_rank
    (g : ℝ → SmoothRiemannianMetric I M)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ t, ContMDiffCovariantDerivative (cov t) ∞]
    (hcov : ∀ t, (cov t).IsMetricCompatible)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M ↦ V x →L[ℝ] V x)⟯)
    {a b : ℝ}
    (hAspace : ContMDiffOnSpacetimeEndomorphism
      (I := I) (F := F) (V := V) (n := ∞)
      (fun t x ↦ A t x) (Ioo a b ×ˢ (Set.univ : Set M)))
    (q : ℕ) (hrange : ∀ t ∈ Ioo a b, ∀ x,
      Module.finrank ℝ (A t x).range = q)
    (hAsymm : ∀ t ∈ Ioo a b, ∀ x,
      ((A t x : V x →L[ℝ] V x) : V x →ₗ[ℝ] V x).IsSymmetric)
    (hApos : ∀ t ∈ Ioo a b, ∀ x, (A t x).IsPositive)
    (X : ℝ → (x : M) → TangentSpace I x)
    (reaction : ℝ → (x : M) →
      (V x →L[ℝ] V x) → V x →L[ℝ] V x)
    (hreactionNull : ∀ t x,
      satisfiesNullEigenvectorCondition (reaction t x))
    (hAt : ∀ t ∈ Ioo a b, ∀ x,
      DifferentiableAt ℝ (fun s ↦ A s x) t)
    (hevolution : ∀ t ∈ Ioo a b, ∀ x,
      deriv (fun s ↦ A s x) t =
        rawBundleEndomorphismConnLap (I := I) (g t) (cov t)
            (fun y ↦ A t y) x +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V (cov t) (cov t) (fun y ↦ A t y) x (X t x) +
          reaction t x (A t x)) :
    let k := Module.finrank ℝ F - q
    (∀ p ∈ Ioo a b ×ˢ (Set.univ : Set M),
      ∃ (U : Set (ℝ × M)) (w : Fin k → (p : ℝ × M) → V p.2),
        IsOpen U ∧ p ∈ U ∧ U ⊆ Ioo a b ×ˢ (Set.univ : Set M) ∧
        (∀ z ∈ U, LinearIndependent ℝ (w · z)) ∧
        (∀ z ∈ U,
          Submodule.span ℝ (Set.range (w · z)) = (A z.1 z.2).ker) ∧
        ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I)
          ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) ∞
          (fun z ↦ TotalSpace.mk' F z (w i z) : ℝ × M →
            TotalSpace F ((ContMDiffMap.snd :
              C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; I, M⟯) *ᵖ V)) U) ∧
      (∀ t ∈ Ioo a b,
        IsCovariantlyInvariantSubmoduleFamily (cov t)
          (fun x ↦ (A t x).ker)) ∧
      (∀ t ∈ Ioo a b, ∀ x v, A t x v = 0 →
        inner ℝ (reaction t x (A t x) v) v = 0) ∧
      (∀ t ∈ Ioo a b, ∀ x v, A t x v = 0 →
        deriv (fun s ↦ A s x) t v = reaction t x (A t x) v) ∧
      ∀ t ∈ Ioo a b,
        ∀ (w : (p : ℝ × M) → V p.2) {U : Set (ℝ × M)},
          IsOpen U → ∀ {x}, (t, x) ∈ U →
          ContMDiffOn (𝓘(ℝ, ℝ).prod I)
            ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) ∞
            (fun p ↦ TotalSpace.mk' F p (w p) : ℝ × M →
              TotalSpace F ((ContMDiffMap.snd :
                C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; I, M⟯) *ᵖ V)) U →
          (∀ p ∈ U, A p.1 p.2 (w p) = 0) →
          A t x (deriv (fun s ↦ w (s, x)) t) =
              -reaction t x (A t x) (w (t, x)) ∧
            deriv (fun s ↦ A s x) t (w (t, x)) =
              reaction t x (A t x) (w (t, x)) := by
  let k := Module.finrank ℝ F - q
  let W := Ioo a b ×ˢ (Set.univ : Set M)
  have hW : IsOpen W := isOpen_Ioo.prod isOpen_univ
  let _ : ∀ x, FiniteDimensional ℝ (V x) := fun x ↦
    VectorBundle.finiteDimensional ℝ F V x
  have hker : ∀ p ∈ W, Module.finrank ℝ (A p.1 p.2).ker = k := by
    intro p hp
    let e := (trivializationAt F V p.2).linearEquivAt ℝ p.2
      (mem_baseSet_trivializationAt F V p.2)
    have hdim : Module.finrank ℝ (V p.2) = Module.finrank ℝ F :=
      e.finrank_eq
    have hsum := (A p.1 p.2).toLinearMap.finrank_range_add_finrank_ker
    have hrank := hrange p.1 hp.1 p.2
    dsimp only [k]
    omega
  let c : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; I, M⟯ := ContMDiffMap.snd
  let _ : TopologicalSpace (TotalSpace F (fun p : ℝ × M ↦ V p.2)) := by
    change TopologicalSpace (TotalSpace F (c *ᵖ V)); infer_instance
  let _ : FiberBundle F (fun p : ℝ × M ↦ V p.2) := by
    change FiberBundle F (c *ᵖ V); infer_instance
  let _ : VectorBundle ℝ F (fun p : ℝ × M ↦ V p.2) := by
    change VectorBundle ℝ F (c *ᵖ V); infer_instance
  let _ : ContMDiffVectorBundle ∞ F (fun p : ℝ × M ↦ V p.2)
      (𝓘(ℝ, ℝ).prod I) := by
    change ContMDiffVectorBundle ∞ F (c *ᵖ V) (𝓘(ℝ, ℝ).prod I)
    infer_instance
  have hAspace' : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun p ↦ TotalSpace.mk' (F →L[ℝ] F) p (A p.1 p.2) :
        ℝ × M → TotalSpace (F →L[ℝ] F)
          (fun p ↦ V p.2 →L[ℝ] V p.2)) W := by
    simpa only [W, ContMDiffOnSpacetimeEndomorphism] using hAspace
  have hsmooth : ∀ p ∈ W,
      ∃ (U : Set (ℝ × M)) (w : Fin k → (p : ℝ × M) → V p.2),
        IsOpen U ∧ p ∈ U ∧ U ⊆ W ∧
        (∀ z ∈ U, LinearIndependent ℝ (w · z)) ∧
        (∀ z ∈ U,
          Submodule.span ℝ (Set.range (w · z)) = (A z.1 z.2).ker) ∧
        ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I)
          ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) ∞
          (fun z ↦ TotalSpace.mk' F z (w i z) : ℝ × M →
            TotalSpace F (fun p : ℝ × M ↦ V p.2)) U := by
    intro p hp
    obtain ⟨U, w, hU, hpU, hUW, hw⟩ :=
      ContMDiffVectorSubbundle.exists_kernel_frameOn
        (I := 𝓘(ℝ, ℝ).prod I) (F₁ := F) (F₂ := F)
        (V₁ := fun p : ℝ × M ↦ V p.2)
        (V₂ := fun p : ℝ × M ↦ V p.2)
        (fun p : ℝ × M ↦ A p.1 p.2) W hW hAspace' k hker p hp
    exact ⟨U, w, hU, hpU, hUW,
      fun z hz ↦ hw.linearIndependent hz,
      fun z hz ↦ hw.spans hz, hw.contMDiffOn⟩
  have hinvariant : ∀ t ∈ Ioo a b,
      IsCovariantlyInvariantSubmoduleFamily (cov t)
        (fun x ↦ (A t x).ker) := by
    intro t ht
    apply kernel_isCovariantlyInvariant_of_constant_rank
      (g t) (cov t) (hcov t) A hW hAspace k hker
      (t := t) (fun x ↦ ⟨ht, Set.mem_univ x⟩)
      (hAsymm t ht) (hApos t ht) (X t)
      (fun x ↦ reaction t x (A t x)) (hAt t ht)
    · intro x v hv
      exact hreactionNull t x (A t x) (hApos t ht x) v hv
    · exact hevolution t ht
  have hreaction : ∀ t ∈ Ioo a b, ∀ x v, A t x v = 0 →
      inner ℝ (reaction t x (A t x) v) v = 0 := by
    intro t ht x
    apply kernel_reaction_inner_eq_zero_of_constant_rank
      (g t) (cov t) (hcov t) A hW hAspace k hker
      (t := t) (x := x) ⟨ht, Set.mem_univ x⟩
      (hAsymm t ht) (hApos t ht x) (X t x)
      (reaction t x (A t x)) (hAt t ht x)
    · intro v hv
      exact hreactionNull t x (A t x) (hApos t ht x) v hv
    · exact hevolution t ht x
  have hderiv : ∀ t ∈ Ioo a b, ∀ x v, A t x v = 0 →
      deriv (fun s ↦ A s x) t v = reaction t x (A t x) v := by
    intro t ht x v hv
    obtain ⟨U, w, hU, htxU, -, -, hwspan, hwsmooth⟩ :=
      hsmooth (t, x) ⟨ht, Set.mem_univ x⟩
    have hvspan : v ∈ Submodule.span ℝ (Set.range (w · (t, x))) := by
      rw [hwspan (t, x) htxU]
      exact LinearMap.mem_ker.mpr hv
    obtain ⟨coeff, hcoeff⟩ :=
      (Submodule.mem_span_range_iff_exists_fun ℝ).mp hvspan
    let z : (p : ℝ × M) → V p.2 := fun p ↦ ∑ i, coeff i • w i p
    have hzsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
        ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) ∞
        (fun p ↦ TotalSpace.mk' F p (z p) : ℝ × M →
          TotalSpace F (fun p : ℝ × M ↦ V p.2)) U := by
      refine ContMDiffOn.sum_section (V := fun p : ℝ × M ↦ V p.2)
        (s := Finset.univ) ?_
      intro i hi
      exact (hwsmooth i).const_smul_section
    have hzker : ∀ p ∈ U, A p.1 p.2 (z p) = 0 := by
      intro p hp
      change A p.1 p.2 (∑ i, coeff i • w i p) = 0
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro i hi
      rw [map_smul]
      have hiKer : w i p ∈ (A p.1 p.2).ker := by
        rw [← hwspan p hp]
        exact Submodule.subset_span (Set.mem_range_self i)
      have hiZero := LinearMap.mem_ker.mp hiKer
      change A p.1 p.2 (w i p) = 0 at hiZero
      rw [hiZero, smul_zero]
    have hzpoint : z (t, x) = v := hcoeff
    have hmotion := kernel_motion_of_isCovariantlyInvariant
      (g t) (cov t) A (fun y ↦ (A t y).ker) (t := t)
      (hinvariant t ht) (fun _ ↦ rfl)
      (fun y u hu ↦ LinearMap.mem_ker.mp hu) z hU htxU hzsmooth
      hzker (hAt t ht x) (X t x) (reaction t x (A t x))
      (hevolution t ht x)
    simpa only [hzpoint] using hmotion.2
  refine ⟨hsmooth, hinvariant, hreaction, hderiv, ?_⟩
  intro t ht w U hU x htxU hw hwker
  apply kernel_motion_of_isCovariantlyInvariant
    (g t) (cov t) A (fun y ↦ (A t y).ker) (t := t)
      (hinvariant t ht) (fun _ ↦ rfl)
      (fun y v hv ↦ LinearMap.mem_ker.mp hv) w hU htxU hw hwker
      (hAt t ht x) (X t x) (reaction t x (A t x))
      (hevolution t ht x)

theorem kernel_time_constant_of_constant_range_rank
    (g : ℝ → SmoothRiemannianMetric I M)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ t, ContMDiffCovariantDerivative (cov t) ∞]
    (hcov : ∀ t, (cov t).IsMetricCompatible)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M ↦ V x →L[ℝ] V x)⟯)
    {a b : ℝ}
    (hAspace : ContMDiffOnSpacetimeEndomorphism
      (I := I) (F := F) (V := V) (n := ∞)
      (fun t x ↦ A t x) (Ioo a b ×ˢ (Set.univ : Set M)))
    (hA_time : ∀ x, ContDiffOn ℝ 1 (fun t ↦ A t x) (Ioo a b))
    (q : ℕ) (hrange : ∀ t ∈ Ioo a b, ∀ x,
      Module.finrank ℝ (A t x).range = q)
    (hAsymm : ∀ t ∈ Ioo a b, ∀ x,
      ((A t x : V x →L[ℝ] V x) : V x →ₗ[ℝ] V x).IsSymmetric)
    (hApos : ∀ t ∈ Ioo a b, ∀ x, (A t x).IsPositive)
    (X : ℝ → (x : M) → TangentSpace I x)
    (reaction : ℝ → (x : M) →
      (V x →L[ℝ] V x) → V x →L[ℝ] V x)
    (hreactionNull : ∀ t x,
      satisfiesNullEigenvectorCondition (reaction t x))
    (hreactionAnn : ∀ t ∈ Ioo a b, ∀ x v, A t x v = 0 →
      reaction t x (A t x) v = 0)
    (hAt : ∀ t ∈ Ioo a b, ∀ x,
      DifferentiableAt ℝ (fun s ↦ A s x) t)
    (hevolution : ∀ t ∈ Ioo a b, ∀ x,
      deriv (fun s ↦ A s x) t =
        rawBundleEndomorphismConnLap (I := I) (g t) (cov t)
            (fun y ↦ A t y) x +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V (cov t) (cov t) (fun y ↦ A t y) x (X t x) +
          reaction t x (A t x))
    {x : M} {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    (A s x).ker = (A t x).ker ∧ (A s x).range = (A t x).range := by
  let _ : ∀ y, FiniteDimensional ℝ (V y) := fun y ↦
    VectorBundle.finiteDimensional ℝ F V y
  let k := Module.finrank ℝ F - q
  have hker : ∀ u ∈ Ioo a b, ∀ y,
      Module.finrank ℝ (A u y).ker = k := by
    intro u hu y
    let e := (trivializationAt F V y).linearEquivAt ℝ y
      (mem_baseSet_trivializationAt F V y)
    have hdim : Module.finrank ℝ (V y) = Module.finrank ℝ F :=
      e.finrank_eq
    have hsum := (A u y).toLinearMap.finrank_range_add_finrank_ker
    have hrank := hrange u hu y
    dsimp only [k]
    omega
  have hrigidity := kernel_rigidity_of_constant_range_rank
    (I := I) g cov hcov A hAspace q hrange hAsymm hApos X reaction
      hreactionNull hAt hevolution
  obtain ⟨-, -, -, hderiv, -⟩ := hrigidity
  let c : C^1⟮𝓘(ℝ, ℝ).prod I, ℝ × M; I, M⟯ := ContMDiffMap.snd
  let _ : TopologicalSpace (TotalSpace F (fun p : ℝ × M ↦ V p.2)) := by
    change TopologicalSpace (TotalSpace F (c *ᵖ V)); infer_instance
  let _ : FiberBundle F (fun p : ℝ × M ↦ V p.2) := by
    change FiberBundle F (c *ᵖ V); infer_instance
  let _ : VectorBundle ℝ F (fun p : ℝ × M ↦ V p.2) := by
    change VectorBundle ℝ F (c *ᵖ V); infer_instance
  let _ : ContMDiffVectorBundle 1 F (fun p : ℝ × M ↦ V p.2)
      (𝓘(ℝ, ℝ).prod I) := by
    change ContMDiffVectorBundle 1 F (c *ᵖ V) (𝓘(ℝ, ℝ).prod I)
    infer_instance
  have hAspace1 : ContMDiffOnSpacetimeEndomorphism
      (I := I) (F := F) (V := V) (n := 1)
      (fun u y ↦ A u y) (Ioo a b ×ˢ (Set.univ : Set M)) :=
    hAspace.of_le (by norm_num)
  apply ContinuousLinearMap.ker_and_range_eq_on_Ioo_of_contMDiffOn_constant_finrank_deriv_annihilation
    (I := I) (F := F) (V := V) (A := fun u y ↦ A u y)
      hAspace1 hA_time k hker
  · intro u hu y v hv
    have hvzero : A u y v = 0 := LinearMap.mem_ker.mp hv
    rw [hderiv u hu y v hvzero, hreactionAnn u hu y v hvzero]
  · exact hAsymm
  · exact hs
  · exact ht

end PositiveSystem
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/PositiveSystem.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/CurvatureOperatorRank.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Set CovariantDerivative Filter
open scoped Manifold ContDiff Topology InnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Operator

private theorem reaction_null
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] :
    PositiveSystem.satisfiesNullEigenvectorCondition
      (fun A : V →L[ℝ] V =>
        (curvatureOperatorReactionEndomorphism3 A.toLinearMap).toContinuousLinearMap) := by
  intro A hA v _
  exact (curvatureOperatorReactionEndomorphism3_isPositive hA.toLinearMap).inner_nonneg_left v

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

local notation "Q" => fun (x : M) (B : V x →L[ℝ] V x) =>
  (@LinearMap.toContinuousLinearMap ℝ _ (V x) _ _ _ _ _ (V x) _ _ _ _ _ _ _
    (VectorBundle.finiteDimensional ℝ F V x))
    (@curvatureOperatorReactionEndomorphism3 (V x) _ _
      (VectorBundle.finiteDimensional ℝ F V x) (ContinuousLinearMap.toLinearMap B))

omit [IsContMDiffRiemannianBundle I ∞ F V] in
private theorem spacetime_endomorphism_contDiffOn_time
    {a b : ℝ}
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M ↦ V x →L[ℝ] V x)⟯)
    (hA : ContMDiffOnSpacetimeEndomorphism
      (I := I) (F := F) (V := V) (n := ∞)
      (fun t x ↦ A t x) (Ioo a b ×ˢ (Set.univ : Set M)))
    (x : M) : ContDiffOn ℝ 1 (fun t ↦ A t x) (Ioo a b) := by
  let _ : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
  let c : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; I, M⟯ := ContMDiffMap.snd
  let _ : TopologicalSpace (TotalSpace F (fun p : ℝ × M => V p.2)) := by
    change TopologicalSpace (TotalSpace F (c *ᵖ V)); infer_instance
  let _ : FiberBundle F (fun p : ℝ × M => V p.2) := by
    change FiberBundle F (c *ᵖ V); infer_instance
  let _ : VectorBundle ℝ F (fun p : ℝ × M => V p.2) := by
    change VectorBundle ℝ F (c *ᵖ V); infer_instance
  let _ : ContMDiffVectorBundle ∞ F (fun p : ℝ × M => V p.2)
      (𝓘(ℝ, ℝ).prod I) := by
    change ContMDiffVectorBundle ∞ F (c *ᵖ V) (𝓘(ℝ, ℝ).prod I); infer_instance
  apply contDiffOn_clm_apply.mpr
  intro v
  obtain ⟨w, hw⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := F) (V := V) (n := (⊤ : ℕ∞)) x v
  have hwsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) ∞
      (fun p : ℝ × M => TotalSpace.mk' F p (w p.2) :
        ℝ × M → TotalSpace F (c *ᵖ V)) (Ioo a b ×ˢ (Set.univ : Set M)) := by
    intro p hp
    let e₀ := trivializationAt F V p.2
    let e := e₀.pullback c
    let _ : MemTrivializationAtlas e := ⟨⟨e₀, inferInstance, rfl⟩⟩
    have hpe : p ∈ e.baseSet := mem_baseSet_trivializationAt F V p.2
    apply (e.contMDiffWithinAt_section _ hpe).mpr
    have hwcoord := (e₀.contMDiffAt_section_iff
      (mem_baseSet_trivializationAt F V p.2)).mp (w.contMDiff p.2)
    convert (hwcoord.comp p contMDiffAt_snd).contMDiffWithinAt using 1
    funext y
    rfl
  have hAsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun p : ℝ × M => TotalSpace.mk' (F →L[ℝ] F) p (A p.1 p.2))
      (Ioo a b ×ˢ (Set.univ : Set M)) := hA
  have happ := hAsmooth.clm_bundle_apply hwsmooth
  have htime := contDiffOn_fixed_spatial_of_contMDiffOn_pullback_section
    (I := I) (F := F) (V := V)
    (w := fun p => A p.1 p.2 (w p.2))
    (isOpen_Ioo.prod isOpen_univ) happ
    (x := x) (fun t (ht : t ∈ Ioo a b) => ⟨ht, mem_univ x⟩)
  simpa only [hw] using htime.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)

private theorem deriv_apply_eq_zero_of_left_kernel
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : ℝ → W →L[ℝ] W} {a b : ℝ} (hab : a < b)
    (hA : DifferentiableAt ℝ A b) (v : W)
    (hv : ∀ s ∈ Ioo a b, A s v = 0) :
    deriv A b v = 0 := by
  have h := hA.hasDerivAt.clm_apply (hasDerivAt_const b v)
  simp only [map_zero, add_zero] at h
  have hb : A b v = 0 := by
    have hlim : Filter.Tendsto (fun s => A s v) (nhdsWithin b (Ioo a b)) (nhds (A b v)) :=
      (hA.continuousAt.clm_apply continuousAt_const).continuousWithinAt.tendsto
    let _ : (nhdsWithin b (Ioo a b)).NeBot := right_nhdsWithin_Ioo_neBot hab
    exact isClosed_singleton.mem_of_tendsto hlim (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hv s hs)
  have hz : HasDerivWithinAt (fun s => A s v) 0 (Ioc a b) b := by
    apply (hasDerivWithinAt_const b (Ioc a b) (0 : W)).congr ?_ hb
    intro s hs
    rcases hs.2.eq_or_lt with rfl | hsb
    · exact hb
    · exact hv s ⟨hs.1, hsb⟩
  exact (h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioc a b b ⟨hab, le_rfl⟩)).symm.trans
    (hz.derivWithin (uniqueDiffOn_Ioc a b b ⟨hab, le_rfl⟩))



theorem curvatureOperator_kernel_parallel_and_reaction_annihilated_of_constant_rank
    (g : ℝ → SmoothRiemannianMetric I M)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ t, ContMDiffCovariantDerivative (cov t) ∞]
    (hcov : ∀ t, (cov t).IsMetricCompatible)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M ↦ V x →L[ℝ] V x)⟯)
    {a b : ℝ}
    (hAspace : ContMDiffOnSpacetimeEndomorphism
      (I := I) (F := F) (V := V) (n := ∞)
      (fun t x ↦ A t x) (Ioo a b ×ˢ (Set.univ : Set M)))
    (q : ℕ) (hrange : ∀ t ∈ Ioo a b, ∀ x,
      Module.finrank ℝ (A t x).range = q)
    (hApos : ∀ t ∈ Ioo a b, ∀ x, (A t x).IsPositive)
    (X : ℝ → (x : M) → TangentSpace I x)
    (hevolution : ∀ t ∈ Ioo a b, ∀ x,
      HasDerivAt (fun s ↦ A s x)
        (rawBundleEndomorphismConnLap (I := I) (g t) (cov t)
            (fun y ↦ A t y) x +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V (cov t) (cov t) (fun y ↦ A t y) x (X t x) +
          Q x (A t x)) t) :
    (∀ t ∈ Ioo a b,
      IsCovariantlyInvariantSubmoduleFamily (cov t)
        (fun x ↦ (A t x).ker)) ∧
      (∀ t ∈ Ioo a b, ∀ x v, A t x v = 0 →
        Q x (A t x) v = 0) ∧
      (∀ t ∈ Ioo a b, ∀ x v, A t x v = 0 →
        deriv (fun s ↦ A s x) t v = 0) := by
  let _ : ∀ x, FiniteDimensional ℝ (V x) :=
    fun x => VectorBundle.finiteDimensional ℝ F V x
  have hrigidity := PositiveSystem.kernel_rigidity_of_constant_range_rank
    g cov hcov A hAspace q hrange (fun t ht x => (hApos t ht x).toLinearMap.isSymmetric)
    hApos X (fun _ _ B =>
      (curvatureOperatorReactionEndomorphism3 B.toLinearMap).toContinuousLinearMap)
    (fun _ _ => reaction_null) (fun t ht x => (hevolution t ht x).differentiableAt)
    (fun t ht x => (hevolution t ht x).deriv)
  have hann : ∀ t ∈ Ioo a b, ∀ x v, A t x v = 0 →
      Q x (A t x) v = 0 := by
    intro t ht x v hv
    exact ((curvatureOperatorReactionEndomorphism3_isPositive
      (hApos t ht x).toLinearMap).inner_apply_self_eq_zero_iff v).mp
        (hrigidity.2.2.1 t ht x v hv)
  refine ⟨hrigidity.2.1, hann, ?_⟩
  intro t ht x v hv
  exact (hrigidity.2.2.2.1 t ht x v hv).trans (hann t ht x v hv)


theorem curvatureOperator_kernel_and_range_eq_of_constant_rank
    (g : ℝ → SmoothRiemannianMetric I M)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ t, ContMDiffCovariantDerivative (cov t) ∞]
    (hcov : ∀ t, (cov t).IsMetricCompatible)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M ↦ V x →L[ℝ] V x)⟯)
    {a b : ℝ}
    (hAspace : ContMDiffOnSpacetimeEndomorphism
      (I := I) (F := F) (V := V) (n := ∞)
      (fun t x ↦ A t x) (Ioo a b ×ˢ (Set.univ : Set M)))
    (q : ℕ) (hrange : ∀ t ∈ Ioo a b, ∀ x,
      Module.finrank ℝ (A t x).range = q)
    (hApos : ∀ t ∈ Ioo a b, ∀ x, (A t x).IsPositive)
    (X : ℝ → (x : M) → TangentSpace I x)
    (hevolution : ∀ t ∈ Ioo a b, ∀ x,
      HasDerivAt (fun s ↦ A s x)
        (rawBundleEndomorphismConnLap (I := I) (g t) (cov t)
            (fun y ↦ A t y) x +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V (cov t) (cov t) (fun y ↦ A t y) x (X t x) +
          Q x (A t x)) t)
    {x : M} {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    (A s x).ker = (A t x).ker ∧ (A s x).range = (A t x).range := by
  let _ : ∀ x, FiniteDimensional ℝ (V x) :=
    fun x => VectorBundle.finiteDimensional ℝ F V x
  have hrigidity := curvatureOperator_kernel_parallel_and_reaction_annihilated_of_constant_rank
    g cov hcov A hAspace q hrange hApos X hevolution
  exact PositiveSystem.kernel_time_constant_of_constant_range_rank
    g cov hcov A hAspace (spacetime_endomorphism_contDiffOn_time A hAspace) q hrange
    (fun t ht x => (hApos t ht x).toLinearMap.isSymmetric) hApos X
    (fun _ _ B => (curvatureOperatorReactionEndomorphism3 B.toLinearMap).toContinuousLinearMap)
    (fun _ _ => reaction_null) hrigidity.2.1
    (fun t ht x => (hevolution t ht x).differentiableAt)
    (fun t ht x => (hevolution t ht x).deriv) hs ht


theorem curvatureOperator_finrank_range_le_at_later_time
    [I.Boundaryless] [ConnectedSpace M]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ t, ContMDiffCovariantDerivative (cov t) ∞]
    (hcov : ∀ t, (cov t).IsMetricCompatible)
    {T : ℝ} (hT : 0 < T)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M ↦ V x →L[ℝ] V x)⟯)
    (hAsymm : ∀ t x, (A t x).IsSymmetric)
    (hApos : ∀ t ∈ Icc 0 T, ∀ x, (A t x).IsPositive)
    (hAcont : ContinuousOn (fun p : ℝ × M =>
      TotalSpace.mk' (F →L[ℝ] F) p.2 (A p.1 p.2) :
        ℝ × M → TotalSpace (F →L[ℝ] F) (fun x => V x →L[ℝ] V x))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (X : ℝ → (x : M) → TangentSpace I x)
    {D : RealTimeInterval}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (hreg : Icc 0 T ⊆ D.regular)
    (hX : ContinuousOn (fun p : ℝ × M =>
      (TotalSpace.mk' E p.2 (X p.1 p.2) : TangentBundle I M))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hGconn : ∀ t ∈ Icc 0 T,
      G.connection t = LeviCivita (I := I) (G.metric t))
    (hevolution : ∀ t ∈ Ioc 0 T, ∀ x,
      HasDerivAt (fun s ↦ A s x)
        (rawBundleEndomorphismConnLap (I := I) (G.metric t) (cov t)
            (fun y ↦ A t y) x +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V (cov t) (cov t) (fun y ↦ A t y) x (X t x) +
          Q x (A t x)) t)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) (x y : M) :
    Module.finrank ℝ (A s x).range ≤ Module.finrank ℝ (A t y).range := by
  let _ : ∀ x, FiniteDimensional ℝ (V x) :=
    fun x => VectorBundle.finiteDimensional ℝ F V x
  let _ : IsContinuousRiemannianBundle F V :=
    IsContMDiffRiemannianBundle.isContinuousRiemannianBundle (I := I) (n := ∞)
  have hbound : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ T →
      ∀ {K : Set M}, IsCompact K →
        ∃ R, ∀ q ∈ Icc s t, ∀ z ∈ K, ‖A q z‖ ≤ R := by
    intro s t hs hst ht K hK
    obtain ⟨R, -, hR⟩ := (isCompact_Icc.prod hK).exists_hom_bundle_opNorm_bound
      (hAcont.mono fun p hp => ⟨⟨hs.trans hp.1.1, hp.1.2.trans ht⟩, mem_univ p.2⟩)
    exact ⟨R, fun q hq z hz => hR (q, z) ⟨hq, hz⟩⟩
  have hdim : ∀ x, Module.finrank ℝ (V x) = Module.finrank ℝ F :=
    fun x => VectorBundle.finrank_eq ℝ F V x
  have hlip (R : ℝ) := curvatureOperatorReactionEndomorphism3_exists_uniform_lipschitzOn_closedBall
    V (Module.finrank ℝ F) hdim (2 * R)
  apply PositiveSystem.finrank_range_le_at_later_time_of_metricFamilySmoothOn
    G cov hcov hT A hAsymm hApos
    (fun k hk => hAcont.lowerKyFanSum_bundle (fun p => hAsymm p.1 p.2) hk)
    hbound X (fun _ _ B =>
      (curvatureOperatorReactionEndomorphism3 B.toLinearMap).toContinuousLinearMap)
    (fun _ _ => reaction_null) ?_ hG hreg hX hGconn
    (fun t ht x => (hevolution t ht x).differentiableAt)
    (fun t ht x => (hevolution t ht x).deriv) hs hst ht x y
  intro s t hs hst ht K hK R
  obtain ⟨L, hL⟩ := hlip R
  refine ⟨L, fun q hq z hz => (hL z).mono ?_⟩
  intro B hB
  exact mem_closedBall_zero_iff.mpr hB.2


theorem curvatureOperator_rank_spatially_constant_and_locally_constant_from_left
    [I.Boundaryless] [ConnectedSpace M]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ t, ContMDiffCovariantDerivative (cov t) ∞]
    (hcov : ∀ t, (cov t).IsMetricCompatible)
    {T : ℝ} (hT : 0 < T)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M ↦ V x →L[ℝ] V x)⟯)
    (hAsymm : ∀ t x, (A t x).IsSymmetric)
    (hApos : ∀ t ∈ Icc 0 T, ∀ x, (A t x).IsPositive)
    (hAcont : ContinuousOn (fun p : ℝ × M =>
      TotalSpace.mk' (F →L[ℝ] F) p.2 (A p.1 p.2) :
        ℝ × M → TotalSpace (F →L[ℝ] F) (fun x => V x →L[ℝ] V x))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (X : ℝ → (x : M) → TangentSpace I x)
    {D : RealTimeInterval}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (hreg : Icc 0 T ⊆ D.regular)
    (hX : ContinuousOn (fun p : ℝ × M =>
      (TotalSpace.mk' E p.2 (X p.1 p.2) : TangentBundle I M))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hGconn : ∀ t ∈ Icc 0 T,
      G.connection t = LeviCivita (I := I) (G.metric t))
    (hevolution : ∀ t ∈ Ioc 0 T, ∀ x,
      HasDerivAt (fun s ↦ A s x)
        (rawBundleEndomorphismConnLap (I := I) (G.metric t) (cov t)
            (fun y ↦ A t y) x +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V (cov t) (cov t) (fun y ↦ A t y) x (X t x) +
          Q x (A t x)) t) :
    (∀ t ∈ Ioc 0 T, ∀ x y,
      Module.finrank ℝ (A t x).range = Module.finrank ℝ (A t y).range) ∧
      (∀ x, MonotoneOn (fun t ↦ Module.finrank ℝ (A t x).range) (Ioc 0 T)) ∧
      (∀ t ∈ Ioc 0 T, ∀ x,
        ∃ ε ∈ Ioc 0 t, ∀ s ∈ Ioc (t - ε) t,
          Module.finrank ℝ (A s x).range = Module.finrank ℝ (A t x).range) ∧
      ∃ δ ∈ Ioc 0 T, ∃ q : ℕ, ∀ t ∈ Ioc 0 δ, ∀ x,
        Module.finrank ℝ (A t x).range = q := by
  let _ : ∀ x, FiniteDimensional ℝ (V x) :=
    fun x => VectorBundle.finiteDimensional ℝ F V x
  apply rank_spatially_constant_and_locally_constant_from_left_of_spreading
    (rank := fun t x => Module.finrank ℝ (A t x).range) hT
  · intro t ht x
    exact (hevolution t ht x).differentiableAt.continuousAt.eventually_finrank_range_ge
      |>.filter_mono inf_le_left
  · intro s t hs hst ht x y
    exact curvatureOperator_finrank_range_le_at_later_time G cov hcov hT A hAsymm hApos
      hAcont X hG hreg hX hGconn hevolution hs hst ht x y


theorem curvatureOperator_kernel_and_range_locally_constant_from_left
    [I.Boundaryless] [ConnectedSpace M]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ t, ContMDiffCovariantDerivative (cov t) ∞]
    (hcov : ∀ t, (cov t).IsMetricCompatible)
    {T : ℝ} (hT : 0 < T)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M ↦ V x →L[ℝ] V x)⟯)
    (hAsymm : ∀ t x, (A t x).IsSymmetric)
    (hApos : ∀ t ∈ Icc 0 T, ∀ x, (A t x).IsPositive)
    (hAcont : ContinuousOn (fun p : ℝ × M =>
      TotalSpace.mk' (F →L[ℝ] F) p.2 (A p.1 p.2) :
        ℝ × M → TotalSpace (F →L[ℝ] F) (fun x => V x →L[ℝ] V x))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hAspace : ContMDiffOnSpacetimeEndomorphism
      (I := I) (F := F) (V := V) (n := ∞)
      (fun t x ↦ A t x) (Ioo 0 T ×ˢ (Set.univ : Set M)))
    (X : ℝ → (x : M) → TangentSpace I x)
    {D : RealTimeInterval}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (hreg : Icc 0 T ⊆ D.regular)
    (hX : ContinuousOn (fun p : ℝ × M =>
      (TotalSpace.mk' E p.2 (X p.1 p.2) : TangentBundle I M))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hGconn : ∀ t ∈ Icc 0 T,
      G.connection t = LeviCivita (I := I) (G.metric t))
    (hevolution : ∀ t ∈ Ioc 0 T, ∀ x,
      HasDerivAt (fun s ↦ A s x)
        (rawBundleEndomorphismConnLap (I := I) (G.metric t) (cov t)
            (fun y ↦ A t y) x +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V (cov t) (cov t) (fun y ↦ A t y) x (X t x) +
          Q x (A t x)) t)
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    ∃ ε ∈ Ioc 0 t, ∀ s ∈ Ioc (t - ε) t, ∀ x,
      (A s x).ker = (A t x).ker ∧ (A s x).range = (A t x).range := by
  let _ : ∀ x, FiniteDimensional ℝ (V x) :=
    fun x => VectorBundle.finiteDimensional ℝ F V x
  have hrank := curvatureOperator_rank_spatially_constant_and_locally_constant_from_left
    G cov hcov hT A hAsymm hApos hAcont X hG hreg hX hGconn hevolution
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  obtain ⟨ε, hε, hrankε⟩ := hrank.2.2.1 t ht x₀
  have hεsub : Ioo (t - ε) t ⊆ Ioo 0 T := by
    intro s hs
    exact ⟨by linarith [hε.2, hs.1], hs.2.trans_le ht.2⟩
  have hεT : Ioo (t - ε) t ⊆ Ioc 0 T :=
    fun _ hs => ⟨(hεsub hs).1, (hεsub hs).2.le⟩
  have hspace := hAspace.mono (Set.prod_mono hεsub Set.Subset.rfl)
  let q := Module.finrank ℝ (A t x₀).range
  have hrange : ∀ s ∈ Ioo (t - ε) t, ∀ y,
      Module.finrank ℝ (A s y).range = q := by
    intro s hs y
    exact (hrank.1 s (hεT hs) y x₀).trans (hrankε s ⟨hs.1, hs.2.le⟩)
  have hpos : ∀ s ∈ Ioo (t - ε) t, ∀ y, (A s y).IsPositive :=
    fun s hs y => hApos s ⟨(hεT hs).1.le, (hεT hs).2⟩ y
  have hevol := fun s (hs : s ∈ Ioo (t - ε) t) y => hevolution s (hεT hs) y
  refine ⟨ε, hε, ?_⟩
  intro s hs x
  rcases hs.2.eq_or_lt with rfl | hst
  · exact ⟨rfl, rfl⟩
  have hs' : s ∈ Ioo (t - ε) t := ⟨hs.1, hst⟩
  have hK : ∀ r ∈ Ioo (t - ε) t, (A r x).ker = (A s x).ker := by
    intro r hr
    exact (curvatureOperator_kernel_and_range_eq_of_constant_rank
      G.metric cov hcov A hspace q hrange hpos X hevol hr hs').1
  have hfin : Module.finrank ℝ (A s x).ker = Module.finrank ℝ (A t x).ker := by
    have hsums := (A s x).toLinearMap.finrank_range_add_finrank_ker
    have hsumt := (A t x).toLinearMap.finrank_range_add_finrank_ker
    have hranks := hrange s hs' x
    have hrankt := hrank.1 t ht x x₀
    dsimp only [q] at hranks
    omega
  have hk := continuousLinearMap_kernel_eq_of_constant_on_left
    (show t - ε < t by linarith [hε.1])
    (hevolution t ht x).differentiableAt.continuousAt hK hfin
  refine ⟨hk, ?_⟩
  have horth : (A s x).rangeᗮ = (A t x).rangeᗮ := by
    rw [(hAsymm s x).orthogonal_range,
      (hAsymm t x).orthogonal_range]
    exact hk
  have horthorth := congrArg (fun K : Submodule ℝ (V x) => Kᗮ) horth
  simpa using horthorth

theorem curvatureOperator_deriv_annihilates_kernel_at_positive_time
    [I.Boundaryless] [ConnectedSpace M]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ t, ContMDiffCovariantDerivative (cov t) ∞]
    (hcov : ∀ t, (cov t).IsMetricCompatible)
    {T : ℝ} (hT : 0 < T)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M ↦ V x →L[ℝ] V x)⟯)
    (hAsymm : ∀ t x, (A t x).IsSymmetric)
    (hApos : ∀ t ∈ Icc 0 T, ∀ x, (A t x).IsPositive)
    (hAcont : ContinuousOn (fun p : ℝ × M =>
      TotalSpace.mk' (F →L[ℝ] F) p.2 (A p.1 p.2) :
        ℝ × M → TotalSpace (F →L[ℝ] F) (fun x => V x →L[ℝ] V x))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hAspace : ContMDiffOnSpacetimeEndomorphism
      (I := I) (F := F) (V := V) (n := ∞)
      (fun t x ↦ A t x) (Ioo 0 T ×ˢ (Set.univ : Set M)))
    (X : ℝ → (x : M) → TangentSpace I x)
    {D : RealTimeInterval}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (hreg : Icc 0 T ⊆ D.regular)
    (hX : ContinuousOn (fun p : ℝ × M =>
      (TotalSpace.mk' E p.2 (X p.1 p.2) : TangentBundle I M))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hGconn : ∀ t ∈ Icc 0 T,
      G.connection t = LeviCivita (I := I) (G.metric t))
    (hevolution : ∀ t ∈ Ioc 0 T, ∀ x,
      HasDerivAt (fun s ↦ A s x)
        (rawBundleEndomorphismConnLap (I := I) (G.metric t) (cov t)
            (fun y ↦ A t y) x +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V (cov t) (cov t) (fun y ↦ A t y) x (X t x) +
          Q x (A t x)) t)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : M) (v : V x) (hv : A t x v = 0) :
    deriv (fun s => A s x) t v = 0 := by
  obtain ⟨ε, hε, hker⟩ := curvatureOperator_kernel_and_range_locally_constant_from_left
    G cov hcov hT A hAsymm hApos hAcont hAspace X hG hreg hX hGconn hevolution ht
  apply deriv_apply_eq_zero_of_left_kernel (show t - ε < t by linarith [hε.1])
    (hevolution t ht x).differentiableAt v
  intro s hs
  apply LinearMap.mem_ker.mp
  rw [(hker s ⟨hs.1, hs.2.le⟩ x).1]
  exact LinearMap.mem_ker.mpr hv

theorem curvatureOperator_kernel_parallel_at_positive_time
    [I.Boundaryless] [ConnectedSpace M]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ t, ContMDiffCovariantDerivative (cov t) ∞]
    (hcov : ∀ t, (cov t).IsMetricCompatible)
    {T : ℝ} (hT : 0 < T)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M ↦ V x →L[ℝ] V x)⟯)
    (hAsymm : ∀ t x, (A t x).IsSymmetric)
    (hApos : ∀ t ∈ Icc 0 T, ∀ x, (A t x).IsPositive)
    (hAcont : ContinuousOn (fun p : ℝ × M =>
      TotalSpace.mk' (F →L[ℝ] F) p.2 (A p.1 p.2) :
        ℝ × M → TotalSpace (F →L[ℝ] F) (fun x => V x →L[ℝ] V x))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hAspace : ContMDiffOnSpacetimeEndomorphism
      (I := I) (F := F) (V := V) (n := ∞)
      (fun t x ↦ A t x) (Ioo 0 T ×ˢ (Set.univ : Set M)))
    (X : ℝ → (x : M) → TangentSpace I x)
    {D : RealTimeInterval}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (hreg : Icc 0 T ⊆ D.regular)
    (hX : ContinuousOn (fun p : ℝ × M =>
      (TotalSpace.mk' E p.2 (X p.1 p.2) : TangentBundle I M))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hGconn : ∀ t ∈ Icc 0 T,
      G.connection t = LeviCivita (I := I) (G.metric t))
    (hevolution : ∀ t ∈ Ioc 0 T, ∀ x,
      HasDerivAt (fun s ↦ A s x)
        (rawBundleEndomorphismConnLap (I := I) (G.metric t) (cov t)
            (fun y ↦ A t y) x +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V (cov t) (cov t) (fun y ↦ A t y) x (X t x) +
          Q x (A t x)) t)
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    IsCovariantlyInvariantSubmoduleFamily (cov t) (fun x => (A t x).ker) := by
  let _ : ∀ x, FiniteDimensional ℝ (V x) :=
    fun x => VectorBundle.finiteDimensional ℝ F V x
  apply PositiveSystem.kernel_isCovariantlyInvariant_of_deriv_inner_eq_zero
    (G.metric t) (cov t) (hcov t) A (hApos t ⟨ht.1.le, ht.2⟩)
    (X t) (fun x => Q x (A t x)) ?_ ?_ (fun x => (hevolution t ht x).deriv)
  · intro x v hv
    rw [curvatureOperator_deriv_annihilates_kernel_at_positive_time
      G cov hcov hT A hAsymm hApos hAcont hAspace X hG hreg hX hGconn hevolution
      ht x v hv, inner_zero_left]
  · intro x v hv
    exact reaction_null (A t x) (hApos t ⟨ht.1.le, ht.2⟩ x) v hv

theorem curvatureOperator_reaction_annihilates_kernel_at_positive_time
    [I.Boundaryless] [ConnectedSpace M]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ t, ContMDiffCovariantDerivative (cov t) ∞]
    (hcov : ∀ t, (cov t).IsMetricCompatible)
    {T : ℝ} (hT : 0 < T)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M ↦ V x →L[ℝ] V x)⟯)
    (hAsymm : ∀ t x, (A t x).IsSymmetric)
    (hApos : ∀ t ∈ Icc 0 T, ∀ x, (A t x).IsPositive)
    (hAcont : ContinuousOn (fun p : ℝ × M =>
      TotalSpace.mk' (F →L[ℝ] F) p.2 (A p.1 p.2) :
        ℝ × M → TotalSpace (F →L[ℝ] F) (fun x => V x →L[ℝ] V x))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hAspace : ContMDiffOnSpacetimeEndomorphism
      (I := I) (F := F) (V := V) (n := ∞)
      (fun t x ↦ A t x) (Ioo 0 T ×ˢ (Set.univ : Set M)))
    (X : ℝ → (x : M) → TangentSpace I x)
    {D : RealTimeInterval}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (hreg : Icc 0 T ⊆ D.regular)
    (hX : ContinuousOn (fun p : ℝ × M =>
      (TotalSpace.mk' E p.2 (X p.1 p.2) : TangentBundle I M))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hGconn : ∀ t ∈ Icc 0 T,
      G.connection t = LeviCivita (I := I) (G.metric t))
    (hevolution : ∀ t ∈ Ioc 0 T, ∀ x,
      HasDerivAt (fun s ↦ A s x)
        (rawBundleEndomorphismConnLap (I := I) (G.metric t) (cov t)
            (fun y ↦ A t y) x +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V (cov t) (cov t) (fun y ↦ A t y) x (X t x) +
          Q x (A t x)) t)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : M) (v : V x) (hv : A t x v = 0) :
    Q x (A t x) v = 0 := by
  let _ : ∀ x, FiniteDimensional ℝ (V x) :=
    fun x => VectorBundle.finiteDimensional ℝ F V x
  obtain ⟨ε, hε, hker⟩ := curvatureOperator_kernel_and_range_locally_constant_from_left
    G cov hcov hT A hAsymm hApos hAcont hAspace X hG hreg hX hGconn hevolution ht
  have hεsub : Ioo (t - ε) t ⊆ Ioo 0 T := by
    intro s hs
    exact ⟨by linarith [hε.2, hs.1], hs.2.trans_le ht.2⟩
  have hεT : Ioo (t - ε) t ⊆ Ioc 0 T :=
    fun _ hs => ⟨(hεsub hs).1, (hεsub hs).2.le⟩
  have hrank := curvatureOperator_rank_spatially_constant_and_locally_constant_from_left
    G cov hcov hT A hAsymm hApos hAcont X hG hreg hX hGconn hevolution
  let q := Module.finrank ℝ (A t x).range
  have hrange : ∀ s ∈ Ioo (t - ε) t, ∀ y,
      Module.finrank ℝ (A s y).range = q := by
    intro s hs y
    change Module.finrank ℝ (A s y).range = Module.finrank ℝ (A t x).range
    rw [(hker s ⟨hs.1, hs.2.le⟩ y).2]
    exact hrank.1 t ht y x
  have hpos : ∀ s ∈ Ioo (t - ε) t, ∀ y, (A s y).IsPositive :=
    fun s hs y => hApos s ⟨(hεT hs).1.le, (hεT hs).2⟩ y
  have hrigidity := curvatureOperator_kernel_parallel_and_reaction_annihilated_of_constant_rank
    G.metric cov hcov A (hAspace.mono (Set.prod_mono hεsub Set.Subset.rfl)) q hrange hpos X
    (fun s hs y => hevolution s (hεT hs) y)
  have hcont := (hevolution t ht x).differentiableAt.continuousAt
  have hQcont : ContinuousAt (fun s => Q x (A s x)) t :=
    curvatureOperatorReactionEndomorphism3_contDiff.continuous.continuousAt.comp hcont
  exact continuousLinearMap_kernel_annihilation_of_constant_on_left
    (show t - ε < t by linarith [hε.1]) hcont hQcont
    (fun s hs => (hker s ⟨hs.1, hs.2.le⟩ x).1) rfl
    (fun s hs w hw => hrigidity.2.1 s hs x w (LinearMap.mem_ker.mp hw)) v
    (LinearMap.mem_ker.mpr hv)

theorem curvatureOperator_finrank_range_trichotomy_at_positive_time
    [I.Boundaryless] [ConnectedSpace M]
    (hF : Module.finrank ℝ F = 3)
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ t, ContMDiffCovariantDerivative (cov t) ∞]
    (hcov : ∀ t, (cov t).IsMetricCompatible)
    {T : ℝ} (hT : 0 < T)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M ↦ V x →L[ℝ] V x)⟯)
    (hAsymm : ∀ t x, (A t x).IsSymmetric)
    (hApos : ∀ t ∈ Icc 0 T, ∀ x, (A t x).IsPositive)
    (hAcont : ContinuousOn (fun p : ℝ × M =>
      TotalSpace.mk' (F →L[ℝ] F) p.2 (A p.1 p.2) :
        ℝ × M → TotalSpace (F →L[ℝ] F) (fun x => V x →L[ℝ] V x))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hAspace : ContMDiffOnSpacetimeEndomorphism
      (I := I) (F := F) (V := V) (n := ∞)
      (fun t x ↦ A t x) (Ioo 0 T ×ˢ (Set.univ : Set M)))
    (X : ℝ → (x : M) → TangentSpace I x)
    {D : RealTimeInterval}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (hreg : Icc 0 T ⊆ D.regular)
    (hX : ContinuousOn (fun p : ℝ × M =>
      (TotalSpace.mk' E p.2 (X p.1 p.2) : TangentBundle I M))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hGconn : ∀ t ∈ Icc 0 T,
      G.connection t = LeviCivita (I := I) (G.metric t))
    (hevolution : ∀ t ∈ Ioc 0 T, ∀ x,
      HasDerivAt (fun s ↦ A s x)
        (rawBundleEndomorphismConnLap (I := I) (G.metric t) (cov t)
            (fun y ↦ A t y) x +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V (cov t) (cov t) (fun y ↦ A t y) x (X t x) +
          Q x (A t x)) t)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : M) :
    Module.finrank ℝ (A t x).range = 0 ∨
      Module.finrank ℝ (A t x).range = 1 ∨
        Module.finrank ℝ (A t x).range = 3 := by
  let _ : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
  have hdim : Module.finrank ℝ (V x) = 3 :=
    (VectorBundle.finrank_eq ℝ F V x).trans hF
  apply curvatureOperatorEndomorphism_finrank_range_trichotomy
    hdim (A t x).toLinearMap (hApos t ⟨ht.1.le, ht.2⟩ x).toLinearMap
  intro v hv
  exact curvatureOperator_reaction_annihilates_kernel_at_positive_time
    G cov hcov hT A hAsymm hApos hAcont hAspace X hG hreg hX hGconn
    hevolution ht x v hv


theorem curvatureOperator_smooth_parallel_kernel_at_right_endpoint
    (g : ℝ → SmoothRiemannianMetric I M)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ t, ContMDiffCovariantDerivative (cov t) ∞]
    (hcov : ∀ t, (cov t).IsMetricCompatible)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M ↦ V x →L[ℝ] V x)⟯)
    {a b : ℝ} (hab : a < b)
    (hAspace : ContMDiffOnSpacetimeEndomorphism
      (I := I) (F := F) (V := V) (n := ∞)
      (fun t x ↦ A t x) (Ioo a b ×ˢ (Set.univ : Set M)))
    (q : ℕ) (hrange : ∀ t ∈ Ioc a b, ∀ x,
      Module.finrank ℝ (A t x).range = q)
    (hApos : ∀ t ∈ Ioc a b, ∀ x, (A t x).IsPositive)
    (X : ℝ → (x : M) → TangentSpace I x)
    (hevolution : ∀ t ∈ Ioc a b, ∀ x,
      HasDerivWithinAt (fun s ↦ A s x)
        (rawBundleEndomorphismConnLap (I := I) (g t) (cov t)
            (fun y ↦ A t y) x +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V (cov t) (cov t) (fun y ↦ A t y) x (X t x) +
          Q x (A t x)) (Ioc a b) t) :
    ∃ K : ContMDiffVectorSubbundle (I := I) (F := F) (V := V) (n := ∞),
      (∀ x, K.fiber x = (A b x).ker) ∧
      IsCovariantlyInvariantSubmoduleFamily (cov b) K.fiber ∧
      ∀ x v, v ∈ K.fiber x → Q x (A b x) v = 0 := by
  let _ : ∀ x, FiniteDimensional ℝ (V x) :=
    fun x => VectorBundle.finiteDimensional ℝ F V x
  let c := (a + b) / 2
  have hc : c ∈ Ioo a b := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have hb : b ∈ Ioc a b := ⟨hab, le_rfl⟩
  have hO : Ioo a b ⊆ Ioc a b := fun _ h => ⟨h.1, h.2.le⟩
  have hpos := fun t (ht : t ∈ Ioo a b) => hApos t (hO ht)
  have hevol := fun t (ht : t ∈ Ioo a b) x =>
    (hevolution t (hO ht) x).hasDerivAt (Ioc_mem_nhds ht.1 ht.2)
  have hrank := fun t (ht : t ∈ Ioo a b) => hrange t (hO ht)
  have hrigidity := curvatureOperator_kernel_parallel_and_reaction_annihilated_of_constant_rank
    g cov hcov A hAspace q hrank hpos X hevol
  have hK (x : M) : ∀ t ∈ Ioo a b, (A t x).ker = (A c x).ker := by
    intro t ht
    exact (curvatureOperator_kernel_and_range_eq_of_constant_rank
      g cov hcov A hAspace q hrank hpos X hevol ht hc).1
  have hfin (x : M) : Module.finrank ℝ (A c x).ker = Module.finrank ℝ (A b x).ker := by
    have hcDim := (A c x).toLinearMap.finrank_range_add_finrank_ker
    have hbDim := (A b x).toLinearMap.finrank_range_add_finrank_ker
    have hcRank := hrange c (hO hc) x
    have hbRank := hrange b hb x
    omega
  have hcont (x : M) : ContinuousWithinAt (fun t => A t x) (Ioo a b) b :=
    (hevolution b hb x).continuousWithinAt.mono hO
  have hKb (x : M) : (A c x).ker = (A b x).ker := by
    apply Submodule.eq_of_le_of_finrank_eq ?_ (hfin x)
    intro v hv
    apply LinearMap.mem_ker.mpr
    let _ : (𝓝[Ioo a b] b).NeBot := right_nhdsWithin_Ioo_neBot hab
    apply isClosed_singleton.mem_of_tendsto
      ((hcont x).clm_apply continuousWithinAt_const).tendsto
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact LinearMap.mem_ker.mp ((hK x t ht).symm ▸ hv)
  have hQ (x : M) (v : V x) (hv : A b x v = 0) : Q x (A b x) v = 0 := by
    have hvC : v ∈ (A c x).ker := (hKb x).symm ▸ LinearMap.mem_ker.mpr hv
    have hQcont := (curvatureOperatorReactionEndomorphism3_contDiff.continuous.continuousAt.comp_continuousWithinAt
      (hcont x)).clm_apply (continuousWithinAt_const (b := v))
    let _ : (𝓝[Ioo a b] b).NeBot := right_nhdsWithin_Ioo_neBot hab
    apply isClosed_singleton.mem_of_tendsto hQcont.tendsto
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hrigidity.2.1 t ht x v (LinearMap.mem_ker.mp ((hK x t ht).symm ▸ hvC))
  have hder (x : M) (v : V x) (hv : A b x v = 0) :
      (rawBundleEndomorphismConnLap (I := I) (g b) (cov b) (fun y => A b y) x +
        HomConnectionGen.homBundleCovariantDerivativeGen
          I M F V F V (cov b) (cov b) (fun y => A b y) x (X b x) +
        Q x (A b x)) v = 0 := by
    have hvC : v ∈ (A c x).ker := (hKb x).symm ▸ LinearMap.mem_ker.mpr hv
    have hzero : ∀ t ∈ Ioc a b, A t x v = 0 := by
      intro t ht
      rcases ht.2.eq_or_lt with rfl | htb
      · exact hv
      · apply LinearMap.mem_ker.mp
        rw [hK x t ⟨ht.1, htb⟩]
        exact hvC
    have hdiff := (hevolution b hb x).clm_apply (hasDerivWithinAt_const b (Ioc a b) v)
    have hconst : HasDerivWithinAt (fun s => A s x v) 0 (Ioc a b) b :=
      (hasDerivWithinAt_const b (Ioc a b) (0 : V x)).congr hzero hv
    have hout := (hdiff.derivWithin (uniqueDiffOn_Ioc a b b hb)).symm.trans
      (hconst.derivWithin (uniqueDiffOn_Ioc a b b hb))
    simpa only [map_zero, add_zero] using hout
  have hparallel : IsCovariantlyInvariantSubmoduleFamily (cov b) (fun x => (A b x).ker) := by
    apply DifferentialGeometry.Analysis.Elliptic.kernel_isCovariantlyInvariant_of_laplacian_add_drift_nonpos_on_kernel
      (g b) (cov b) (hcov b) (A b) (hApos b hb) (X b)
    intro x v hv
    have heval := congrArg (fun z => inner ℝ z v) (hder x v hv)
    simp only [add_apply, hQ x v hv, inner_add_left, inner_zero_left, add_zero] at heval
    simpa only [add_apply, inner_add_left] using heval.le
  have hker : ∀ x, Module.finrank ℝ (A b x).ker = Module.finrank ℝ F - q := by
    intro x
    have hsum := (A b x).toLinearMap.finrank_range_add_finrank_ker
    have hdim := VectorBundle.finrank_eq ℝ F V x
    have hrank := hrange b hb x
    omega
  obtain ⟨K, -, hKeq⟩ := ContMDiffVectorSubbundle.exists_smooth_kernel
    (fun x => A b x) (A b).contMDiff (Module.finrank ℝ F - q) hker
  refine ⟨K, hKeq, ?_, ?_⟩
  · have heq : K.fiber = fun x => (A b x).ker := funext hKeq
    rw [heq]
    exact hparallel
  · intro x v hv
    exact hQ x v (LinearMap.mem_ker.mp (hKeq x ▸ hv))


end DifferentialGeometry.Analysis.Parabolic
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/CurvatureOperatorRank.lean ======
