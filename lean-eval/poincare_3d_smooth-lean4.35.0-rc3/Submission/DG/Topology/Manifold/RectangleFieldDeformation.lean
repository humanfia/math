-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/ODE/Flow/Planar/ParameterizedConstantFlow.lean, DifferentialGeometry/Topology/Connected/RectangleComplement.lean, DifferentialGeometry/Topology/Manifold/ComplexLogarithm.lean, DifferentialGeometry/Topology/Manifold/NonvanishingHomotopy.lean, DifferentialGeometry/Topology/Manifold/RectangleFieldDeformation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Submission.DG.Analysis.ODE.Flow.Planar.ConstantOutsideCompactFlow
import Submission.DG.Analysis.Calculus.Cutoff.Basic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.MetricSpace.ProperSpace
import Submission.DG.Topology.Connected.BallComplement
import Mathlib.Dynamics.Flow
import Submission.DG.Analysis.ODE.Flow.Planar.ConstantHyperplaneFlow

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/ODE/Flow/Planar/ParameterizedConstantFlow.lean ======
section


noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold

namespace DifferentialGeometry.Analysis

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

set_option backward.isDefEq.respectTransparency false in
theorem exists_smoothFlow_family_of_uniform_const_off_compact
    {v : P × E → E} (hv : ContDiff ℝ ∞ v) (c : E)
    {K : Set P} (hK : IsCompact K) {L : Set E} (hL : IsCompact L)
    (hfixed : ∀ p x, x ∉ L → v (p, x) = c) :
    ∃ D : P → ℝ → Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞,
      ContDiff ℝ ∞ (fun q : P × ℝ × E ↦ D q.1 q.2.1 q.2.2) ∧
      (∀ p ∈ K, ∀ x t, HasDerivAt (fun r ↦ D p r x) (v (p, D p t x)) t) ∧
      (∀ p, D p 0 = Diffeomorph.refl 𝓘(ℝ, E) E ∞) ∧
      (∀ p s t, D p (s + t) = (D p s).trans (D p t)) ∧
      ∀ p t, (D p t).symm = D p (-t) := by
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_ball (0 : P)
  obtain ⟨χ, hχ, hχone, hχsupp, _⟩ :=
    DifferentialGeometry.Analysis.exists_bump_one_on hK isOpen_ball hKR
  have hχcompact : IsCompact (tsupport χ) := (isCompact_closedBall (0 : P) R).of_isClosed_subset
    (isClosed_tsupport χ) (hχsupp.trans ball_subset_closedBall)
  let W : P × E → P × E := fun q ↦ (0, c + χ q.1 • (v q - c))
  have hW : ContDiff ℝ ∞ W := contDiff_const.prodMk
    (contDiff_const.add ((hχ.comp contDiff_fst).smul (hv.sub contDiff_const)))
  have hWcompact : HasCompactSupport (fun q ↦ W q - (0, c)) := by
    apply HasCompactSupport.intro (hχcompact.prod hL)
    intro q hq
    by_cases hp : q.1 ∈ tsupport χ
    · have hx : q.2 ∉ L := fun hx ↦ hq ⟨hp, hx⟩
      simp [W, hfixed q.1 q.2 hx]
    · simp [W, image_eq_zero_of_notMem_tsupport hp]
  obtain ⟨F, hF, hderiv, hzero, hadd, hinv⟩ :=
    exists_smoothFlow_of_eq_const_off_compact hW (0, c) hWcompact
  have hparam (q : P × E) (t : ℝ) : (F t q).1 = q.1 := by
    have hd (r : ℝ) : HasDerivAt (fun r ↦ (F r q).1) (0 : P) r := (hderiv q r).fst
    have he := is_const_of_deriv_eq_zero (fun r ↦ (hd r).differentiableAt)
      (fun r ↦ (hd r).deriv) t 0
    exact he.trans (by rw [hzero]; rfl)
  have hpair (p : P) (t : ℝ) (x : E) : (p, (F t (p, x)).2) = F t (p, x) :=
    Prod.ext (hparam (p, x) t).symm rfl
  let D (p : P) (t : ℝ) : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ :=
    { toEquiv :=
        { toFun := fun x ↦ (F t (p, x)).2
          invFun := fun x ↦ (F (-t) (p, x)).2
          left_inv := fun x ↦ by
            change (F (-t) (p, (F t (p, x)).2)).2 = x
            rw [hpair, ← hinv, (F t).symm_apply_apply]
          right_inv := fun x ↦ by
            change (F t (p, (F (-t) (p, x)).2)).2 = x
            rw [hpair, ← hinv, (F t).apply_symm_apply] }
      contMDiff_toFun := (hF.comp
        (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).snd.contMDiff
      contMDiff_invFun := (hF.comp
        (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).snd.contMDiff }
  have hD : ContDiff ℝ ∞ (fun q : P × ℝ × E ↦ D q.1 q.2.1 q.2.2) :=
    (hF.comp (contDiff_snd.fst.prodMk (contDiff_fst.prodMk contDiff_snd.snd))).snd
  refine ⟨D, hD, ?_, ?_, ?_, ?_⟩
  · intro p hp x t
    have hd : HasDerivAt (fun r ↦ (F r (p, x)).2) (W (F t (p, x))).2 t :=
      (hderiv (p, x) t).snd
    have hs : (W (F t (p, x))).2 = v (p, D p t x) := by
      change c + χ (F t (p, x)).1 • (v (F t (p, x)) - c) = _
      rw [← hpair, hχone hp]
      simp only [Pi.one_apply, one_smul]
      change c + (v (p, D p t x) - c) = _
      abel
    rw [hs] at hd
    exact hd
  · intro p
    apply Diffeomorph.ext
    intro x
    change (F 0 (p, x)).2 = x
    rw [hzero]
    rfl
  · intro p s t
    apply Diffeomorph.ext
    intro x
    change (F (s + t) (p, x)).2 = (F t (p, (F s (p, x)).2)).2
    rw [hpair, hadd]
    rfl
  · intro p t
    apply Diffeomorph.ext
    exact fun _ ↦ rfl

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/ODE/Flow/Planar/ParameterizedConstantFlow.lean ======

-- ====== begin DifferentialGeometry/Topology/Connected/RectangleComplement.lean ======
section


open Set

namespace DifferentialGeometry.Topology

theorem isConnected_compl_openRectangle (a b c d : ℝ) :
    IsConnected {z : ℂ | z.re ≤ a ∨ b ≤ z.re ∨ z.im ≤ c ∨ d ≤ z.im} := by
  let L : Set ℂ := {z | z.re ≤ a}
  let R : Set ℂ := {z | b ≤ z.re}
  let B : Set ℂ := {z | z.im ≤ c}
  let T : Set ℂ := {z | d ≤ z.im}
  have hL : IsConnected L := (convex_halfSpace_re_le a).isConnected ⟨⟨a, 0⟩, by simp⟩
  have hR : IsConnected R := (convex_halfSpace_re_ge b).isConnected ⟨⟨b, 0⟩, by simp⟩
  have hB : IsConnected B := (convex_halfSpace_im_le c).isConnected ⟨⟨0, c⟩, by simp⟩
  have hT : IsConnected T := (convex_halfSpace_im_ge d).isConnected ⟨⟨0, d⟩, by simp⟩
  have hLB : IsConnected (L ∪ B) :=
    IsConnected.union ⟨⟨a, c⟩, by simp [L], by simp [B]⟩ hL hB
  have hRT : IsConnected (R ∪ T) :=
    IsConnected.union ⟨⟨b, d⟩, by simp [R], by simp [T]⟩ hR hT
  have hconn : IsConnected ((L ∪ B) ∪ (R ∪ T)) :=
    IsConnected.union ⟨⟨a, d⟩, Or.inl (by simp [L]), Or.inr (by simp [T])⟩ hLB hRT
  convert hconn using 1
  ext z
  change (z.re ≤ a ∨ b ≤ z.re ∨ z.im ≤ c ∨ d ≤ z.im) ↔
    ((z.re ≤ a ∨ z.im ≤ c) ∨ b ≤ z.re ∨ d ≤ z.im)
  tauto

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Connected/RectangleComplement.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/ComplexLogarithm.lean ======
section


noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞}

theorem contMDiff_logarithm_of_continuous {f g : M → ℂ}
    (hf : ContMDiff I 𝓘(ℝ, ℂ) n f) (hg : Continuous g)
    (hexp : ∀ x, Complex.exp (g x) = f x) : ContMDiff I 𝓘(ℝ, ℂ) n g := by
  intro x
  let q : M → ℂ := fun y ↦ f y * (f x)⁻¹
  have hq : ContMDiff I 𝓘(ℝ, ℂ) n q :=
    contDiff_mul.contMDiff.comp (hf.prodMk_space contMDiff_const)
  have hxq : q x = 1 := mul_inv_cancel₀ ((hexp x) ▸ Complex.exp_ne_zero (g x))
  have hlog : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n Complex.log (q x) := by
    apply (Complex.contDiffAt_log (n := n) ?_).restrict_scalars ℝ |>.contMDiffAt
    rw [hxq]
    exact Complex.one_mem_slitPlane
  have hlocal : ContMDiffAt I 𝓘(ℝ, ℂ) n (fun y ↦ g x + Complex.log (q y)) x :=
    contMDiffAt_const.add (hlog.comp x (hq x))
  apply hlocal.congr_of_eventuallyEq
  have hc : ContinuousAt (fun y ↦ (g y - g x).im) x :=
    Complex.continuous_im.continuousAt.comp (hg.continuousAt.sub continuousAt_const)
  have hn : ∀ᶠ y in 𝓝 x, (g y - g x).im ∈ Ioo (-Real.pi) Real.pi :=
    hc.eventually (isOpen_Ioo.mem_nhds (by simpa using
      (show (0 : ℝ) ∈ Ioo (-Real.pi) Real.pi from ⟨by linarith [Real.pi_pos], Real.pi_pos⟩)))
  filter_upwards [hn] with y hy
  have he : q y = Complex.exp (g y - g x) := by
    dsimp only [q]
    rw [Complex.exp_sub, hexp, hexp, div_eq_mul_inv]
  rw [he, Complex.log_exp hy.1 hy.2.le]
  ring

theorem exists_contMDiff_logarithm [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    {f : M → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) n f) (hne : ∀ x, f x ≠ 0)
    (x₀ : M) (z₀ : ℂ) (hz₀ : Complex.exp z₀ = f x₀) :
    ∃ g : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) n g ∧ g x₀ = z₀ ∧
      ∀ x, Complex.exp (g x) = f x := by
  let F : C(M, {z : ℂ // z ≠ 0}) :=
    ⟨fun x ↦ ⟨f x, hne x⟩, hf.continuous.subtype_mk _⟩
  obtain ⟨g, ⟨hg₀, hg⟩, _⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    F x₀ z₀ (Subtype.ext hz₀)
  have he (x : M) : Complex.exp (g x) = f x :=
    congrArg Subtype.val (congrFun hg x)
  exact ⟨g, contMDiff_logarithm_of_continuous hf g.continuous he, hg₀, he⟩

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/ComplexLogarithm.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/NonvanishingHomotopy.lean ======
section


noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}

private theorem logarithm_eq_zero_on_preconnected {g : M → ℂ} {U : Set M}
    (hU : IsPreconnected U) (hg : ContinuousOn g U)
    (hexp : ∀ x ∈ U, Complex.exp (g x) = 1)
    {x₀ : M} (hx₀ : x₀ ∈ U) (hg₀ : g x₀ = 0) : EqOn g (fun _ ↦ 0) U := by
  apply Complex.isCoveringMap_exp.eqOn_of_comp_eqOn hU hg continuousOn_const ?_ hx₀ hg₀
  intro x hx
  apply Subtype.ext
  exact (hexp x hx).trans Complex.exp_zero.symm

theorem exists_smooth_nonvanishing_homotopy_relative
    [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    {f : M → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) (hne : ∀ x, f x ≠ 0)
    {U : Set M} (hU : IsConnected U) (hfixed : ∀ x ∈ U, f x = 1) :
    ∃ Φ : ℝ × M → ℂ,
      ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℂ) ∞ Φ ∧
      (∀ t x, Φ (t, x) ≠ 0) ∧
      (∀ x, Φ (0, x) = f x) ∧
      (∀ x, Φ (1, x) = 1) ∧
      ∀ t x, x ∈ U → Φ (t, x) = 1 := by
  obtain ⟨x₀, hx₀⟩ := hU.nonempty
  obtain ⟨g, hg, hg₀, hexp⟩ := exists_contMDiff_logarithm hf hne x₀ 0
    ((Complex.exp_zero).trans (hfixed x₀ hx₀).symm)
  have hgz : EqOn g (fun _ ↦ 0) U := logarithm_eq_zero_on_preconnected hU.isPreconnected
    hg.continuous.continuousOn (fun x hx ↦ (hexp x).trans (hfixed x hx)) hx₀ hg₀
  let Φ : ℝ × M → ℂ := fun p ↦ Complex.exp ((1 - p.1) • g p.2)
  have he : ContDiff ℝ ∞ Complex.exp :=
    (show ContDiff ℂ ∞ Complex.exp from Complex.contDiff_exp).restrict_scalars ℝ
  have ht : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M ↦ 1 - p.1) :=
    contMDiff_const.sub contMDiff_fst
  have hΦ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℂ) ∞ Φ :=
    he.contMDiff.comp (ht.smul (hg.comp contMDiff_snd))
  exact ⟨Φ, hΦ, fun _ _ ↦ Complex.exp_ne_zero _, by simpa [Φ] using hexp,
    by simp [Φ], fun t x hx ↦ by simp [Φ, hgz hx]⟩

theorem exists_smooth_nonvanishing_homotopy_of_compactMulSupport
    {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hne : ∀ z, f z ≠ 0)
    (hc : HasCompactMulSupport f) :
    ∃ Φ : ℝ × ℂ → ℂ,
      ContDiff ℝ ∞ Φ ∧
      (∀ t z, Φ (t, z) ≠ 0) ∧
      (∀ z, Φ (0, z) = f z) ∧
      (∀ z, Φ (1, z) = 1) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ t, mulTSupport (fun z ↦ Φ (t, z)) ⊆ Metric.closedBall 0 r := by
  obtain ⟨r, hr, hsupport⟩ := hc.isCompact.isBounded.subset_closedBall_lt 0 (0 : ℂ)
  have hd : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank]
    norm_num
  have hU := (DifferentialGeometry.Topology.isPathConnected_compl_closedBall hd (0 : ℂ) r).isConnected
  have hfixed (z : ℂ) (hz : z ∈ (Metric.closedBall (0 : ℂ) r)ᶜ) : f z = 1 :=
    image_eq_one_of_notMem_mulTSupport (fun hs ↦ hz (hsupport hs))
  obtain ⟨Φ, hΦ, hnonzero, hzero, hone, hout⟩ :=
    exists_smooth_nonvanishing_homotopy_relative hf.contMDiff hne hU hfixed
  have hparam : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) ∞
      (fun p : ℝ × ℂ ↦ p) := contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff
  refine ⟨Φ, (hΦ.comp hparam).contDiff, hnonzero, hzero, hone, r, hr, ?_⟩
  intro t
  apply closure_minimal _ Metric.isClosed_closedBall
  intro z hz
  by_contra hzball
  exact hz (hout t z hzball)

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/NonvanishingHomotopy.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/RectangleFieldDeformation.lean ======
section


noncomputable section
open Set
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.Manifold

theorem exists_rectangle_deformation_with_smooth_flows
    {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hne : ∀ z, f z ≠ 0)
    (a b c d : ℝ)
    (hfixed : ∀ z : ℂ, z.re ≤ a ∨ b ≤ z.re ∨ z.im ≤ c ∨ d ≤ z.im → f z = 1) :
    ∃ V : ℝ × ℂ → ℂ, ContDiff ℝ ∞ V ∧
      (∀ p z, V (p, z) ≠ 0) ∧ (∀ z, V (0, z) = f z) ∧ (∀ z, V (1, z) = 1) ∧
      (∀ p z, z.re ≤ a ∨ b ≤ z.re ∨ z.im ≤ c ∨ d ≤ z.im → V (p, z) = 1) ∧
      ∃ φ : ℝ → _root_.Flow ℝ ℂ,
        ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℂ ↦ φ q.1 q.2.1 q.2.2) ∧
        (∀ p ∈ Icc (0 : ℝ) 1, ∀ z t,
          HasDerivAt (fun s ↦ φ p s z) (V (p, φ p t z)) t) ∧
        ∀ t z, φ 1 t z = z + t • (1 : ℂ) := by
  obtain ⟨V, hVm, hnz, hzero, hone, hout⟩ :=
    exists_smooth_nonvanishing_homotopy_relative hf.contMDiff hne
      (DifferentialGeometry.Topology.isConnected_compl_openRectangle a b c d) hfixed
  have hparam : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) ∞
      (fun p : ℝ × ℂ ↦ p) := contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff
  have hV : ContDiff ℝ ∞ V := (hVm.comp hparam).contDiff
  let K : Set ℂ := Complex.reProdIm (Icc a b) (Icc c d)
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have houtside (p : ℝ) (z : ℂ) (hz : z ∉ K) : V (p, z) = 1 := by
    apply hout p z
    by_contra h
    change ¬ (z.re ≤ a ∨ b ≤ z.re ∨ z.im ≤ c ∨ d ≤ z.im) at h
    push Not at h
    exact hz ⟨⟨h.1.le, h.2.1.le⟩, h.2.2.1.le, h.2.2.2.le⟩
  obtain ⟨D, hD, hderiv, hDzero, hadd, _⟩ :=
    DifferentialGeometry.Analysis.exists_smoothFlow_family_of_uniform_const_off_compact hV (1 : ℂ)
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hK houtside
  let φ (p : ℝ) : _root_.Flow ℝ ℂ := {
    toFun := fun t z ↦ D p t z
    cont' := (hD.comp (contDiff_const.prodMk contDiff_id)).continuous
    map_add' := fun t s z ↦ by rw [add_comm, hadd]; rfl
    map_zero' := fun z ↦ by rw [hDzero]; rfl }
  refine ⟨V, hV, hnz, hzero, hone, hout, φ, hD, hderiv, ?_⟩
  intro t z
  have he := DifferentialGeometry.Analysis.integralCurve_eq_translation_on_constant_hyperplane
    ((hV.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp))
    (0 : ℂ →L[ℝ] ℝ) (1 : ℂ) (b := 0) (by simp) (fun w _ ↦ hone w)
    (γ := fun s ↦ φ 1 s z) (fun s ↦ hderiv 1 (by norm_num) z s) (t := 0) (by simp) t
  simpa only [(φ 1).map_zero_apply, sub_zero] using he

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/RectangleFieldDeformation.lean ======
