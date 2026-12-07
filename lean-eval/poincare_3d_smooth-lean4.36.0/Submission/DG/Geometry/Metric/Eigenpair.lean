-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/FiniteDimensional/BilinearEigenpairDerivative.lean, DifferentialGeometry/Analysis/Spectral/FiniteDimensional/SmoothBilinearEigenpair.lean, DifferentialGeometry/Bundle/RightInverse.lean, DifferentialGeometry/Topology/Manifold/SmoothBilinearEigenpair.lean, DifferentialGeometry/Geometry/Metric/Eigenpair.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Submission.DG.Analysis.Calculus.Inverse.VectorParameterizedInverse
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Submission.DG.Geometry.Metric.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/FiniteDimensional/BilinearEigenpairDerivative.lean ======
section


noncomputable section

namespace DifferentialGeometry.Analysis

theorem bijective_fderiv_bilinear_normalized_eigenpair
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ u v : E, B u v = B v u)
    (hA : ∀ u v : E, B (A u) v = B u (A v))
    (μ : ℝ) (w : E) (hw : B w w = 1) (heigen : A w = μ • w)
    (hsimple : Module.End.eigenspace A.toLinearMap μ = Submodule.span ℝ {w}) :
    Function.Bijective (fderiv ℝ
      (fun q : ℝ × E ↦ ((B q.2 q.2 - 1) / 2, A q.2 - q.1 • q.2)) (μ, w)) := by
  let S := ContinuousLinearMap.snd ℝ ℝ E
  let F := ContinuousLinearMap.fst ℝ ℝ E
  let K := ((B w).comp S).prod (A.comp S - (μ • S + F.smulRight w))
  have hker (q : ℝ × E) (hq : K q = 0) : q = 0 := by
    have hor : B w q.2 = 0 := congrArg Prod.fst hq
    have heq : A q.2 = q.1 • w + μ • q.2 := by
      have h := sub_eq_zero.mp (congrArg Prod.snd hq)
      change A q.2 = μ • q.2 + q.1 • w at h
      rwa [add_comm] at h
    have hs := hA w q.2
    rw [heigen, map_smul, smul_apply, heq, map_add, map_smul, map_smul, hw, hor] at hs
    have hfirst : q.1 = 0 := by simpa only [smul_eq_mul, mul_zero, mul_one, zero_add, add_zero] using hs.symm
    rw [hfirst, zero_smul, zero_add] at heq
    have hmem : q.2 ∈ Submodule.span ℝ {w} := hsimple ▸ Module.End.mem_eigenspace_iff.mpr heq
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hc0 := hor
    rw [← hc, map_smul, hw] at hc0
    have hc' : c = 0 := by simpa only [smul_eq_mul, mul_one] using hc0
    have hsecond : q.2 = 0 := by simpa only [hc', zero_smul] using hc.symm
    exact Prod.ext hfirst hsecond
  have hinj : Function.Injective K := by
    intro a b hab
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub, hab, sub_self]
  have hbij : Function.Bijective K := ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hf : HasFDerivAt (fun q : ℝ × E ↦ (B q.2 q.2 - 1) / 2)
      ((B w).comp S) (μ, w) := by
    have h := (((B.hasFDerivAt.comp (μ, w)
      (show HasFDerivAt (Prod.snd : ℝ × E → E) S (μ, w) from hasFDerivAt_snd)).clm_apply
      (show HasFDerivAt (Prod.snd : ℝ × E → E) S (μ, w) from hasFDerivAt_snd)).sub_const 1).mul_const (1 / 2 : ℝ)
    convert h using 1 <;> first
      | rfl
      | (funext q; simp [div_eq_mul_inv])
      | (apply ContinuousLinearMap.ext
         intro q
         change B w q.2 = (1 / 2 : ℝ) * (B w q.2 + B q.2 w)
         rw [hB q.2 w]
         ring)
  have hg : HasFDerivAt (fun q : ℝ × E ↦ A q.2 - q.1 • q.2)
      (A.comp S - (μ • S + F.smulRight w)) (μ, w) :=
    (A.hasFDerivAt.comp (μ, w) (show HasFDerivAt (Prod.snd : ℝ × E → E) S (μ, w) from
      hasFDerivAt_snd)).sub ((show HasFDerivAt (Prod.fst : ℝ × E → ℝ) F (μ, w) from
      hasFDerivAt_fst).smul hasFDerivAt_snd)
  rw [(hf.prodMk hg).fderiv]
  exact hbij

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/FiniteDimensional/BilinearEigenpairDerivative.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/FiniteDimensional/SmoothBilinearEigenpair.lean ======
section


noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace DifferentialGeometry.Analysis

theorem exists_smooth_bilinear_normalized_eigenpair
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : P → E →L[ℝ] E) (B : P → E →L[ℝ] E →L[ℝ] ℝ)
    {U : Set P} (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U)
    {p₀ : P} (hp₀ : p₀ ∈ U) (hsym : ∀ u v : E, B p₀ u v = B p₀ v u)
    (hself : ∀ u v : E, B p₀ (A p₀ u) v = B p₀ u (A p₀ v))
    (μ₀ : ℝ) (w₀ : E) (hw₀ : B p₀ w₀ w₀ = 1) (heigen : A p₀ w₀ = μ₀ • w₀)
    (hsimple : Module.End.eigenspace (A p₀).toLinearMap μ₀ = Submodule.span ℝ {w₀}) :
    ∃ V : Set P, IsOpen V ∧ p₀ ∈ V ∧ V ⊆ U ∧
      ∃ (μ : P → ℝ) (w : P → E), ContDiffOn ℝ ∞ μ V ∧ ContDiffOn ℝ ∞ w V ∧
        μ p₀ = μ₀ ∧ w p₀ = w₀ ∧ ∀ p ∈ V, B p (w p) (w p) = 1 ∧ A p (w p) = μ p • w p := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let f : P × (ℝ × E) → ℝ × E := fun q ↦
    ((B q.1 q.2.2 q.2.2 - 1) / 2, A q.1 q.2.2 - q.2.1 • q.2.2)
  let q₀ : P × (ℝ × E) := (p₀, μ₀, w₀)
  have hq₀ : q₀ ∈ U ×ˢ univ := ⟨hp₀, mem_univ _⟩
  have hf : ContDiffOn ℝ ∞ f (U ×ˢ univ) := by
    have hAp : ContDiffOn ℝ ∞ (fun q : P × (ℝ × E) ↦ A q.1) (U ×ˢ univ) :=
      hA.comp contDiffOn_fst (fun _ h ↦ h.1)
    have hs : ContDiffOn ℝ ∞ (fun q : P × (ℝ × E) ↦ q.2.2) (U ×ˢ univ) :=
      contDiffOn_snd.snd
    have hBp : ContDiffOn ℝ ∞ (fun q : P × (ℝ × E) ↦ B q.1) (U ×ˢ univ) :=
      hB.comp contDiffOn_fst (fun _ h ↦ h.1)
    exact ((((hBp.clm_apply hs).clm_apply hs).sub contDiffOn_const).div_const 2).prodMk
      ((hAp.clm_apply contDiffOn_snd.snd).sub (contDiffOn_snd.fst.smul contDiffOn_snd.snd))
  let D := fderiv ℝ (fun q : ℝ × E ↦ ((B p₀ q.2 q.2 - 1) / 2, A p₀ q.2 - q.1 • q.2)) (μ₀, w₀)
  have hbij : Function.Bijective D :=
    bijective_fderiv_bilinear_normalized_eigenpair (A p₀) (B p₀) hsym hself μ₀ w₀ hw₀ heigen hsimple
  let L : (ℝ × E) ≃L[ℝ] (ℝ × E) := (LinearEquiv.ofBijective D.toLinearMap hbij).toContinuousLinearEquiv
  have hslice := (((hf.contDiffAt ((hU.prod isOpen_univ).mem_nhds hq₀)).differentiableAt
    (by simp)).hasFDerivAt).comp (μ₀, w₀)
      ((hasFDerivAt_const p₀ (μ₀, w₀)).prodMk (hasFDerivAt_id (μ₀, w₀)))
  have hvertical : ∀ q : ℝ × E, fderiv ℝ f q₀ (0, q) = L q := by
    intro q
    have h := congrArg (fun K : (ℝ × E) →L[ℝ] (ℝ × E) ↦ K q) hslice.fderiv
    exact h.symm
  obtain ⟨e, he₀, _, _, hei, he, hparam⟩ :=
    exists_localInverse_preserving_vector_parameter hf (hU.prod isOpen_univ) hq₀ L hvertical
  have hf₀ : f q₀ = 0 := by
    change ((B p₀ w₀ w₀ - 1) / 2, A p₀ w₀ - μ₀ • w₀) = 0
    simp [hw₀, heigen]
  have heval : e q₀ = (p₀, 0) := by rw [he, hf₀]
  have htarget : (p₀, (0 : ℝ × E)) ∈ e.target := heval ▸ e.map_source he₀
  let V := U ∩ (fun p : P ↦ (p, (0 : ℝ × E))) ⁻¹' e.target
  have hVo : IsOpen V := hU.inter (e.open_target.preimage (continuous_id.prodMk continuous_const))
  let s : P → ℝ × E := fun p ↦ (e.symm (p, 0)).2
  have hs : ContDiffOn ℝ ∞ s V :=
    (hei.comp (s := V) (contDiffOn_id.prodMk contDiffOn_const) (fun _ h ↦ h.2)).snd
  have hs₀ : s p₀ = (μ₀, w₀) := by
    change (e.symm (p₀, 0)).2 = (μ₀, w₀)
    rw [← heval, e.left_inv he₀]
  refine ⟨V, hVo, ⟨hp₀, htarget⟩, inter_subset_left, (fun p ↦ (s p).1),
    (fun p ↦ (s p).2), hs.fst, hs.snd, congrArg Prod.fst hs₀, congrArg Prod.snd hs₀, ?_⟩
  intro p hp
  have hroot := hparam (p, 0) hp.2
  have hpair : (p, s p) = e.symm (p, 0) := Prod.ext hroot.1.symm rfl
  have heq : f (p, s p) = 0 := (congrArg f hpair).trans hroot.2
  have hnorm := congrArg Prod.fst heq
  have heigen' := congrArg Prod.snd heq
  change (B p (s p).2 (s p).2 - 1) / 2 = 0 at hnorm
  change A p (s p).2 - (s p).1 • (s p).2 = 0 at heigen'
  exact ⟨by linarith only [hnorm], sub_eq_zero.mp heigen'⟩

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/FiniteDimensional/SmoothBilinearEigenpair.lean ======

-- ====== begin DifferentialGeometry/Bundle/RightInverse.lean ======
section


set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.VectorBundle

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : WithTop ℕ∞}

omit [CompleteSpace G] in
theorem contMDiffOn_clm_apply_iff [FiniteDimensional ℝ F]
    {A : M → F →L[ℝ] G} {U : Set M} :
    ContMDiffOn I 𝓘(ℝ, F →L[ℝ] G) n A U ↔
      ∀ v, ContMDiffOn I 𝓘(ℝ, G) n (fun x ↦ A x v) U := by
  refine ⟨fun h v ↦ h.clm_apply contMDiffOn_const, fun h ↦ ?_⟩
  let d := Module.finrank ℝ F
  have hd : d = Module.finrank ℝ (Fin d → ℝ) := (Module.finrank_fin_fun ℝ).symm
  let e₁ := ContinuousLinearEquiv.ofFinrankEq hd
  let e₂ := (e₁.arrowCongr (1 : G ≃L[ℝ] G)).trans
    (ContinuousLinearEquiv.piRing (Fin d))
  have he : ContMDiffOn I 𝓘(ℝ, Fin d → G) n (fun x ↦ e₂ (A x)) U :=
    contMDiffOn_pi_space.mpr (fun i ↦ h (e₁.symm (Pi.single i 1)))
  exact (e₂.symm.contDiff.contMDiff.comp_contMDiffOn he).congr (fun x _ ↦ by simp)

theorem exists_contMDiffOn_rightInverse
    {A : M → F →L[ℝ] G} {U : Set M} {x₀ : M}
    (hA : ContMDiffOn I 𝓘(ℝ, F →L[ℝ] G) n A U)
    (hU : U ∈ 𝓝 x₀) (hsplit : (A x₀).HasRightInverse) :
    ∃ V ∈ 𝓝 x₀, V ⊆ U ∧ ∃ R : M → G →L[ℝ] F,
      ContMDiffOn I 𝓘(ℝ, G →L[ℝ] F) n R V ∧
      ∀ x ∈ V, Function.RightInverse (R x) (A x) := by
  let R₀ := hsplit.rightInverse
  let B : M → G →L[ℝ] G := fun x ↦ (A x).comp R₀
  have hB : ContMDiffOn I 𝓘(ℝ, G →L[ℝ] G) n B U :=
    hA.clm_comp contMDiffOn_const
  have hB₀ : B x₀ = ContinuousLinearMap.id ℝ G := by
    ext v
    exact hsplit.rightInverse_rightInverse v
  have hopen : IsOpen {L : G →L[ℝ] G | L.IsInvertible} :=
    ContinuousLinearEquiv.isOpen
  have hnear : {x | (B x).IsInvertible} ∈ 𝓝 x₀ := by
    change B ⁻¹' {L : G →L[ℝ] G | L.IsInvertible} ∈ 𝓝 x₀
    apply (hB.continuousOn.continuousAt hU).preimage_mem_nhds
    apply hopen.mem_nhds
    rw [hB₀]
    exact ⟨ContinuousLinearEquiv.refl ℝ G, rfl⟩
  refine ⟨U ∩ {x | (B x).IsInvertible}, Filter.inter_mem hU hnear,
    Set.inter_subset_left, (fun x ↦ R₀.comp (B x).inverse), ?_, ?_⟩
  · intro x hx
    exact contMDiffWithinAt_const.clm_comp
      (hx.2.contDiffAt_map_inverse.comp_contMDiffWithinAt
        ((hB x hx.1).mono Set.inter_subset_left))
  · intro x hx v
    exact hx.2.self_apply_inverse v

end DifferentialGeometry.Geometry.VectorBundle
end
end
-- ====== end DifferentialGeometry/Bundle/RightInverse.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SmoothBilinearEigenpair.lean ======
section


noncomputable section
open Set
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.Manifold

theorem exists_contMDiff_bilinear_normalized_eigenpair
    {P H M E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [TopologicalSpace H] {I : ModelWithCorners ℝ P H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : M → E →L[ℝ] E) (B : M → E →L[ℝ] E →L[ℝ] ℝ)
    {U : Set M} (hU : IsOpen U)
    (hA : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) ∞ A U)
    (hB : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ B U)
    {p₀ : M} (hp₀ : p₀ ∈ U) (hsym : ∀ u v : E, B p₀ u v = B p₀ v u)
    (hself : ∀ u v : E, B p₀ (A p₀ u) v = B p₀ u (A p₀ v))
    (μ₀ : ℝ) (w₀ : E) (hw₀ : B p₀ w₀ w₀ = 1) (heigen : A p₀ w₀ = μ₀ • w₀)
    (hsimple : Module.End.eigenspace (A p₀).toLinearMap μ₀ = Submodule.span ℝ {w₀}) :
    ∃ V : Set M, IsOpen V ∧ p₀ ∈ V ∧ V ⊆ U ∧
      ∃ (μ : M → ℝ) (w : M → E), ContMDiffOn I 𝓘(ℝ) ∞ μ V ∧
        ContMDiffOn I 𝓘(ℝ, E) ∞ w V ∧ μ p₀ = μ₀ ∧ w p₀ = w₀ ∧
        ∀ p ∈ V, B p (w p) (w p) = 1 ∧ A p (w p) = μ p • w p := by
  let c : OpenPartialHomeomorph M P :=
    { toPartialEquiv := extChartAt I p₀
      open_source := isOpen_extChartAt_source p₀
      open_target := isOpen_extChartAt_target p₀
      continuousOn_toFun := continuousOn_extChartAt p₀
      continuousOn_invFun := continuousOn_extChartAt_symm p₀ }
  have hp : p₀ ∈ c.source := mem_extChartAt_source p₀
  let D := c.target ∩ c.symm ⁻¹' U
  have hD : IsOpen D := c.isOpen_inter_preimage_symm hU
  have hpD : c p₀ ∈ D := ⟨c.map_source hp, by
    change c.symm (c p₀) ∈ U
    rwa [c.left_inv hp]⟩
  have hc : ContMDiffOn I 𝓘(ℝ, P) ∞ c c.source :=
    (contMDiffOn_extChartAt (I := I) (x := p₀)).mono (fun z hz ↦ by
      have hz' : z ∈ (extChartAt I p₀).source := hz
      simpa only [extChartAt_source] using hz')
  have hci : ContMDiffOn 𝓘(ℝ, P) I ∞ c.symm D :=
    (contMDiffOn_extChartAt_symm (I := I) p₀).mono inter_subset_left
  obtain ⟨W, hWo, hpW, hWD, μ, w, hμ, hw, hμ₀, hw₀', heq⟩ :=
    DifferentialGeometry.Analysis.exists_smooth_bilinear_normalized_eigenpair
      (A ∘ c.symm) (B ∘ c.symm) hD
      (hA.comp hci (fun _ hz ↦ hz.2)).contDiffOn
      (hB.comp hci (fun _ hz ↦ hz.2)).contDiffOn hpD
      (by simpa only [Function.comp_apply, c.left_inv hp] using hsym)
      (by simpa only [Function.comp_apply, c.left_inv hp] using hself)
      μ₀ w₀ (by simpa only [Function.comp_apply, c.left_inv hp] using hw₀)
      (by simpa only [Function.comp_apply, c.left_inv hp] using heigen)
      (by simpa only [Function.comp_apply, c.left_inv hp] using hsimple)
  let V := c.source ∩ c ⁻¹' W
  refine ⟨V, c.isOpen_inter_preimage hWo, ⟨hp, hpW⟩, ?_, μ ∘ c, w ∘ c,
    hμ.contMDiffOn.comp (hc.mono inter_subset_left) (fun _ hz ↦ hz.2),
    hw.contMDiffOn.comp (hc.mono inter_subset_left) (fun _ hz ↦ hz.2), hμ₀, hw₀', ?_⟩
  · intro z hz
    have hu := (hWD hz.2).2
    change c.symm (c z) ∈ U at hu
    rwa [c.left_inv hz.1] at hu
  · intro z hz
    simpa only [Function.comp_apply, c.left_inv hz.1] using heq (c z) hz.2

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/SmoothBilinearEigenpair.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Eigenpair.lean ======
section


noncomputable section
open Set Bundle
open scoped ContDiff Manifold
open DifferentialGeometry

namespace DifferentialGeometry.Geometry.VectorBundle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem frame_section_smooth
    (e : Trivialization E (TotalSpace.proj : TangentBundle I M → M))
    [MemTrivializationAtlas e] {U : Set M} (hU : U ⊆ e.baseSet)
    {v : M → E} (hv : ContMDiffOn I 𝓘(ℝ, E) ∞ v U) :
    ContMDiffOn I I.tangent ∞ (fun x ↦ (⟨x, e.symmL ℝ x (v x)⟩ : TangentBundle I M)) U := by
  rw [e.contMDiffOn_iff (fun x hx ↦ e.mem_source.mpr (hU hx))]
  refine ⟨contMDiffOn_id, hv.congr ?_⟩
  intro x hx
  rw [e.symmL_apply (hU hx), e.apply_mk_symm (hU hx)]

theorem exists_smooth_metric_normalized_eigenpair
    (g : SmoothRiemannianMetric I M)
    (A : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
    {U : Set M} (hU : IsOpen U)
    (hA : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) x (A x)) U)
    {x₀ : M} (hx₀ : x₀ ∈ U)
    (hself : ∀ u v : TangentSpace I x₀, g.inner x₀ (A x₀ u) v = g.inner x₀ u (A x₀ v))
    (μ₀ : ℝ) (w₀ : TangentSpace I x₀) (hw₀ : g.inner x₀ w₀ w₀ = 1)
    (heigen : A x₀ w₀ = μ₀ • w₀)
    (hsimple : Module.End.eigenspace (A x₀).toLinearMap μ₀ = Submodule.span ℝ {w₀}) :
    ∃ V : Set M, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧
      ∃ (μ : M → ℝ) (w : ∀ x : M, TangentSpace I x),
        ContMDiffOn I 𝓘(ℝ) ∞ μ V ∧
        ContMDiffOn I I.tangent ∞ (fun x ↦ (⟨x, w x⟩ : TangentBundle I M)) V ∧
        μ x₀ = μ₀ ∧ w x₀ = w₀ ∧
        ∀ x ∈ V, g.inner x (w x) (w x) = 1 ∧ A x (w x) = μ x • w x := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let e := trivializationAt E (TangentSpace I : M → Type _) x₀
  have hx : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let D := U ∩ e.baseSet
  let C : M → E →L[ℝ] E := fun x ↦
    (e.continuousLinearMapAt ℝ x).comp ((A x).comp (e.symmL ℝ x))
  let B : M → E →L[ℝ] E →L[ℝ] ℝ := fun x ↦ LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ (g.inner x (e.symmL ℝ x v)).comp (e.symmL ℝ x)
      map_add' := by
        intro v w
        ext u
        simp only [map_add, ContinuousLinearMap.comp_apply, add_apply]
      map_smul' := by
        intro c v
        ext u
        simp only [map_smul, ContinuousLinearMap.comp_apply, smul_apply]
        rfl }
  have hC : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) ∞ C D := by
    apply contMDiffOn_clm_apply_iff.mpr
    intro v
    have hv := frame_section_smooth e (U := D) inter_subset_right (contMDiffOn_const (c := v))
    have ha := ContMDiffOn.clm_bundle_apply (E₁ := TangentSpace I) (E₂ := TangentSpace I)
      (b := id) (ϕ := A) (v := fun x ↦ e.symmL ℝ x v) (hA.mono inter_subset_left) hv
    have hc := (e.contMDiffOn (IB := I) (n := ∞)).comp ha
      (fun x hx ↦ e.mem_source.mpr hx.2)
    exact (contMDiff_snd.comp_contMDiffOn hc).congr (fun x hx ↦
      e.continuousLinearMapAt_apply_of_mem ℝ hx.2 _)
  have hB : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ B D := by
    apply contMDiffOn_clm_apply_iff.mpr
    intro v
    apply contMDiffOn_clm_apply_iff.mpr
    intro w
    have hv := frame_section_smooth e (U := D) inter_subset_right (contMDiffOn_const (c := v))
    have hw := frame_section_smooth e (U := D) inter_subset_right (contMDiffOn_const (c := w))
    have ht := ContMDiffOn.clm_bundle_apply₂ (E₁ := TangentSpace I) (E₂ := TangentSpace I)
      (E₃ := fun _ : M ↦ ℝ) (b := id) (ψ := g.inner)
      (v := fun x ↦ e.symmL ℝ x v) (w := fun x ↦ e.symmL ℝ x w) g.contMDiff.contMDiffOn hv hw
    intro x hx
    exact (contMDiffWithinAt_totalSpace.mp (ht x hx)).2
  let p := e.continuousLinearEquivAt ℝ x₀ hx
  have hp (v : TangentSpace I x₀) : e.symmL ℝ x₀ (p v) = v := by
    simpa only [p, Trivialization.symm_continuousLinearEquivAt_eq] using p.symm_apply_apply v
  have hCp (v : TangentSpace I x₀) : C x₀ (p v) = p (A x₀ v) := by
    change e.continuousLinearMapAt ℝ x₀ (A x₀ (e.symmL ℝ x₀ (p v))) = p (A x₀ v)
    rw [hp]
    simp only [p, Trivialization.coe_continuousLinearEquivAt_eq]
  have hCs (v : E) : e.symmL ℝ x₀ (C x₀ v) = A x₀ (e.symmL ℝ x₀ v) := by
    exact e.symmL_continuousLinearMapAt (R := ℝ) hx _
  have hCe : C x₀ (p w₀) = μ₀ • p w₀ := by rw [hCp, heigen, map_smul]
  have hCsimple : Module.End.eigenspace (C x₀).toLinearMap μ₀ = Submodule.span ℝ {p w₀} := by
    apply le_antisymm
    · intro v hv
      have hve := Module.End.mem_eigenspace_iff.mp hv
      change C x₀ v = μ₀ • v at hve
      have ha : A x₀ (e.symmL ℝ x₀ v) = μ₀ • e.symmL ℝ x₀ v := by
        rw [← hCs, hve, map_smul]
      have hm : e.symmL ℝ x₀ v ∈ Submodule.span ℝ {w₀} :=
        hsimple ▸ Module.End.mem_eigenspace_iff.mpr ha
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
      apply Submodule.mem_span_singleton.mpr
      refine ⟨c, ?_⟩
      have hh := congrArg p hc
      rw [map_smul] at hh
      apply hh.trans
      simpa only [p, Trivialization.coe_continuousLinearEquivAt_eq] using
        e.continuousLinearMapAt_symmL (R := ℝ) hx v
    · apply Submodule.span_le.mpr
      intro v hv
      obtain rfl := Set.mem_singleton_iff.mp hv
      exact Module.End.mem_eigenspace_iff.mpr hCe
  obtain ⟨V, hVo, hxV, hVD, μ, w, hμ, hw, hμ₀, hw₀', heq⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_contMDiff_bilinear_normalized_eigenpair C B
      (hU.inter e.open_baseSet) hC hB (p₀ := x₀) ⟨hx₀, hx⟩
      (fun u v ↦ g.symm x₀ _ _)
      (by intro u v; change g.inner x₀ (e.symmL ℝ x₀ (C x₀ u)) (e.symmL ℝ x₀ v) =
            g.inner x₀ (e.symmL ℝ x₀ u) (e.symmL ℝ x₀ (C x₀ v))
          rw [hCs, hCs]; exact hself _ _)
      μ₀ (p w₀) (by change g.inner x₀ (e.symmL ℝ x₀ (p w₀)) (e.symmL ℝ x₀ (p w₀)) = 1
                    rwa [hp]) hCe hCsimple
  refine ⟨V, hVo, hxV, fun x hx ↦ (hVD hx).1, μ, (fun x ↦ e.symmL ℝ x (w x)),
    hμ, frame_section_smooth e (fun x hx ↦ (hVD hx).2) hw, hμ₀, ?_, ?_⟩
  · change e.symmL ℝ x₀ (w x₀) = w₀
    rw [hw₀', hp]
  · intro x hx
    refine ⟨(heq x hx).1, ?_⟩
    apply (e.continuousLinearEquivAt ℝ x (hVD hx).2).injective
    have hh := (heq x hx).2
    change e.continuousLinearMapAt ℝ x (A x (e.symmL ℝ x (w x))) = μ x • w x at hh
    simpa only [Trivialization.coe_continuousLinearEquivAt_eq, map_smul,
      e.continuousLinearMapAt_symmL (R := ℝ) (hVD hx).2] using hh

end DifferentialGeometry.Geometry.VectorBundle
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Eigenpair.lean ======
