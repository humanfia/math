import Submission.Port.RealIrreducible
import Mathlib
import Submission.Seed.Mandelbar.SecondIterate
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.PlaneUniformization
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.SurfaceNoncompact
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.UniformizedSurface

/-!
# Uniformization of the parabolic continuation surface

The universal cover of the continuation surface of the basin conjugacy is biholomorphic to `ℂ`
(`exists_plane_uniformization`), which yields the plane covering data `HasPlaneOrDiskCover` of
the classification (`saturation_bound_of_uniformized_surface`).
-/

open Set Filter Topology Metric Rado Function
open scoped Manifold ContDiff ComplexConjugate

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

/-- The tenth iterate of `Tantibar c` is holomorphic: it is the fifth iterate of the quartic
second iterate. -/
theorem analyticAt_tantibar_ten (c w : ℂ) :
    AnalyticAt ℂ ((LeanEval.ComplexAnalysis.Tantibar c)^[10]) w := by
  rw [show 10 = 2 * 5 from rfl, Submission.Seed.Mandelbar.iterate_two_mul]
  exact ((Polynomial.differentiable (Submission.Seed.Mandelbar.secondIterate c)).iterate
    5).analyticAt w

theorem clm_apply_one_ne_zero {L : ℂ →L[ℂ] ℂ} (h : L ≠ 0) : L 1 ≠ 0 := by
  intro h1
  apply h
  ext
  simpa using h1

/-- The composition of nonzero `ℂ`-linear endomorphisms of `ℂ` is nonzero. -/
theorem clm_comp_ne_zero {L₁ L₂ : ℂ →L[ℂ] ℂ} (h₁ : L₁ ≠ 0) (h₂ : L₂ ≠ 0) :
    L₁.comp L₂ ≠ 0 := by
  intro h
  have h1 : (L₁.comp L₂) 1 = L₂ 1 * L₁ 1 := by
    rw [ContinuousLinearMap.comp_apply]
    conv_lhs => rw [show L₂ 1 = L₂ 1 • (1 : ℂ) by rw [smul_eq_mul, mul_one]]
    rw [L₁.map_smul, smul_eq_mul]
  rw [h, ContinuousLinearMap.zero_apply] at h1
  rcases mul_eq_zero.mp h1.symm with h3 | h3
  · exact clm_apply_one_ne_zero h₂ h3
  · exact clm_apply_one_ne_zero h₁ h3

section Maps

variable {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]

/-- The differential of a composition of unramified holomorphic maps does not vanish. -/
theorem mfderiv_comp_ne_zero {f : Y → Z} {g : X → Y} {x : X}
    (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f (g x)) (hg : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω g x)
    (hf0 : mfderiv 𝓘(ℂ) 𝓘(ℂ) f (g x) ≠ 0) (hg0 : mfderiv 𝓘(ℂ) 𝓘(ℂ) g x ≠ 0) :
    mfderiv 𝓘(ℂ) 𝓘(ℂ) (f ∘ g) x ≠ 0 := by
  rw [mfderiv_comp x (hf.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))]
  exact clm_comp_ne_zero hf0 hg0

end Maps

section Inverse

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [T2Space X]

/-- An injective holomorphic function on a surface is unramified. -/
theorem mfderiv_ne_zero_of_injective {g : X → ℂ} (hg : HolomorphicOn g univ)
    (hgi : Function.Injective g) (x : X) : mfderiv 𝓘(ℂ) 𝓘(ℂ) g x ≠ 0 := by
  have hgc : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω g := holomorphicOn_univ_iff_contMDiff.mp hg
  rw [mfderiv_ne_zero_iff ((hgc x).mdifferentiableAt (by simp))]
  set e := chartAt ℂ x with he
  have hxe : x ∈ e.source := mem_chart_source ℂ x
  obtain ⟨r, hr, hrt⟩ := exists_chart_radius' e hxe
  have hbt : ball (e x) r ⊆ e.target := ball_subset_closedBall.trans hrt
  obtain ⟨hfa, hfi⟩ := chart_rep_univalent (x := x) (hg.mono (subset_univ _))
    (hgi.injOn) hbt (subset_univ _)
  exact deriv_ne_zero_of_inj isOpen_ball hfa.differentiableOn hfi (mem_ball_self hr)

/-- An injective holomorphic function on a surface is an open map. -/
theorem isOpenMap_of_injective {g : X → ℂ} (hg : HolomorphicOn g univ)
    (hgi : Function.Injective g) : IsOpenMap g := by
  refine isOpenMap_iff_nhds_le.mpr fun x ↦ ?_
  set e := chartAt ℂ x with he
  have hxe : x ∈ e.source := mem_chart_source ℂ x
  have ha : AnalyticAt ℂ (g ∘ e.symm) (e x) := hg x trivial
  have hnc : ¬ ∀ᶠ z in 𝓝 (e x), (g ∘ e.symm) z = (g ∘ e.symm) (e x) := by
    intro hev
    have hev' : ∀ᶠ y in 𝓝 x, g y = g x := by
      filter_upwards [(e.continuousAt hxe).eventually hev, e.open_source.mem_nhds hxe]
        with y hy hys
      simpa [Function.comp_apply, e.left_inv hys, e.left_inv hxe] using hy
    obtain ⟨N, hN, hNo, hxN⟩ := mem_nhds_iff.mp hev'
    obtain ⟨y, hyN, hyx⟩ := exists_mem_ne_of_isOpen hNo hxN x
    exact hyx (hgi (hN hyN))
  have h1 := (ha.eventually_constant_or_nhds_le_map_nhds).resolve_left hnc
  have h2 : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    have := e.continuousAt_symm (e.map_source hxe)
    rwa [ContinuousAt, e.left_inv hxe] at this
  have hval : (g ∘ e.symm) (e x) = g x := by simp [e.left_inv hxe]
  rw [hval] at h1
  exact h1.trans (by rw [← Filter.map_map]; exact Filter.map_mono h2)

end Inverse

/-- **Plane covering of the continuation surface.** -/
theorem hasPlaneOrDiskCover_of_continuation_surface {c z : ℂ} {E : ℂ → ℂ} {V : Set ℂ}
    (D : ParabolicContinuationSurface c z E V)
    (hFd : deriv ((LeanEval.ComplexAnalysis.Tantibar c)^[10]) z = 1)
    (hFdd : deriv (deriv ((LeanEval.ComplexAnalysis.Tantibar c)^[10])) z ≠ 0) :
    HasPlaneOrDiskCover (fun g : D.space => g.val.val.1.1) D.point := by
  classical
  haveI := D.countable
  set P : D.space → ℂ := fun g ↦ g.val.val.1.1 with hPdef
  set p₀ : PathCover D.point := PathCover.base D.point with hp₀
  have hproj₀ : p₀.proj = D.point := rfl
  have hcov := PathCover.complex_covering D.point
  have hprojc : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (PathCover.proj : PathCover D.point → D.space) :=
    PathCover.contMDiff_proj D.point
  have hprojn := PathCover.mfderiv_proj_ne_zero D.point
  haveI : LocallyPathConnectedSpace (PathCover D.point) :=
    ChartedSpace.locallyPathConnectedSpace ℂ _
  -- the lift of the return map fixing the base point
  obtain ⟨H, hH, hHp, hHπ⟩ := exists_holomorphic_fixed_lift hcov hprojc hprojn
    D.map_holomorphic (a := p₀) (by rw [hproj₀]; exact D.map_fixed)
  set Pt : PathCover D.point → ℂ := P ∘ PathCover.proj with hPtdef
  have hPt : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω Pt := D.first_holomorphic.comp hprojc
  have hmf : mfderiv 𝓘(ℂ) 𝓘(ℂ) Pt p₀ ≠ 0 :=
    mfderiv_comp_ne_zero (D.first_holomorphic _) (hprojc p₀) (by rw [hproj₀]; exact D.regular_at_point)
      (hprojn p₀)
  have hpn : deriv (Pt ∘ (chartAt ℂ p₀).symm) (chartAt ℂ p₀ p₀) ≠ 0 :=
    (mfderiv_ne_zero_iff ((hPt p₀).mdifferentiableAt (by simp))).mp hmf
  have hPz : Pt p₀ = z := by simp only [hPtdef, Function.comp_apply, hproj₀]; exact D.first_at_point
  have hsemi : ∀ t, Pt (H t) = (LeanEval.ComplexAnalysis.Tantibar c)^[10] (Pt t) := by
    intro t
    simp only [hPtdef, Function.comp_apply, hHπ, hPdef]
    exact congrArg Prod.fst (D.semiconjugacy t.proj)
  obtain ⟨g, hgh, hgb, hg0⟩ := exists_plane_uniformization hPt hH hHp hpn
    (analyticAt_tantibar_ten c _) (by rw [hPz]; exact hFd) (by rw [hPz]; exact hFdd) hsemi
  -- `g` is a biholomorphism
  have hgc : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω g := holomorphicOn_univ_iff_contMDiff.mp hgh
  have hgo : IsOpenMap g := isOpenMap_of_injective hgh hgb.1
  set e : PathCover D.point ≃ₜ ℂ :=
    (Equiv.ofBijective g hgb).toHomeomorphOfContinuousOpen hgc.continuous hgo with he
  have hge : ∀ q, e q = g q := fun _ ↦ rfl
  have hgn := mfderiv_ne_zero_of_injective hgh hgb.1
  have hes : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω e.symm :=
    holomorphic_of_continuous_lift hgc hgn contMDiff_id e.symm.continuous
      (funext fun w ↦ by simp only [Function.comp_apply, id]; exact e.apply_symm_apply w)
  have hesn : ∀ w, mfderiv 𝓘(ℂ) 𝓘(ℂ) e.symm w ≠ 0 := by
    intro w h0
    have hcomp : g ∘ e.symm = id := funext fun w ↦ e.apply_symm_apply w
    have := mfderiv_comp w ((hgc (e.symm w)).mdifferentiableAt (by simp))
      ((hes w).mdifferentiableAt (by simp))
    rw [hcomp, h0, ContinuousLinearMap.comp_zero, mfderiv_id] at this
    have h1 := DFunLike.congr_fun this (1 : ℂ)
    change (1 : ℂ) = 0 at h1
    exact one_ne_zero h1
  have hes0 : e.symm 0 = p₀ := by
    rw [Homeomorph.symm_apply_eq, hge, hg0]
  -- the plane covering
  left
  refine ⟨PathCover.proj ∘ e.symm, hcov.comp_homeomorph e.symm,
    (PathCover.complex_proj_surjective D.point).comp e.symm.surjective, hprojc.comp hes,
    fun w ↦ mfderiv_comp_ne_zero (hprojc _) (hes w) (hprojn _) (hesn w), ?_, ?_⟩
  · simp only [Function.comp_apply, hes0, hproj₀]
  · have hcomp : P ∘ (PathCover.proj ∘ e.symm) = Pt ∘ e.symm := rfl
    have hmf' : mfderiv 𝓘(ℂ) 𝓘(ℂ) (Pt ∘ e.symm) 0 ≠ 0 :=
      mfderiv_comp_ne_zero (hPt _) (hes 0) (by rw [hes0]; exact hmf) (hesn 0)
    rw [hcomp]
    have h2 := (mfderiv_ne_zero_iff (((hPt.comp hes) 0).mdifferentiableAt (by simp))).mp hmf'
    simpa [chartAt_self_eq] using h2

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
