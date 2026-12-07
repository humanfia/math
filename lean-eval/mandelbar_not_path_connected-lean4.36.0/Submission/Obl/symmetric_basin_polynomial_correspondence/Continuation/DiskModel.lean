import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.SurfaceLifting
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.SemiconjugacyJet

-- v4.36 port: noncomputable section
noncomputable section


open Set Filter Topology Function
open scoped ContDiff Manifold

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

/-- A total representative of a function defined on an open plane domain. -/
noncomputable def openDomainExtension (U : TopologicalSpace.Opens ℂ) (f : U → ℂ) : ℂ → ℂ := by
  classical
  exact fun z => if hz : z ∈ U then f ⟨z, hz⟩ else 0

@[simp] theorem openDomainExtension_apply {U : TopologicalSpace.Opens ℂ} (f : U → ℂ) (z : U) :
    openDomainExtension U f z = f z := by simp [openDomainExtension, z.property]

/-- Holomorphic functions on an open submanifold give analytic total
representatives at every point in that open set. -/
theorem openDomainExtension_analyticOnNhd {U : TopologicalSpace.Opens ℂ} {f : U → ℂ}
    (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f) :
    AnalyticOnNhd ℂ (openDomainExtension U f) U := by
  intro z hz
  let z' : U := ⟨z, hz⟩
  have heq : (fun w : U => openDomainExtension U f w) = f := by
    funext w
    exact openDomainExtension_apply f w
  have hg : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun w : U => openDomainExtension U f w) z' := by
    rw [heq]
    exact hf z'
  exact (contMDiffAt_subtype_iff.mp hg).contDiffAt.analyticAt

/-- The unit disk as an open complex submanifold. -/
def continuationDisk : TopologicalSpace.Opens ℂ := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- Its marked center. -/
def continuationDiskCenter : continuationDisk := ⟨0, by simp [continuationDisk]⟩

/-- A centered unramified holomorphic disk covering cannot support the
simple parabolic dynamics seen through an unramified coordinate. -/
theorem no_disk_cover_simple_parabolic_model
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {π : continuationDisk → S} (hcov : IsCoveringMap π)
    (hπ : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω π)
    (hπn : ∀ w : continuationDisk, mfderiv 𝓘(ℂ) 𝓘(ℂ) π w ≠ 0)
    {P : S → ℂ} {h : S → S} {F : ℂ → ℂ}
    (hP : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω P) (hh : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω h)
    (hfix : h (π continuationDiskCenter) = π continuationDiskCenter)
    (hpn : deriv (openDomainExtension continuationDisk (P ∘ π)) 0 ≠ 0)
    (hF : AnalyticAt ℂ F (P (π continuationDiskCenter)))
    (hFd : deriv F (P (π continuationDiskCenter)) = 1)
    (hFdd : deriv (deriv F) (P (π continuationDiskCenter)) ≠ 0)
    (hsemi : ∀ t : S, P (h t) = F (P t)) : False := by
  let : ContractibleSpace continuationDisk :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  let : LocallyPathConnectedSpace continuationDisk :=
    Metric.isOpen_ball.locallyPathConnectedSpace
  obtain ⟨H, hH, hH0, hHπ⟩ := exists_holomorphic_fixed_lift hcov hπ hπn hh hfix
  let p : ℂ → ℂ := openDomainExtension continuationDisk (P ∘ π)
  let K : ℂ → ℂ := openDomainExtension continuationDisk (fun w => (H w : ℂ))
  have hp : AnalyticAt ℂ p 0 := openDomainExtension_analyticOnNhd (hP.comp hπ)
    0 (by simp [continuationDisk])
  have hK : AnalyticOnNhd ℂ K (Metric.ball 0 1) :=
    openDomainExtension_analyticOnNhd (contMDiff_subtype_val.comp hH)
  have hKm : MapsTo K (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro w hw
    have he : K w = (H ⟨w, hw⟩ : ℂ) := openDomainExtension_apply _ ⟨w, hw⟩
    rw [he]
    exact (H ⟨w, hw⟩).property
  have hK0 : K 0 = 0 := by
    change openDomainExtension continuationDisk (fun w => (H w : ℂ))
      (continuationDiskCenter : ℂ) = 0
    rw [openDomainExtension_apply, hH0]
    rfl
  have hp0 : p 0 = P (π continuationDiskCenter) :=
    openDomainExtension_apply (P ∘ π) continuationDiskCenter
  have hcomp : (p ∘ K) =ᶠ[𝓝 (0 : ℂ)] (F ∘ p) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with w hw
    let w' : continuationDisk := ⟨w, hw⟩
    change p (K (w' : ℂ)) = F (p (w' : ℂ))
    dsimp only [p, K]
    rw [openDomainExtension_apply, openDomainExtension_apply, openDomainExtension_apply]
    dsimp only [Function.comp_apply]
    rw [hHπ, hsemi]
  exact no_disk_semiconjugacy_to_simple_parabolic hp hK.differentiableOn hKm
    (hp0.symm ▸ hF) hK0 hpn hcomp (hp0.symm ▸ hFd) (hp0.symm ▸ hFdd)

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
