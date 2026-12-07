import ChallengeDeps
import Mathlib.Analysis.Convex.Contractible
import Submission.IFT.LocalDiffeomorph
import Submission.ThirdParty.TauCeti.Analysis.Complex.Conformal.Biholomorph
import Submission.ThirdParty.TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence

open LeanEval.Geometry Set Metric Function
open scoped Manifold ContDiff

namespace Submission

noncomputable section

/-- A nonempty open simply connected planar domain is smoothly equivalent either to the complex
plane or to the upper half-plane. -/
theorem simply_connected_planar_domain_uniformization
    (U : Set ℂ) (_hU_nonempty : U.Nonempty) (hU_open : IsOpen U)
    (hU_simplyConnected : IsSimplyConnected U) :
    (∃ f : PartialDiffeomorph mℂ mℂ ℂ ℂ ((⊤ : ℕ∞) : WithTop ℕ∞),
      f.source = U ∧ f.target = Set.univ) ∨
    (∃ f : PartialDiffeomorph mℂ mℂ ℂ ℂ ((⊤ : ℕ∞) : WithTop ℕ∞),
      f.source = U ∧ f.target = UpperHalfPlane.upperHalfPlaneSet) := by
  by_cases hU_univ : U = Set.univ
  · left
    let f :=
      (Diffeomorph.refl mℂ ℂ ((⊤ : ℕ∞) : WithTop ℕ∞)).toPartialDiffeomorph
    exact ⟨f, hU_univ.symm, rfl⟩
  · let H : Set ℂ := UpperHalfPlane.upperHalfPlaneSet
    have hH_nonempty : H.Nonempty := ⟨Complex.I, by simp [H]⟩
    have hH_open : IsOpen H := UpperHalfPlane.isOpen_upperHalfPlaneSet
    have hH_simplyConnected : IsSimplyConnected H := by
      change SimplyConnectedSpace H
      exact @SimplyConnectedSpace.ofContractible H inferInstance
        ((convex_halfSpace_im_gt 0).contractibleSpace hH_nonempty)
    have hH_proper : H ≠ Set.univ := by
      intro hH_univ
      have hzero : (0 : ℂ) ∈ H := hH_univ.symm ▸ Set.mem_univ 0
      simp [H] at hzero
    obtain ⟨g, hg_bij, hg_diff, -⟩ :=
      TauCeti.riemannMapping hU_open hU_simplyConnected hU_univ
    obtain ⟨h, hh_bij, -, hh_inv_diff, -, -⟩ :=
      TauCeti.exists_bijOn_ball_differentiableOn_invFunOn
        hH_open hH_simplyConnected hH_proper
    have hh_inv_bij :
        BijOn (Function.invFunOn h H) (Metric.ball (0 : ℂ) 1) H :=
      BijOn.symm hh_bij.invOn_invFunOn.symm hh_bij
    let F : ℂ → ℂ := Function.invFunOn h H ∘ g
    have hF_bij : BijOn F U H := hh_inv_bij.comp hg_bij
    have hF_diff : DifferentiableOn ℂ F U :=
      hh_inv_diff.comp hg_diff hg_bij.mapsTo
    let e : OpenPartialHomeomorph ℂ ℂ :=
      TauCeti.DifferentiableOn.toOpenPartialHomeomorph hF_diff hU_open hF_bij.injOn
    have he_source : e.source = U :=
      TauCeti.DifferentiableOn.toOpenPartialHomeomorph_source
        hF_diff hU_open hF_bij.injOn
    have he_target : e.target = H := by
      exact (TauCeti.DifferentiableOn.toOpenPartialHomeomorph_target
        hF_diff hU_open hF_bij.injOn).trans hF_bij.image_eq
    have he_diff : DifferentiableOn ℂ e e.source := by
      rw [he_source,
        TauCeti.DifferentiableOn.toOpenPartialHomeomorph_coe
          hF_diff hU_open hF_bij.injOn]
      exact hF_diff
    have he_symm_diff : DifferentiableOn ℂ e.symm e.target := by
      rw [he_target]
      have hinv := TauCeti.DifferentiableOn.differentiableOn_toOpenPartialHomeomorph_symm
        hF_diff hU_open hF_bij.injOn
      rwa [hF_bij.image_eq] at hinv
    let f : PartialDiffeomorph mℂ mℂ ℂ ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
      TauCeti.PartialDiffeomorph.ofOpenPartialHomeomorph e
        (he_diff.contDiffOn e.open_source) (he_symm_diff.contDiffOn e.open_target)
    right
    exact ⟨f, he_source, he_target⟩

end

end Submission
