import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_basin_jordan_extension.ClosureExtension
import Submission.Obl.parabolic_basin_jordan_extension.JordanTransport

-- v4.36 port: noncomputable section
noncomputable section


namespace Submission.Obl.parabolic_basin_jordan_extension

open Set

/-- The analytic boundary theorem needed by the closure construction. -/
def JordanUniformContinuity : Prop :=
  ∀ (U V : Set ℂ), IsOpen U → IsConnected U → Bornology.IsBounded U →
    (∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ range γ = frontier U) →
    IsOpen V → IsConnected V → Bornology.IsBounded V →
    (∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ range γ = frontier V) →
    ∀ e : OpenPartialHomeomorph ℂ ℂ, U ⊆ e.source →
      AnalyticOnNhd ℂ (fun w : ℂ => e w) e.source →
      AnalyticOnNhd ℂ (fun w : ℂ => e.symm w) e.target →
      (fun w : ℂ => e w) '' U = V → UniformContinuousOn (fun w : ℂ => e w) U

/-- A one-directional Jordan-domain boundary theorem supplies both directions
of the closure homeomorphism by applying it to the inverse map as well. -/
theorem closure_extension_of_jordan_uniformContinuity
    (hUC : JordanUniformContinuity) {U V : Set ℂ}
    (hUo : IsOpen U) (hUc : IsConnected U) (hUb : Bornology.IsBounded U)
    (hUj : ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ range γ = frontier U)
    (hVo : IsOpen V) (hVc : IsConnected V) (hVb : Bornology.IsBounded V)
    (hVj : ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ range γ = frontier V)
    (e : OpenPartialHomeomorph ℂ ℂ) (hUs : U ⊆ e.source)
    (he : AnalyticOnNhd ℂ (fun w : ℂ => e w) e.source)
    (hei : AnalyticOnNhd ℂ (fun w : ℂ => e.symm w) e.target)
    (heU : (fun w : ℂ => e w) '' U = V) :
    ∃ b : ℂ → ℂ, ContinuousOn b (closure U) ∧
      BijOn b (closure U) (closure V) ∧ EqOn b (fun w : ℂ => e w) U := by
  have hVs : V ⊆ e.symm.source := by
    rw [← heU]
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hUs hx)
  have heiV : (fun w : ℂ => e.symm w) '' V = U := by
    rw [← heU, image_image]
    apply subset_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      simpa only [e.left_inv (hUs hx)] using hx
    · intro x hx
      exact ⟨x, hx, e.left_inv (hUs hx)⟩
  have hf := hUC U V hUo hUc hUb hUj hVo hVc hVb hVj e hUs he hei heU
  have hg := hUC V U hVo hVc hVb hVj hUo hUc hUb hUj e.symm hVs hei he heiV
  exact exists_closure_extension_of_uniformContinuousOn e hUs heU hf hg

/-- For the frozen basin theorem, only the Jordan boundary and the analytic
uniform-continuity theorem remain after the elementary closure construction. -/
theorem conjugate_closure_extension_of_jordan_uniformContinuity
    (hUC : JordanUniformContinuity) {U : Set ℂ}
    (hUo : IsOpen U) (hUc : IsConnected U) (hUb : Bornology.IsBounded U)
    (hUj : ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ range γ = frontier U)
    (e : OpenPartialHomeomorph ℂ ℂ) (hUs : U ⊆ e.source)
    (he : AnalyticOnNhd ℂ (fun w : ℂ => e w) e.source)
    (hei : AnalyticOnNhd ℂ (fun w : ℂ => e.symm w) e.target)
    (heU : (fun w : ℂ => e w) '' U = (starRingEnd ℂ) '' U) :
    ∃ b : ℂ → ℂ, ContinuousOn b (closure U) ∧
      BijOn b (closure U) (closure ((starRingEnd ℂ) '' U)) ∧
      EqOn b (fun w : ℂ => e w) U := by
  obtain ⟨hVo, hVc, hVb, hVj⟩ := conj_domain_properties hUo hUc hUb hUj
  exact closure_extension_of_jordan_uniformContinuity hUC hUo hUc hUb hUj
    hVo hVc hVb hVj e hUs he hei heU

end Submission.Obl.parabolic_basin_jordan_extension
