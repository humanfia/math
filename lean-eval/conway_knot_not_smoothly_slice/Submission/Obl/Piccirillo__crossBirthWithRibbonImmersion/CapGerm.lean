import Submission.Lib.RibbonSurface
import Submission.Lib.TraceGluing

namespace Submission.Obl.Piccirillo__crossBirthWithRibbonImmersion

open Function Set Filter Metric LeanEval.KnotTheory Submission.Lib.RibbonSurface
open scoped ContDiff Topology

/-- The critical point has a closed parameter neighborhood on which the spatial
projection embeds, and on which the central height is attained only at the center. -/
theorem spatial_cap_germ {F : Plane → R3 × ℝ} (sF : ContDiff ℝ ∞ F) {p : Plane}
    (im : Injective (fderiv ℝ F p)) {φ : Plane → Plane}
    (φp : φ p = 0) (sφ : ContDiffAt ℝ ∞ φ p) (iφ : Injective (fderiv ℝ φ p))
    (form : ∀ᶠ x in 𝓝 p, (F x).2 = (F p).2 - (φ x).1 ^ 2 - (φ x).2 ^ 2) :
    ∃ ρ > 0, InjOn (Prod.fst ∘ F) (closedBall p ρ) ∧
      ∀ x ∈ closedBall p ρ, Injective (fderiv ℝ (Prod.fst ∘ F) x) ∧
        (x ≠ p → (F x).2 < (F p).2) := by
  let X := Prod.fst ∘ F
  let h := Prod.snd ∘ F
  have hm : IsLocalMax h p := by
    filter_upwards [form] with x hx
    change (F x).2 ≤ (F p).2
    nlinarith [sq_nonneg (φ x).1, sq_nonneg (φ x).2]
  have dF := (sF.differentiable (by decide) p).hasFDerivAt
  have reg : Injective (fderiv ℝ X p) := by
    intro v w he
    apply im
    apply Prod.ext
    · rwa [show fderiv ℝ X p = _ from dF.fst.fderiv] at he
    · have eq : fderiv ℝ h p v = fderiv ℝ h p w := by rw [hm.fderiv_eq_zero]; rfl
      rwa [show fderiv ℝ h p = _ from dF.snd.fderiv] at eq
  obtain ⟨P, _, hP⟩ := Lib.TraceGluing.local_left_inverse (b := X) sF.fst.contDiffAt reg
  obtain ⟨Q, _, hQ⟩ := Lib.TraceGluing.local_left_inverse sφ iφ
  have op : IsOpen {x | Injective (fderiv ℝ X x)} :=
    ContinuousLinearMap.isOpen_injective.preimage (sF.fst.continuous_fderiv (by decide))
  have near : ∀ᶠ x in 𝓝 p, P (X x) = x ∧ Injective (fderiv ℝ X x) ∧
      (x ≠ p → (F x).2 < (F p).2) := by
    filter_upwards [hP, op.mem_nhds reg, hQ, form] with x hx hi hq hf
    refine ⟨hx,hi,fun ne => ?_⟩
    have nz : φ x ≠ 0 := fun e => ne (hq.symm.trans ((congrArg Q (e.trans φp.symm)).trans hQ.self_of_nhds))
    have coord : (φ x).1 ≠ 0 ∨ (φ x).2 ≠ 0 := by
      by_contra! eq
      exact nz (Prod.ext eq.1 eq.2)
    rcases coord with h₁ | h₂
    · nlinarith [sq_pos_of_ne_zero h₁, sq_nonneg (φ x).2]
    · nlinarith [sq_pos_of_ne_zero h₂, sq_nonneg (φ x).1]
  obtain ⟨ρ,hρ,good⟩ := nhds_basis_closedBall.mem_iff.mp near
  exact ⟨ρ,hρ,fun x hx y hy e => (good hx).1.symm.trans ((congrArg P e).trans (good hy).1),
    fun _ hx => (good hx).2⟩

end Submission.Obl.Piccirillo__crossBirthWithRibbonImmersion
