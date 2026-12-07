import Submission.Lib.RibbonImmersion
import Submission.Lib.RibbonSurface
import Submission.Obl.Piccirillo__transportRibbonImmersionOnSlab.RibbonTransport

theorem Submission.Piccirillo.transportRibbonImmersionOnSlab : ∀ (d : ℕ) (F : Submission.Lib.RibbonSurface.Plane → LeanEval.KnotTheory.R3 × ℝ), ContDiff ℝ (⊤ : ℕ∞) F → Set.InjOn F (Submission.Lib.RibbonSurface.domain d) → (∀ x ∈ Submission.Lib.RibbonSurface.domain d, Function.Injective (fderiv ℝ F x)) → (∀ x ∈ Submission.Lib.RibbonSurface.domain d, 0 ≤ (F x).2 ∧ ((F x).2 = 0 ↔ x ∈ Submission.Lib.RibbonSurface.rim d)) → ∀ a b : ℝ, 0 ≤ a → a < b → (∀ x ∈ Submission.Lib.RibbonSurface.domain d, (F x).2 ∈ Set.Icc a b → fderiv ℝ (Prod.snd ∘ F) x ≠ 0) → Submission.Lib.RibbonImmersion.RealizedAbove d F b → Submission.Lib.RibbonImmersion.RealizedAbove d F a := by
  intro d F smooth embedding immersion floor a b ha hab regular
  exact Submission.Obl.Piccirillo__transportRibbonImmersionOnSlab.regular_ribbon_step smooth embedding immersion floor ha hab.le regular
