import Submission.P2M.Sol_9693c2efe87345098b6f5ad4795512a3
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

open Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.analyticAt_fiber_product_power_coordinates (f g : ℂ → ℂ) (x y : ℂ)
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g y) (hxy : f x = g y)
    (hfn : ¬ ∀ᶠ z in 𝓝 x, f z = f x) (hgn : ¬ ∀ᶠ z in 𝓝 y, g z = g y)
    (U V : Set ℂ) (hU : U ∈ 𝓝 x) (hV : V ∈ 𝓝 y) :
    ∃ (m n : ℕ) (c₁ c₂ : OpenPartialHomeomorph ℂ ℂ),
      0 < m ∧ 0 < n ∧
      analyticOrderAt (fun z => f z - f x) x = (m : ℕ∞) ∧
      analyticOrderAt (fun z => g z - g y) y = (n : ℕ∞) ∧
      x ∈ c₁.source ∧ c₁.source ⊆ U ∧ c₁ x = 0 ∧
      y ∈ c₂.source ∧ c₂.source ⊆ V ∧ c₂ y = 0 ∧
      AnalyticOnNhd ℂ c₁ c₁.source ∧ AnalyticOnNhd ℂ c₁.symm c₁.target ∧
      AnalyticOnNhd ℂ c₂ c₂.source ∧ AnalyticOnNhd ℂ c₂.symm c₂.target ∧
      (∀ z ∈ c₁.source, f z = f x + c₁ z ^ m) ∧
      (∀ z ∈ c₂.source, g z = g y + c₂ z ^ n) ∧
      (∀ z ∈ c₁.source, ∀ w ∈ c₂.source,
        f z = g w ↔ c₁ z ^ m = c₂ w ^ n) ∧
      ∃ e : {p : ℂ × ℂ | p.1 ∈ c₁.source ∧ p.2 ∈ c₂.source ∧ f p.1 = g p.2} ≃ₜ
          {p : ℂ × ℂ | p.1 ∈ c₁.target ∧ p.2 ∈ c₂.target ∧ p.1 ^ m = p.2 ^ n},
        (∀ p, (e p).val = (c₁ p.val.1, c₂ p.val.2)) ∧
        ∀ p, (e.symm p).val = (c₁.symm p.val.1, c₂.symm p.val.2) := by
  first
    | (revert f g x y hf hg hxy hfn hgn U V hU hV; exact @_root_.P2M_Sol_9693c2efe87345098b6f5ad4795512a3.solution)
    | (revert f g x y hf hg hxy hfn hgn U V hU hV; exact no_implicit_lambda% _root_.P2M_Sol_9693c2efe87345098b6f5ad4795512a3.solution)
    | (revert f g x y hf hg hxy hfn hgn U V hU hV; exact _root_.P2M_Sol_9693c2efe87345098b6f5ad4795512a3.solution)
    | (apply _root_.P2M_Sol_9693c2efe87345098b6f5ad4795512a3.solution <;> assumption)
    | exact _root_.P2M_Sol_9693c2efe87345098b6f5ad4795512a3.solution
    | (intros; apply _root_.P2M_Sol_9693c2efe87345098b6f5ad4795512a3.solution <;> assumption)
