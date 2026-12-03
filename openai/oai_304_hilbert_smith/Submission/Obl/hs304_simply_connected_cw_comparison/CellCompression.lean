import Submission.Obl.hs304_simply_connected_cw_comparison.CellAvoidance
import Submission.Obl.hs304_simply_connected_cw_comparison.CellRetraction

noncomputable section

open Metric Set Topology

namespace Submission.Obl.hs304_simply_connected_cw_comparison

/-- Compress a disk map into the base of a higher-dimensional cell attachment,
using a zero-avoiding approximation in cell coordinates. -/
theorem cell_attachment_compression (n m : ℕ) {X : Type} [TopologicalSpace X] [T2Space X]
    (Φ : C((Fin m → ℝ), X)) (A : Set X) (hA : IsClosed A)
    (hopen : IsOpenEmbedding (fun v : ball (0 : Fin m → ℝ) 1 ↦ Φ v.val))
    (hboundary : Φ '' sphere 0 1 ⊆ A) (hdisj : Disjoint (Φ '' ball 0 1) A)
    (happrox : ∀ f : C(closedBall (0 : Fin n → ℝ) 1, Fin m → ℝ),
      ∃ h : C(closedBall (0 : Fin n → ℝ) 1, Fin m → ℝ),
        (∀ x, dist (h x) (f x) < 1 / 8) ∧ ∀ x, h x ≠ 0)
    (g : C(closedBall (0 : Fin n → ℝ) 1, X))
    (hcover : ∀ x, g x ∈ A ∪ Φ '' closedBall 0 1) :
    ∃ g' : C(closedBall (0 : Fin n → ℝ) 1, X), (∀ x, g' x ∈ A) ∧
      Nonempty (g.HomotopyRel g' {x | g x ∈ A}) := by
  let Φd := Φ.restrict (closedBall (0 : Fin m → ℝ) 1)
  obtain ⟨g₁, hg₁avoid, hg₁range, ⟨H₁⟩⟩ := cell_center_avoidance n m Φd hopen happrox g
  have hg₁cover (x : closedBall (0 : Fin n → ℝ) 1) :
      g₁ x ∈ A ∪ Φ '' closedBall 0 1 := by
    rcases hg₁range x with hx | ⟨v, hv⟩
    · rw [hx]
      exact hcover x
    · exact Or.inr ⟨v.val, v.property, hv⟩
  have hinj : InjOn Φ (ball 0 1) := by
    intro v hv w hw hvw
    have he : (⟨v, hv⟩ : ball (0 : Fin m → ℝ) 1) = ⟨w, hw⟩ := hopen.injective hvw
    exact congrArg Subtype.val he
  obtain ⟨g₂, hg₂, ⟨H₂⟩⟩ := homotopy_into_base_of_avoids_center Φ A
    Φ.continuous.continuousOn hA hinj hboundary hdisj g₁ hg₁cover hg₁avoid
  let H₁A : g.HomotopyRel g₁ {x | g x ∈ A} :=
    { H₁.toHomotopy with
      prop' := fun t x hx ↦ H₁.eq_fst t (by
        rintro ⟨v, hv⟩
        exact hdisj.notMem_of_mem_left ⟨v.val, v.property, hv⟩ hx) }
  let H₂A : g₁.HomotopyRel g₂ {x | g x ∈ A} :=
    { H₂.toHomotopy with
      prop' := fun t x hx ↦ H₂.eq_fst t (by
        change g₁ x ∈ A
        rw [← H₁A.fst_eq_snd hx]
        exact hx) }
  exact ⟨g₂, hg₂, ⟨H₁A.trans H₂A⟩⟩

end Submission.Obl.hs304_simply_connected_cw_comparison
