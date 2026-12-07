import Submission.Port.RealIrreducible
import ChallengeDeps
import Submission.Obl.equator_fatou_free_points_accumulate.Components

-- v4.36 port: noncomputable section
noncomputable section


open Set Filter Topology Function
open LeanEval.ComplexAnalysis

namespace Submission.Obl.equator_fatou_free_points_accumulate

/-- The filled set, in the exact orbit-boundedness convention of the obligation. -/
def filledSet (c : ℂ) : Set ℂ :=
  {w | ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M}

/-- A limit belonging to one component closure excludes containment in any
other component closure, provided distinct closures are disjoint. -/
lemma excludes_component_tails_of_limit
    {Ω : Set ℂ} {γ : ℝ → ℂ} {z v₀ : ℂ} {A : ℝ}
    (hv₀ : v₀ ∈ Ω) (hz : z ∈ closure (connectedComponentIn Ω v₀))
    (hlim : Tendsto γ atBot (𝓝 z))
    (hdis : ∀ v ∈ Ω, ∀ w ∈ Ω, connectedComponentIn Ω v ≠ connectedComponentIn Ω w →
      Disjoint (closure (connectedComponentIn Ω v)) (closure (connectedComponentIn Ω w)))
    (havoid : ∀ x < A, γ x ∉ closure (connectedComponentIn Ω v₀)) :
    ∀ v ∈ Ω, ∀ B < A, ¬ MapsTo γ (Iio B) (closure (connectedComponentIn Ω v)) := by
  intro v hv B hBA htail
  have hzv : z ∈ closure (connectedComponentIn Ω v) :=
    isClosed_closure.mem_of_tendsto hlim
      ((eventually_lt_atBot B).mono fun x hx => htail hx)
  have heq : connectedComponentIn Ω v = connectedComponentIn Ω v₀ := by
    by_contra hne
    exact Set.disjoint_left.mp (hdis v hv v₀ hv₀ hne) hzv hz
  have ht := htail (show B - 1 ∈ Iio B by change B - 1 < B; linarith)
  rw [heq] at ht
  exact havoid (B - 1) (by linarith) ht

/-- Separation from a connected open piece also excludes its boundary points
other than the separating point. -/
lemma avoids_closure_of_separation
    {K V : Set ℂ} {γ : ℝ → ℂ} {z : ℂ} {A : ℝ}
    (hVK : V ⊆ K) (hV : IsPreconnected V) (hVne : V.Nonempty) (hzV : z ∉ V)
    (hγK : MapsTo γ (Iio A) K) (hγz : ∀ x < A, γ x ≠ z)
    (hsep : ∀ C : Set ℂ, C ⊆ K → IsPreconnected C → (C ∩ V).Nonempty →
      (∃ x < A, γ x ∈ C) → z ∈ C) :
    ∀ x < A, γ x ∉ closure V := by
  intro x hx hcl
  have hconn : IsPreconnected (insert (γ x) V) :=
    hV.subset_closure (subset_insert _ _) (insert_subset hcl subset_closure)
  have hsubset : insert (γ x) V ⊆ K := insert_subset (hγK hx) hVK
  obtain ⟨v, hv⟩ := hVne
  have hz := hsep (insert (γ x) V) hsubset hconn
    ⟨v, mem_insert_of_mem _ hv, hv⟩ ⟨x, hx, mem_insert _ _⟩
  rcases hz with h | h
  · exact hγz x hx h.symm
  · exact hzV h

/-- The exact conclusion of o073 follows from its repelling holomorphy and
these two geometric assertions. This result has no dynamical classification
hidden in the countability argument. -/
theorem equator_accumulation_of_disjoint_closures_and_tail_exclusion
    {c : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (hΨ : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hdis : ∀ v ∈ interior (filledSet c), ∀ w ∈ interior (filledSet c),
      connectedComponentIn (interior (filledSet c)) v ≠
        connectedComponentIn (interior (filledSet c)) w →
      Disjoint (closure (connectedComponentIn (interior (filledSet c)) v))
        (closure (connectedComponentIn (interior (filledSet c)) w)))
    (htail : ∀ v ∈ interior (filledSet c), ∀ B < -R - 1,
      ¬ MapsTo (fun x : ℝ => Ψ (x : ℂ)) (Iio B)
        (closure (connectedComponentIn (interior (filledSet c)) v))) :
    ∀ X : ℝ, ∃ b : ℝ, b < X ∧ ∃ᶠ x in 𝓝[≠] b,
      x < -R - 1 ∧ ∀ v ∈ interior (filledSet c),
        Ψ (x : ℂ) ∉ closure (connectedComponentIn (interior (filledSet c)) v) := by
  apply component_free_accumulation_of_disjoint_closures isOpen_interior
      (A := -R - 1) _ hdis htail
  exact hΨ.continuousOn.comp Complex.continuous_ofReal.continuousOn (by
    intro x hx
    change x < -R
    change x < -R - 1 at hx
    linarith)

end Submission.Obl.equator_fatou_free_points_accumulate
