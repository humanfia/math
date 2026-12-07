import Submission.Obl.hs304_newman_boundary.Boundary.Inversion
import Submission.Obl.hs304_newman_boundary.Boundary.Setup

/-!
Dimension-generic assembly of the seed's boundary setup. The component proofs
are adapted in the imported modules from
`Submission.Seed.HSPort.newman_boundary_setup`; the invariant neighborhood
lemma is imported directly from the seed.
-/

namespace Submission.Obl.hs304_newman_boundary.Boundary

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem boundary_setup (V : Set E) (hV : IsOpen V) (hVc : IsConnected V)
    (h : V ≃ₜ V) (n : ℕ) (hn : 0 < n) (hperiod : (h : V → V)^[n] = id)
    (hpatch : ∃ U : Set V, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, h x = x)
    (hmoved : ∃ x : V, h x ≠ x) :
    ∃ (A : Set E) (g : A ≃ₜ A) (f : A → E) (W : Set A)
      (D : Set E) (z : A) (y : E),
      IsOpen A ∧ (g : A → A)^[n] = id ∧ Continuous f ∧
      (∀ x, f (g x) = f x) ∧ IsOpen W ∧ IsConnected W ∧
      IsCompact (closure W) ∧ g '' W = W ∧ IsConnected D ∧
      Disjoint D (f '' frontier W) ∧ z ∈ W ∧ f z ∈ D ∧
      (∀ x ∈ W, f x = f z → x = z) ∧
      (∃ U : Set A, IsOpen U ∧ z ∈ U ∧ U ⊆ W ∧ ∀ x ∈ U, f x = (x : E)) ∧
      y ∈ D ∧ ¬ ∃ x ∈ W, g x = x ∧ f x = y := by
  obtain ⟨a, r, b, hr, hball, hfix, hbdist, hbcl⟩ :=
    maximal_fixed_ball V hV hVc h hpatch hmoved
  obtain ⟨A, g, c, hA, hgperiod, hcnorm, houter, hccl⟩ :=
    normalized_action V hV h n hperiod a r b hr hball hfix hbdist hbcl
  obtain ⟨f, W, D, z, y, hsetup⟩ :=
    setup_of_normalized A hA g n hn hgperiod c hcnorm houter hccl
  exact ⟨A, g, f, W, D, z, y, hA, hgperiod, hsetup⟩

end Submission.Obl.hs304_newman_boundary.Boundary
