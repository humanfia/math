-- Adapted from: here:o223
-- Shared geometry helpers by sessions x0803, x0870, x0961, x1010 and x1009.
-- Namespace and local module imports changed for the independent library.
import Submission.Lib.HS304CylindricalGeometry.BarycentricPeeling
import Submission.Lib.HS304CylindricalGeometry.SimplexRemoval

set_option autoImplicit false

namespace Submission.Lib.HS304CylindricalGeometry

open Convexity
open Submission.Lib.HS304SimplicialLocalProducts
open Submission.Lib.HS304SimplicialLocalProducts.FibreNerve

noncomputable section

namespace BarycentricFaces

variable {n : ℕ}

theorem evaluate_single (s : Face n) : evaluate (StdSimplex.single s) = center s := by
  classical
  apply StdSimplex.ext
  ext i
  simp [evaluate_weights, StdSimplex.weights_single, Finsupp.single_apply]

/-- Every point of a simplex has a chain-of-face-barycentres expression, and
every face occurring in the expression stays within its original support. -/
theorem exists_chain_expression (x : StdSimplex ℝ (Fin n)) :
    ∃ w : StdSimplex ℝ (Face n),
      IsChain (· ≤ ·) (w.weights.support : Set (Face n)) ∧
      (∀ s ∈ w.weights.support, s.val ⊆ x.weights.support) ∧ evaluate w = x := by
  classical
  suffices hall : ∀ k : ℕ, ∀ x : StdSimplex ℝ (Fin n),
      x.weights.support.card = k →
      ∃ w : StdSimplex ℝ (Face n),
        IsChain (· ≤ ·) (w.weights.support : Set (Face n)) ∧
        (∀ s ∈ w.weights.support, s.val ⊆ x.weights.support) ∧ evaluate w = x from
    hall _ x rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro x hk
      let s : Face n := ⟨x.weights.support, x.support_weights_nonempty⟩
      rcases simplex_peeling x with hcenter | ⟨y, c, hc₀, hc₁, hysub, hycard, hblend⟩
      · refine ⟨StdSimplex.single s, ?_, ?_, ?_⟩
        · simp
        · intro t ht
          have hts : t = s := by simpa using ht
          subst t
          exact Finset.Subset.refl _
        · exact (evaluate_single s).trans hcenter.symm
      · obtain ⟨w₀, hwchain, hwsub, hweval⟩ := ih y.weights.support.card
          (hycard.trans_le hk.le) y rfl
        let w := blend w₀ (StdSimplex.single s) c hc₀ hc₁
        have hws : w.weights.support ⊆ w₀.weights.support ∪ {s} := by
          simpa only [StdSimplex.weights_single, Finsupp.support_single s (one_ne_zero)] using
            blend_support_subset w₀ (StdSimplex.single s) c hc₀ hc₁
        have hwsubx (t : Face n) (ht : t ∈ w₀.weights.support) : t.val ⊆ s.val :=
          (hwsub t ht).trans hysub
        have hchain : IsChain (· ≤ ·) ((w₀.weights.support ∪ {s} : Finset (Face n)) : Set (Face n)) := by
          intro a ha b hb hab
          rcases Finset.mem_union.mp ha with ha | ha
          · rcases Finset.mem_union.mp hb with hb | hb
            · exact hwchain ha hb hab
            · have hbs : b = s := Finset.mem_singleton.mp hb
              subst b
              exact Or.inl (hwsubx a ha)
          · have has : a = s := Finset.mem_singleton.mp ha
            subst a
            rcases Finset.mem_union.mp hb with hb | hb
            · exact Or.inr (hwsubx b hb)
            · exact (hab (Finset.mem_singleton.mp hb).symm).elim
        refine ⟨w, IsChain.mono hws hchain, ?_, ?_⟩
        · intro t ht
          rcases Finset.mem_union.mp (hws ht) with ht | ht
          · exact hwsubx t ht
          · have hts : t = s := Finset.mem_singleton.mp ht
            subst t
            exact Finset.Subset.refl _
        · change weightedSum (blend w₀ (StdSimplex.single s) c hc₀ hc₁) center = x
          rw [SimplexRemoval.weightedSum_blend]
          change blend (evaluate w₀) (evaluate (StdSimplex.single s)) c hc₀ hc₁ = x
          rw [hweval, evaluate_single]
          exact hblend

theorem map_surjective (K : PreAbstractSimplicialComplex (Fin n)) :
    Function.Surjective (map K) := by
  intro x
  obtain ⟨w, hwchain, hwsub, hweval⟩ := exists_chain_expression x.val
  have hw : w ∈ realization (complex K) := by
    refine ⟨w.support_weights_nonempty, ?_, hwchain⟩
    intro s hs
    exact (K.isRelLowerSet_faces x.property).2 (hwsub s hs) s.property
  exact ⟨⟨w, hw⟩, Subtype.ext hweval⟩

end BarycentricFaces

end

end Submission.Lib.HS304CylindricalGeometry
