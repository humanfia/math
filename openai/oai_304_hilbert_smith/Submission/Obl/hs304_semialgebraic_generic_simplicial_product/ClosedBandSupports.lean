import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.ClosedBands
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.ClosedSupportSubcomplex

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Set Convexity
open Submission.Lib.HS304SimplicialLocalProducts

noncomputable section

/-- Parameters over which the entire closed band belongs to a given set. -/
def fullBandSupport {X : Type} (l u : X → ℝ) (S : Set (X × ℝ)) : Set X :=
  {x | ∀ t : ℝ, l x ≤ t → t ≤ u x → (x, t) ∈ S}

theorem mem_fullBandSupport_iff_param {X : Type} [TopologicalSpace X]
    (l u : C(X, ℝ)) (hlu : ∀ x, l x ≤ u x) (S : Set (X × ℝ)) (x : X) :
    x ∈ fullBandSupport l u S ↔
      ∀ a : unitInterval, (x, l x + a.val * (u x - l x)) ∈ S := by
  constructor
  · intro hx a
    exact hx _ (closedBandParam l u hlu (x, a)).property.1
      (closedBandParam l u hlu (x, a)).property.2
  · intro hx t ht₀ ht₁
    obtain ⟨⟨y, a⟩, heq⟩ := closedBandParam_surjective l u hlu ⟨(x, t), ht₀, ht₁⟩
    have hy : y = x := congrArg (fun z => z.val.1) heq
    subst y
    have ht : l x + a.val * (u x - l x) = t := congrArg (fun z => z.val.2) heq
    simpa only [ht] using hx a

/-- Closedness follows by testing every fixed interpolation parameter. The
intervals may collapse, and the parameter space need not be Hausdorff. -/
theorem isClosed_fullBandSupport {X : Type} [TopologicalSpace X]
    (l u : C(X, ℝ)) (hlu : ∀ x, l x ≤ u x) (S : Set (X × ℝ)) (hS : IsClosed S) :
    IsClosed (fullBandSupport l u S) := by
  have heq : fullBandSupport l u S =
      ⋂ a : unitInterval, {x | (x, l x + a.val * (u x - l x)) ∈ S} := by
    ext x
    simpa only [mem_iInter, mem_ofPred_eq] using mem_fullBandSupport_iff_param l u hlu S x
  rw [heq]
  apply isClosed_iInter
  intro a
  exact hS.preimage (continuous_id.prodMk
    (l.continuous.add (continuous_const.mul (u.continuous.sub l.continuous))))

/-- Closed full-band supports constant on parameterized open faces are
represented by actual constant subcomplexes of the finite base model. -/
theorem exists_subcomplex_fullBandSupport {B I : Type}
    [TopologicalSpace B] [Nonempty B] [Fintype I]
    (K : PreAbstractSimplicialComplex I) (l u : C(B × realization K, ℝ))
    (hlu : ∀ x, l x ≤ u x)
    (S : Set ((B × realization K) × ℝ)) (hS : IsClosed S)
    (hinv : ∀ (b c : B) (x y : realization K),
      x.val.weights.support = y.val.weights.support →
      ((b, x) ∈ fullBandSupport l u S ↔ (c, y) ∈ fullBandSupport l u S)) :
    ∃ D : PreAbstractSimplicialComplex I, D.faces ⊆ K.faces ∧
      ∀ (b : B) (x : realization K),
        (b, x) ∈ fullBandSupport l u S ↔ x.val ∈ realization D :=
  exists_subcomplex_of_closed_parameter_support_invariant K (fullBandSupport l u S)
    (isClosed_fullBandSupport l u hlu S hS) hinv

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
