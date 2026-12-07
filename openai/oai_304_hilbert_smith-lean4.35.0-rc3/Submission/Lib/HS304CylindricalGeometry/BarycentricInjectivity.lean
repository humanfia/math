-- Adapted from: here:o223
-- Shared geometry helpers by sessions x0803, x0870, x0961, x1010 and x1009.
-- Namespace and local module imports changed for the independent library.
import Submission.Lib.HS304CylindricalGeometry.BarycentricFaces
import Submission.Lib.HS304CylindricalGeometry.SimplexRemoval

set_option autoImplicit false

namespace Submission.Lib.HS304CylindricalGeometry

open Convexity
open Submission.Lib.HS304SimplicialLocalProducts
open Submission.Lib.HS304SimplicialLocalProducts.FibreNerve

noncomputable section

namespace BarycentricFaces

variable {n : ℕ}

/-- A point has at most one expression as a positive barycentric combination
of barycentres of a chain of faces. -/
theorem evaluate_injective_on_chains (x y : StdSimplex ℝ (Face n))
    (hx : IsChain (· ≤ ·) (x.weights.support : Set (Face n)))
    (hy : IsChain (· ≤ ·) (y.weights.support : Set (Face n)))
    (he : evaluate x = evaluate y) : x = y := by
  classical
  suffices hall : ∀ k : ℕ, ∀ x y : StdSimplex ℝ (Face n),
      x.weights.support.card = k →
      IsChain (· ≤ ·) (x.weights.support : Set (Face n)) →
      IsChain (· ≤ ·) (y.weights.support : Set (Face n)) →
      evaluate x = evaluate y → x = y from hall _ x y rfl hx hy he
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro x y hk hx hy he
      obtain ⟨s, hsx, hux⟩ := union_eq_largest x.weights.support x.support_weights_nonempty hx
      obtain ⟨r, hry, huy⟩ := union_eq_largest y.weights.support y.support_weights_nonempty hy
      have hsr : s = r := by
        apply Subtype.ext
        rw [← hux, ← huy, ← evaluate_support, ← evaluate_support, he]
      subst r
      have hmaxx : ∀ t ∈ x.weights.support, t.val ⊆ s.val := by
        intro t ht i hi
        rw [← hux]
        exact Finset.mem_biUnion.mpr ⟨t, ht, hi⟩
      have hmaxy : ∀ t ∈ y.weights.support, t.val ⊆ s.val := by
        intro t ht i hi
        rw [← huy]
        exact Finset.mem_biUnion.mpr ⟨t, ht, hi⟩
      have hcoef : x.weights s = y.weights s :=
        largest_coefficient_eq x y hx hy s hsx hry hmaxx hmaxy he
      by_cases hc : x.weights s = 1
      · exact (SimplexRemoval.eq_single_of_weight_one x s hc).trans
          (SimplexRemoval.eq_single_of_weight_one y s (hcoef ▸ hc)).symm
      · have hcx : x.weights s < 1 := lt_of_le_of_ne (x.weights_apply_le_one s) hc
        have hcy : y.weights s < 1 := hcoef ▸ hcx
        let xr := SimplexRemoval.remove x s hcx
        let yr := SimplexRemoval.remove y s hcy
        have hxr : IsChain (· ≤ ·) (xr.weights.support : Set (Face n)) := by
          exact IsChain.mono (by
            rw [SimplexRemoval.remove_support]
            exact Finset.erase_subset _ _) hx
        have hyr : IsChain (· ≤ ·) (yr.weights.support : Set (Face n)) := by
          exact IsChain.mono (by
            rw [SimplexRemoval.remove_support]
            exact Finset.erase_subset _ _) hy
        have hcard : xr.weights.support.card < k := by
          rw [SimplexRemoval.remove_support, ← hk]
          exact Finset.card_erase_lt_of_mem hsx
        have her : evaluate xr = evaluate yr := by
          apply StdSimplex.ext
          ext i
          change (weightedSum (SimplexRemoval.remove x s hcx) center).weights i =
            (weightedSum (SimplexRemoval.remove y s hcy) center).weights i
          rw [SimplexRemoval.weightedSum_remove, SimplexRemoval.weightedSum_remove, hcoef]
          exact congrArg (fun w : StdSimplex ℝ (Fin n) =>
            (w.weights i - y.weights s * (center s).weights i) / (1 - y.weights s)) he
        have hrem := ih xr.weights.support.card hcard xr yr rfl hxr hyr her
        have hreconx := SimplexRemoval.blend_remove x s hcx
        have hrecony := SimplexRemoval.blend_remove y s hcy
        change blend xr (StdSimplex.single s) (x.weights s)
          (x.weights_nonneg s) (x.weights_apply_le_one s) = x at hreconx
        change blend yr (StdSimplex.single s) (y.weights s)
          (y.weights_nonneg s) (y.weights_apply_le_one s) = y at hrecony
        apply StdSimplex.ext
        ext a
        have hax := congrArg (fun z : StdSimplex ℝ (Face n) => z.weights a) hreconx
        have hay := congrArg (fun z : StdSimplex ℝ (Face n) => z.weights a) hrecony
        simp only [blend_weights] at hax hay
        rw [hcoef, congrArg (fun z : StdSimplex ℝ (Face n) => z.weights a) hrem] at hax
        exact hax.symm.trans hay

theorem map_injective (K : PreAbstractSimplicialComplex (Fin n)) :
    Function.Injective (map K) := by
  intro x y h
  exact Subtype.ext (evaluate_injective_on_chains x.val y.val x.property.2.2 y.property.2.2
    (congrArg Subtype.val h))

/-- The barycentric construction is compatible with every subcomplex of the
base, since the largest supported face determines the image support. -/
theorem map_mem_subcomplex (K L : PreAbstractSimplicialComplex (Fin n))
    (w : realization (complex K)) :
    (map K w).val ∈ realization L ↔ w.val ∈ realization (complex L) := by
  constructor
  · intro h
    obtain ⟨s, hs, hmax⟩ := exists_largest w.val.weights.support w.val.support_weights_nonempty
      w.property.2.2
    have hsf : s.val ∈ L.faces := by
      have hsupp := evaluate_support w.val
      have hsub : s.val ⊆ (evaluate w.val).weights.support := by
        rw [hsupp]
        intro i hi
        exact Finset.mem_biUnion.mpr ⟨s, hs, hi⟩
      exact (L.isRelLowerSet_faces h).2 hsub s.property
    refine ⟨w.property.1, ?_, w.property.2.2⟩
    intro t ht
    exact (L.isRelLowerSet_faces hsf).2 (hmax t ht) t.property
  · exact evaluate_mem L w.val

end BarycentricFaces

end

end Submission.Lib.HS304CylindricalGeometry
