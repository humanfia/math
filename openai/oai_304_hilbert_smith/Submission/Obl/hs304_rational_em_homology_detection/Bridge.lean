module

public import Mathlib
import all Submission.Obl.hs304_rational_em_homology_detection.Cocycle
import all Submission.Obl.hs304_rational_em_homology_detection.RationalChains
import all Submission.Obl.hs304_rational_em_homology_detection.Straightening
import all LeanPool.HopfProblem.Hurewicz.HigherHurewicz1
import all LeanPool.HopfProblem.Hurewicz.HigherHurewicz2

/-!
# The fundamental cocycle in native Mathlib coordinates

The simplex-coordinate conversion and facet formulas are imported from the
pinned `LeanPool.HopfProblem` modules named above.
-/

namespace Submission.Obl.hs304_rational_em_homology_detection

open CategoryTheory Mathoverflow1973
open SecondHurewicz.SimplyConnected HigherHurewicz.SimplexGeometry
open HigherHurewicz.CubeTriangulation HigherHurewicz.CubicalBoundary
open scoped unitInterval

noncomputable section

/-- Every simplex boundary point is the image of a cube boundary point under
the prefix-minimum quotient map. -/
theorem simplexQuotient_boundary_surjective (n : ℕ) (s : Simplex (n + 1))
    (hs : s ∈ simplexBoundary (n + 1)) :
    ∃ u : Fin (n + 1) → I, u ∈ Cube.boundary (Fin (n + 1)) ∧
      simplexQuotient (n + 1) u = s := by
  obtain ⟨i, z, hz⟩ := simplexBoundary_exists_face n ⟨s, hs⟩
  have hface : FirstHurewicz.simplexFace n i z = s := congrArg Subtype.val hz
  let v := cubeSimplex (Equiv.refl (Fin n)) z
  have hv : simplexQuotient n v = z :=
    ContinuousMap.congr_fun (simplexQuotient_cubeSimplex_refl n) z
  cases i using Fin.lastCases with
  | last =>
    refine ⟨cubeFacet n (Fin.last n) 0 v, ⟨Fin.last n, Or.inl ?_⟩, ?_⟩
    · exact cubeFacet_apply_self n (Fin.last n) 0 v
    · rw [simplexQuotient_cubeFacet_last_zero_apply, hv]
      exact hface
  | cast j =>
    refine ⟨cubeFacet n j 1 v, ⟨j, Or.inr ?_⟩, ?_⟩
    · exact cubeFacet_apply_self n j 1 v
    · rw [simplexQuotient_cubeFacet_one_apply, hv]
      exact hface

def nativeSimplexQuotient (n : ℕ) :
    C(Fin n → I, Convexity.StdSimplex ℝ (Fin (n + 1))) :=
  (FirstHurewicz.ofSimplex n).comp (simplexQuotient n)

theorem nativeSimplexQuotient_weights (n : ℕ) (t : Fin n → I) (i : Fin (n + 1)) :
    let p : ℕ → I := fun k => if k ≤ n then
      (Finset.univ.filter (fun j : Fin n => j.val < k)).inf t else 0
    (nativeSimplexQuotient n t).weights i = (p i.val : ℝ) - (p (i.val + 1) : ℝ) := by
  change (FirstHurewicz.ofSimplex n (simplexQuotient n t)).weights i = _
  have h := congrArg (fun s : FirstHurewicz.Simplex n => s i)
    (FirstHurewicz.toSimplex_ofSimplex n (simplexQuotient n t))
  exact h.trans (simplexQuotient_apply t i)

theorem rationalSimplex_native (Y : Type) [TopologicalSpace Y] (n : ℕ)
    (smp : C(Convexity.StdSimplex ℝ (Fin (n + 1)), Y)) :
    rationalSimplex Y n (smp.comp (FirstHurewicz.ofSimplex n)) =
      ((TopCat.toSSet.obj (TopCat.of Y)).ιChainComplex
        (((TopCat.of Y).toSSetObjEquiv (Opposite.op (SimplexCategory.mk n))).symm smp)
        (R := ModuleCat.of ℚ ℚ)) (1 : ℚ) := by
  have hi : FirstHurewicz.simplexIndex Y n (smp.comp (FirstHurewicz.ofSimplex n)) =
      (((TopCat.of Y).toSSetObjEquiv (Opposite.op (SimplexCategory.mk n))).symm smp) := by
    apply ((TopCat.of Y).toSSetObjEquiv (Opposite.op (SimplexCategory.mk n))).injective
    simp only [FirstHurewicz.simplexIndex, FirstHurewicz.simplexIndexEquiv,
      Equiv.coe_fn_mk, Equiv.apply_symm_apply]
    ext w
    exact congrArg smp (FirstHurewicz.ofSimplex_toSimplex n w)
  unfold rationalSimplex
  rw [hi]

/-- Existence of the rational fundamental cocycle, with its normalization
stated entirely in Mathlib's native simplex and singular-chain primitives. -/
public theorem normalized_cocycle_exists :
    ∀ (d : ℕ) (Y : Type) [TopologicalSpace Y], PathConnectedSpace Y →
    (∀ (y : Y) (m : ℕ), m < d + 2 → Subsingleton (HomotopyGroup.Pi m Y y)) →
    ∀ (y : Y) (e : HomotopyGroup.Pi (d + 2) Y y ≃* Multiplicative ℚ),
    ∃ q : C(Fin (d + 2) → unitInterval, Convexity.StdSimplex ℝ (Fin (d + 3))),
      (∀ (t : Fin (d + 2) → unitInterval) (i : Fin (d + 3)),
        let p : ℕ → unitInterval := fun k => if k ≤ d + 2 then
          (Finset.univ.filter (fun j : Fin (d + 2) => j.val < k)).inf t else 0
        (q t).weights i = (p i.val : ℝ) - (p (i.val + 1) : ℝ)) ∧
      let CY := (((AlgebraicTopology.singularChainComplexFunctor.{0, 0, 1}
        (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of Y))
      ∃ c : CY.X (d + 2) →ₗ[ℚ] ℚ,
        c.comp (CY.d (d + 3) (d + 2)).hom = 0 ∧
        (∀ (smp : C(Convexity.StdSimplex ℝ (Fin (d + 3)), Y))
          (f : GenLoop (Fin (d + 2)) Y y), (∀ t, f t = smp (q t)) →
          c ((SSet.ιChainComplex (TopCat.toSSet.obj (TopCat.of Y))
            ((TopCat.toSSetObjEquiv (TopCat.of Y)
              (Opposite.op (SimplexCategory.mk (d + 2)))).symm smp)
            (R := ModuleCat.of ℚ ℚ)) (1 : ℚ)) =
              Multiplicative.toAdd (e (Quotient.mk' f))) := by
  intro d Y _ hY hπ y e
  letI := hY
  letI : SimplyConnectedSpace Y := simplyConnected_of_pi_one_subsingleton Y
    (fun y => hπ y 1 (by omega))
  let D := belowStraightening y (d + 1) (fun m hm => hπ y m (by omega))
  refine ⟨nativeSimplexQuotient (d + 2), nativeSimplexQuotient_weights (d + 2),
    fundamentalCocycle D e, fundamentalCocycle_boundary D e, ?_⟩
  intro smp f hf
  let τ := smp.comp (FirstHurewicz.ofSimplex (d + 2))
  have hτ : ∀ s ∈ simplexBoundary (d + 2), τ s = y := by
    intro s hs
    obtain ⟨u, hu, he⟩ := simplexQuotient_boundary_surjective (d + 1) s hs
    rw [← he]
    exact (hf u).symm.trans (f.property u hu)
  let bτ : HigherHurewicz.SimplexGeometry.BasedSimplex (d + 2) y := ⟨τ, hτ⟩
  have hp : basedSimplexLoop bτ = f := by
    apply GenLoop.ext
    intro t
    exact (hf t).symm
  rw [← rationalSimplex_native Y (d + 2) smp]
  change fundamentalCocycle D e (rationalSimplex Y (d + 2) bτ.val) = _
  rw [fundamentalCocycle_basedSimplex]
  change Multiplicative.toAdd (e (Quotient.mk' (basedSimplexLoop bτ))) = _
  rw [hp]

end
end Submission.Obl.hs304_rational_em_homology_detection
