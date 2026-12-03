module

public import Mathlib
import all Submission.Obl.hs304_polyhedral_higher_extension.HigherExtension
import all Submission.Obl.hs304_polyhedral_primary_obstruction.ZeroObstruction
import all Submission.Obl.hs304_polyhedral_primary_obstruction.ConeCancellation

open Submission.Obl.hs304_polyhedral_primary_obstruction
open Submission.Obl.hs304_polyhedral_higher_extension

public theorem Submission.hs304_polyhedral_primary_obstruction : ∀ (d : ℕ) (Y : Type) [TopologicalSpace Y], PathConnectedSpace Y → (∀ (y : Y) (m : ℕ), m < d + 2 → Subsingleton (HomotopyGroup.Pi m Y y)) → ∀ (y : Y) (e : HomotopyGroup.Pi (d + 2) Y y ≃* Multiplicative ℚ), ∀ q : C(Fin (d + 2) → unitInterval, Convexity.StdSimplex ℝ (Fin (d + 3))), (∀ (t : Fin (d + 2) → unitInterval) (i : Fin (d + 3)), (q t).weights i = ((if i.val ≤ d + 2 then (Finset.univ.filter (fun j : Fin (d + 2) => j.val < i.val)).inf t else 0 : unitInterval) : ℝ) - ((if i.val + 1 ≤ d + 2 then (Finset.univ.filter (fun j : Fin (d + 2) => j.val < i.val + 1)).inf t else 0 : unitInterval) : ℝ)) → ∀ c : (((AlgebraicTopology.singularChainComplexFunctor.{0, 0, 1} (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of Y)).X (d + 2) →ₗ[ℚ] ℚ, c.comp ((((AlgebraicTopology.singularChainComplexFunctor.{0, 0, 1} (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of Y)).d (d + 3) (d + 2)).hom = 0 → (∀ (σ : C(Convexity.StdSimplex ℝ (Fin (d + 3)), Y)) (f : GenLoop (Fin (d + 2)) Y y), (∀ t, f t = σ (q t)) → c ((@SSet.ιChainComplex (ModuleCat.{0} ℚ) inferInstance inferInstance inferInstance (TopCat.toSSet.obj (TopCat.of Y)) (ModuleCat.of ℚ ℚ) (d + 2) ((TopCat.toSSetObjEquiv (TopCat.of Y) (Opposite.op (SimplexCategory.mk (d + 2)))).symm σ)) (1 : ℚ)) = Multiplicative.toAdd (e (Quotient.mk' f))) → ∀ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ)), Set.Finite K.faces → ∀ h : C(K.space, Y), (∃ b : (((AlgebraicTopology.singularChainComplexFunctor.{0, 0, 1} (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of K.space)).X (d + 1) →ₗ[ℚ] ℚ, c.comp ((((AlgebraicTopology.singularChainComplexFunctor.{0, 0, 1} (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom h)).f (d + 2)).hom = b.comp ((((AlgebraicTopology.singularChainComplexFunctor.{0, 0, 1} (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of K.space)).d (d + 2) (d + 1)).hom) → ∃ g : C(K.space, Y), h.Homotopic g ∧ (∀ (s : Finset (Fin N → ℝ)), s ∈ K.faces → s.card ≤ d + 3 → ∀ x : K.space, (x : Fin N → ℝ) ∈ convexHull ℝ (s : Set (Fin N → ℝ)) → g x = y) := by
  intro d Y _ hconn hπ y e q hq c hc hnorm N K hK h hb
  have hq' : q = prefixQuotient (d + 2) := prefixQuotient_eq_of_weights q hq
  obtain ⟨g, H, hg, b, hb⟩ := normalize_coboundary d hK h y (hπ y) c hc hb
  obtain ⟨g', H', hg'⟩ := cancel_primary_obstruction d hK g y e q hq' c hc hnorm hg b hb
  exact ⟨g', H.trans H', faces_of_constOn hg'⟩
