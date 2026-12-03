module

public import Submission.Obl.hs304_polyhedral_primary_obstruction.CocycleInterface
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.Hurewicz.SecondHurewicz
import all LeanPool.HopfProblem.Hurewicz.HigherHurewicz1
import all LeanPool.HopfProblem.Hurewicz.HigherHurewicz2

namespace Submission.Obl.hs304_polyhedral_primary_obstruction

open CategoryTheory Mathoverflow1973
open scoped BigOperators

noncomputable section

def legacySimplexGenerator {X : Type} [TopologicalSpace X] {n : ℕ}
    (σ : C(FirstHurewicz.Simplex n, X)) : RationalChains X n :=
  ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℚ ℚ)
    (FirstHurewicz.simplexIndex X n σ)) 1

theorem legacySimplexGenerator_eq {X : Type} [TopologicalSpace X] {n : ℕ}
    (σ : C(FirstHurewicz.Simplex n, X)) :
    legacySimplexGenerator σ = rationalSimplexGenerator (σ.comp (FirstHurewicz.toSimplex n)) :=
  rfl

-- The coefficient-independent generator calculation of
-- LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris.lean,
-- FirstHurewicz.boundary_simplex, with rational coefficients.
theorem legacySimplexGenerator_boundary {X : Type} [TopologicalSpace X] (n : ℕ)
    (σ : C(FirstHurewicz.Simplex (n + 1), X)) :
    ((rationalSingularComplex X).d (n + 1) n).hom (legacySimplexGenerator σ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        legacySimplexGenerator (σ.comp (FirstHurewicz.simplexFace n i)) := by
  have h := (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex_d (R := ModuleCat.of ℚ ℚ)
    (FirstHurewicz.simplexIndex X (n + 1) σ)
  let ev : (ModuleCat.of ℚ ℚ ⟶ RationalChains X n) →+ RationalChains X n :=
    { toFun := fun f => f.hom 1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have he := congrArg ev h
  erw [_root_.map_sum] at he
  simp only [FirstHurewicz.simplexIndex_face] at he
  exact he

abbrev rationalSingularMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : C(X, Y)) :=
  ((AlgebraicTopology.singularChainComplexFunctor.{0, 0, 1} (ModuleCat.{0} ℚ)).obj
    (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom h)

theorem legacySimplexGenerator_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : C(X, Y)) (n : ℕ) (σ : C(FirstHurewicz.Simplex n, X)) :
    ((rationalSingularMap h).f n).hom (legacySimplexGenerator σ) =
      legacySimplexGenerator (h.comp σ) := by
  have he := SSet.ι_chainComplexMap_f (TopCat.toSSet.obj (TopCat.of X))
    (TopCat.toSSet.obj (TopCat.of Y)) (TopCat.toSSet.map (TopCat.ofHom h))
    (ModuleCat.of ℚ ℚ) (FirstHurewicz.simplexIndex X n σ)
  exact congrArg (fun g : ModuleCat.of ℚ ℚ ⟶ RationalChains Y n => g.hom 1) he

def legacyCochain {Y : Type} [TopologicalSpace Y] {n : ℕ}
    (c : RationalChains Y n →ₗ[ℚ] ℚ) (σ : C(FirstHurewicz.Simplex n, Y)) : ℚ :=
  c (legacySimplexGenerator σ)

theorem legacyCochain_cocycle {Y : Type} [TopologicalSpace Y] (n : ℕ)
    (c : RationalChains Y n →ₗ[ℚ] ℚ)
    (hc : c.comp ((rationalSingularComplex Y).d (n + 1) n).hom = 0)
    (σ : C(FirstHurewicz.Simplex (n + 1), Y)) :
    (∑ i : Fin (n + 2), (-1 : ℚ) ^ i.val *
      legacyCochain c (σ.comp (FirstHurewicz.simplexFace n i))) = 0 := by
  have he := LinearMap.congr_fun hc (legacySimplexGenerator σ)
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at he
  rw [legacySimplexGenerator_boundary, map_sum] at he
  simpa only [map_zsmul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    legacyCochain] using he

theorem legacyCochain_coboundary {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (h : C(X, Y)) (c : RationalChains Y (n + 1) →ₗ[ℚ] ℚ)
    (b : RationalChains X n →ₗ[ℚ] ℚ)
    (hb : c.comp ((rationalSingularMap h).f (n + 1)).hom =
      b.comp ((rationalSingularComplex X).d (n + 1) n).hom)
    (σ : C(FirstHurewicz.Simplex (n + 1), X)) :
    legacyCochain c (h.comp σ) =
      ∑ i : Fin (n + 2), (-1 : ℚ) ^ i.val *
        legacyCochain b (σ.comp (FirstHurewicz.simplexFace n i)) := by
  have he := LinearMap.congr_fun hb (legacySimplexGenerator σ)
  simp only [LinearMap.comp_apply, legacySimplexGenerator_map] at he
  rw [legacySimplexGenerator_boundary, map_sum] at he
  simpa only [map_zsmul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    legacyCochain] using he

theorem legacyCochain_constant {d : ℕ} {Y : Type} [TopologicalSpace Y] (y : Y)
    (e : HomotopyGroup.Pi (d + 2) Y y ≃* Multiplicative ℚ)
    (q : C(Cube (d + 2), Simplex (d + 2)))
    (c : RationalChains Y (d + 2) →ₗ[ℚ] ℚ) (hc : NormalizedCochain d y e q c) :
    legacyCochain c (ContinuousMap.const (FirstHurewicz.Simplex (d + 2)) y) = 0 := by
  have he := hc (ContinuousMap.const (Simplex (d + 2)) y) GenLoop.const (fun _ => rfl)
  change legacyCochain c (ContinuousMap.const (FirstHurewicz.Simplex (d + 2)) y) =
    Multiplicative.toAdd (e 1) at he
  simpa only [map_one, _root_.toAdd_one] using he

def legacyCochain_nullHomotopy {d : ℕ} {Y : Type} [TopologicalSpace Y] (y : Y)
    (e : HomotopyGroup.Pi (d + 2) Y y ≃* Multiplicative ℚ)
    (q : C(Cube (d + 2), Simplex (d + 2))) (hq : q = prefixQuotient (d + 2))
    (c : RationalChains Y (d + 2) →ₗ[ℚ] ℚ) (hc : NormalizedCochain d y e q c)
    (σ : C(FirstHurewicz.Simplex (d + 2), Y))
    (hσ : ∀ s ∈ SecondHurewicz.SimplyConnected.simplexBoundary (d + 2), σ s = y)
    (hz : legacyCochain c σ = 0) :
    σ.HomotopyRel (ContinuousMap.const (FirstHurewicz.Simplex (d + 2)) y)
      (SecondHurewicz.SimplyConnected.simplexBoundary (d + 2)) := by
  let σ' := σ.comp (FirstHurewicz.toSimplex (d + 2))
  have hσ' : ∀ s ∈ simplexBoundary (d + 2), σ' s = y := by
    rintro s ⟨i, hi⟩
    exact hσ _ ⟨i, hi⟩
  let H := normalizedCochain_nullHomotopy y e q hq c hc σ' hσ' hz
  exact {
    toFun z := H (z.1, FirstHurewicz.ofSimplex (d + 2) z.2)
    continuous_toFun := H.continuous.comp
      (continuous_fst.prodMk ((FirstHurewicz.ofSimplex (d + 2)).continuous.comp continuous_snd))
    map_zero_left := fun s => by
      rw [H.apply_zero]
      exact congrArg σ (FirstHurewicz.toSimplex_ofSimplex (d + 2) s)
    map_one_left := fun s => H.apply_one _
    prop' := fun t s hs => by
      have hb : FirstHurewicz.ofSimplex (d + 2) s ∈ simplexBoundary (d + 2) := by
        obtain ⟨i, hi⟩ := hs
        exact ⟨i, by
          change s.val i = 0
          exact hi⟩
      exact (H.eq_fst t hb).trans
        (congrArg σ (FirstHurewicz.toSimplex_ofSimplex (d + 2) s)) }

theorem legacyCochain_realizes {d : ℕ} {Y : Type} [TopologicalSpace Y] (y : Y)
    (e : HomotopyGroup.Pi (d + 2) Y y ≃* Multiplicative ℚ)
    (q : C(Cube (d + 2), Simplex (d + 2))) (hq : q = prefixQuotient (d + 2))
    (c : RationalChains Y (d + 2) →ₗ[ℚ] ℚ) (hc : NormalizedCochain d y e q c) (a : ℚ) :
    ∃ σ : C(FirstHurewicz.Simplex (d + 2), Y),
      (∀ s ∈ SecondHurewicz.SimplyConnected.simplexBoundary (d + 2), σ s = y) ∧
      legacyCochain c σ = a := by
  obtain ⟨σ, hσ, ha⟩ := normalizedCochain_realizes y e q hq c hc a
  refine ⟨σ.comp (FirstHurewicz.ofSimplex (d + 2)), ?_, ?_⟩
  · rintro s ⟨i, hi⟩
    exact hσ _ ⟨i, by
      change s.val i = 0
      exact hi⟩
  · have he : (σ.comp (FirstHurewicz.ofSimplex (d + 2))).comp
        (FirstHurewicz.toSimplex (d + 2)) = σ := by
      apply ContinuousMap.ext
      intro s
      exact congrArg σ (FirstHurewicz.ofSimplex_toSimplex (d + 2) s)
    rw [legacyCochain, legacySimplexGenerator_eq, he]
    exact ha

def legacyCochain_homotopy {d : ℕ} {Y : Type} [TopologicalSpace Y] (y : Y)
    (e : HomotopyGroup.Pi (d + 2) Y y ≃* Multiplicative ℚ)
    (q : C(Cube (d + 2), Simplex (d + 2))) (hq : q = prefixQuotient (d + 2))
    (c : RationalChains Y (d + 2) →ₗ[ℚ] ℚ) (hc : NormalizedCochain d y e q c)
    (σ τ : C(FirstHurewicz.Simplex (d + 2), Y))
    (hσ : ∀ s ∈ SecondHurewicz.SimplyConnected.simplexBoundary (d + 2), σ s = y)
    (hτ : ∀ s ∈ SecondHurewicz.SimplyConnected.simplexBoundary (d + 2), τ s = y)
    (heq : legacyCochain c σ = legacyCochain c τ) :
    σ.HomotopyRel τ (SecondHurewicz.SimplyConnected.simplexBoundary (d + 2)) := by
  let σ' := σ.comp (FirstHurewicz.toSimplex (d + 2))
  let τ' := τ.comp (FirstHurewicz.toSimplex (d + 2))
  have hσ' : ∀ s ∈ simplexBoundary (d + 2), σ' s = y := by
    rintro s ⟨i, hi⟩
    exact hσ _ ⟨i, hi⟩
  have hτ' : ∀ s ∈ simplexBoundary (d + 2), τ' s = y := by
    rintro s ⟨i, hi⟩
    exact hτ _ ⟨i, hi⟩
  let H := normalizedCochain_homotopy y e q hq c hc σ' τ' hσ' hτ' heq
  exact {
    toFun z := H (z.1, FirstHurewicz.ofSimplex (d + 2) z.2)
    continuous_toFun := H.continuous.comp
      (continuous_fst.prodMk ((FirstHurewicz.ofSimplex (d + 2)).continuous.comp continuous_snd))
    map_zero_left := fun s => by
      rw [H.apply_zero]
      exact congrArg σ (FirstHurewicz.toSimplex_ofSimplex (d + 2) s)
    map_one_left := fun s => by
      rw [H.apply_one]
      exact congrArg τ (FirstHurewicz.toSimplex_ofSimplex (d + 2) s)
    prop' := fun t s hs => by
      have hb : FirstHurewicz.ofSimplex (d + 2) s ∈ simplexBoundary (d + 2) := by
        obtain ⟨i, hi⟩ := hs
        exact ⟨i, by change s.val i = 0; exact hi⟩
      exact (H.eq_fst t hb).trans
        (congrArg σ (FirstHurewicz.toSimplex_ofSimplex (d + 2) s)) }

end

end Submission.Obl.hs304_polyhedral_primary_obstruction
