import Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.RiemannInequality
import Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.PlaceCharts
import Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.CurvePlaces
namespace Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.RiemannRoch
open AlgebraicGeometry CategoryTheory FunctionField FunctionField.Chart
open scoped Polynomial RatFunc
open Submission.Lib.CurvePicard
noncomputable section
private theorem enumerate_effective {T : Type*} (D : T →₀ ℤ) (h : 0 ≤ D) (N : ℕ)
    (hn : D.sum (fun _ n => n) = (N : ℤ)) :
    ∃ x : Fin N → T, ∑ i, Finsupp.single (x i) (1 : ℤ) = D := by
  classical
  let I := Σ p : D.support, Fin (D p).toNat
  have hv (p : T) : ((D p).toNat : ℤ) = D p := Int.toNat_of_nonneg (h p)
  have hc : Fintype.card I = N := by
    apply Int.ofNat_inj.mp
    change ((Fintype.card (Σ p : D.support, Fin (D p).toNat) : ℕ) : ℤ) = _
    simp only [Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum, hv]
    exact (Finset.sum_attach D.support D).trans hn
  let e : I ≃ Fin N := Fintype.equivFinOfCardEq hc
  refine ⟨fun i => (e.symm i).1, ?_⟩
  rw [← e.sum_comp]
  simp only [e.symm_apply_apply]
  change (∑ i : Σ p : D.support, Fin (D p).toNat, Finsupp.single i.1.val (1 : ℤ)) = D
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finsupp.smul_single,
    nsmul_eq_mul, mul_one, hv]
  exact (Finset.sum_attach D.support (fun p => Finsupp.single p (D p))).trans (Finsupp.sum_single D)
private theorem finrank_residue_one {k : Type*} [Field k] [IsAlgClosed k]
    (L : Type*) [CommRing L] [IsDomain L] [Algebra k L] (hp : 0 < Module.finrank k L) :
    Module.finrank k L = 1 := by
  let := FiniteDimensional.of_finrank_pos hp
  exact Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr IsAlgClosed.algebraMap_bijective_of_isIntegral
section Field
variable (k K : Type*) [Field k] [Field K] [IsAlgClosed k]
  [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K]
  [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K] [FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K]
omit [Algebra k K] [IsScalarTower k k[X] K] in
theorem chart_degree_one (p : PlaceA k K) : placeDegree k K p = 1 := by
  rcases p with p | p
  · exact finrank_residue_one (ringOfIntegers k K ⧸ p.asIdeal) (placeDegree_pos k K (.inl p))
  · exact finrank_residue_one (infiniteIntegers k K ⧸ p.asIdeal) (placeDegree_pos k K (.inr p))
omit [Algebra k K] [IsScalarTower k k[X] K] in
theorem degree_eq_sum (D : DivisorA k K) : deg k K D = D.sum (fun _ n => n) := by
  simp only [deg, chart_degree_one, Nat.cast_one, mul_one]
/-- Every degree-zero divisor is equivalent to a sum of a fixed number of point
differences from any chosen base point. -/
theorem bounded_places : ∃ N : ℕ, ∀ (p : PlaceA k K) (D : DivisorA k K), deg k K D = 0 →
    ∃ (f : Kˣ) (x : Fin N → PlaceA k K),
      D + Finsupp.single p (N : ℤ) + principalDivisorA k K (Additive.ofMul f) =
        ∑ i, Finsupp.single (x i) 1 := by
  obtain ⟨N, hN⟩ := exists_effective_bound k K
  refine ⟨N, fun p D hD => ?_⟩
  let D' := D + Finsupp.single p (N : ℤ)
  have hdeg : deg k K D' = (N : ℤ) := by
    simp only [D', deg_add, deg_single, chart_degree_one, Nat.cast_one, mul_one, hD, zero_add]
  obtain ⟨f, hf⟩ := hN D' hdeg.ge
  refine ⟨f, ?_⟩
  obtain ⟨x, hx⟩ := enumerate_effective _ hf N (by
    rw [← degree_eq_sum k K, deg_add, hdeg, deg_principalDivisorA_eq_zero, add_zero])
  exact ⟨x, hx.symm⟩
end Field
section Scheme
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  (s : X ⟶ Spec (.of k)) [IsProper s] [SmoothOfRelativeDimension 1 s]
  [Algebra k X.functionField] (hs : algebraMap k X.functionField = CurvePlaces.scalar s (genericPoint X))
  [Algebra k[X] X.functionField] [Algebra k⟮X⟯ X.functionField]
  [IsScalarTower k k[X] X.functionField] [IsScalarTower k[X] k⟮X⟯ X.functionField]
  [FunctionField k X.functionField] [Algebra.IsSeparable k⟮X⟯ X.functionField]
include s hs
/-- A uniform number of closed points represents every degree-zero class modulo
a principal divisor on a smooth proper curve with a rational function field chart. -/
theorem bounded_curve_divisors :
    ∃ N : ℕ, ∀ (c : CurveDivisors.Point X) (D : CurveDivisors.Point X →₀ ℤ),
      D.sum (fun _ n => n) = 0 →
      ∃ (f : X.functionFieldˣ) (x : Fin N → CurveDivisors.Point X), ∀ p : CurveDivisors.Point X,
        D p + Finsupp.single c (N : ℤ) p + X.ord f.val p.val =
          (∑ i, Finsupp.single (x i) (1 : ℤ)) p := by
  classical
  let v := CurvePlaces.placesEquiv s hs (dvr_curve_point s)
  let e := v.trans (chartToPlace k X.functionField).symm
  let transport := Finsupp.domCongr (M := ℤ) e
  obtain ⟨N, hN⟩ := bounded_places k X.functionField
  refine ⟨N, fun c D hD => ?_⟩
  have hd : deg k X.functionField (transport D) = 0 := by
    rw [degree_eq_sum]
    change ((D.equivMapDomain e).sum _) = _
    rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.sum_mapDomain_index_inj e.injective]
    exact hD
  obtain ⟨f, q, hq⟩ := hN (e c) (transport D) hd
  let x := e.symm ∘ q
  refine ⟨f, x, fun p => ?_⟩
  let := dvr_curve_point s p
  have he : chartToPlace k X.functionField (e p) = CurvePlaces.place s hs p :=
    (chartToPlace k X.functionField).apply_symm_apply (v p)
  have hval := placeValuation_eq_exp_neg_principalDivisor k X.functionField (Additive.ofMul f) (e p)
  rw [← placeValuation_eq, he] at hval
  have ho : principalDivisorA k X.functionField (Additive.ofMul f) (e p) = X.ord f.val p.val := by
    exact neg_injective (WithZero.exp_injective (hval.symm.trans (CurvePlaces.valuation_eq_exp_neg_ord s hs p f)))
  have h := DFunLike.congr_fun hq (e p)
  simp only [transport, Finsupp.add_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
    e.symm_apply_apply, ho, Finsupp.single_apply, e.apply_eq_iff_eq, Finsupp.finsetSum_apply] at h
  simpa only [Finsupp.single_apply, Finsupp.finsetSum_apply, x, Function.comp_apply,
    Equiv.symm_apply_eq] using h
end Scheme
end
end Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.RiemannRoch
