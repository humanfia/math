import Submission.Obl.Mazur__principal_divisor_sum_in_abelian_variety.CurveModel
namespace Submission.Obl.Mazur__principal_divisor_sum_in_abelian_variety
open AlgebraicGeometry CategoryTheory Polynomial
open scoped Polynomial
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
omit [IsAlgClosed k] in
private lemma ord_constant (s : Y ⟶ Spec (.of k)) (c : k) (y : Y) :
    Y.ord (stalkScalars s (genericPoint Y) c) y = 0 := by
  by_cases hc : c = 0
  · simp [hc]
  rw [← RingHom.congr_fun (stalkScalars_specialize s y) c]
  exact Scheme.ord_algebraMap_eq_zero_of_isUnit ((isUnit_iff_ne_zero.mpr hc).map (stalkScalars s y))
/-- Replace a nonconstant function by the parameter that puts its zeros at
zero and its poles at one in a common affine chart. -/
theorem parameter_or_zero (s : Y ⟶ Spec (.of k)) (u : Y.functionField) (hu : u ≠ 0) :
    (∀ y, Y.ord u y = 0) ∨
    ∃ φ : k[X] →+* Y.functionField, Function.Injective φ ∧
      φ.comp C = stalkScalars s (genericPoint Y) ∧
      ∀ y, Y.ord u y = Y.ord (φ X) y - Y.ord (φ (X - 1)) y := by
  by_cases h₁ : u = 1
  · exact Or.inl (by simp [h₁])
  let t := u / (u - 1)
  have h : u - 1 ≠ 0 := sub_ne_zero.mpr h₁
  have ht : t ≠ 0 := div_ne_zero hu h
  have ht' : t - 1 ≠ 0 := sub_ne_zero.mpr fun he => by
    have := (div_eq_one_iff_eq h).mp he
    exact one_ne_zero (by linear_combination this)
  have hrep : u = t / (t - 1) := by
    apply (eq_div_iff ht').mpr
    dsimp only [t]
    field_simp
    ring
  let : Algebra k Y.functionField := (stalkScalars s (genericPoint Y)).toAlgebra
  by_cases ha : IsAlgebraic k t
  · left
    obtain ⟨c, hc⟩ := ha.isIntegral.mem_range_algebraMap_of_minpoly_splits
      (K := k) (by simpa using IsAlgClosed.splits (minpoly k t))
    have hc' : stalkScalars s (genericPoint Y) c = t := hc
    have he : stalkScalars s (genericPoint Y) (c / (c - 1)) = u := by
      rw [map_div₀, map_sub, map_one, hc', ← hrep]
    exact fun y => he ▸ ord_constant s (c / (c - 1)) y
  · let φ := (aeval (R := k) t).toRingHom
    refine Or.inr ⟨φ, transcendental_iff_injective.mp ha, RingHom.ext (fun c => aeval_C t c), ?_⟩
    intro y
    have hφ : φ X = t := aeval_X t
    have hφ' : φ (X - 1) = t - 1 := (φ.map_sub X 1).trans (congrArg₂ (· - ·) hφ φ.map_one)
    rw [hφ, hφ', hrep, Scheme.ord_div y ht ht']
/-- Finite lists contributing to two fibers give a relation whenever their
products agree and the coefficient at each point is their count difference. -/
theorem product_of_counts {T I G : Type*} [Fintype I] [CommGroup G] (D : T →₀ ℤ)
    (v : T → G) (x₀ x₁ : I → T)
    (hD : ∀ x, D x = (Nat.card {i // x₀ i = x} : ℤ) - (Nat.card {i // x₁ i = x} : ℤ))
    (he : ∏ i, v (x₀ i) = ∏ i, v (x₁ i)) : D.prod (fun x n => v x ^ n) = 1 := by
  classical
  let E (g : I → T) : T →₀ ℤ := ∑ i, Finsupp.single (g i) 1
  have coeff (g : I → T) (x : T) : E g x = Nat.card {i // g i = x} := by
    simp [E, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  have sum : D + E x₁ = E x₀ := by
    ext x
    simp [coeff, hD]
  have prod (g : I → T) : (E g).prod (fun x n => v x ^ n) = ∏ i, v (g i) := by
    dsimp only [E]
    rw [← Finsupp.prod_finsetSum_index (fun _ => zpow_zero _) (fun _ => zpow_add _)]
    simp [Finsupp.prod_single_index]
  have hp := congrArg (fun d : T →₀ ℤ => d.prod fun x n => v x ^ n) sum
  rw [Finsupp.prod_add_index' (fun _ => zpow_zero _) (fun _ => zpow_add _), prod, prod, he] at hp
  exact mul_right_cancel (hp.trans (one_mul _).symm)
end
end Submission.Obl.Mazur__principal_divisor_sum_in_abelian_variety
