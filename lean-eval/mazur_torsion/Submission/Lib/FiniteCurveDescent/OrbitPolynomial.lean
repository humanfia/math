import Mathlib
namespace Submission.Lib.FiniteCurveDescent
open Polynomial
open scoped TensorProduct
noncomputable section
variable {A S k : Type*} [CommRing A] [CommRing S] [CommRing k] [Algebra A S] [Algebra A k]
variable (G : Type*) [Group G] [Fintype G] [MulSemiringAction G S]
/-- Evaluate polynomial parameters at the scalars in a fiber. -/
def fiberEval : MvPolynomial k S →+* k ⊗[A] S :=
  MvPolynomial.eval₂Hom Algebra.TensorProduct.includeRight.toRingHom (algebraMap k _)
/-- Every element of the fiber admits a polynomial expression in the scalar parameters. -/
theorem fiberEval_surjective : Function.Surjective (fiberEval (A := A) (S := S) (k := k)) := by
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul c s =>
    refine ⟨MvPolynomial.X c * MvPolynomial.C s, ?_⟩
    simp only [fiberEval, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]
    change (c ⊗ₜ[A] (1 : S)) * ((1 : k) ⊗ₜ[A] s) = _
    simp
  | add x y hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact ⟨p + q, map_add _ _ _⟩
/-- A monic relation for an algebra generator bounds its vector-space dimension. -/
theorem finrank_le_degree_of_generator {K E : Type*} [Field K] [CommRing E] [Algebra K E]
    (x : E) (hx : Function.Surjective (aeval (R := K) x)) {p : K[X]} (hm : p.Monic)
    (hz : aeval x p = 0) : Module.finrank K E ≤ p.natDegree := by
  let f := AdjoinRoot.liftAlgHom p (Algebra.ofId K E) x hz
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨q, rfl⟩ := hx y
    exact ⟨AdjoinRoot.mk p q, rfl⟩
  have := (AdjoinRoot.powerBasis' hm).finite
  exact (LinearMap.finrank_le_finrank_of_surjective (f := f.toLinearMap) hsurj).trans_eq
    (AdjoinRoot.powerBasis' hm).finrank
end
end Submission.Lib.FiniteCurveDescent
