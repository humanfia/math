import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.LaurentBounds
import Mathlib.Algebra.Module.LocalizedModule.Away
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.RingTheory.TensorProduct.Finite
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open Polynomial LaurentPolynomial
open scoped Polynomial LaurentPolynomial
noncomputable section
namespace LaurentChart
variable {R A B W : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup B] [AddCommGroup W]
  [Module R A] [Module R B] [Module R W] [Module R[X] A] [Module R[X] B]
  [Module R[T;T⁻¹] W] [IsScalarTower R R[T;T⁻¹] W]
/-- Restriction from a polynomial chart to the overlap, written in its own
coordinate. The second chart uses Laurent inversion for the coordinate change. -/
structure IsChart (σ : R[T;T⁻¹] ≃ₐ[R] R[T;T⁻¹]) (i : A →ₗ[R] W) : Prop where
  injective : Function.Injective i
  polynomial_smul (q : R[X]) (a : A) : i (q • a) = σ q.toLaurent • i a
  clear (w : W) : ∃ n : ℕ, ∃ a : A, σ (T n) • w = i a
variable {σ : R[T;T⁻¹] ≃ₐ[R] R[T;T⁻¹]} {i : A →ₗ[R] W}
omit [IsScalarTower R R[T;T⁻¹] W] in
theorem IsChart.neg (h : IsChart σ i) : IsChart σ (-i) where
  injective := fun _ _ he => h.injective (neg_inj.mp he)
  polynomial_smul q x := (congrArg Neg.neg (h.polynomial_smul q x)).trans (smul_neg ..).symm
  clear w := by
    obtain ⟨n,x,hx⟩ := h.clear w
    exact ⟨n,-x,by simpa only [LinearMap.neg_apply,map_neg,neg_neg] using hx⟩
omit [IsScalarTower R R[T;T⁻¹] W] in
theorem IsChart.tail (h : IsChart σ i) (w : W) :
    ∃ n : ℤ, ∀ d ≥ n, σ (T d) • w ∈ i.range := by
  obtain ⟨n,a,ha⟩ := h.clear w
  refine ⟨n, fun d hd => ?_⟩
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, d = m + (n : ℤ) := ⟨(d-n).toNat, by omega⟩
  exact ⟨X^m • a, by rw [h.polynomial_smul, toLaurent_X_pow, T_add, map_mul, mul_smul, ha]⟩
abbrev twistedPolynomialModule (σ : R[T;T⁻¹] ≃ₐ[R] R[T;T⁻¹]) (W : Type*) [AddCommGroup W]
    [Module R[T;T⁻¹] W] : Module R[X] W :=
  Module.compHom W (σ.toRingHom.comp (algebraMap R[X] R[T;T⁻¹]))
def IsChart.toPolynomialMap (h : IsChart σ i) :
    letI := twistedPolynomialModule σ W
    A →ₗ[R[X]] W :=
  letI := twistedPolynomialModule σ W
  { i.toAddHom with map_smul' := h.polynomial_smul }
omit [IsScalarTower R R[T;T⁻¹] W] in
theorem IsChart.localized (h : IsChart σ i) :
    letI := twistedPolynomialModule σ W
    IsLocalizedModule.Away (X : R[X]) h.toPolynomialMap := by
  let := twistedPolynomialModule σ W
  apply IsLocalizedModule.Away.mk_of_addCommGroup
  · apply (Module.End.isUnit_iff _).mpr
    change Function.Bijective (fun w : W => σ (toLaurent X) • w)
    rw [toLaurent_X]
    exact ((isUnit_T (R := R) 1).map σ.toRingHom).smul_bijective
  · intro w
    obtain ⟨n,a,ha⟩ := h.clear w
    refine ⟨n,a,?_⟩
    change σ (toLaurent (X ^ n)) • w = i a
    rwa [toLaurent_X_pow]
  · intro a ha
    have hz : a = 0 := h.injective (ha.trans (map_zero i).symm)
    exact ⟨0, by simp [hz]⟩
omit [IsScalarTower R R[T;T⁻¹] W] in
theorem IsChart.finite_projective (h : IsChart (AlgEquiv.refl : R[T;T⁻¹] ≃ₐ[R] _) i)
    [Module.Finite R[X] A] [Module.Projective R[X] A] :
    Module.Finite R[T;T⁻¹] W ∧ Module.Projective R[T;T⁻¹] W := by
  let := twistedPolynomialModule (AlgEquiv.refl : R[T;T⁻¹] ≃ₐ[R] _) W
  have : IsScalarTower R[X] R[T;T⁻¹] W := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have := h.localized
  let e := (IsLocalizedModule.isBaseChange (Submonoid.powers X) R[T;T⁻¹] h.toPolynomialMap).equiv
  exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv e⟩
/-- A polynomial-linear test extends to the overlap and is linear in the
Laurent coordinate of the chosen chart. -/
theorem IsChart.extend (h : IsChart σ i) (l : A →ₗ[R[X]] R[X]) :
    ∃ v : W →ₗ[R] R[T;T⁻¹], (∀ a, v (i a) = (l a).toLaurent) ∧
      ∀ (z : R[T;T⁻¹]) w, v (σ z • w) = z * v w := by
  let := twistedPolynomialModule σ W
  let f := h.toPolynomialMap
  have : IsLocalizedModule.Away (X : R[X]) f := h.localized
  let v := IsLocalizedModule.map (.powers X) f (Algebra.linearMap R[X] R[T;T⁻¹]) l
  have hv (q : R[X]) (w : W) : v (σ q.toLaurent • w) = q.toLaurent * v w := v.map_smul q w
  let vR : W →ₗ[R] R[T;T⁻¹] :=
    { v.toAddHom with
      map_smul' := fun r w => by
        change v (r • w) = r • v w
        simpa only [toLaurent_C, LaurentPolynomial.C_eq_algebraMap, AlgEquiv.commutes,
          algebraMap_smul, Algebra.smul_def] using hv (Polynomial.C r) w }
  refine ⟨vR, fun a => IsLocalizedModule.map_apply (.powers X) f _ l a, fun z w => ?_⟩
  change v (σ z • w) = z * v w
  obtain ⟨n,p,hp⟩ := z.exists_T_pow
  apply (isUnit_T (R := R) n).mul_right_inj.mp
  have ht (w' : W) : v (σ (T n) • w') = T n * v w' := by
    simpa only [toLaurent_X_pow] using hv (X^n) w'
  rw [← ht, ← mul_smul, ← map_mul, mul_comm (T _), ← hp, hv, ← mul_assoc, mul_comm (T _), ← hp]
theorem IsChart.extend_opposite {j : B →ₗ[R] W} (h : IsChart σ i)
    (h' : IsChart (LaurentPolynomial.invert.trans σ) j) (l : A →ₗ[R[X]] R[X]) :
    ∃ v : W →ₗ[R] R[T;T⁻¹], (∀ a, v (i a) = (l a).toLaurent) ∧
      ∀ (q : R[X]) b, v (j (q • b)) = LaurentPolynomial.invert q.toLaurent * v (j b) := by
  obtain ⟨v,hv,hs⟩ := h.extend l
  exact ⟨v,hv,fun q b => by rw [h'.polynomial_smul]; exact hs _ _⟩
end LaurentChart
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
