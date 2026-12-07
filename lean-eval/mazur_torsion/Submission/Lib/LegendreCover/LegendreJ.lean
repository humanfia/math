import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic
/-! Adapted from: here:root (a45f0b9). -/
namespace Submission.Lib.LegendreCover
open Polynomial IntermediateField
open scoped IntermediateField
noncomputable section
abbrev F := RatFunc ℚ
local instance ratFuncAlgebra : Algebra ℚ F := RatFunc.instAlgebraOfPolynomial ℚ ℚ
local instance ratFuncCharZero : CharZero F := ⟨fun m n h => Nat.cast_injective (R := ℚ)
  ((RatFunc.C (K := ℚ)).injective (by simpa only [map_natCast] using h))⟩
local instance ratFuncInfinite : Infinite F := Infinite.of_injective (RatFunc.C (K := ℚ)) RatFunc.C_injective
abbrev t : F := RatFunc.X
def jValue {K : Type*} [Field K] (x : K) : K := 256*(x^2-x+1)^3 / (x^2*(1-x)^2)
abbrev j := jValue t
abbrev base := ℚ⟮j⟯
abbrev jCoord : base := AdjoinSimple.gen ℚ j
private abbrev u : ℚ[X] := X*(X-1)
private abbrev N : ℚ[X] := C 256*(u+1)^3
private abbrev D : ℚ[X] := u^2
private theorem degrees : N.natDegree = 6 ∧ D.natDegree = 4 := by
  constructor <;> dsimp only [N, D, u] <;> compute_degree <;> norm_num
private theorem D_ne : D ≠ 0 := fun h => by simpa [h] using degrees.2
private theorem N_ne : N ≠ 0 := fun h => by simpa [h] using degrees.1
private theorem j_eq_fraction : j = algebraMap ℚ[X] F N / algebraMap ℚ[X] F D := by
  simp only [j, jValue, N, D, u, map_mul, map_pow, map_add, map_sub, map_one,
    RatFunc.algebraMap_X, map_ofNat]
  apply congrArg₂ (· / ·) <;> ring
private theorem coprime : IsCoprime N D := by
  have hu : IsCoprime (u+1) u := ⟨1, -1, by ring⟩
  apply IsCoprime.mul_left _ hu.pow
  refine ⟨C (256 : ℚ)⁻¹, 0, ?_⟩
  rw [zero_mul, add_zero, ← C_mul]
  norm_num
private theorem num_degree : j.num.natDegree = 6 := by
  have hz : j ≠ 0 := j_eq_fraction ▸ div_ne_zero (RatFunc.algebraMap_ne_zero N_ne)
    (RatFunc.algebraMap_ne_zero D_ne)
  have he := (RatFunc.num_mul_eq_mul_denom_iff D_ne).mpr j_eq_fraction
  have h₁ : N ∣ j.num := coprime.dvd_of_dvd_mul_right (by rw [he]; exact dvd_mul_right _ _)
  have h₂ : j.num ∣ N := by rw [j_eq_fraction]; exact RatFunc.num_div_dvd N D_ne
  exact (le_antisymm (natDegree_le_of_dvd h₂ N_ne)
    (natDegree_le_of_dvd h₁ (RatFunc.num_ne_zero hz))).trans degrees.1
private theorem t_ne : t ≠ 0 := RatFunc.X_ne_zero
private theorem one_sub_ne : (1 : F)-t ≠ 0 := by
  intro h
  have he : t = 1 := (sub_eq_zero.mp h).symm
  apply (RatFunc.transcendental_X (K := ℚ))
  rw [show (RatFunc.X : F) = 1 from he]
  exact isAlgebraic_one
/-- The Legendre j-function is a transcendental generator of the base j-line. -/
theorem j_transcendental : Transcendental ℚ j := by
  apply RatFunc.transcendental_of_ne_C
  rintro ⟨c, he⟩
  have h := num_degree
  rw [he, RatFunc.num_C, natDegree_C] at h
  omega
/-- The ordered-two-torsion cover of the generic j-line has degree six. -/
theorem generic_degree : Module.finrank base F = 6 := by
  rw [RatFunc.finrank_eq_max_natDegree, num_degree, max_eq_left]
  have h : j.denom ∣ D := j_eq_fraction ▸ RatFunc.denom_div_dvd N D
  exact (natDegree_le_of_dvd h D_ne).trans (degrees.2.le.trans (by decide))
/-- The monic sextic of the Legendre parameter over the j-line. The parameter
c is j divided by 256, so the equation makes sense over any commutative ring. -/
def sextic {R : Type*} [CommRing R] (c : R) : R[X] := (X*(X-1)+1)^3 - C c*(X*(X-1))^2
theorem sextic_monic {R : Type*} [CommRing R] [Nontrivial R] (c : R) : (sextic c).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 6
  · unfold sextic
    compute_degree
  · unfold sextic
    compute_degree <;> norm_num
abbrev legendreEquation : base[X] := sextic (jCoord / 256)
set_option maxRecDepth 10000 in
/-- Over the Legendre field, the six anharmonic transforms give all roots. -/
theorem sextic_factorization :
    legendreEquation.map (algebraMap base F) = (X-C t)*(X-C (1-t))*(X-C t⁻¹)*(X-C (1-t)⁻¹)*
      (X-C (t/(t-1)))*(X-C ((t-1)/t)) := by
  apply Polynomial.funext
  intro z
  simp only [legendreEquation, sextic, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_add, Polynomial.map_one, Polynomial.map_X, Polynomial.map_C,
    eval_sub, eval_mul, eval_pow, eval_add, eval_one, eval_X, eval_C, map_div₀, map_ofNat]
  rw [show algebraMap base F jCoord = jValue t from rfl]
  have ht : t-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp one_sub_ne))
  unfold jValue
  field_simp [t_ne, one_sub_ne, ht]
  ring
private theorem f_splits : (legendreEquation.map (algebraMap base F)).Splits := by
  rw [sextic_factorization]
  repeat first | apply Polynomial.Splits.mul | exact Polynomial.Splits.X_sub_C _
private theorem t_root : aeval t legendreEquation = 0 := by
  rw [← eval_map_algebraMap, sextic_factorization]
  simp
/-- The field of ordered two-torsion coordinates is the splitting field of
this one sextic over the rational j-line. -/
theorem generic_splitting_field : legendreEquation.IsSplittingField base F := by
  refine ⟨f_splits, top_unique ?_⟩
  have hit : IsIntegral base t := ⟨legendreEquation, sextic_monic _, t_root⟩
  have hadj : Algebra.adjoin base ({t} : Set F) = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hit.isAlgebraic,
      RatFunc.IntermediateField.adjoin_X]
    rfl
  rw [← hadj]
  apply Algebra.adjoin_mono
  exact Set.singleton_subset_iff.mpr ((mem_rootSet_of_ne (sextic_monic _).ne_zero).mpr t_root)
/-- The generic Legendre cover is Galois, with degree six. -/
theorem generic_galois : IsGalois base F := by
  let := generic_splitting_field
  have : Normal base F := Normal.of_isSplittingField legendreEquation
  have : FiniteDimensional base F := Module.finite_of_finrank_pos (generic_degree ▸ (by decide : 0 < 6))
  exact ⟨⟩
end
end Submission.Lib.LegendreCover
