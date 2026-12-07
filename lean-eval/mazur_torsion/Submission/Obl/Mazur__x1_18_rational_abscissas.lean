import Submission.Lib.LevelEighteenTorsion
import Submission.Obl.Mazur__x1_18_rational_abscissas.OrdinateClasses
import Submission.Obl.Mazur__x1_18_rational_abscissas.AbscissaHeight
noncomputable section
namespace Submission.Obl.Mazur__x1_18_rational_abscissas
open Submission.Lib.LevelEighteenQuotient WeierstrassCurve.Affine
open scoped Submission.Lib.LevelEighteenQuotient
open Submission.Lib.NinthCyclotomicDescent
private def ω : L := (zetaInt : L)^3
private theorem omega_relation : ω^2+ω+1=0 := by
  have h := congrArg (algebraMap O L) zeta_rel
  simpa only [ω, ← pow_mul, map_add, map_pow, map_one, map_zero] using h
private def values (b : L) : Set L :=
  {s | ∃ x y : L, x ≠ 0 ∧ y*(y+3*x+b) = x^3 ∧ s = quotientX b x}
/-- The Hesse cover of a point with normalized ordinate gives a preimage on
the other curve, after applying the flex-invariant rational functions. -/
private theorem value_preimage (b : ℤ) (hb : b = -2 ∨ b = 3) (s : L) (hs : s ∈ values b) :
    s ∈ quotientX (b : L) '' values (1 - (b : L)) := by
  obtain ⟨x, y, hx, he, rfl⟩ := hs
  obtain ⟨i, c, hc⟩ := ninth_ordinate_classes b hb he
  have h0 : (b : L) ≠ 0 := by rcases hb with rfl | rfl <;> norm_num
  have h1 : 1 - (b : L) ≠ 0 := by rcases hb with rfl | rfl <;> norm_num
  obtain ⟨z,w,hz,hw,_,h⟩ := quotient_predecessor h0 h1 omega_relation hx he ⟨i.val,c,hc⟩
  exact ⟨_,⟨z,w,hz,hw,rfl⟩,h⟩
private theorem finite_values : (values (-2)).Finite := by
  apply finite_alternating_values _ (values 3)
  · intro s hs
    convert value_preimage (-2) (Or.inl rfl) s (by simpa using hs) using 1
    norm_num
  · intro s hs
    convert value_preimage 3 (Or.inr rfl) s (by simpa using hs) using 1
    norm_num
open Polynomial in
private theorem cyclotomic_finite : Finite (curve L).toAffine.Point := by
  let fiber (s : L) : Polynomial L := X^3 + C (3+3*s)*X^2 - 6*X + 4
  have hf (s : L) : {x | (fiber s).IsRoot x}.Finite := by
    apply Polynomial.finite_setOfPred_isRoot
    exact Monic.ne_zero (by dsimp only [fiber]; monicity!)
  let xs : Set L := insert 1 (insert 0 (⋃ s ∈ values (-2), {x | (fiber s).IsRoot x}))
  have hxs : xs.Finite := ((finite_values.biUnion fun s _ => hf s).insert 0).insert 1
  have hx (P : (curve L).toAffine.Point) : P.xRep 0 ∈ xs := by
    cases P with
    | zero => exact Set.mem_insert 1 _
    | some x y h =>
      change x ∈ xs
      apply Set.mem_insert_of_mem
      by_cases hx : x = 0
      · exact Set.mem_insert_iff.mpr (Or.inl hx)
      apply Set.mem_insert_of_mem
      have he := ((curve L).toAffine.equation_iff x y).mp h.1
      change y^2 + 3*x*y + (-2)*y = x^3 + 0*x^2 + 0*x + 0 at he
      let s := quotientX (-2) x
      have hs : s ∈ values (-2) := ⟨x, y, hx, by linear_combination he, rfl⟩
      apply Set.mem_iUnion₂_of_mem hs
      change (fiber s).IsRoot x
      simp only [fiber, Polynomial.IsRoot.def, eval_add, eval_sub, eval_pow, eval_mul,
        eval_C, eval_X, eval_ofNat]
      dsimp only [s, quotientX]
      field_simp [hx]
      ring
  apply Finite.of_finite_univ
  exact (hxs.biUnion fun x _ => finite_preimage_xRep0 (W := (curve L).toAffine) x).subset
    (fun P _ => Set.mem_iUnion₂_of_mem (hx P) rfl)
theorem cubic_finite : Finite (curve CubicField).toAffine.Point := by
  classical
  let t : L := rUnit
  have ht : t^3 - 3*t + 1 = 0 := by
    have h := congrArg (algebraMap O L) rUnit_cubic
    simpa only [t, map_add, map_sub, map_pow, map_mul, map_ofNat, map_one, map_zero] using h
  let ι : CubicField →ₐ[ℚ] L := AdjoinRoot.liftAlgHom cubic (Algebra.ofId ℚ L) t
    (by simpa [cubic, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow] using ht)
  have base (F : Type) [Field F] [CharZero F] :
      (curve ℚ).baseChange F = curve F := by
    ext <;> simp [curve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have : Finite ((curve ℚ).baseChange L).toAffine.Point := by
    rw [base]
    exact cyclotomic_finite
  rw [← base]
  exact Finite.of_injective _ (WeierstrassCurve.Affine.Point.map_injective
    (W' := (curve ℚ).toAffine) ι)
end Submission.Obl.Mazur__x1_18_rational_abscissas
open scoped Submission.Lib.LevelEighteenQuotient in
theorem Submission.Mazur.x1_18_rational_abscissas : ∀ x y : ℚ, y ^ 2 = x ^ 6 + 2 * x ^ 5 + 5 * x ^ 4 + 10 * x ^ 3 + 10 * x ^ 2 + 4 * x + 1 → x = 0 ∨ x = -1 :=
  Submission.Lib.LevelEighteenTorsion.level18_of_finite
    Submission.Obl.Mazur__x1_18_rational_abscissas.cubic_finite
