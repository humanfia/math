-- Adapted from: here:root
import Submission.Lib.PrimeLevelModularUnit.OrbitResultant
import Submission.Lib.PrimeLevelModularUnit.AnalyticModularField
namespace Submission.Lib.PrimeLevelModularUnit
open UpperHalfPlane Polynomial
open Lib.PrimeModularPolynomial
noncomputable section
/-- Evaluation of rational polynomials along the modular j-line. -/
def holJLine : ℚ[X] →+* holomorphicRing :=
  eval₂RingHom (constantHol.comp (Rat.castHom ℂ)) analyticJ
theorem eval_holJLine (τ : ℍ) (a : ℚ[X]) : evalHol τ (holJLine a) = aeval (j τ) a := by
  change evalHol τ (a.eval₂ _ _) = _
  rw [hom_eval₂]
  rfl
theorem holJLine_injective : Function.Injective holJLine := by
  apply (RingHom.injective_iff_ker_eq_bot holJLine).mpr
  apply le_antisymm _ bot_le
  intro a ha
  change holJLine a = 0 at ha
  change a = 0
  apply Polynomial.map_injective (Rat.castHom ℂ) Rat.cast_injective
  apply Polynomial.funext
  intro z
  obtain ⟨τ,rfl⟩ := j_surjective z
  rw [Polynomial.map_zero,eval_zero,eval_map]
  change aeval (j τ) a = 0
  rw [← eval_holJLine,ha,map_zero]
/-- If a cover splits into holomorphic branches above the upper half plane,
an everywhere holomorphic rational function on all branches satisfies a
monic polynomial over the rational polynomial ring in j. -/
theorem monic_orbit_of_holomorphic {I : Type*} [Fintype I]
    (P N D : ℚ[X][X]) (y u : I → holomorphicRing)
    (hP : P.map holJLine = ∏ i, (X - C (y i)))
    (hD : ∀ i, D.eval₂ holJLine (y i) ≠ 0)
    (hU : ∀ i, D.eval₂ holJLine (y i) * u i = N.eval₂ holJLine (y i)) :
    ∃ A : ℚ[X][X], A.Monic ∧ A.map holJLine = ∏ i, (X - C (u i)) := by
  classical
  let d := Fintype.card I
  let Q := orbitNumerator P N D d
  let s := ∏ i, D.eval₂ holJLine (y i)
  let O : holomorphicRing[X] := ∏ i, (X-C (u i))
  have hs : s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hD i
  have hO : O.Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  have hdeg : O.natDegree = d := (natDegree_finsetProd_X_sub_C_eq_card Finset.univ u).trans Finset.card_univ
  have hQ : Q.map holJLine = C s * O := by
    rw [orbitNumerator_map P N D _ y hP]
    dsimp only [s,O]
    rw [map_prod,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [mul_sub,← C_mul,hU]
  have hc (i : ℕ) : holJLine (Q.coeff i) = s * O.coeff i := by
    simpa only [coeff_map,coeff_C_mul] using congrArg (fun A : holomorphicRing[X] => A.coeff i) hQ
  have hd : holJLine (Q.coeff d) = s := by
    rw [hc,← hdeg,hO.coeff_natDegree,mul_one]
  have hb : Q.coeff d ≠ 0 := fun h => hs (hd.symm.trans (h ▸ map_zero _))
  have hL : O ∈ lifts holJLine := by
    apply (lifts_iff_coeff_lifts O).mpr
    intro i
    obtain ⟨c,hc'⟩ := rational_polynomial_of_holomorphic hb (O.coeff i).val (O.coeff i).property (a := Q.coeff i) (by
      intro τ
      rw [← eval_holJLine,← eval_holJLine,hd,hc,map_mul]
      rfl)
    exact ⟨c,Subtype.ext (funext fun τ => (eval_holJLine τ c).trans (hc' τ).symm)⟩
  obtain ⟨A,ha⟩ := (lifts_iff_set_range O).mp hL
  exact ⟨A,holJLine_injective.monic_map_iff.mpr (ha ▸ hO),ha⟩
end
end Submission.Lib.PrimeLevelModularUnit
