-- Adapted from: here:root
import Submission.Lib.PrimeLevelModularUnit.HolomorphicOrbit
namespace Submission.Lib.PrimeLevelModularUnit
open UpperHalfPlane ModularForm Polynomial
open Lib.PrimeModularPolynomial Lib.ModularPolynomialChart
open scoped Manifold MatrixGroups
noncomputable section
set_option maxHeartbeats 350000
variable (p : ℕ) [Fact p.Prime]
private def cosetRep : Option (ZMod p) → SL(2,ℤ)
  | none => 1
  | some b => ModularGroup.S * ModularGroup.T^(b.val : ℤ)
private theorem target_at_coset (i : Option (ZMod p)) (τ : ℍ) :
    f p none (cosetRep p i • τ) = f p i τ := by
  cases i with
  | none => simp [cosetRep]
  | some b =>
    rw [cosetRep,mul_smul,f_S_smul,show σS p none = some 0 from rfl,f_some,f_some,modular_T_zpow_smul]
    apply congrArg j
    apply UpperHalfPlane.ext
    simp only [coe_Acol_smul,coe_vadd,ZMod.val_zero]
    push_cast
    ring
private def branchJ (i : Option (ZMod p)) : holomorphicRing := ⟨f p i,mdifferentiable_f i⟩
private theorem holomorphic_smul (γ : SL(2,ℤ)) : MDiff (fun τ : ℍ => γ • τ) :=
  mdifferentiable_smul (g := (γ : GL (Fin 2) ℝ)) (by simp)
private def translateHol (γ : SL(2,ℤ)) (a : holomorphicRing) : holomorphicRing :=
  ⟨fun τ => a.val (γ • τ), (show MDiff a.val from a.property).comp (holomorphic_smul γ)⟩
private def invertibleHol (a : holomorphicRing) (hn : ∀ τ, a.val τ ≠ 0) : holomorphicRingˣ := by
  let b : holomorphicRing := ⟨a.val⁻¹,(show MDiff a.val from a.property).inv hn⟩
  apply Units.mkOfMulEqOne a b
  apply Subtype.ext
  funext τ
  exact mul_inv_cancel₀ (hn τ)
private def branchUnit (i : Option (ZMod p)) : holomorphicRingˣ :=
  invertibleHol (translateHol (cosetRep p i) (analyticUnit p))
    (fun τ => unitValue_ne_zero p (cosetRep p i • τ))
def holomorphicDiscriminantUnit : holomorphicRingˣ :=
  invertibleHol (analyticUnit p) (unitValue_ne_zero p)
private theorem branchUnit_none : branchUnit p none = holomorphicDiscriminantUnit p := by
  apply Units.ext
  apply Subtype.ext
  funext τ
  change unitValue p ((1 : SL(2,ℤ)) • τ) = unitValue p τ
  rw [one_smul]
private def intJLine : ℤ[X] →+* holomorphicRing := eval₂RingHom (Int.castRingHom _) analyticJ
private abbrev ratLine : ℤ[X] →+* ℚ[X] := mapRingHom (Int.castRingHom ℚ)
private abbrev ratPlane (P : ℤ[X][X]) := P.map ratLine
private theorem rationalizeLine : holJLine.comp ratLine = intJLine := by
  ext <;> simp [holJLine,intJLine,ratLine,RingHom.comp_apply]
private theorem specializeLine (τ : ℍ) :
    (evalHol τ).comp intJLine = eval₂RingHom (Int.castRingHom ℂ) (j τ) := by
  ext <;> simp [intJLine,RingHom.comp_apply]
  rfl
private theorem branchEval (P : ℤ[X][X]) (i : Option (ZMod p)) (τ : ℍ) :
    evalHol τ ((ratPlane P).eval₂ holJLine (branchJ p i)) = bivarEval P (j τ) (f p i τ) := by
  rw [eval₂_map,rationalizeLine,hom_eval₂,specializeLine]
  rfl
private theorem branchFactorization :
    (ratPlane (phi p)).map holJLine = ∏ i, (X - C (branchJ p i)) := by
  classical
  rw [ratPlane,map_map,rationalizeLine]
  apply AddMonoidAlgebra.ext_iff.mpr
  apply Finsupp.ext
  intro n
  apply Subtype.ext
  funext τ
  have he : ((phi p).map intJLine).map (evalHol τ) =
      (∏ i, (X - C (branchJ p i))).map (evalHol τ) := by
    rw [map_map,specializeLine,Polynomial.map_prod]
    simp only [Polynomial.map_sub,map_X,map_C]
    exact specialize_phi p τ
  change evalHol τ (((phi p).map intJLine).coeff n) = evalHol τ ((_ : holomorphicRing[X]).coeff n)
  simpa only [coeff_map] using congrArg (fun A : ℂ[X] => A.coeff n) he
private theorem branchEquation (i : Option (ZMod p)) :
    (ratPlane (denomPoly p)).eval₂ holJLine (branchJ p i) * ↑(branchUnit p i) =
      (ratPlane (numer p)).eval₂ holJLine (branchJ p i) := by
  apply Subtype.ext
  funext τ
  change evalHol τ (_ * _) = evalHol τ _
  rw [map_mul,branchEval,branchEval]
  have h := analytic_unit_equation p (cosetRep p i • τ)
  rw [j_smul,target_at_coset] at h
  change _ * unitValue p (cosetRep p i • τ) = _
  exact h
private theorem branchDenom_ne (i : Option (ZMod p)) :
    (ratPlane (denomPoly p)).eval₂ holJLine (branchJ p i) ≠ 0 := by
  obtain ⟨τ,hτ⟩ := good_denom p
  intro hn
  let w : ℍ := (cosetRep p i)⁻¹ • τ
  have he := congrArg (evalHol w) hn
  rw [branchEval,map_zero,← target_at_coset p i w,show cosetRep p i • w = τ from smul_inv_smul ..,
    show j w = j τ from j_smul _ _] at he
  exact hτ he
/-- Each of the two reciprocal modular units satisfies a monic equation over
the rational j-line, simultaneously on all branches of the modular curve. -/
theorem monic_unit_branches :
    (∃ A : ℚ[X][X], A.Monic ∧ (A.map holJLine).eval (analyticUnit p) = 0) ∧
    (∃ A : ℚ[X][X], A.Monic ∧ (A.map holJLine).eval ((holomorphicDiscriminantUnit p)⁻¹).val = 0) := by
  classical
  let U := branchUnit p
  let N := ratPlane (numer p)
  let D := ratPlane (denomPoly p)
  have hN (i : Option (ZMod p)) : N.eval₂ holJLine (branchJ p i) ≠ 0 := by
    rw [show N.eval₂ holJLine (branchJ p i) = _ from (branchEquation p i).symm]
    exact mul_ne_zero (branchDenom_ne p i) (U i).ne_zero
  have invEq (i : Option (ZMod p)) : N.eval₂ holJLine (branchJ p i) * ((U i)⁻¹).val =
      D.eval₂ holJLine (branchJ p i) := by
    rw [show N.eval₂ holJLine (branchJ p i) = _ from (branchEquation p i).symm,mul_assoc]
    simp [U,D]
  obtain ⟨A,hA,ha⟩ := monic_orbit_of_holomorphic _ N D (branchJ p) (fun i => (U i).val)
    (branchFactorization p) (branchDenom_ne p) (branchEquation p)
  obtain ⟨B,hB,hb⟩ := monic_orbit_of_holomorphic _ D N (branchJ p) (fun i => ((U i)⁻¹).val)
    (branchFactorization p) hN invEq
  have h₀ : (U none).val = analyticUnit p := by
    change (branchUnit p none).val = _
    rw [branchUnit_none]
    rfl
  refine ⟨⟨A,hA,?_⟩,⟨B,hB,?_⟩⟩
  · rw [ha,eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ none)
    simp [h₀]
  · rw [hb,eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ none)
    simp [U,branchUnit_none]
end
end Submission.Lib.PrimeLevelModularUnit
