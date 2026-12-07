-- Adapted from this LOT tree, o098/x0233 at 684c902, Submission/Obl/Mazur__prime_level_jacobian_split_toric_reduction/BranchDegree/Uniform.lean.
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.BranchDegree.Correction
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.BranchDegree.LineGenerator
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.BranchDegree.ModularDegree
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.BalancedTorsion
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.ModularAdicPicard
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model.BranchDegree
open Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model
open Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
open Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.ModularAdicPicard
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.CurvePicard Submission.Lib.CurvePicardDiagonal
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
open ArithmeticCurve LevelCrossings IntegralCusps SemistablePicard ModularAdicPicard
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (p : ℕ) [Fact p.Prime]
omit [Fact p.Prime] in
theorem change_integral {R K : Type} [CommRing R] [CommRing K] (g : R →+* K)
    (L : Picard.Group (model p).left) :
    Picard.pull (change p g) (Picard.pull (fiberProjection p R) L) = Picard.pull (fiberProjection p K) L :=
  (Picard.pull_comp_apply _ _ L).symm.trans (congrArg (fun j ↦ Picard.pull j L) (pullback.lift_fst ..))
attribute [local instance] ArithmeticCurve.integral
set_option maxHeartbeats 750000 in
/-- An integral lift of generic degree zero can be made balanced after
taking its fixed (p−1)st power on the generic fiber. -/
theorem balanced_multiple {R K F : Type} [CommRing R] [IsDomain R] [Field K] [CharZero K] [Field F] [CharZero F] [IsAlgClosed F]
    (g : R →+* K) (ge : R →+* F) (sp : R →+* AlgebraicClosure (ZMod p))
    (x : Picard.Group (fiber p R).left) (dx : modularDegree p F (Picard.pull (change p ge) x) = 1) :
    ∃ y : Picard.Group (fiber p R).left, Picard.pull (change p g) y = Picard.pull (change p g) x ^ (p-1) ∧
      Picard.pull (change p sp) y ∈ balanced (fiber p (AlgebraicClosure (ZMod p))) := by
  let k := AlgebraicClosure (ZMod p)
  obtain ⟨_,_,_,_,_,b,_,_,closed,pre,cover⟩ := projective_lines_at_level p k
  obtain ⟨E,hE⟩ := infinity_equations p
  obtain ⟨H,hH⟩ := zero_equations p
  obtain ⟨a,ue,vf,uf,ve⟩ := separate_cusp_restrictions k p E H hE hH b pre cover
  let base := Picard.pull (fiberProjection p R)
  let e := base E.lineClass
  let f := base H.lineClass
  let res := Picard.pull (change p sp)
  let restriction (i : Bool) := (Picard.pull (b i).left).comp res
  let deg := (modularDegree p F).comp (Picard.pull (change p ge))
  have eqr (i : Bool) (t : Picard.Group (model p).left) :
      restriction i (base t) = Picard.pull ((b i).left ≫ fiberProjection p k) t :=
    (congrArg (Picard.pull (b i).left) (change_integral p sp t)).trans (Picard.pull_comp_apply ..).symm
  have de : deg e = Multiplicative.ofAdd 1 :=
    (congrArg (modularDegree p F) (change_integral p ge E.lineClass)).trans (degree_section p F _ E hE)
  have df : deg f = Multiplicative.ofAdd 1 :=
    (congrArg (modularDegree p F) (change_integral p ge H.lineClass)).trans (degree_section p F _ H hH)
  have rel : Picard.pull (change p g) ((e/f)^(p-1)) = 1 := by
    have eqn : (e/f)^(p-1) = base ((E.lineClass/H.lineClass)^(p-1)) := by rw [map_pow,map_div]
    exact (congrArg (Picard.pull (change p g)) eqn).trans
      ((change_integral p g _).trans (vertical_charZero p E H hE hH K))
  have both (t : Picard.Group (fiber p R).left) (h₁ : restriction a t = 1)
      (h₂ : restriction (!a) t = 1) : res t ∈ balanced (fiber p k) := by
    apply (balanced_iff_branches b cover _).mpr
    intro i
    cases a <;> cases i <;> first | exact h₁ | exact h₂
  obtain ⟨i,hi⟩ := infinity_generates k (restriction a x)
  obtain ⟨j,hj⟩ := infinity_generates k (restriction (!a) x)
  obtain ⟨_,y,hy,h₁,h₂⟩ := correct_two_degrees (A := Picard.Group (fiber p R).left)
    (B := Picard.Group (fiber p K).left) (D := Picard.Group (projectiveLine k).left) (Picard.pull (change p g)) (restriction a)
    (restriction (!a)) deg (infinityClass k) e f (p-1) rel ((eqr a _).trans ue) ((eqr (!a) _).trans ve)
    ((eqr a _).trans uf) ((eqr (!a) _).trans vf) de df
    (fun t h₁ h₂ ↦ degree_zero_from_torsion p F sp ge t (balanced_special_torsion p _ (both t h₁ h₂))) x dx i j hi hj
  exact ⟨y,hy,both y h₁ h₂⟩
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model.BranchDegree
