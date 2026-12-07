import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.BranchCharts
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.ModularBalance
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
open AlgebraicGeometry CategoryTheory Polynomial
open Submission.Lib.CurvePicard Picard
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open NodalPicard LevelCrossings
noncomputable section
private theorem algClosureUnit {F : Type*} [Field F] [Finite F] (v : (AlgebraicClosure F)ˣ) : IsOfFinOrder v := by
  let E := IntermediateField.adjoin F ({v.val} : Set (AlgebraicClosure F))
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral v.val (R := F))
  let a : E := ⟨v.val,IntermediateField.subset_adjoin F _ (Set.mem_singleton _)⟩
  have ha : a ≠ 0 := fun h ↦ v.ne_zero (congrArg Subtype.val h)
  let u := (isUnit_iff_ne_zero.mpr ha).unit
  have : Finite E := Module.finite_of_finite F
  obtain ⟨m,hm,h⟩ := (isOfFinOrder_of_finite u).exists_pow_eq_one
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨m,hm,Units.ext ?_⟩
  have H := congrArg (fun t : Eˣ ↦ (t.val : AlgebraicClosure F)) h
  change (u.val : AlgebraicClosure F)^m = 1 at H
  rwa [show u.val = a from (isUnit_iff_ne_zero.mpr ha).unit_spec] at H
/-- The two marked component maps suffice to test the balanced condition. -/
theorem balanced_iff_branches {k : Type} [Field k] {C : Over (Spec (.of k))}
    (b : Bool → (projectiveLine k ⟶ C)) [∀ s, IsClosedImmersion (b s).left]
    (cover : ∀ x : C.left, ∃ s, x ∈ Set.range (b s).left) (L : Picard.Group C.left) :
    L ∈ balanced C ↔ ∀ s, pull (b s).left L = 1 := by
  refine ⟨fun h s ↦ (mem_balanced _).mp h _,fun h ↦ (mem_balanced _).mpr (fun v ↦ ?_)⟩
  have : IsIntegral (projectiveLine k).left := Submission.Lib.RationalCurveConstancy.projectiveLine_integral k
  obtain ⟨s,t,ht⟩ := PicardExcision.lift_to_branch (fun s ↦ (b s).left) cover v.left
  rw [← ht,Picard.pull_comp_apply,h,map_one]
variable (p : ℕ) [Fact p.Prime]
/-- All balanced line classes on the complete special modular curve over
the algebraic closure of the finite field have finite order. -/
theorem balanced_special_torsion (L : Picard.Group (fiber p (AlgebraicClosure (ZMod p))).left)
    (hL : L ∈ balanced (fiber p (AlgebraicClosure (ZMod p)))) : IsOfFinOrder L := by
  let k := AlgebraicClosure (ZMod p)
  obtain ⟨Q,_,_,_,⟨o⟩,⟨E⟩⟩ := finite_chart_nodes p k
  let J := nodeSet (Q.map (algebraMap (ZMod p) k))
  let a (i : J) := i.val^p
  let b (i : J) := i.val
  have hb : Function.Injective b := Subtype.val_injective
  have ha : Function.Injective a := (frobenius_inj k p).comp hb
  let H := (picardIso E).trans ((AffineFrames.specPicard _).trans (affineTorus a b ha hb o))
  let U := chartOpen p k 0
  have h : IsOfFinOrder (H (pull U.ι L)) := IsOfFinOrder.pi (fun i ↦ algClosureUnit _)
  obtain ⟨n,hn,he⟩ := h.exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,PicardExcision.modular_chart_injective p k _ ?_ ?_⟩
  · intro v
    rw [map_pow,(mem_balanced _).mp hL v,one_pow]
  · apply H.injective
    rw [map_pow,map_pow,he,map_one]
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
