import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.BoundaryBranches
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.BalancedTorsion
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.PicardExcision
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Polynomial
open Submission.Lib.CurvePicard Picard
open Submission.Lib.PrimeChartCompactification.ProjectiveLine
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open NodalPicard LevelCrossings SemistablePicard
noncomputable section
universe u
theorem nodeRing_not_domain {k ι : Type u} [Field k] [Finite ι] (a b : ι → k) :
    ¬ IsDomain (nodeRing a b) := by
  classical
  let := Fintype.ofFinite ι
  let Z (c : ι → k) := ∏ i, (X-C (c i) : k[X])
  have nonzero (c : ι → k) : Z c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_sub_C_ne_zero _
  have vanish (c : ι → k) (i : ι) : (Z c).eval (c i) = 0 := by
    rw [show Z c = _ from rfl,eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  let l : nodeRing a b := ⟨(Z a,0),by ext i; exact (vanish a i).trans (eval_zero (x := b i)).symm⟩
  let r : nodeRing a b := ⟨(0,Z b),by ext i; exact (eval_zero (x := a i)).trans (vanish b i).symm⟩
  have h : l*r = 0 := Subtype.ext (Prod.ext (mul_zero _) (zero_mul _))
  intro hdom
  rcases mul_eq_zero.mp h with hl | hr
  · exact nonzero a (congrArg (fun z : nodeRing a b ↦ z.val.1) hl)
  · exact nonzero b (congrArg (fun z : nodeRing a b ↦ z.val.2) hr)
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k]
theorem distinct_branches (b : Bool → (projectiveLine k ⟶ fiber p k))
    (cover : ∀ x : (fiber p k).left, ∃ s, x ∈ Set.range (b s).left) (s : Bool) :
    ¬ Set.range (b s).left ⊆ Set.range (b (!s)).left := by
  intro h
  have surj : Function.Surjective (b (!s)).left := by
    intro x
    obtain ⟨t,ht⟩ := cover x
    by_cases e : t=s
    · exact h (e ▸ ht)
    · cases s <;> cases t <;> simp_all
  have : IsIntegral (projectiveLine k).left := Submission.Lib.RationalCurveConstancy.projectiveLine_integral k
  have : IrreducibleSpace (fiber p k).left := surj.irreducibleSpace (b (!s)).left.continuous
  obtain ⟨Q,_,_,_,_,⟨E⟩⟩ := finite_chart_nodes p k
  let J := nodeSet (Q.map (algebraMap (ZMod p) k))
  let a (i : J) := i.val^p
  let b' (i : J) := i.val
  let A := nodeRing a b'
  have : _root_.IsReduced A := isReduced_of_injective (nodeRing a b').subtype Subtype.val_injective
  let i := E.inv ≫ (chartOpen p k 0).ι
  have : IrreducibleSpace (Spec (.of A)) := i.isOpenEmbedding.irreducibleSpace
  exact nodeRing_not_domain a b' ((affine_isIntegral_iff (.of A)).mp (isIntegral_of_irreducibleSpace_of_isReduced _))
/-- Choose the entire cusp neighborhood of each marked branch, independent
of the branch parametrization. -/
def modularNeighborhoods (b : Bool → (projectiveLine k ⟶ fiber p k)) [∀ s, IsClosedImmersion (b s).left]
    (cover : ∀ x : (fiber p k).left, ∃ s, x ∈ Set.range (b s).left) :
    Neighborhoods (chartOpen p k 0) (fun s ↦ (b s).left) := by
  have : IsReduced (fiber p k).left := modular_geometric_reduced p k
  have : IsIntegral (projectiveLine k).left := Submission.Lib.RationalCurveConstancy.projectiveLine_integral k
  apply of_two_branches _ cover (distinct_branches p k b cover) _
  intro x hx
  obtain ⟨Y,j,_,hj,hr,hI,_,_⟩ := cusp_neighborhoods p k x hx
  exact ⟨j.opensRange,hr,IsIntegral.of_isIso j.isoOpensRange.hom⟩
theorem in_modularNeighborhood (b : Bool → (projectiveLine k ⟶ fiber p k)) [∀ s, IsClosedImmersion (b s).left]
    (cover : ∀ x : (fiber p k).left, ∃ s, x ∈ Set.range (b s).left) (s : Bool) (z : (projectiveLine k).left)
    (hz : (b s).left z ∉ chartOpen p k 0) : (b s).left z ∈ (modularNeighborhoods p k b cover).V s := by
  have : IsIntegral (projectiveLine k).left := Submission.Lib.RationalCurveConstancy.projectiveLine_integral k
  apply outside_singleBranch (fun t ↦ (b t).left) cover (distinct_branches p k b cover) (chartOpen p k 0) _ s z hz
  intro x hx
  obtain ⟨Y,j,_,hj,hr,hI,_,_⟩ := cusp_neighborhoods p k x hx
  exact ⟨j.opensRange,hr,IsIntegral.of_isIso j.isoOpensRange.hom⟩
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.PicardExcision
