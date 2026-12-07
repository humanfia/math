import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.FamilyTorus
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
open AlgebraicGeometry CategoryTheory Limits Polynomial
open Submission.Lib.CurvePicard Picard
open Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open LevelCrossings PicardExcision NodalPicard
open scoped TensorProduct
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra AddCommGroup.toIntModule
attribute [local instance 2100] Algebra.toModule
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k]
structure TorusMark where
  P : k[X]
  sep : P.Separable
  origin : nodeSet P
  chart : k ⊗[ℤ] chartOrder p 0 ≃ₐ[k] polynomialGluing p P
  branch : Bool → (projectiveLine k ⟶ fiber p k)
  closed : ∀ s, IsClosedImmersion (branch s).left
  fac : ∀ s, lineInclusion k ≫ branch s = chartComponents p 0 chart s ≫ specialMark ℤ k (inclusion p 0)
  pre : ∀ s x, (branch s).left x ∈ chartOpen p k 0 ↔ x ∈ Set.range (lineInclusion k).left
  cover : ∀ x : (fiber p k).left, ∃ s, x ∈ Set.range (branch s).left
theorem exists_torusMark : Nonempty (TorusMark p k) := by
  classical
  obtain ⟨Q,hs,hn,_,e,b,_,hw,hc,hpre,cov⟩ := projective_lines_at_level p k
  let P := Q.map (algebraMap (ZMod p) k)
  have hP : P.Separable := hs.map
  have hdeg : 0 < P.natDegree := by rwa [natDegree_map]
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root P (natDegree_pos_iff_degree_pos.mp hdeg).ne'
  let o : nodeSet P := ⟨x,Multiset.mem_toFinset.mpr ((mem_roots hP.ne_zero).mpr hx)⟩
  exact ⟨⟨P,hP,o,e,b,hc,hw,hpre,cov⟩⟩
variable {p k} (M : TorusMark p k) (A : Type) [CommRing A] [Algebra k A] [_root_.IsReduced A]
attribute [local instance] TorusMark.closed
abbrev TorusMark.classes := familyBranchClasses p k A M.branch
def TorusMark.coordinates : M.classes A ≃* ({i : nodeSet M.P // i ≠ M.origin} → Aˣ) :=
  familyTorus p k A M.sep M.chart M.branch M.fac M.pre M.cover M.origin
/-- The class in the affine conductor square is the actual restriction of
the complete line bundle, viewed as an invertible module over the node ring. -/
theorem TorusMark.restrict_val (L : M.classes A) :
    (familyNodePicard p k A M.sep M.chart M.branch M.fac M.pre M.cover L).val =
      AffineFrames.specPicard _ (pull (familyNodeChart p k A M.sep M.chart) L.val) := by
  change AffineFrames.specPicard _ (pull _ (pull _ L.val)) = _
  rw [← pull_comp_apply,Iso.symm_inv,IsOpenImmersion.isoOfRangeEq_hom_fac]
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
