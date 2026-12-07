import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.ProjectiveLineSections
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.ModularFunctions
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.ProjectiveComponents
-- Adapted from this tree, o097/x0223, SemistablePicard/LevelSectionBound.lean at e3ce46c.
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
open AlgebraicGeometry CategoryTheory Polynomial
open Submission.Lib.CurvePicard CurveDivisors Submission.Lib.AbelFiberDegree
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction
open Submission.Lib.FiniteProjectiveLineFiber Submission.Lib.PrimeChartCompactification.ProjectiveLine LevelCrossings NodalPicard
open scoped TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] Ring.toIntAlgebra AddCommGroup.toIntModule
attribute [local instance 2100] Algebra.toModule
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k]
omit [CharP k p] [Algebra (ZMod p) k] in
private theorem node_compat {Q : k[X]} (hQ : Q.Separable)
    (e : k ⊗[ℤ] chartOrder p 0 ≃ₐ[k] polynomialGluing p Q) (i : nodeSet Q) :
    valueMap k (i.val^p) ≫ chartComponents p 0 e false = valueMap k i.val ≫ chartComponents p 0 e true := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  have hm : (e a).val ∈ gluedPair
      (nodeEvaluation (fun j : nodeSet Q => j.val^p)) (nodeEvaluation Subtype.val) := by
    rw [← polynomialGluing_eq_nodes p Q hQ]
    exact (e a).prop
  exact congrFun hm i
local instance : IsIntegral (projectiveLine k).left := Submission.Lib.RationalCurveConstancy.projectiveLine_integral k
local instance : SmoothOfRelativeDimension 1 (projectiveLine k).hom := projective_line_smooth k
local instance : AlgebraicGeometry.IsNoetherian (projectiveLine k).left := projective_line_noetherian k
omit [CharP k p] [Algebra (ZMod p) k] in
private theorem point_at_node {Q : k[X]} (hQ : Q.Separable)
    (e : k ⊗[ℤ] chartOrder p 0 ≃ₐ[k] polynomialGluing p Q)
    (b : Bool → (projectiveLine k ⟶ fiber p k))
    (hb : ∀ s, lineInclusion k ≫ b s = chartComponents p 0 e s ≫ specialMark ℤ k (inclusion p 0))
    (i : nodeSet Q) :
    (b false).left (linePoint k (i.val^p)).val = (b true).left (linePoint k i.val).val := by
  have h : valueMap k (i.val^p) ≫ lineInclusion k ≫ b false =
      valueMap k i.val ≫ lineInclusion k ≫ b true := by
    rw [hb,hb,← Category.assoc,← Category.assoc,node_compat p k hQ e i]
  exact congrArg (fun f : Over.mk (𝟙 (Spec (.of k))) ⟶ fiber p k =>
    f.left (IsLocalRing.closedPoint k)) h
/-- The marked affine coordinates determine the common-point bound for
any pair of branches extending them and covering the complete fiber. -/
theorem marked_section_bound {Q : (ZMod p)[X]} (hs : Q.Separable)
    (f : k ⊗[ℤ] chartOrder p 0 ≃ₐ[k] polynomialGluing p (Q.map (algebraMap (ZMod p) k)))
    (b : Bool → (projectiveLine k ⟶ fiber p k))
    (hb : ∀ s, lineInclusion k ≫ b s = chartComponents p 0 f s ≫ specialMark ℤ k (inclusion p 0))
    (hcover : ∀ x, ∃ s, x ∈ Set.range (b s).left) :
    ∃ S : Finset (Point (projectiveLine k).left),
        S.card = Q.natDegree ∧ (∀ x ∈ S, (b false).left x.val ∈ Set.range (b true).left) ∧
        ∀ (e : Frames (fiber p k).left) (D : Point (projectiveLine k).left →₀ ℤ),
          Picard.pull (b false).left (QuotientGroup.mk e) =
            lineClass (dvr_curve_point (projectiveLine k).hom) (.ofAdd D) →
          Picard.pull (b true).left (QuotientGroup.mk e) = 1 →
          -OrderedDivisor.degree D < (Q.natDegree : ℤ) →
          Module.finrank k (overSections (fiber p k).hom e ⊤) ≤ 1 := by
  classical
  let q := Q.map (algebraMap (ZMod p) k)
  let v (i : nodeSet q) := linePoint k (i.val^p)
  have hv : Function.Injective v := (linePoint_injective k).comp ((frobenius_inj k p).comp Subtype.val_injective)
  let S := Finset.univ.map ⟨v,hv⟩
  have hcard : S.card = Q.natDegree := by
    rw [Finset.card_map,Finset.card_univ]
    change Fintype.card ↥q.roots.toFinset = Q.natDegree
    rw [Fintype.card_coe,Multiset.toFinset_card_of_nodup (nodup_roots hs.map),IsAlgClosed.card_roots_eq_natDegree]
    exact natDegree_map ..
  have hS (x) (hx : x ∈ S) : (b false).left x.val ∈ Set.range (b true).left := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    exact ⟨(linePoint k i.val).val,(point_at_node p k hs.map f b hb i).symm⟩
  refine ⟨S,hcard,hS,?_⟩
  intro e D hD he hl
  have := modular_geometric_reduced p k
  have := projective_line_scalar k
  apply finrank_le_one_of_branches (b false).left (b true).left (b true).w (projectiveLinePencil k)
    (dvr_curve_point (projectiveLine k).hom) _ e D hD he S (hcard ▸ hl) hS
  intro x
  obtain ⟨s,h⟩ := hcover x
  cases s
  · exact Or.inl h
  · exact Or.inr h
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
