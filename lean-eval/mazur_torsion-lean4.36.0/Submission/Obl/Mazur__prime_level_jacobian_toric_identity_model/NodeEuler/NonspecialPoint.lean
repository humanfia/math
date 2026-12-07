import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodeEuler.ModularIndex
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodeEuler.PointIndex
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.LevelPointDivisor
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodeEuler
open AlgebraicGeometry CategoryTheory Polynomial
open Submission.Lib.CurvePicard Submission.Lib.PrimeChartCompactification.ProjectiveLine
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open scoped TensorProduct
open Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction
open FrameSections LevelCrossings NodalCurve SemistablePicard
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2000] Ring.toIntAlgebra AddCommGroup.toIntModule
attribute [local instance 2100] Algebra.toModule
theorem nonspecial_marked_point (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
    [Algebra (ZMod p) k] :
    ∃ Q : (ZMod p)[X], Q.Separable ∧ 0 < Q.natDegree ∧ Q ∣ X-X^(p*p) ∧
      ∃ (e : k ⊗[ℤ] chartOrder p 0 ≃ₐ[k] polynomialGluing p (Q.map (algebraMap (ZMod p) k)))
        (b : Bool → (projectiveLine k ⟶ fiber p k)) (t : k)
        (I : (fiber p k).left.IdealSheafData) (hI : CartierIdeal.IsCartier I),
        (e (tensorFiniteParameter p k)).val = (X,X^p) ∧
        (∃ r, branchValue p e t r = 1 ∧ (e r).val.2 = 0) ∧
        I = (Spec.map (CommRingCat.ofHom (branchValue p e t)) ≫ (specialMark ℤ k (inclusion p 0)).left).ker ∧
        I = ((valueMap k t ≫ lineInclusion k ≫ b false).left).ker ∧
        Picard.pull (b true).left (CartierIdeal.lineClass I hI) = 1 ∧
        Good (modular_pencil p k) ((CartierIdeal.presentation I hI).frames⁻¹^(Q.natDegree-1)) 1 := by
  obtain ⟨Q,hs,hn,hd,e,b,t,I,hI,he,hu,hchart,hp,_,hr,hsec⟩ := level_point_divisors_with_presentation p k
  refine ⟨Q,hs,hn,hd,e,b,t,I,hI,he,hu,hchart,hp,hr,?_⟩
  let P := modular_pencil p k
  let C := fiber p k
  let i := (valueMap k t ≫ lineInclusion k ≫ b false).left
  have hi : i ≫ C.hom = 𝟙 _ := (valueMap k t ≫ lineInclusion k ≫ b false).w
  have := proper_fiber p k
  have : IsClosedImmersion i := isClosedImmersion_of_comp_eq_id C.hom i hi
  let n := Q.natDegree-1
  apply good_of_index P _ 1 (hsec n (by dsimp [n]; omega))
  have hf := special_euler_of_presentation p k Q hn hd e he
  change I = i.ker at hp
  clear hchart
  subst I
  have h := multiple_point_euler i hi P hI n
  change (differential P 1).index = _ at hf
  rw [h,hf]
  dsimp [n]
  omega
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodeEuler
