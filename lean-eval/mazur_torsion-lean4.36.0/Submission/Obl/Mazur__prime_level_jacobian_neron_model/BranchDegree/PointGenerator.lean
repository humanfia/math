-- Adapted from this LOT tree, o098/x0233 at 5ba9177, Submission/Obl/Mazur__prime_level_jacobian_split_toric_reduction/BranchDegree/PointGenerator.lean.
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.OpenPicard
import Submission.Lib.CurvePicard.Weil
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model.BranchDegree
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Submission.Lib.CurvePicard CurveDivisors
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
noncomputable section
universe u
variable {X U : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [NoetherianSpace X]
  (hd : ∀ x : Point X, IsDiscreteValuationRing (X.presheaf.stalk x.val))
theorem power_of_point_complement (j : U ⟶ X) [IsOpenImmersion j] (q : Point X)
    (outside : ∀ x : X, x ∉ Set.range j → x = q.val) (L : Picard.Group X) (hL : Picard.pull j L = 1) :
    ∃ n : ℤ, L = lineClass hd (.ofAdd (Finsupp.single q 1)) ^ n := by
  classical
  obtain ⟨e,he,hu⟩ := OpenPicard.exists_supported_equations j L hL
  let D := orders hd e
  have hD : lineClass hd (.ofAdd D) = L := by
    apply (Cartier.picardEquiv X).injective
    change (Cartier.picardEquiv X) ((Cartier.picardEquiv X).symm _) = _
    rw [MulEquiv.apply_symm_apply]
    change _ = Cartier.ofPicard X L
    rw [← he]
    apply (mk_eq_iff hd).mpr
    exact ⟨1,fun x ↦ by simp [D,ord_equationsOfDivisor,orders_apply]⟩
  have support : D = Finsupp.single q (D q) := by
    ext x
    by_cases hx : q = x
    · simp [hx]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hx)]
      have hr : x.val ∈ Set.range j := by
        by_contra hn
        exact hx (Subtype.ext (outside x.val hn).symm)
      obtain ⟨v,hv⟩ := hr
      have hunit : e.val x.val ∈ (rationalUnit x.val).range := hv ▸ hu v
      exact (unit_iff_ord_zero hd x _).mp hunit
  refine ⟨D q,hD.symm.trans ?_⟩
  have pow : D = (D q) • Finsupp.single q (1 : ℤ) := by simpa [Finsupp.smul_single] using support
  exact (congrArg (fun z ↦ lineClass hd (.ofAdd z)) pow).trans (by rw [ofAdd_zsmul,map_zpow])
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model.BranchDegree
