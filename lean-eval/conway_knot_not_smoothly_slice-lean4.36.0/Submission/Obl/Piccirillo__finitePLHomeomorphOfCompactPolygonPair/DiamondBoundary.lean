import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiamondClock
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SquareParametrization
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CompactPair

open Set Function LeanEval.KnotTheory
open Submission.Lib.PolygonMotion Submission.Obl.Piccirillo__inscribedPolygonRoundings
open scoped Real Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

noncomputable section

def affineDiskPlane (a : R3) (A : ℂ →L[ℝ] R3) : (ℝ × ℝ) →ᵃ[ℝ] R3 :=
  AffineMap.const ℝ (ℝ × ℝ) a + A.toLinearMap.toAffineMap.comp squareDiamond

theorem diamondRim_cardinal (n : ℕ) : diamondRim ((n:ℝ)*(π/2)) = Complex.I^n := by
  induction n with
  | zero =>
    apply Complex.ext <;> simp [diamondRim_re,diamondRim_im,Real.pi_ne_zero]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,diamondRim_quarter,ih,pow_succ,mul_comm]

/-- The four sampled straight sides form exactly the image of the entire
frontier of the closed parameter square under its affine placement. -/
theorem affine_diamond_boundary (a : R3) (A : ℂ →L[ℝ] R3) :
    affineDiskPlane a A '' frontier parameterSquare =
      (sampledPolygon 4 (by decide) (fun s => a+A (diamondRim s))).image := by
  let f (s : ℝ) := a+A (diamondRim s)
  let Q := sampledPolygon 4 (by decide) f
  have per : Periodic f period :=
    fun s => congrArg (fun z => a+A (diamondPoint 1 z)) (diskCircle_periodic s)
  have step : meshStep 4 = π/2 := by norm_num [meshStep,period]; ring
  have vertex_nat (j : ℕ) : vertex Q j = a + A (Complex.I^j) := by
    rw [show vertex Q j = f (meshPoint (meshStep 4) j) from sampled_vertex (by decide) per _,step]
    simp only [f,meshPoint,Int.cast_natCast,diamondRim_cardinal]
  have edges : Q.image = ⋃ i : Fin 4,
      segment ℝ (a+A (Complex.I^i.val)) (a+A (Complex.I^(i.val+1))) := by
    rw [image_eq_union_segments]
    change (⋃ i : Fin 4, segment ℝ (vertex Q i.val) (vertex Q (i.val+1))) = _
    congr 1
    funext i
    rw [vertex_nat,←Nat.cast_add_one,vertex_nat]
  change affineDiskPlane a A '' frontier parameterSquare = Q.image
  rw [edges,parameterSquare_frontier]
  simp only [image_union,image_segment]
  have plane (p : ℝ × ℝ) : affineDiskPlane a A p = a+A (squareDiamond p) := rfl
  obtain ⟨H₁,H₂,H₃,H₄⟩ := squareDiamond_corners
  simp only [plane,H₁,H₂,H₃,H₄,iUnion_fin_add_one_eq_iUnion_succ,Fin.val_zero,iUnion_of_empty,
    union_empty]
  norm_num [pow_succ,Complex.I_mul_I,union_assoc]

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
