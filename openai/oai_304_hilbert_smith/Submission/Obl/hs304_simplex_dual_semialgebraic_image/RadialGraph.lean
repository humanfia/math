-- Adapted from o172, session x0629, commits d164f8c through 04079a3,
-- Submission/Obl/hs304_semialgebraic_sphere_duality/RadialGraph.lean. All proofs written in this workspace.
import Submission.Obl.hs304_simplex_dual_semialgebraic_image.PolynomialSets

set_option autoImplicit false

namespace Submission.Obl.hs304_simplex_dual_semialgebraic_image

open Set MvPolynomial
open Submission.Lib.HS304SphereWittInputs Submission.Lib.HS304SheafWitt

noncomputable section

lemma euclidean_coordinates_norm_sq {n : ℕ} (x : Fin n → ℝ) :
    ‖(EuclideanSpace.equiv (Fin n) ℝ).symm x‖ ^ 2 = ∑ i, x i ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

/-- The graph of radial normalization is described using only a unit-length
condition, a positive scalar product, and polynomial equations for a ray. -/
lemma polynomialSet_radialGraph {d : ℕ}
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin (d + 1) → ℝ))
    (hK : PolynomialSet (Fin (d + 1)) K.space)
    (h0 : (0 : Fin (d + 1) → ℝ) ∉ K.space)
    (f : C(↥K.space, (TestSpace.sphere d).top))
    (hf : ∀ x i, (f x).val i =
      ‖(EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm x.val‖⁻¹ * x.val i) :
    PolynomialSet (Fin (d + 1) ⊕ Fin (d + 1)) (sphereGraph K f) := by
  classical
  let p : MvPolynomial (Fin (d + 1) ⊕ Fin (d + 1)) ℝ :=
    ∑ i, X (Sum.inl i) * X (Sum.inr i)
  let q : MvPolynomial (Fin (d + 1) ⊕ Fin (d + 1)) ℝ :=
    ∑ i, X (Sum.inr i) ^ 2
  have hp : ∀ z, MvPolynomial.eval z p = ∑ i, z (Sum.inl i) * z (Sum.inr i) := by
    intro z
    simp [p]
  have hq : ∀ z, MvPolynomial.eval z q = ∑ i, z (Sum.inr i) ^ 2 := by
    intro z
    simp [q]
  have h := ((PolynomialSets.coordinate_preimage Sum.inl hK).inter
      (PolynomialSets.equal q 1)).inter ((PolynomialSet.positive p).inter
        (PolynomialSets.all (fun i =>
          {z | MvPolynomial.eval z (X (Sum.inl i)) =
            MvPolynomial.eval z (p * X (Sum.inr i))})
          (fun i => PolynomialSets.equal _ _)))
  convert h using 1
  ext z
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, hp, hq,
    map_one, MvPolynomial.eval_X, map_mul]
  constructor
  · rintro ⟨x, hx, hy⟩
    let w := (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm x.val
    have hw : w ≠ 0 := by
      intro hw
      apply h0
      convert x.property using 1
      exact (congrArg (EuclideanSpace.equiv (Fin (d + 1)) ℝ) hw).symm
    have hnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    have ha : (fun i => z (Sum.inl i)) = x.val := funext hx
    have hb : (fun i => z (Sum.inr i)) = (fun i => (f x).val i) := funext hy
    have hdot : ∑ i, z (Sum.inl i) * z (Sum.inr i) = ‖w‖ := by
      simp_rw [hx, hy, hf]
      calc
        _ = ‖w‖⁻¹ * ∑ i, x.val i ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = ‖w‖ := by
          rw [← euclidean_coordinates_norm_sq x.val]
          dsimp [w] at *
          field_simp
    refine ⟨⟨ha ▸ x.property, ?_⟩, norm_pos_iff.mpr hw |>.trans_eq hdot.symm, ?_⟩
    · calc
        _ = ∑ i, (f x).val i ^ 2 := by simp_rw [hy]
        _ = ‖(f x).val‖ ^ 2 := by
          simpa using (euclidean_coordinates_norm_sq ((f x).val.ofLp)).symm
        _ = 1 := by rw [mem_sphere_zero_iff_norm.mp (f x).property, one_pow]
    · intro i
      rw [hdot, hx, hy, hf]
      change x.val i = ‖w‖ * (‖w‖⁻¹ * x.val i)
      rw [← mul_assoc, mul_inv_cancel₀ hnorm, one_mul]
  · rintro ⟨⟨ha, hb⟩, hc, hd⟩
    let a : Fin (d + 1) → ℝ := fun i => z (Sum.inl i)
    let b : Fin (d + 1) → ℝ := fun i => z (Sum.inr i)
    let c : ℝ := ∑ i, a i * b i
    let w := (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm a
    let v := (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm b
    have hv : ‖v‖ = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := (euclidean_coordinates_norm_sq b).trans hb
      nlinarith [norm_nonneg v]
    have hwv : w = c • v := by
      apply PiLp.ext
      exact hd
    have hw : ‖w‖ = c := by
      rw [hwv, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos hc]
    refine ⟨⟨a, ha⟩, fun i => rfl, fun i => ?_⟩
    rw [hf]
    change b i = ‖w‖⁻¹ * a i
    rw [hw, show a i = c * b i from hd i, ← mul_assoc,
      inv_mul_cancel₀ hc.ne', one_mul]

end
end Submission.Obl.hs304_simplex_dual_semialgebraic_image
