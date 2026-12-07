-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/VertexMotion.lean.
-- From this LOT tree, o061/x0175, VertexMotion.lean at d928aaa.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Interpolation

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

open Set Geometry LeanEval.KnotTheory
open scoped NNReal

/-- Simultaneously perturb finitely many interior vertices of a mesh. The
allowable displacement is uniform over all assignments, and the resulting
ambient homeomorphism is affine on every face and fixes the outer boundary. -/
theorem small_vertex_motion (K B : SimplicialComplex ℝ R3) (hK : K.faces.Finite)
    (hBK : B ≤ K) (hB : B.space = frontier K.space)
    (V : Finset R3) (hV : (V : Set R3) ⊆ interior K.space) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : R3 → R3, (∀ p ∈ V, ‖u p‖ ≤ ε) →
      ∃ G : R3 ≃ₜ R3, EqOn G id (interior K.space)ᶜ ∧ ∀ s ∈ K.faces,
        ∃ A : R3 →ᵃ[ℝ] R3, EqOn G A (convexHull ℝ (s : Set R3)) ∧
          ∀ q ∈ s, A q = q + if q ∈ V then u q else 0 := by
  classical
  choose w c hl hzero hw using fun p : V => nodal_extension K B hK hBK hB p (hV p.2)
  let C : ℝ := ∑ p, (c p : ℝ)
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
  let ε := (1 / 2 : ℝ) / (C + 1)
  have hε : 0 < ε := div_pos (by norm_num) (by linarith)
  have hbudget : ε * C ≤ 1 / 2 := by
    calc ε * C ≤ ε * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
         _ = _ := div_mul_cancel₀ _ (by linarith)
  refine ⟨ε, hε, fun u hu => ?_⟩
  let d (x : R3) := ∑ p : V, w p x • u p
  let f (x : R3) := x + d x
  have hsmall (x y : R3) : ‖d x - d y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    unfold d
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc (∑ p : V, ‖w p x • u p.val - w p y • u p.val‖) ≤
        ∑ p : V, (c p * ‖x-y‖) * ε := by
          apply Finset.sum_le_sum
          intro p _
          rw [← sub_smul, norm_smul]
          have hp := (hl p).dist_le_mul x y
          rw [dist_eq_norm, dist_eq_norm] at hp
          exact mul_le_mul hp (hu p p.2) (norm_nonneg _) (by positivity)
         _ = (ε * C) * ‖x-y‖ := by
           simp only [← Finset.sum_mul, C]
           ring
         _ ≤ _ := mul_le_mul_of_nonneg_right hbudget (norm_nonneg _)
  let e := ContinuousLinearEquiv.refl ℝ R3
  have happrox : ApproximatesLinearOn f (e : R3 →L[ℝ] R3) univ (1/2) := by
    intro x _ y _
    change ‖x + d x - (y + d y) - (x - y)‖ ≤ _ * ‖x-y‖
    rw [show x + d x - (y + d y) - (x - y) = d x - d y by abel]
    simpa using hsmall x y
  let G := happrox.toHomeomorph f (f' := e) (Or.inr (by norm_num [e]))
  have hG (x) : G x = f x := rfl
  refine ⟨G, fun x hx => ?_, fun s hs => ?_⟩
  · simp [hG, f, d, fun p : V => hzero p x hx]
  · choose a he hv using fun p : V => hw p s hs
    let L (p : V) := ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (u p)).toAffineMap.comp (a p)
    let A := AffineMap.id ℝ R3 + ∑ p, L p
    have hA (x) : A x = x + ∑ p : V, a p x • u p := by
      let ev : (R3 →ᵃ[ℝ] R3) →+ R3 := ⟨⟨fun g => g x, rfl⟩, fun _ _ => rfl⟩
      change x + ev (∑ p, L p) = _
      rw [map_sum]
      rfl
    refine ⟨A, fun x hx => ?_, fun q hq => ?_⟩
    · simp only [hG, f, d, hA, fun p : V => he p hx]
    · rw [hA]
      congr 1
      by_cases hqV : q ∈ V
      · let j : V := ⟨q, hqV⟩
        rw [ite_eq_left hqV, Finset.sum_eq_single j]
        · rw [hv j q hq]
          simp [j]
        · intro i _ hij
          rw [hv i q hq, ite_eq_right (fun hi => hij (Subtype.ext hi)), zero_smul]
        · simp
      · rw [ite_eq_right hqV]
        apply Finset.sum_eq_zero
        intro i _
        have hi : i.val ≠ q := fun he => hqV (he ▸ i.property)
        rw [hv i q hq, ite_eq_right hi, zero_smul]

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
