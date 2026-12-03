-- Adapted from o232 (k4_finite_positive_prepared_models), session branches merged: x0891 1eea2098, x0807 96b53fe0, x0812 ed32fd12, x0923 e804508c; namespace and module path renamed to k4_finite_affine_parent_sources.
import Submission.Lib.K4VelocityStrips.StripIntersections
import Submission.Lib.K4AngularCharge.ChartCells

namespace Submission.Obl.k4_finite_affine_parent_sources

open Submission.Lib.K4XInterface Submission.Lib.K4VelocityStrips

noncomputable section

/-- Any row projection of a framed velocity has the corresponding row-norm bound. -/
theorem velocity_projection_of_frame
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (hQ : Q.det ≠ 0)
    (u v n : EuclideanSpace ℝ (Fin 2)) (L : ℝ)
    (hv : ‖Matrix.toEuclideanLin Q⁻¹ (v - u)‖ ≤ L) :
    |inner ℝ (v - u) n| ≤ L * ‖Matrix.toEuclideanLin Q.transpose n‖ := by
  let w := Matrix.toEuclideanLin Q⁻¹ (v - u)
  have hrec : Matrix.toEuclideanLin Q w = v - u := toEuclideanLin_inv_cancel Q hQ _
  have hAdj : Matrix.toEuclideanLin Q.transpose = (Matrix.toEuclideanLin Q).adjoint := by
    simpa using Q.toEuclideanLin_conjTranspose_eq_adjoint
  have heq : inner ℝ (v - u) n = inner ℝ w (Matrix.toEuclideanLin Q.transpose n) := by
    rw [← hrec, hAdj, LinearMap.adjoint_inner_right]
  rw [heq]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right hv (norm_nonneg _))

/-- A small major projection in a child and a small transverse projection
in its true parent force physical velocities into a small ball. This is
the geometric input for angular pruning of deficient relative major rows. -/
theorem two_frames_velocity_diameter
    (Q₀ Q₁ : Matrix (Fin 2) (Fin 2) ℝ) (hQ₀ : Q₀.det ≠ 0) (hQ₁ : Q₁.det ≠ 0)
    (u₀ u₁ n m : EuclideanSpace ℝ (Fin 2)) (L₀ L₁ width d : ℝ)
    (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hd : 0 < d) (hdet : d ≤ |stripWedge n m|)
    (hrow₀ : L₀ * ‖Matrix.toEuclideanLin Q₀.transpose m‖ ≤ width)
    (hrow₁ : L₁ * ‖Matrix.toEuclideanLin Q₁.transpose n‖ ≤ width)
    (V : Set (EuclideanSpace ℝ (Fin 2)))
    (hV : ∀ v ∈ V, ‖Matrix.toEuclideanLin Q₀⁻¹ (v - u₀)‖ ≤ L₀ ∧
      ‖Matrix.toEuclideanLin Q₁⁻¹ (v - u₁)‖ ≤ L₁) :
    ∀ v ∈ V, ∀ w ∈ V, dist v w ≤ 8 * width / d := by
  have hs₀ (v : EuclideanSpace ℝ (Fin 2)) (hv : v ∈ V) :
      v ∈ affineStrip m (inner ℝ u₀ m) width := by
    have h := (velocity_projection_of_frame Q₀ hQ₀ u₀ v m L₀ (hV v hv).1).trans hrow₀
    simpa only [inner_sub_left, affineStrip, Set.mem_ofPred_eq] using h
  have hs₁ (v : EuclideanSpace ℝ (Fin 2)) (hv : v ∈ V) :
      v ∈ affineStrip n (inner ℝ u₁ n) width := by
    have h := (velocity_projection_of_frame Q₁ hQ₁ u₁ v n L₁ (hV v hv).2).trans hrow₁
    simpa only [inner_sub_left, affineStrip, Set.mem_ofPred_eq] using h
  intro v hv w hw
  exact strip_intersection_diameter hn hm hd hdet
    (hs₁ v hv) (hs₀ v hv) (hs₁ w hw) (hs₀ w hw)

/-- The same two-frame constraint gives a short list of canonical physical
velocity cells, suitable for the original terminal angular charge. -/
theorem two_frames_velocity_cells
    (Q₀ Q₁ : Matrix (Fin 2) (Fin 2) ℝ) (hQ₀ : Q₀.det ≠ 0) (hQ₁ : Q₁.det ≠ 0)
    (u₀ u₁ n m : EuclideanSpace ℝ (Fin 2)) (L₀ L₁ width d ε : ℝ)
    (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hd : 0 < d) (hdet : d ≤ |stripWedge n m|)
    (hwidth : 0 ≤ width) (hε : 0 < ε)
    (hrow₀ : L₀ * ‖Matrix.toEuclideanLin Q₀.transpose m‖ ≤ width)
    (hrow₁ : L₁ * ‖Matrix.toEuclideanLin Q₁.transpose n‖ ≤ width)
    (V : Set (EuclideanSpace ℝ (Fin 2)))
    (hV : ∀ v ∈ V, ‖Matrix.toEuclideanLin Q₀⁻¹ (v - u₀)‖ ≤ L₀ ∧
      ‖Matrix.toEuclideanLin Q₁⁻¹ (v - u₁)‖ ≤ L₁) :
    ∃ Z : Finset (Fin 2 → ℤ),
      (Z.card : ℝ) ≤ (2 * (8 * width / d) / ε + 2) * (2 * (8 * width / d) / ε + 2) ∧
      ∀ v ∈ V, (fun e => ⌊v e / ε⌋) ∈ Z := by
  classical
  by_cases hne : V.Nonempty
  · obtain ⟨v₀, hv₀⟩ := hne
    have hdist := two_frames_velocity_diameter Q₀ Q₁ hQ₀ hQ₁ u₀ u₁ n m L₀ L₁ width d
      hn hm hd hdet hrow₀ hrow₁ V hV
    let R := 8 * width / d
    have hR : 0 ≤ R := by dsimp [R]; positivity
    obtain ⟨Z, hZ, hmem⟩ := Submission.Lib.K4AngularCharge.exists_cells_tilted
      (v₀ 0) (v₀ 1) 0 R R ε hε hR hR
    refine ⟨Z, ?_, fun v hv => ?_⟩
    · simpa only [abs_zero, zero_mul, mul_zero, add_zero, R] using hZ
    · have hc (e : Fin 2) : |v e - v₀ e| ≤ R := by
        have h := PiLp.norm_apply_le (v - v₀) e
        have he : |v e - v₀ e| ≤ ‖v - v₀‖ := by
          simpa only [PiLp.sub_apply, Real.norm_eq_abs] using h
        exact he.trans (by simpa only [dist_eq_norm] using hdist v hv v₀ hv₀)
      have hz := hmem (v 0) (v 1) (hc 0) (by simpa using hc 1)
      simpa only [show (![⌊v 0 / ε⌋, ⌊v 1 / ε⌋] : Fin 2 → ℤ) = (fun e => ⌊v e / ε⌋) by
        funext e; fin_cases e <;> rfl] using hz
  · refine ⟨∅, by simp; positivity, fun v hv => ?_⟩
    exact (hne ⟨v, hv⟩).elim

end

end Submission.Obl.k4_finite_affine_parent_sources
