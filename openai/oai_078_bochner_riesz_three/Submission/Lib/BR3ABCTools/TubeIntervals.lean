/- Adapted from: here:o088
Original weighted projection and density tools by x0331. -/
import Submission.Lib.BR3Incidence

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Submission.Lib.BR3ABCTools

/-- A longitudinal interval in a thin tube fits in an original planar ball. -/
theorem thin_tube_interval_dist_le_three
    {x : EuclideanSpace ℝ (Fin 2)} {δ R m b z : ℝ}
    (hδR : δ ≤ R) (hm : |m| ≤ 1)
    (htube : |x 1 - m * x 0 - b| ≤ δ) (hx : |x 0 - z| ≤ R) :
    dist x !₂[z, m * z + b] ≤ 3 * R := by
  have hy : |x 1 - (m * z + b)| ≤ 2 * R := by
    calc
      _ = |(x 1 - m * x 0 - b) + m * (x 0 - z)| := by congr 1; ring
      _ ≤ |x 1 - m * x 0 - b| + |m * (x 0 - z)| := abs_add_le _ _
      _ ≤ δ + 1 * R := add_le_add htube (by
        rw [abs_mul]
        exact mul_le_mul hm hx (abs_nonneg _) (by norm_num))
      _ ≤ 2 * R := by linarith
  have hh := Submission.Lib.BR3Incidence.plane_dist_le x !₂[z, m * z + b]
  change dist x !₂[z, m * z + b] ≤ |x 0 - z| + |x 1 - (m * z + b)| at hh
  exact hh.trans (by linarith)

/-- Keep the original planar weights when taking the longitudinal marginal of
a tube. The whole-population Frostman constant precedes normalization of the
possibly small tube mass. -/
theorem thin_tube_longitudinal_nc
    (P F : Finset (EuclideanSpace ℝ (Fin 2)))
    (μ : EuclideanSpace ℝ (Fin 2) → ℝ) {δ L d m b : ℝ}
    (hδ : 0 < δ) (hL : 1 ≤ L) (hd : 0 ≤ d)
    (hFP : F ⊆ P) (hμ : ∀ x ∈ P, 0 ≤ μ x) (hprob : (∑ x ∈ P, μ x) ≤ 1)
    (hm : |m| ≤ 1) (htube : ∀ x ∈ F, |x 1 - m * x 0 - b| ≤ δ)
    (hNC : ∀ (z : EuclideanSpace ℝ (Fin 2)) (R : ℝ), δ ≤ R → R ≤ 1 →
      (∑ x ∈ P.filter (fun x => dist x z ≤ R), μ x) ≤ L * R ^ d)
    {z R : ℝ} (hδR : δ ≤ R) (hR1 : R ≤ 1) :
    (∑ x ∈ F.filter (fun x => |x 0 - z| ≤ R), μ x) ≤
      (3 : ℝ) ^ d * L * R ^ d := by
  classical
  have hR : 0 < R := hδ.trans_le hδR
  have hsplit : L * (3 * R) ^ d = (3 : ℝ) ^ d * L * R ^ d := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hR.le]
    ring
  rw [← hsplit]
  by_cases hsmall : 3 * R ≤ 1
  · have hsub : F.filter (fun x => |x 0 - z| ≤ R) ⊆
        P.filter (fun x => dist x !₂[z, m * z + b] ≤ 3 * R) := by
      intro x hx
      obtain ⟨hxF, hlong⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hFP hxF,
        thin_tube_interval_dist_le_three hδR hm (htube x hxF) hlong⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun x hx _ => hμ x (Finset.mem_filter.mp hx).1)).trans
        (hNC !₂[z, m * z + b] (3 * R) (by linarith) hsmall)
  · have hsub : F.filter (fun x => |x 0 - z| ≤ R) ⊆ P :=
      (Finset.filter_subset _ _).trans hFP
    have hmass := (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun x hx _ => hμ x hx)).trans hprob
    have hpow : 1 ≤ (3 * R) ^ d := Real.one_le_rpow (by linarith) hd
    exact hmass.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hpow)])

/-- The counting form for one actual source fiber. Empty fibers are allowed. -/
theorem thin_tube_longitudinal_card_nc
    (P : Finset (EuclideanSpace ℝ (Fin 2))) {δ L d m b : ℝ}
    (hδ : 0 < δ) (hL : 1 ≤ L) (hd : 0 ≤ d)
    (hm : |m| ≤ 1) (htube : ∀ x ∈ P, |x 1 - m * x 0 - b| ≤ δ)
    (hNC : ∀ (z : EuclideanSpace ℝ (Fin 2)) (R : ℝ), δ ≤ R → R ≤ 1 →
      ((P.filter (fun x => dist x z ≤ R)).card : ℝ) ≤ L * R ^ d * P.card)
    {z R : ℝ} (hδR : δ ≤ R) (hR1 : R ≤ 1) :
    ((P.filter (fun x => |x 0 - z| ≤ R)).card : ℝ) ≤
      (3 : ℝ) ^ d * L * R ^ d * P.card := by
  classical
  obtain hP | hP := P.eq_empty_or_nonempty
  · simp [hP]
  let N := (P.card : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr hP.card_pos
  have hprob : (∑ _x ∈ P, (1 : ℝ) / N) = 1 := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    change N * (1 / N) = 1
    field_simp
  have hnorm : ∀ (z : EuclideanSpace ℝ (Fin 2)) (R : ℝ), δ ≤ R → R ≤ 1 →
      (∑ _x ∈ P.filter (fun x => dist x z ≤ R), (1 : ℝ) / N) ≤ L * R ^ d := by
    intro z R hδR hR1
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    apply (div_le_iff₀ hN).mpr
    exact hNC z R hδR hR1
  have hh := thin_tube_longitudinal_nc P P (fun _ => 1 / N) hδ hL hd
    (by rfl) (fun _ _ => by positivity) hprob.le hm htube hnorm (z := z) (R := R) hδR hR1
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div] at hh
  exact (div_le_iff₀ hN).mp hh

end Submission.Lib.BR3ABCTools
