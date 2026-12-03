import Submission.Obl.br3_rw_degree_controlled_collision_localization.ZoomGeometry

set_option autoImplicit false

namespace Submission.Obl.br3_rw_degree_controlled_collision_localization

open Submission.Lib.BR3TwoSided (Upper Lower cells)

/-- The retained original population supplies the denominator for the zoomed
point upper bound. -/
theorem pointZoom_upper {ρ η d a τ C : ℝ} {P Q : Finset Plane}
    (hρ : 0 < ρ) (ha : 0 < a) (ha1 : a ≤ 1) (hd : 0 ≤ d) (hC : 1 ≤ C)
    (i : Fin 2 → ℤ) (hU : Upper ρ η d P) (hQP : Q ⊆ P)
    (hret : τ * a ^ d * P.card ≤ (Q.card : ℝ))
    (hbudget : ρ ^ (-η) ≤ C * τ) :
    Submission.Lib.BR3Incidence.Nonconcentrated (ρ / (2 * a)) d (C * 4 ^ d)
      (Q.image (pointZoom a i)) := by
  classical
  have hNC : ∀ (z : Plane) (R : ℝ), ρ ≤ R → R ≤ a →
      ((Q.filter (fun x => dist x z ≤ R)).card : ℝ) ≤
        C * (R / a) ^ d * Q.card := by
    intro z R hρR hRa
    have hR : 0 < R := hρ.trans_le hρR
    calc
      _ ≤ ((P.filter (fun x => dist x z ≤ R)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hQP))
      _ ≤ ρ ^ (-η) * R ^ d * P.card := hU z R hρR (hRa.trans ha1)
      _ ≤ (C * τ) * R ^ d * P.card := by gcongr
      _ = (C * (R / a) ^ d) * (τ * a ^ d * P.card) := by
        rw [Real.div_rpow hR.le ha.le]
        field_simp [(Real.rpow_pos_of_pos ha d).ne']
        <;> ring
      _ ≤ C * (R / a) ^ d * Q.card :=
        mul_le_mul_of_nonneg_left hret (by positivity)
  have h := pointZoom_nonconcentrated hρ ha hd hC i Q hNC
  intro z R hδR hR1
  apply h z R (le_trans ?_ hδR) hR1
  have hp : 0 < ρ / a := div_pos hρ ha
  have he₁ : ρ / (4 * a) = (ρ / a) / 4 := by field_simp
  have he₂ : ρ / (2 * a) = (ρ / a) / 2 := by field_simp
  rw [he₁, he₂]
  linarith

/-- Point covers after the fixed cell chart, taken from the original
two-sided source and valid for arbitrary retained point subsets. -/
theorem pointZoom_cover_counts {ρ η d a : ℝ} {P Q : Finset Plane}
    {i : Fin 2 → ℤ} (hρ : 0 < ρ) (ha : 0 < a) (ha4 : a ≤ 1 / 4)
    (hρa : ρ ≤ 2 * a) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (hP : P.Nonempty)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y)
    (hU : Upper ρ η d P) (hL : Lower ρ η d P)
    (hQP : Q ⊆ P) (hQ : Q.Nonempty) (hcell : ∀ x ∈ Q, pointTag a x = i) :
    ((Q.image (pointZoom a i)).card : ℝ) ≤
        100 * ρ ^ (-2 * η) * (ρ / (2 * a)) ^ (-d) ∧
      ∀ r : ℝ, ρ / (2 * a) ≤ r → r ≤ 1 →
        (((Q.image (pointZoom a i)).image (cells r)).card : ℝ) * r ^ d ≤
          36 * ρ ^ (-2 * η) := by
  classical
  obtain ⟨z, hz⟩ := hQ
  have hball (x : Plane) (hx : x ∈ Q) : dist x z ≤ 2 * a :=
    (Submission.Lib.BR3AffineGain.SamplingCore.pointCell_close ha
      ((hcell x hx).trans (hcell z hz).symm)).le
  have hF (x : Plane) (_hx : x ∈ P) (y : Plane) (_hy : y ∈ P) :
      dist (pointZoom a i x) (pointZoom a i y) ≤ dist x y / (2 * a) :=
    pointZoom_dist_upper ha i x y
  refine ⟨Submission.Lib.BR3TwoSided.local_zoom_population_upper
    (pointZoom a i) hρ (by positivity : 0 < 2 * a) (by linarith : 2 * a ≤ 1)
    hρa hP hsep hU hL hQP hball, ?_⟩
  intro r hδr hr1
  exact Submission.Lib.BR3TwoSided.local_zoom_cover_counts (pointZoom a i) hρ
    (by positivity : 0 < 2 * a) (by linarith : 2 * a ≤ 1 / 2)
    hd hd2 hδr hr1 hP hU hL hQP hball hF

end Submission.Obl.br3_rw_degree_controlled_collision_localization
