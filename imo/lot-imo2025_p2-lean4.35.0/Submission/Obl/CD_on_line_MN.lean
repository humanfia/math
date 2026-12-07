import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.CD_on_line_MN`

Positions of the two points where the line `MN` meets the circles centred at `M` and at `N`,
in the configuration where the four points occur in the order `C, M, N, D` on that line.

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.CD_on_line_MN`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/CD_on_line_MN/`
belong to this obligation.
-/

namespace Submission.Obl.CD_on_line_MN

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- If `0` lies strictly between `s • n` and `n` and `n ≠ 0`, then `s < 0`. -/
lemma sbtw_smul_zero_neg {n : V} {s : ℝ} (hn : n ≠ 0) (h : Sbtw ℝ (s • n) (0 : V) n) :
    s < 0 := by
  rw [sbtw_iff_right_ne_and_left_mem_image_Ioi] at h
  obtain ⟨u, hu, hueq⟩ := h.2
  rw [Set.mem_Ioi] at hu
  rw [AffineMap.lineMap_apply_module] at hueq
  have h1 : (1 - u) • n = s • n := by simpa using hueq
  have hzero : ((1 - u) - s) • n = 0 := by rw [sub_smul, h1, sub_self]
  have hs : (1 - u) - s = 0 := by
    rcases smul_eq_zero.mp hzero with h' | h'
    · exact h'
    · exact absurd h' hn
  linarith

/-- If `n` lies strictly between `0` and `t • n` and `n ≠ 0`, then `1 < t`. -/
lemma one_lt_of_sbtw_smul {n : V} {t : ℝ} (hn : n ≠ 0) (h : Sbtw ℝ (0 : V) n (t • n)) :
    1 < t := by
  rw [sbtw_iff_left_ne_and_right_mem_image_Ioi] at h
  obtain ⟨u, hu, hueq⟩ := h.2
  rw [Set.mem_Ioi] at hu
  rw [AffineMap.lineMap_apply_module] at hueq
  have h1 : u • n = t • n := by simpa using hueq
  have hzero : (u - t) • n = 0 := by rw [sub_smul, h1, sub_self]
  have hut : u - t = 0 := by
    rcases smul_eq_zero.mp hzero with h' | h'
    · exact h'
    · exact absurd h' hn
  linarith

/-- On a line through the origin, the point of the sphere of radius `r` around `0` that lies
strictly on the opposite side of `0` from a nonzero vector `n` is `-(r / ‖n‖) • n`. -/
lemma eq_neg_div_norm_smul {n x : V} {s r : ℝ} (hn : n ≠ 0) (hx : x = s • n)
    (hr : ‖x‖ = r) (h : Sbtw ℝ x (0 : V) n) : x = (-(r / ‖n‖)) • n := by
  have hs : s < 0 := by
    subst hx
    exact sbtw_smul_zero_neg hn h
  have hdpos : (0 : ℝ) < ‖n‖ := norm_pos_iff.mpr hn
  have hnorm : ‖x‖ = |s| * ‖n‖ := by
    rw [hx, norm_smul, Real.norm_eq_abs]
  have habs : |s| = -s := abs_of_neg hs
  have hmul : (-s) * ‖n‖ = r := by
    rw [← hr, hnorm, habs]
  have hcoef : s = -(r / ‖n‖) := by
    have hd : ‖n‖ ≠ 0 := hdpos.ne'
    have hmul' : s * ‖n‖ = -r := by linarith
    rw [neg_div']
    exact (eq_div_iff hd).mpr hmul'
  rw [hx, hcoef]

/-- On a line through the origin, the point of the sphere of radius `r` around `n` that lies
strictly beyond `n` from `0` is `((‖n‖ + r) / ‖n‖) • n`. -/
lemma eq_add_div_norm_smul {n x : V} {t r : ℝ} (hn : n ≠ 0) (hx : x = t • n)
    (hr : ‖x - n‖ = r) (h : Sbtw ℝ (0 : V) n x) : x = ((‖n‖ + r) / ‖n‖) • n := by
  have ht : 1 < t := by
    subst hx
    exact one_lt_of_sbtw_smul hn h
  have hdpos : (0 : ℝ) < ‖n‖ := norm_pos_iff.mpr hn
  have hsub : x - n = (t - 1) • n := by
    rw [hx, sub_smul, one_smul]
  have hnorm : ‖x - n‖ = |t - 1| * ‖n‖ := by
    rw [hsub, norm_smul, Real.norm_eq_abs]
  have habs : |t - 1| = t - 1 := abs_of_pos (by linarith)
  have hmul : (t - 1) * ‖n‖ = r := by
    rw [← hr, hnorm, habs]
  have hcoef : t = (‖n‖ + r) / ‖n‖ := by
    have hd : ‖n‖ ≠ 0 := hdpos.ne'
    have hmul' : t * ‖n‖ = ‖n‖ + r := by linarith
    exact (eq_div_iff hd).mpr hmul'
  rw [hx, hcoef]

end Submission.Obl.CD_on_line_MN

theorem Submission.CD_on_line_MN : ∀ {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)], ∀ {M N C D : Pt} {Ω Γ : EuclideanGeometry.Sphere Pt}, Ω.center = M → Γ.center = N → M ≠ N → C ∈ (line[ℝ, M, N] ∩ Ω : Set Pt) → D ∈ (line[ℝ, M, N] ∩ Γ : Set Pt) → List.Sbtw ℝ [C, M, N, D] → C -ᵥ M = (-(Ω.radius / ‖N -ᵥ M‖)) • (N -ᵥ M) ∧ D -ᵥ M = ((‖N -ᵥ M‖ + Γ.radius) / ‖N -ᵥ M‖) • (N -ᵥ M) := by
  intro V Pt _ _ _ _ _ M N C D Ω Γ hΩc hΓc hMN hC hD hSbtw
  have hn : N -ᵥ M ≠ 0 := fun h => hMN (vsub_eq_zero_iff_eq.mp h).symm
  obtain ⟨hCMN, -, -, hMND⟩ := List.sbtw_four.mp hSbtw
  have hCM : Sbtw ℝ (C -ᵥ M) (0 : V) (N -ᵥ M) := by
    have h := (sbtw_vsub_const_iff (R := ℝ) M).mpr hCMN
    simpa using h
  have hMD : Sbtw ℝ (0 : V) (N -ᵥ M) (D -ᵥ M) := by
    have h := (sbtw_vsub_const_iff (R := ℝ) M).mpr hMND
    simpa using h
  constructor
  · obtain ⟨u, hu, hueq⟩ := ((sbtw_iff_right_ne_and_left_mem_image_Ioi (R := ℝ)).mp hCM).2
    rw [Set.mem_Ioi] at hu
    rw [AffineMap.lineMap_apply_module] at hueq
    have hCeq : C -ᵥ M = (1 - u) • (N -ᵥ M) := by simpa using hueq.symm
    have hCrad : ‖C -ᵥ M‖ = Ω.radius := by
      have h := EuclideanGeometry.mem_sphere.mp hC.2
      rwa [hΩc, dist_eq_norm_vsub V] at h
    exact Submission.Obl.CD_on_line_MN.eq_neg_div_norm_smul hn hCeq hCrad hCM
  · obtain ⟨v, hv, hveq⟩ := ((sbtw_iff_left_ne_and_right_mem_image_Ioi (R := ℝ)).mp hMD).2
    rw [Set.mem_Ioi] at hv
    rw [AffineMap.lineMap_apply_module] at hveq
    have hDeq : D -ᵥ M = v • (N -ᵥ M) := by simpa using hveq.symm
    have hDsub : (D -ᵥ M) - (N -ᵥ M) = D -ᵥ N := vsub_sub_vsub_cancel_right D N M
    have hDrad : ‖(D -ᵥ M) - (N -ᵥ M)‖ = Γ.radius := by
      have h := EuclideanGeometry.mem_sphere.mp hD.2
      rw [hΓc, dist_eq_norm_vsub V, ← hDsub] at h
      exact h
    exact Submission.Obl.CD_on_line_MN.eq_add_div_norm_smul hn hDeq hDrad hMD
