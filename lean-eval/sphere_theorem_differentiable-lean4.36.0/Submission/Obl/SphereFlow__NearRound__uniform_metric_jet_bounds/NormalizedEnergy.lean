import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.NormalizedRing

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.Shi

variable {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ}

/-- The reciprocal integrating factor satisfies the opposite scalar equation. -/
lemma deriv_inverse_factor (dt : Derivation ℝ R R) {ρ q r : R}
    (hqr : r*q = 1) (hqt : dt q = -2*ρ*q) : dt r = 2*ρ*r := by
  have h : r*dt q + q*dt r = 0 := by
    simpa only [Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero] using congrArg dt hqr
  rw [hqt] at h
  have hh := congrArg (r * ·) h
  have heq : r*(r*(-2*ρ*q)+q*dt r) = (r*q)*(dt r - 2*ρ*r) := by ring
  rw [heq, hqr, one_mul, mul_zero] at hh
  exact sub_eq_zero.mp hh

namespace NormalizedRFData

variable (A : NormalizedRFData R n) (q r : R) (hqr : r*q = 1)
    (hq : ∀ i, A.d i q = 0) (hqt : A.dt q = -2*A.ρ*q)

include hqr hq in
/-- Spatial derivatives of the multiplier in the rescaled squared norm vanish. -/
lemma energy_factor_spatial (k : ℕ) (i : Fin n) : A.d i (r^k*q*q) = 0 := by
  have hr : A.d i r = 0 := deriv_inverse_of_constant _ hqr (hq i)
  simp [Derivation.leibniz, Derivation.leibniz_pow, hr, hq i, smul_eq_mul]

/-- At a point where the factor is one, the time derivative of a rescaled
squared tensor norm has an explicit scalar correction. -/
lemma energy_time_rescale (ev : R →ₐ[ℝ] ℝ) (heq : ev q = 1)
    {k : ℕ} (S : Ten R n k) :
    ev ((A.rescale q r hqr hq hqt).dt
      (inner (A.rescale q r hqr hq hqt).P (fun J => q*S J) (fun J => q*S J))) =
      ev (A.dt (inner A.P S S)) +
        (2*(k : ℝ)-4)*ev A.ρ*ev (inner A.P S S) := by
  have her : ev r = 1 := eval_inverse q r hqr ev heq
  have hrt : A.dt r = 2*A.ρ*r := deriv_inverse_factor A.dt hqr hqt
  change ev (r*A.dt (inner (fun i j => r*A.P i j) (fun J => q*S J) (fun J => q*S J))) = _
  rw [inner_rescale]
  simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
    hqt, hrt, map_add, map_mul, map_pow, map_natCast, map_ofNat, map_neg, heq, her, one_pow]
  ring

/-- The scalar Laplacian of a rescaled norm agrees with the normalized one at
an evaluation point where the integrating factor equals one. -/
lemma energy_lap_rescale (ev : R →ₐ[ℝ] ℝ) (heq : ev q = 1)
    {k : ℕ} (S : Ten R n k) :
    ev ((A.rescale q r hqr hq hqt).lap0
      (inner (A.rescale q r hqr hq hqt).P (fun J => q*S J) (fun J => q*S J))) =
      ev (A.lap0 (inner A.P S S)) := by
  have her : ev r = 1 := eval_inverse q r hqr ev heq
  rw [rescale_lap0]
  change ev (r*A.lap0 (inner (fun i j => r*A.P i j) (fun J => q*S J) (fun J => q*S J))) = _
  rw [inner_rescale]
  have hlap : A.lap0 ((r^k*q*q)*inner A.P S S) = (r^k*q*q)*A.lap0 (inner A.P S S) :=
    lap_const_mul A.d A.g A.P _ (A.energy_factor_spatial q r hqr hq k) _
  rw [hlap]
  simp only [map_mul, map_pow, her, heq, one_pow, one_mul]

/-- The gradient energy is unchanged at a centered evaluation point. -/
lemma energy_cv_rescale (ev : R →ₐ[ℝ] ℝ) (heq : ev q = 1)
    {k : ℕ} (S : Ten R n k) :
    ev (inner (A.rescale q r hqr hq hqt).P
      ((A.rescale q r hqr hq hqt).cv (fun J => q*S J))
      ((A.rescale q r hqr hq hqt).cv (fun J => q*S J))) =
      ev (inner A.P (A.cv S) (A.cv S)) := by
  have her : ev r = 1 := eval_inverse q r hqr ev heq
  rw [rescale_cv]
  have hcv : A.cv (fun J => q*S J) = fun J => q*A.cv S J :=
    cov_const_mul A.d A.Γ q hq S
  rw [hcv]
  change ev (inner (fun i j => r*A.P i j) (fun J => q*A.cv S J) (fun J => q*A.cv S J)) = _
  rw [inner_rescale]
  simp only [map_mul, map_pow, her, heq, one_pow, one_mul]

/-- Transfer a dissipative curvature-energy bound through the normalized
rescaling at a centered point. -/
theorem curvature_energy_dissipation (ev : R →ₐ[ℝ] ℝ) (heq : ev q = 1)
    (m : ℕ) (BP BS BH BdP : ℝ) (hBP : 1 ≤ BP) (hBS : 0 ≤ BS) (hBdP : 0 ≤ BdP)
    (hP : ∀ i j, |ev (A.P i j)| ≤ BP)
    (hS : ∀ J, |ev (A.N m J)| ≤ BS)
    (hheat : ∀ J, |ev (A.heat (A.N m) J - 2*A.ρ*A.N m J)| ≤ BH)
    (hdP : ∀ i j, |ev ((A.rescale q r hqr hq hqt).dt
      ((A.rescale q r hqr hq hqt).P i j))| ≤ BdP) :
    ev (A.dt (inner A.P (A.N m) (A.N m))) ≤
      ev (A.lap0 (inner A.P (A.N m) (A.N m))) -
      2*ev (inner A.P (A.cv (A.N m)) (A.cv (A.N m))) +
      2*((n : ℝ)^(m+4)*(n : ℝ)^(m+4)*(BP^(m+4)*BS*BH)) +
      (n : ℝ)^(m+4)*(n : ℝ)^(m+4)*(((m+4 : ℕ)*BP^(m+4)*BdP)*BS*BS) -
      (2*((m+4 : ℕ) : ℝ)-4)*ev A.ρ*ev (inner A.P (A.N m) (A.N m)) := by
  let B := A.rescale q r hqr hq hqt
  have her : ev r = 1 := eval_inverse q r hqr ev heq
  have hP' : ∀ i j, |ev (B.P i j)| ≤ BP := by
    intro i j
    change |ev (r*A.P i j)| ≤ BP
    simpa only [map_mul, her, one_mul] using hP i j
  have hS' : ∀ J, |ev (B.N m J)| ≤ BS := by
    intro J
    rw [A.rescale_N]
    simpa only [map_mul, heq, one_mul] using hS J
  have hh : ∀ J, |ev (B.heat (B.N m) J)| ≤ BH := by
    intro J
    rw [A.rescale_heat_N]
    exact hheat J
  have h := energy_dissipation_bound B ev (B.N m) BP BS BH BdP
    hBP hBS hBdP hP' hS' hh hdP
  dsimp only [B] at h
  rw [A.rescale_N, A.energy_time_rescale q r hqr hq hqt ev heq,
    A.energy_lap_rescale q r hqr hq hqt ev heq,
    A.energy_cv_rescale q r hqr hq hqt ev heq] at h
  linarith

end NormalizedRFData
end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
