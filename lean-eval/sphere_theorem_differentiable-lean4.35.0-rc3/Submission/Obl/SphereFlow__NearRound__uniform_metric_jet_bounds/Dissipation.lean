import Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.ShiBound

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

open Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.Shi

/-- A componentwise energy estimate retaining both the scalar Laplacian and the
negative next-derivative energy. These terms are needed when combining adjacent
energies in a Bernstein estimate. -/
theorem energy_dissipation_bound {R : Type*} [CommRing R] [Algebra ℝ R] {n k : ℕ}
    (D : RFData R n) (ev : R →ₐ[ℝ] ℝ) (S : Ten R n k)
    (BP BS BH BdP : ℝ) (hBP : 1 ≤ BP) (hBS : 0 ≤ BS) (hBdP : 0 ≤ BdP)
    (hP : ∀ i j, |ev (D.P i j)| ≤ BP)
    (hS : ∀ I, |ev (S I)| ≤ BS)
    (hheat : ∀ I, |ev (D.heat S I)| ≤ BH)
    (hdP : ∀ i j, |ev (D.dt (D.P i j))| ≤ BdP) :
    ev (D.dt (inner D.P S S)) ≤ ev (D.lap0 (inner D.P S S)) -
      2 * ev (inner D.P (D.cv S) (D.cv S)) +
      2 * ((n : ℝ)^k * (n : ℝ)^k * (BP^k * BS * BH)) +
      (n : ℝ)^k * (n : ℝ)^k * ((k * BP^k * BdP) * BS * BS) := by
  classical
  have hBP0 : 0 ≤ BP := by linarith
  have hheat' : ev (inner D.P S (D.heat S)) ≤
      (n : ℝ)^k * (n : ℝ)^k * (BP^k * BS * BH) := by
    apply (le_abs_self _).trans
    rw [sb_ev_inner]
    exact sb_abs_inner_le _ _ _ BP BS BH hBP0 hBS hP hS hheat
  let Q : ℝ := k * BP^k * BdP
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hprod (I J : Fin k → Fin n) :
      |ev (D.dt (∏ l, D.P (I l) (J l)))| ≤ Q := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (sb_deriv_prod ev D.dt Finset.univ (fun l => D.P (I l) (J l))
        BP BdP hBP hBdP (fun l => hP _ _) (fun l => hdP _ _)).2
  have hterm (I J : Fin k → Fin n) :
      |ev (D.dt (∏ l, D.P (I l) (J l))) * ev (S I) * ev (S J)| ≤ Q*BS*BS := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hprod I J) (hS I) (abs_nonneg _) hQ)
      (hS J) (abs_nonneg _) (mul_nonneg hQ hBS)
  have hmetric : ev (∑ I : Fin k → Fin n, ∑ J : Fin k → Fin n,
      D.dt (∏ l, D.P (I l) (J l)) * S I * S J) ≤ (n : ℝ)^k * (n : ℝ)^k * (Q*BS*BS) := by
    apply (le_abs_self _).trans
    simp only [map_sum, map_mul]
    simpa only [sb_card_tuples] using sb_abs_sum2_le
      (fun I J : Fin k → Fin n => ev (D.dt (∏ l, D.P (I l) (J l))) * ev (S I) * ev (S J))
      (Q*BS*BS) hterm
  have hid := congrArg ev (D.inner_evolution S)
  simp only [map_sub, map_add, map_mul, map_ofNat] at hid
  dsimp [Q] at hmetric
  linarith

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
