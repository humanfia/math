import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.JetBootstrap
import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.BallLogistic

/-! Iterating the local Bernstein estimate. -/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time
open Submission.Obl.SphereFlow__SurfaceParabolic__short_time.B1

theorem contDiffOn_spacetime_hs2 {S : Set (ℝ × R2)} (hS : IsOpen S)
    {u : ℝ → R2 → ℝ} (hu : ContDiffOn ℝ ∞ (fun p : ℝ × R2 => u p.1 p.2) S) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × R2 => hs2 n (u p.1) p.2) S :=
  ContDiffOn.sum fun wd _ => (contDiffOn_spacetime_dw hS hu wd).pow 2

theorem contDiffOn_jetProduct {S : Set (ℝ × R2)} (hS : IsOpen S)
    {u : ℝ → R2 → ℝ} (hu : ContDiffOn ℝ ∞ (fun p : ℝ × R2 => u p.1 p.2) S)
    (A : ℝ) (n : ℕ) : ContDiffOn ℝ ∞ (fun p : ℝ × R2 => jetProduct A n u p.1 p.2) S :=
  (contDiffOn_const.add (contDiffOn_spacetime_hs2 hS hu n)).mul
    (contDiffOn_spacetime_hs2 hS hu (n + 1))

/-- The local estimate gains one derivative after shrinking the spatial ball
and waiting a positive amount of time. -/
theorem interior_jet_step {Ω : Set R2} (hΩ : IsOpen Ω) {z₀ : R2} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hRΩ : Metric.closedBall z₀ R ⊆ Ω)
    {a : Fin 2 → Fin 2 → R2 → ℝ} {b : Fin 2 → R2 → ℝ} {K : R2 → ℝ}
    (hcoef : CoefOK Ω a b K)
    (hsquare : ∀ z ∈ Ω, ∃ v w : R2, ∀ i j, a i j z = v i * v j + w i * w j)
    (n : ℕ) (hn : 1 ≤ n) {L B μ : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B) (hμ : 0 < μ)
    (hbd : ∀ z ∈ Metric.closedBall z₀ R, CoefBd a b K z (n + 1) B)
    (hell : ∀ z ∈ Metric.closedBall z₀ R, ∀ v : Fin 2 → ℝ,
      μ * ∑ i, v i ^ 2 ≤ ∑ i, ∑ j, a i j z * v i * v j)
    {τ δ k : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {u : ℝ → R2 → ℝ}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × R2 => u p.1 p.2) (Ioi τ ×ˢ Ω))
    (hflow : ∀ t > τ, ∀ z ∈ Ω, deriv (fun s => u s z) t = Ff k a b K (u t) z)
    (hlow : ∀ t > τ, ∀ z ∈ Metric.closedBall z₀ R, ∀ j ≤ n, nD j (u t) z ≤ L) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, τ + δ ≤ t → ∀ z ∈ Metric.closedBall z₀ r,
      nD (n + 1) (u t) z ≤ D := by
  obtain ⟨A, C, d, hA, hC, hd, hprod⟩ := jetProduct_damping n hn hL hB hμ k
  have hpu := contDiffOn_jetProduct (isOpen_Ioi.prod hΩ) hu A n
  have hpos : ∀ t > τ, ∀ z ∈ Metric.closedBall z₀ R, 0 ≤ jetProduct A n u t z := by
    intro t ht z hz
    have hp := hs2_nonneg n (u t) z
    have hq := hs2_nonneg (n + 1) (u t) z
    dsimp [jetProduct]
    positivity
  have he : ∀ t > τ, ∀ z ∈ Metric.closedBall z₀ R,
      0 ≤ Real.exp (-2 * u t z) ∧ Real.exp (-2 * u t z) ≤ Real.exp (2 * L) := by
    intro t ht z hz
    refine ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ?_⟩
    have h := hlow t ht z hz 0 (by omega)
    rw [nD_zero] at h
    linarith [neg_abs_le (u t z)]
  obtain ⟨D, hD⟩ := ball_logistic_bound hΩ hr hrR hRΩ hcoef.1 hsquare hC hd
    (Real.exp_pos (2 * L)).le hδ hδ1 hpu hpos he
    (fun t ht z hz => hprod (Ioi τ) Ω isOpen_Ioi hΩ a b K hcoef u hu t ht
      (hflow t ht) z (hRΩ hz) (hbd z hz) (hlow t ht z hz) (hell z hz))
  let D' := Real.sqrt (2 ^ (n + 1) * max 0 D / A)
  refine ⟨D', Real.sqrt_nonneg _, ?_⟩
  intro t ht z hz
  have hq0 := hs2_nonneg (n + 1) (u t) z
  have hp0 := hs2_nonneg n (u t) z
  have hpD := hD t ht z hz
  have hnq := norm_sq_le_hs2 (n + 1) (u t) z
  have hpq : A * hs2 (n + 1) (u t) z ≤ max 0 D := by
    have hm := mul_nonneg hp0 hq0
    dsimp [jetProduct] at hpD
    nlinarith only [hpD, hm, le_max_right (0 : ℝ) D]
  have hnq' := mul_le_mul_of_nonneg_left hnq hA.le
  have hpq' := mul_le_mul_of_nonneg_left hpq (show 0 ≤ (2 : ℝ) ^ (n + 1) by positivity)
  have hnorm : nD (n + 1) (u t) z ^ 2 ≤ 2 ^ (n + 1) * max 0 D / A := by
    apply (le_div_iff₀ hA).mpr
    dsimp only [nD]
    nlinarith only [hnq', hpq']
  apply (sq_le_sq₀ (nD_nonneg _ _ _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity)]
  exact hnorm

/-- Smooth fixed coefficients have bounded jets of any prescribed finite
order on a compact subset of their domain. -/
theorem compact_coefficient_bounds {Ω Q : Set R2} (hΩ : IsOpen Ω) (hQ : IsCompact Q)
    (hQΩ : Q ⊆ Ω) {a : Fin 2 → Fin 2 → R2 → ℝ} {b : Fin 2 → R2 → ℝ} {K : R2 → ℝ}
    (hcoef : CoefOK Ω a b K) (n : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ Q, CoefBd a b K z n B := by
  classical
  have hb (f : R2 → ℝ) (hf : ContDiffOn ℝ ∞ f Ω) (m : ℕ) :
      ∃ B : ℝ, ∀ z ∈ Q, nD m f z ≤ B := by
    exact hQ.exists_bound_of_continuousOn (fun z hz =>
      ((hf.contDiffAt (hΩ.mem_nhds (hQΩ hz))).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt)
  have ha := fun p : Fin (n + 1) × (Fin 2 × Fin 2) => hb (a p.2.1 p.2.2) (hcoef.1 _ _) p.1
  have hb' := fun p : Fin (n + 1) × Fin 2 => hb (b p.2) (hcoef.2.1 _) p.1
  have hk := fun m : Fin (n + 1) => hb K hcoef.2.2 m
  choose ca hca using ha
  choose cb hcb using hb'
  choose ck hck using hk
  obtain ⟨Ba, hBa⟩ := Finite.exists_le ca
  obtain ⟨Bb, hBb⟩ := Finite.exists_le cb
  obtain ⟨Bk, hBk⟩ := Finite.exists_le ck
  let B := max 0 Ba + max 0 Bb + max 0 Bk
  have hBaB : Ba ≤ B := by dsimp [B]; linarith [le_max_right 0 Ba, le_max_left 0 Bb, le_max_left 0 Bk]
  have hBbB : Bb ≤ B := by dsimp [B]; linarith [le_max_left 0 Ba, le_max_right 0 Bb, le_max_left 0 Bk]
  have hBkB : Bk ≤ B := by dsimp [B]; linarith [le_max_left 0 Ba, le_max_left 0 Bb, le_max_right 0 Bk]
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  intro z hz m hm
  let m' : Fin (n + 1) := ⟨m, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    exact (hca (m', i, j) z hz).trans ((hBa _).trans hBaB)
  · intro i
    exact (hcb (m', i) z hz).trans ((hBb _).trans hBbB)
  · exact (hck m' z hz).trans ((hBk _).trans hBkB)

/-- A uniform first-jet bound bootstraps to every spatial derivative on any
strictly smaller ball, after an arbitrarily small positive waiting time. -/
theorem all_interior_jets_of_first_jet {Ω : Set R2} (hΩ : IsOpen Ω) {z₀ : R2} {R : ℝ}
    (hRΩ : Metric.closedBall z₀ R ⊆ Ω)
    {a : Fin 2 → Fin 2 → R2 → ℝ} {b : Fin 2 → R2 → ℝ} {K : R2 → ℝ}
    (hcoef : CoefOK Ω a b K)
    (hsquare : ∀ z ∈ Ω, ∃ v w : R2, ∀ i j, a i j z = v i * v j + w i * w j)
    {μ L₀ : ℝ} (hμ : 0 < μ) (hL₀ : 0 ≤ L₀)
    (hell : ∀ z ∈ Metric.closedBall z₀ R, ∀ v : Fin 2 → ℝ,
      μ * ∑ i, v i ^ 2 ≤ ∑ i, ∑ j, a i j z * v i * v j)
    {τ k : ℝ} {u : ℝ → R2 → ℝ}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × R2 => u p.1 p.2) (Ioi τ ×ˢ Ω))
    (hflow : ∀ t > τ, ∀ z ∈ Ω, deriv (fun s => u s z) t = Ff k a b K (u t) z)
    (hfirst : ∀ t > τ, ∀ z ∈ Metric.closedBall z₀ R, ∀ j ≤ 1, nD j (u t) z ≤ L₀) :
    ∀ m : ℕ, ∀ r : ℝ, 0 < r → r < R → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, τ + δ ≤ t → ∀ z ∈ Metric.closedBall z₀ r,
        ∀ j ≤ m, nD j (u t) z ≤ B := by
  intro m
  induction m with
  | zero =>
    intro r hr hrR δ hδ hδ1
    refine ⟨L₀, hL₀, ?_⟩
    intro t ht z hz j hj
    exact hfirst t (by linarith) z (Metric.closedBall_subset_closedBall hrR.le hz) j (by omega)
  | succ m ih =>
    intro r hr hrR δ hδ hδ1
    by_cases hm : m = 0
    · subst m
      refine ⟨L₀, hL₀, ?_⟩
      intro t ht z hz j hj
      exact hfirst t (by linarith) z (Metric.closedBall_subset_closedBall hrR.le hz) j hj
    have hm1 : 1 ≤ m := by omega
    let R' := (r + R) / 2
    have hrR' : r < R' := by dsimp [R']; linarith
    have hR'R : R' < R := by dsimp [R']; linarith
    have hR'pos : 0 < R' := hr.trans hrR'
    have hsub : Metric.closedBall z₀ R' ⊆ Metric.closedBall z₀ R :=
      Metric.closedBall_subset_closedBall hR'R.le
    obtain ⟨L, hL, hlow⟩ := ih R' hR'pos hR'R (δ / 2) (half_pos hδ) (by linarith)
    obtain ⟨Bc, hBc, hcoefb⟩ := compact_coefficient_bounds hΩ
      (isCompact_closedBall z₀ R') (hsub.trans hRΩ) hcoef (m + 1)
    have hus : ContDiffOn ℝ ∞ (fun p : ℝ × R2 => u p.1 p.2)
        (Ioi (τ + δ / 2) ×ˢ Ω) := hu.mono (fun p hp => ⟨by change τ < p.1; have hp1 : τ + δ / 2 < p.1 := hp.1; linarith, hp.2⟩)
    obtain ⟨D, hD, hnew⟩ := interior_jet_step hΩ hr hrR' (hsub.trans hRΩ) hcoef hsquare
      m hm1 hL hBc hμ hcoefb (fun z hz => hell z (hsub hz))
      (half_pos hδ) (by linarith : δ / 2 ≤ 1) hus
      (fun t ht z hz => hflow t (by linarith) z hz)
      (fun t ht z hz j hj => hlow t ht.le z hz j hj)
    refine ⟨max L D, hL.trans (le_max_left _ _), ?_⟩
    intro t ht z hz j hj
    by_cases hjm : j ≤ m
    · exact (hlow t (by linarith) z (Metric.closedBall_subset_closedBall hrR'.le hz) j hjm).trans
        (le_max_left _ _)
    · have hje : j = m + 1 := by omega
      subst j
      exact (hnew t (by linarith) z hz).trans (le_max_right _ _)

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
