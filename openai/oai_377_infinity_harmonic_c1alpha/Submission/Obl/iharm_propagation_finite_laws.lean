import Mathlib
import ChallengeDeps
import Submission.Obl.iharm_propagation_finite_laws.Stage
import Submission.Obl.iharm_propagation_finite_laws.Setup
import Submission.Obl.iharm_propagation_finite_laws.Frames
set_option linter.unusedVariables false

/-!
# `Submission.iharm_propagation_finite_laws`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.iharm_propagation_finite_laws`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/iharm_propagation_finite_laws/`
belong to this obligation.
-/

theorem Submission.iharm_propagation_finite_laws : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (C0 c H Cq CU : ℝ) (v : E × ℝ → ℝ) (J : ℝ → E × ℝ → ℝ) (Qp Qm Q0 : ℝ → E × ℝ → E) (r : ℕ → ℝ), Continuous v → (∀ (z : E × ℝ) (r : ℝ), 0 < r → ∃ (p : E) (a : ℝ), (∀ (h : E) (ℓ : ℝ), |ℓ| ≤ r → ‖h - ℓ • p‖ ≤ r → |v ((z).1 + h, (z).2 + ℓ) - v (z) - inner ℝ p h - (a - ‖p‖ ^ 2 / 2) * ℓ| ≤ C0 * r)) → (∀ B r : ℝ, 0 < r → ∃ Γ : ℝ, ∀ z : E × ℝ, ‖z.1‖ ≤ B → |z.2| ≤ B → ∀ (p : E) (a : ℝ), (∀ (h : E) (ℓ : ℝ), |ℓ| ≤ r → ‖h - ℓ • p‖ ≤ r → |v ((z).1 + h, (z).2 + ℓ) - v (z) - inner ℝ p h - (a - ‖p‖ ^ 2 / 2) * ℓ| ≤ C0 * r) → ‖p‖ ≤ Γ ∧ |a| ≤ Γ) → (∀ (h : E) (ℓ : ℝ), |ℓ| ≤ 1 → ‖h - ℓ • (0 : E)‖ ≤ 1 → |v (((0, 1)).1 + h, ((0, 1)).2 + ℓ) - v ((0, 1)) - inner ℝ (0 : E) h - ((0 : ℝ) - ‖(0 : E)‖ ^ 2 / 2) * ℓ| ≤ C0 * 1) → 0 < c → (∀ ε : ℝ, 0 < ε → ∀ z : E × ℝ, ε < z.2 → J ε z + c * (‖Qp ε z - Q0 ε z‖ ^ 2 + ‖Qm ε z - Q0 ε z‖ ^ 2) ≤ (J ε (z.1 + ε • Qp ε z, z.2 + ε) + J ε (z.1 - ε • Qm ε z, z.2 - ε)) / 2) → Filter.Tendsto (fun ε : ℝ => J ε (0, 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds H) → (∀ B : ℝ, 2 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ z : E × ℝ, ‖z.1‖ ≤ B → 0 < z.2 → z.2 ≤ B → J ε z ≤ CU * (1 + Real.log B) ^ 4) → (∀ (x₀ : E) (r : ℝ) (p : E) (a : ℝ), 0 < r → (∀ (h : E) (ℓ : ℝ), |ℓ| ≤ r → ‖h - ℓ • p‖ ≤ r → |v (((x₀, r)).1 + h, ((x₀, r)).2 + ℓ) - v ((x₀, r)) - inner ℝ p h - (a - ‖p‖ ^ 2 / 2) * ℓ| ≤ C0 * r) → ∀ K : ℝ, 2 ≤ K → ∀ ε : ℝ, 0 < ε → ε ≤ r → ∀ z : E × ℝ, ε < z.2 → z.2 ≤ K * r → ‖z.1 - x₀ - (z.2 - r) • p‖ ≤ K * r → ‖Q0 ε z - p‖ ≤ Cq * ((1 + Real.log K) ^ 2 + |Real.log (z.2 / r)|)) → (∀ B : ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ z : E × ℝ, ‖z.1‖ ≤ B → 0 < z.2 → z.2 ≤ B → ε * ‖Qp ε z‖ ≤ 1 ∧ ε * ‖Qm ε z‖ ≤ 1) → (∀ j, r j = (1 / 2 : ℝ) ^ (j + 1)) → ∃ (B K : ℝ) (ε : ℕ → ℝ) (S : Set ((E × ℝ) × Bool × (ℕ → (E × ℝ) × E × ℝ))) (μ : ℕ → MeasureTheory.ProbabilityMeasure S) (e : S → E × ℝ) (η : S → Bool) (z : ℕ → S → E × ℝ) (p : ℕ → S → E) (a : ℕ → S → ℝ), 2 ≤ B ∧ 0 ≤ K ∧ (∀ N, 0 < ε N) ∧ Filter.Tendsto ε Filter.atTop (nhds 0) ∧ IsCompact S ∧ Continuous e ∧ Continuous η ∧ (∀ j, Continuous (z j)) ∧ (∀ j, Continuous (p j)) ∧ (∀ j, Continuous (a j)) ∧ (∀ ω, ‖(e ω).1‖ ≤ B ∧ 0 ≤ (e ω).2 ∧ (e ω).2 ≤ B) ∧ (∀ j ω, ‖(z j ω).1‖ ≤ B ∧ r j ≤ (z j ω).2 ∧ (z j ω).2 ≤ B ∧ (∀ (h : E) (ℓ : ℝ), |ℓ| ≤ (r j) → ‖h - ℓ • (p j ω)‖ ≤ (r j) → |v (((z j ω)).1 + h, ((z j ω)).2 + ℓ) - v ((z j ω)) - inner ℝ (p j ω) h - ((a j ω) - ‖(p j ω)‖ ^ 2 / 2) * ℓ| ≤ C0 * (r j))) ∧ (∀ N, MeasureTheory.Integrable (fun ω => J (ε N) (e ω)) (μ N : MeasureTheory.Measure S) ∧ H - 1 ≤ ∫ ω, J (ε N) (e ω) ∂(μ N : MeasureTheory.Measure S) ∧ (∀ᵐ ω ∂(μ N : MeasureTheory.Measure S), 0 < (e ω).2 ∧ (η ω = true → (e ω).2 = r N))) ∧ (∀ N j, j ≤ N → MeasureTheory.Integrable (fun ω => J (ε N) (z j ω)) (μ N : MeasureTheory.Measure S) ∧ H - 1 ≤ ∫ ω, J (ε N) (z j ω) ∂(μ N : MeasureTheory.Measure S) ∧ (∀ᵐ ω ∂(μ N : MeasureTheory.Measure S), η ω = true → (z j ω).2 = r j) ∧ (1 / 4 : ENNReal) ≤ (μ N : MeasureTheory.Measure S) {ω | η ω = true ∧ ‖(e ω).1 - (z j ω).1 - ((e ω).2 - r j) • p j ω‖ ≤ K * r j}) := by
  intro E _ _ _ _ _ C0 c H Cq CU v J Qp Qm Q0 r hv hfit hΓ h01 hc hdrift hH hCU hQ0 hQpm hr
  classical
  open Submission.Obl.iharm_propagation_finite_laws in
  open Submission.Obl.iharm_propagation_finite_laws.WalkTools in
  -- the reference velocity in the original frame
  have hvel0 : ∀ B, 2 ≤ B → ∀ ε, 0 < ε → ε ≤ 1 → ∀ z : E × ℝ,
      ε < z.2 → z.2 ≤ B → ‖z.1‖ ≤ B →
      ‖Q0 ε z‖ ≤ Cq * ((1 + Real.log B) ^ 2 + |Real.log z.2|) := by
    intro B hB ε hε hε1 z hz1 hz2 hz3
    have h := hQ0 0 1 0 0 one_pos h01 B hB ε hε hε1 z hz1 (by linarith) (by simpa using hz3)
    simpa using h
  -- global cutoffs, budgets and one dyadic mesh offset
  obtain ⟨G⟩ := exists_global_setup hc hdrift hH hCU hvel0 hQpm
  -- the fitted-frame cutoff
  obtain ⟨K, hK2, hKcut⟩ := exists_cutoff Cq 0 G.D le_rfl G.budget_nonneg
  have hcut : initialPotential Cq K + (K + 1) * G.D ≤ K ^ 2 / 8 := by simpa using hKcut
  have hK0 : 0 < K := by linarith
  -- one selected fit at every point and dyadic radius
  have hrpos : ∀ j, 0 < r j := fun j => by rw [hr j]; positivity
  have hr1 : ∀ j, r j ≤ 1 := fun j => by
    rw [hr j]; exact pow_le_one₀ (by norm_num) (by norm_num)
  choose fp fa hfp using fun (j : ℕ) (z : E × ℝ) => hfit z (r j) (hrpos j)
  set m := G.offset with hm_def
  set B := G.R + 18 with hB_def
  have hR0 : 0 ≤ G.R := by linarith [G.radius]
  have hB : 2 ≤ B := by rw [hB_def]; linarith [G.radius]
  -- the horizon
  have hhor : ∀ N, 2048 ≤ (mesh m N) ^ 2 * ((2048 * 4 ^ (m + N + 3) : ℕ) : ℝ) := by
    intro N
    have he : (mesh m N) ^ 2 * ((2048 * 4 ^ (m + N + 3) : ℕ) : ℝ) = 2048 := by
      simp only [mesh]
      push_cast
      rw [← pow_mul, mul_comm (m + N + 3) 2, pow_mul, mul_left_comm, ← mul_pow]
      norm_num
    rw [he]
  -- the finite data at every stage
  have hdata : ∀ N, FiniteData E C0 H B K (mesh m N) v (J (mesh m N)) r N := by
    intro N
    have hlo4 := lowerLevel_ge_four m
    have hq0 : (0 : ℤ) < startLevel m N := by simp only [startLevel]; positivity
    have hloq : lowerLevel m ≤ startLevel m N := by
      simp only [lowerLevel, startLevel]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hlevel : ∀ j, j ≤ N → lowerLevel m ≤ markLevel m N j ∧
        markLevel m N j ≤ startLevel m N ∧ (markLevel m N j : ℝ) * mesh m N = r j := by
      intro j hj
      obtain ⟨h1, h2⟩ := markLevel_bounds m N j hj
      exact ⟨h1, h2.le, by rw [markLevel_mesh m N j hj, hr j]⟩
    have hhi : ((16 * startLevel m N : ℤ) : ℝ) * mesh m N ≤ B := by
      push_cast
      rw [mul_assoc, startLevel_mesh, hB_def]
      linarith [G.radius]
    have hlive : ∀ s : E × ℤ, StoppedWalk.live (lowerLevel m) (16 * startLevel m N) G.R s →
        mesh m N < (StoppedWalk.point (mesh m N) s).2 := by
      intro s hs
      have hk : (1 : ℤ) < s.2 := by have := hs.1; omega
      simpa only [StoppedWalk.point, one_mul] using
        mul_lt_mul_of_pos_right (by exact_mod_cast hk : (1 : ℝ) < s.2) (mesh_pos m N)
    refine construct_finite_data (n := 2048 * 4 ^ (m + N + 3)) (markLevel m N)
      (fun j z => (fp j z, fa j z)) (mesh_pos m N) hc.le hB hR0 (by rw [hB_def]; linarith)
      (by omega) hloq (by omega) (startLevel_mesh m N) hhi
      (by rw [lowerLevel_mesh, hr N]) hlevel hr1 (fun j z => hfp j z) (G.short N)
      (fun s hs => hdrift (mesh m N) (mesh_pos m N) _ (hlive s hs)) (G.start N) ?_
    intro j hj
    obtain ⟨hl1, hl2⟩ := markLevel_bounds m N j hj
    have hrj : (markLevel m N j : ℝ) * mesh m N = r j := by
      rw [markLevel_mesh m N j hj, hr j]
    have hεr : mesh m N ≤ r j := by
      rw [← hrj]
      have : (1 : ℝ) ≤ markLevel m N j := by exact_mod_cast (by omega : (1 : ℤ) ≤ markLevel m N j)
      nlinarith [mesh_pos m N]
    exact Frames.frame_good_probability (R := G.R) (qp := Qp (mesh m N)) (qm := Qm (mesh m N))
      (q0 := Q0 (mesh m N)) (s₀ := (0, startLevel m N)) (fp := fun z => fp j z) (Cq := Cq)
      (mesh_pos m N) (by omega) hl1 hl2 (by simp only; omega) hrj hK0
      (fun x₀ z hz1 hz2 hz3 => hQ0 x₀ (r j) (fp j (x₀, r j)) (fa j (x₀, r j)) (hrpos j)
        (hfp j (x₀, r j)) (K + 18) (by linarith) (mesh m N) (mesh_pos m N) hεr z hz1
        (by nlinarith [hrpos j]) (by nlinarith [hrpos j]))
      _ (G.energy N _) hcut (G.success N _ (hhor N))
  -- the compact carrier and the laws
  let L := package hv hrpos (fun j => hΓ B (r j) (hrpos j)) hdata
  exact ⟨B, K, mesh m, L.S, L.μ, L.e, L.η, L.z, L.p, L.a, hB, hK0.le, fun N => mesh_pos m N,
    mesh_tendsto m, L.compact, L.continuous_e, L.continuous_η, L.continuous_z, L.continuous_p,
    L.continuous_a, L.endpoint_bounds, L.mark_bounds, L.endpoint_law, L.mark_law⟩
