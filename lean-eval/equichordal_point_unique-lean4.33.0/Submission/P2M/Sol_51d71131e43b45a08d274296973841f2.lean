import Submission.P2M.Context_6dcc481d13a84034b4fefc628070ba30
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_reduced_fan_stage_cover
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
                                                                                      
                                            
                     

open Geometry.Equichordal Filter Topology Set Function Metric

theorem _root_.P2M_Sol_51d71131e43b45a08d274296973841f2.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    (J : CP2 → CP2) (hJ : ∀ w : ℂ × ℂ, J (affineToCP2 w) = affineToCP2 (-w))
    (R : ℝ) (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ r < D.r ∧
      ∀ a : ℝ, 0 < a → ∀ c : ℂ, ∃ N : ℕ, 0 < N ∧
        ∀ (A B : ℕ → DirectLimit (BoundaryAnchoredHistory D) T.transition) (z : ℂ),
          a ≤ ‖z‖ → ‖z‖ ≤ r / 2 →
          Tendsto (T.parameter ∘ A) atTop (𝓝 z) →
          Tendsto (T.parameter ∘ B) atTop (𝓝 (c / z)) →
          (∀ n, T.phase (B n) = J (T.phase (A n))) →
          ∃ (k : ℕ) (u v : ℕ → List Bool) (p : ℕ → ℂ × ℂ),
            (∀ n, p n = (T.parameter (A (n + k)),
              T.parameter (T.shift^[N] (B (n + k))))) ∧
            Tendsto p atTop (𝓝 (z, (D.B.μ : ℂ)^N * c / z)) ∧
            ∀ n, fanWordCore (u n) = u n ∧ fanWordCore (v n) = v n ∧
              ‖(p n).1‖ < r ∧ ‖(p n).2‖ < r ∧
              T.phase (A (n + k)) = affineToCP2 (boundaryFanPhase D (u n) (p n).1) ∧
              T.phase (T.shift^[N] (B (n + k))) =
                affineToCP2 (boundaryFanPhase D (v n) (p n).2) ∧
              ∃ H : CartesianProjectiveHistory (cfg.b : ℂ) N,
                H.val 0 = affineToCP2 (-boundaryFanPhase D (u n) (p n).1) ∧
                H.val (Fin.last N) = affineToCP2 (boundaryFanPhase D (v n) (p n).2) ∧
                ∀ i : Fin (N + 1), H.val i = T.phase (T.shift^[i.val] (B (n + k))) := by
  obtain ⟨r, hr, hrR, hrD, hfan⟩ := rawBoundaryTrajectory_reduced_fan_stage_cover cfg D T R hR
  refine ⟨r, hr, hrR, hrD, ?_⟩
  intro a ha c
  have hsmall : Tendsto (fun n : ℕ => D.B.μ^n * (‖c‖ / a)) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one D.B.μ_mem.1.le D.B.μ_mem.2).mul_const (‖c‖ / a)
  obtain ⟨N, hN, hNpos⟩ := (hsmall.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < r / 2))).and
    (eventually_gt_atTop 0) |>.exists
  refine ⟨N, hNpos, ?_⟩
  have hparam (n : ℕ) (x : DirectLimit (BoundaryAnchoredHistory D) T.transition) :
      T.parameter (T.shift^[n] x) = (D.B.μ : ℂ)^n * T.parameter x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply', T.parameter_shift, ih, pow_succ]
      ring
  intro A B z haz hzr hA hB hmatch
  have hz0 : z ≠ 0 := norm_pos_iff.mp (ha.trans_le haz)
  have hμnorm : ‖(D.B.μ : ℂ)‖ = D.B.μ := by
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos D.B.μ_mem.1]
  have hznorm : ‖(D.B.μ : ℂ)^N * c / z‖ < r / 2 := by
    rw [norm_div, norm_mul, norm_pow, hμnorm, mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (norm_nonneg c) ha haz)
        (pow_nonneg D.B.μ_mem.1.le N)).trans_lt hN
  have hshift : Tendsto (fun n => T.parameter (T.shift^[N] (B n))) atTop
      (𝓝 ((D.B.μ : ℂ)^N * c / z)) := by
    have h := hB.const_mul ((D.B.μ : ℂ)^N)
    simpa only [hparam, mul_div_assoc, comp_apply] using h
  have hnearA : ∀ᶠ n in atTop, ‖T.parameter (A n)‖ < r :=
    (tendsto_norm.comp hA).eventually (gt_mem_nhds (hzr.trans_lt (by linarith)))
  have hnearB : ∀ᶠ n in atTop, ‖T.parameter (T.shift^[N] (B n))‖ < r :=
    (tendsto_norm.comp hshift).eventually (gt_mem_nhds (hznorm.trans (by linarith)))
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hnearA.and hnearB)
  have hnb (n : ℕ) := hk (n + k) (Nat.le_add_left k n)
  choose u hu huv hust using fun n => hfan (A (n + k)) (hnb n).1
  choose v hv hvv hvst using fun n => hfan (T.shift^[N] (B (n + k))) (hnb n).2
  let p : ℕ → ℂ × ℂ := fun n =>
    (T.parameter (A (n + k)), T.parameter (T.shift^[N] (B (n + k))))
  refine ⟨k, u, v, p, fun _ => rfl,
    (hA.comp (tendsto_add_atTop_nat k)).prodMk_nhds
      (hshift.comp (tendsto_add_atTop_nat k)), ?_⟩
  intro n
  refine ⟨hu n, hv n, (hnb n).1, (hnb n).2, huv n, hvv n, ?_⟩
  let H : CartesianProjectiveHistory (cfg.b : ℂ) N :=
    ⟨fun i => T.phase (T.shift^[i.val] (B (n + k))), by
      intro i
      change CartesianProjectiveRelation (cfg.b : ℂ)
        (T.phase (T.shift^[i.val] (B (n + k))))
        (T.phase (T.shift^[i.val + 1] (B (n + k))))
      rw [iterate_succ_apply']
      exact T.phase_relation _⟩
  refine ⟨H, ?_, hvv n, fun _ => rfl⟩
  change T.phase (B (n + k)) = _
  rw [hmatch, huv, hJ]

