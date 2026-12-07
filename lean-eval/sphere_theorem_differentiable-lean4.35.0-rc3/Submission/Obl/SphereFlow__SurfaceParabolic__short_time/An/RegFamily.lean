import Mathlib
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.Integral
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.Euclid
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.CoreA
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.CoreB1
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.Basic
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.RegFamilyBase
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.RegFamilyOp
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.RegFamilyLocal
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.RegFamilyEnergy
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.RegFamilyODE

/-!
# The regularized family

For every scale `ε ∈ (0,1]` a solution `W ε` of the regularized equation
`∂_t W = Gr ε W = J_ε F(J_ε W)`, `W ε 0 = φ`, on a common interval `[0, T₀]`, smooth in space,
with energies of every order bounded uniformly in `ε` and `t`, and `L²`-Cauchy as `ε → 0`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__SurfaceParabolic__short_time

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas M)

/-- Sobolev embedding in sup norm, from `sup_deriv_le_energy` with `j = 0`. -/
private theorem sobolev0 : ∃ CS : ℝ, 0 ≤ CS ∧ ∀ f : M → ℝ, A.Smooth f → ∀ x,
    |f x| ≤ CS * Real.sqrt (A.energy n₀ f) := by
  obtain ⟨C, hC⟩ := sup_deriv_le_energy A 0
  refine ⟨|C|, abs_nonneg _, fun f hf x => ?_⟩
  obtain ⟨i, hi⟩ := RF.exists_mem_tsupport A x
  have h := hC f hf i x hi
  rw [norm_iteratedFDeriv_zero, RF.hat_ch A (A.σ_supp i hi), Real.norm_eq_abs] at h
  have h2 : A.energy (0 + 2) f ≤ A.energy n₀ f := energy_mono A (by decide) f hf
  calc |f x| ≤ C * Real.sqrt (A.energy (0 + 2) f) := h
    _ ≤ |C| * Real.sqrt (A.energy (0 + 2) f) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _)
    _ ≤ |C| * Real.sqrt (A.energy n₀ f) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) (abs_nonneg C)

/-- The clamped nonlinearity `f ↦ F (J ε (clamp_R f))` on `C(M, ℝ)`: globally Lipschitz and
bounded. -/
private theorem exists_Q (P : EllOp A) (K : M → ℝ) (hK : A.Smooth K) (k : ℝ) {ε : ℝ}
    (hε : 0 < ε) {R : ℝ} (hR : 0 ≤ R) :
    ∃ Q : C(M, ℝ) → C(M, ℝ), ∃ L : NNReal, LipschitzWith L Q ∧ (∃ Bq : ℝ, ∀ f, ‖Q f‖ ≤ Bq) ∧
      ∀ f, ⇑(Q f) = A.Fop P K k (A.J ε ⇑(RF.clampC R f)) := by
  obtain ⟨L, hL0, hL⟩ := RF.Fop_J_lipschitz A P K hK k hε R
  let Phi : C(M, ℝ) → C(M, ℝ) := fun g =>
    ⟨A.Fop P K k (A.J ε g), RF.Fop_J_continuous A P K hK k hε g⟩
  have hPhi : ∀ f g : C(M, ℝ), ‖f‖ ≤ R → ‖g‖ ≤ R → ‖Phi f - Phi g‖ ≤ L * ‖f - g‖ := by
    intro f g hf hg
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro x
    simpa [Phi, Real.norm_eq_abs] using hL f g hf hg x
  refine ⟨fun f => Phi (RF.clampC R f), ⟨L, hL0⟩, ?_, ⟨‖Phi 0‖ + L * R, ?_⟩, fun f => rfl⟩
  · apply LipschitzWith.of_dist_le_mul
    intro f g
    simp only [dist_eq_norm]
    calc ‖Phi (RF.clampC R f) - Phi (RF.clampC R g)‖
        ≤ L * ‖RF.clampC R f - RF.clampC R g‖ :=
          hPhi _ _ (RF.clampC_norm_le hR f) (RF.clampC_norm_le hR g)
      _ ≤ L * ‖f - g‖ := mul_le_mul_of_nonneg_left (RF.clampC_lipschitz R f g) hL0
  · intro f
    have h0 : ‖(0 : C(M, ℝ))‖ ≤ R := by simpa using hR
    have h1 := hPhi (RF.clampC R f) 0 (RF.clampC_norm_le hR f) h0
    rw [sub_zero] at h1
    calc ‖Phi (RF.clampC R f)‖ = ‖Phi 0 + (Phi (RF.clampC R f) - Phi 0)‖ := by
          rw [add_sub_cancel]
      _ ≤ ‖Phi 0‖ + ‖Phi (RF.clampC R f) - Phi 0‖ := norm_add_le _ _
      _ ≤ ‖Phi 0‖ + L * ‖RF.clampC R f‖ := by gcongr
      _ ≤ ‖Phi 0‖ + L * R := by gcongr; exact RF.clampC_norm_le hR f

/-- For a fixed scale: the solution of the clamped equation `α' = J ε (F (J ε (clamp_R α)))`. -/
private theorem exists_sol_raw (P : EllOp A) (K : M → ℝ) (hK : A.Smooth K) (k : ℝ)
    (φ : M → ℝ) (hφ : A.Smooth φ) {ε : ℝ} (hε : 0 < ε) {R : ℝ} (hR : 0 ≤ R) {T : ℝ}
    (hT : 0 ≤ T) :
    ∃ α : ℝ → C(M, ℝ), Continuous α ∧ ⇑(α 0) = φ ∧
      (∀ t ∈ Ioo (-1 : ℝ) (T + 1), A.Smooth ⇑(α t)) ∧
      (∀ t ∈ Ioo (-1 : ℝ) (T + 1), ∀ n : ℕ, HasDerivAt (fun s => A.energy n ⇑(α s))
        (A.denergy n ⇑(α t) (A.J ε (A.Fop P K k (A.J ε ⇑(RF.clampC R (α t)))))) t) ∧
      (∀ t ∈ Ioo (-1 : ℝ) (T + 1), ∃ v : C(M, ℝ), HasDerivAt α v t ∧
        ⇑v = A.J ε (A.Fop P K k (A.J ε ⇑(RF.clampC R (α t))))) ∧
      (∀ t ∈ Ioo (-1 : ℝ) (T + 1), ∀ x, α t x = φ x +
        ∫ s in (0 : ℝ)..t, A.J ε (A.Fop P K k (A.J ε ⇑(RF.clampC R (α s)))) x) ∧
      (∀ i m, ContinuousOn (fun p : ℝ × R2 => iteratedFDeriv ℝ m (A.hat i ⇑(α p.1)) p.2)
        (Icc 0 T ×ˢ (A.ch i).target)) := by
  obtain ⟨Q, L, hQL, ⟨Bq, hBq⟩, hQ⟩ := exists_Q A P K hK k hε hR
  have hBq0 : 0 ≤ Bq := (norm_nonneg _).trans (hBq 0)
  let J : C(M, ℝ) →L[ℝ] C(M, ℝ) := RF.Jclm A ε hε
  have hJ : ∀ f : C(M, ℝ), ⇑(J f) = A.J ε ⇑f := fun f => RF.Jclm_apply A ε hε f
  let G : C(M, ℝ) → C(M, ℝ) := fun f => J (Q f)
  have hGL : LipschitzWith (‖J‖₊ * L) G := J.lipschitzWith.comp hQL
  have hGB : ∀ f, ‖G f‖ ≤ ‖J‖ * Bq := fun f =>
    (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hBq f) (norm_nonneg _))
  have hGc : ∀ f, ⇑(G f) = A.J ε (A.Fop P K k (A.J ε ⇑(RF.clampC R f))) := fun f => by
    simp only [G, hJ, hQ]
  let φc : C(M, ℝ) := ⟨φ, RF.continuous_of_smooth A hφ⟩
  obtain ⟨α, hαc, hα0, hα'⟩ := RF.exists_sol_of_lipschitz G _ hGL _ hGB φc T hT
  have hQc : Continuous Q := hQL.continuous
  have hint : Continuous (fun s => Q (α s)) := hQc.comp hαc
  have hGint : Continuous (fun s => G (α s)) := J.continuous.comp hint
  let H : ℝ → C(M, ℝ) := fun t => ∫ s in (0 : ℝ)..t, Q (α s)
  have hH' : ∀ t, HasDerivAt H (Q (α t)) t := fun t =>
    (hint.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hHc : Continuous H := continuous_iff_continuousAt.2 fun t => (hH' t).continuousAt
  have h0mem : (0 : ℝ) ∈ Ioo (-1 : ℝ) (T + 1) := ⟨by norm_num, by linarith⟩
  -- the fundamental theorem of calculus for `α`
  have hftc : ∀ t ∈ Ioo (-1 : ℝ) (T + 1), ∫ s in (0 : ℝ)..t, G (α s) = α t - φc := by
    intro t ht
    have hsub : uIcc 0 t ⊆ Ioo (-1 : ℝ) (T + 1) := ordConnected_Ioo.uIcc_subset h0mem ht
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hα' s (hsub hs))
      (hGint.intervalIntegrable 0 t), hα0]
  have hαH : ∀ t ∈ Ioo (-1 : ℝ) (T + 1), α t = φc + J (H t) := by
    intro t ht
    have h1 := hftc t ht
    have h2 : ∫ s in (0 : ℝ)..t, G (α s) = J (H t) :=
      J.intervalIntegral_comp_comm (hint.intervalIntegrable 0 t)
    rw [h2] at h1
    rw [h1]
    abel
  have hcoe : ∀ t ∈ Ioo (-1 : ℝ) (T + 1), ⇑(α t) = φ + A.J ε ⇑(H t) := by
    intro t ht
    rw [hαH t ht, ContinuousMap.coe_add, hJ]
    rfl
  have hsm : ∀ t ∈ Ioo (-1 : ℝ) (T + 1), A.Smooth ⇑(α t) := by
    intro t ht
    rw [hcoe t ht]
    exact RF.smooth_add A hφ (J_smooth A hε _ (H t).continuous)
  refine ⟨α, hαc, by rw [hα0]; rfl, hsm, ?_, ?_, ?_, ?_⟩
  · -- the derivative of the energies
    intro t₀ ht₀ n
    have hU : Ioo (-1 : ℝ) (T + 1) ∈ 𝓝 t₀ := Ioo_mem_nhds ht₀.1 ht₀.2
    have hb : ∀ t ∈ Ioo (-1 : ℝ) (T + 1),
        ‖H t‖ ≤ Bq * (T + 1) + Bq ∧ ‖Q (α t)‖ ≤ Bq * (T + 1) + Bq := by
      intro t ht
      have habs : |t - 0| ≤ T + 1 := by
        rw [sub_zero, abs_le]
        constructor <;> linarith [ht.1, ht.2]
      have h1 : ‖H t‖ ≤ Bq * |t - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ => hBq (α s))
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left habs hBq0]
      · nlinarith [hBq (α t)]
    have h := RF.hasDerivAt_energy_J A hε φ hφ n H (fun t => Q (α t)) t₀ _ hU
      (fun t _ => hH' t) _ hb
    rw [← hcoe t₀ ht₀, hQ] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hU] with s hs
    rw [hcoe s hs]
  · -- the derivative of `α`
    intro t ht
    exact ⟨G (α t), hα' t ht, hGc _⟩
  · -- the integral equation, pointwise
    intro t ht x
    have h1 := congrArg (fun f : C(M, ℝ) => f x) (hftc t ht)
    have h2 : (∫ s in (0 : ℝ)..t, G (α s)) x = ∫ s in (0 : ℝ)..t, (G (α s)) x :=
      ((ContinuousMap.evalCLM ℝ x).intervalIntegral_comp_comm
        (hGint.intervalIntegrable 0 t)).symm
    rw [h2, ContinuousMap.sub_apply] at h1
    simp only [hGc] at h1
    rw [h1]
    simp [φc]
  · -- joint continuity of the chart derivatives
    intro i m
    refine (RF.continuousOn_iteratedFDeriv_J A hε φ hφ H (Icc 0 T) hHc.continuousOn i m).congr ?_
    intro p hp
    simp only
    rw [hcoe p.1 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩]

/-- For a fixed scale `ε ∈ (0,1]`: the solution of the regularized equation on `[0, T]`, with the
energy of order `n₀` controlled by the barrier (so that the clamp is inactive). -/
private theorem per_eps (P : EllOp A) (K : M → ℝ) (hK : A.Smooth K) (k : ℝ)
    (φ : M → ℝ) (hφ : A.Smooth φ) (C₀ : ℝ → ℝ) (hC₀m : Monotone C₀)
    (hC₀ : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ f : M → ℝ, A.Smooth f →
      A.denergy n₀ f (A.Gr P K k ε f) ≤ C₀ (A.energy n₀ f) * (1 + A.energy n₀ f))
    (CS : ℝ) (hCS0 : 0 ≤ CS)
    (hCS : ∀ f : M → ℝ, A.Smooth f → ∀ x, |f x| ≤ CS * Real.sqrt (A.energy n₀ f))
    {T c R : ℝ} (hT : 0 ≤ T) (hc0 : 0 < c) (hc : C₀ (2 * A.energy n₀ φ + 1) < c)
    (hexp : Real.exp (c * T) ≤ 2) (hR : CS * Real.sqrt (2 * A.energy n₀ φ + 1) < R)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) :
    ∃ α : ℝ → C(M, ℝ), Continuous α ∧ ⇑(α 0) = φ ∧
      (∀ t ∈ Icc 0 T, A.Smooth ⇑(α t)) ∧
      (∀ t ∈ Icc 0 T, A.energy n₀ ⇑(α t) ≤ 2 * A.energy n₀ φ + 1) ∧
      (∀ t ∈ Icc 0 T, ∀ n : ℕ, HasDerivAt (fun s => A.energy n ⇑(α s))
        (A.denergy n ⇑(α t) (A.Gr P K k ε ⇑(α t))) t) ∧
      (∀ t ∈ Icc 0 T, ∃ v : C(M, ℝ), HasDerivAt α v t ∧ ⇑v = A.Gr P K k ε ⇑(α t)) ∧
      (∀ t ∈ Icc 0 T, ∀ x, α t x = φ x + ∫ s in (0 : ℝ)..t, A.Gr P K k ε ⇑(α s) x) ∧
      (∀ i m, ContinuousOn (fun p : ℝ × R2 => iteratedFDeriv ℝ m (A.hat i ⇑(α p.1)) p.2)
        (Icc 0 T ×ˢ (A.ch i).target)) := by
  obtain ⟨hε0, hε1⟩ := hε
  have he0 : 0 ≤ A.energy n₀ φ := energy_nonneg A n₀ φ
  have hB₀0 : 0 ≤ 2 * A.energy n₀ φ + 1 := by linarith
  have hR0 : 0 ≤ R := le_trans (by positivity) hR.le
  obtain ⟨α, hαc, hα0, hsm, hder, hv, hint, hjc⟩ := exists_sol_raw A P K hK k φ hφ hε0 hR0 hT
  have hIcc : ∀ t ∈ Icc 0 T, t ∈ Ioo (-1 : ℝ) (T + 1) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- the clamp is inactive under the energy bound
  have hclamp : ∀ t ∈ Ioo (-1 : ℝ) (T + 1), A.energy n₀ ⇑(α t) ≤ 2 * A.energy n₀ φ + 1 →
      RF.clampC R (α t) = α t := by
    intro t ht hE
    apply RF.clampC_eq
    have h1 : CS * Real.sqrt (A.energy n₀ ⇑(α t)) ≤ CS * Real.sqrt (2 * A.energy n₀ φ + 1) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE) hCS0
    have h2 : ‖α t‖ ≤ CS * Real.sqrt (2 * A.energy n₀ φ + 1) := by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro x
      rw [Real.norm_eq_abs]
      exact (hCS _ (hsm t ht) x).trans h1
    linarith
  -- the barrier for the energy of order `n₀`
  have hbar : ∀ t ∈ Icc 0 T,
      A.energy n₀ ⇑(α t) ≤ (1 + A.energy n₀ φ) * Real.exp (c * t) - 1 := by
    refine RF.barrier_le (f := fun s => A.energy n₀ ⇑(α s))
      (f' := fun s => A.denergy n₀ ⇑(α s)
        (A.J ε (A.Fop P K k (A.J ε ⇑(RF.clampC R (α s))))))
      (fun t ht => hder t (hIcc t ht) n₀) (by rw [hα0]) ?_
    intro t ht heq
    have htI : t ∈ Ioo (-1 : ℝ) (T + 1) := hIcc t (Ico_subset_Icc_self ht)
    have hct : c * t ≤ c * T := mul_le_mul_of_nonneg_left ht.2.le hc0.le
    have hexpt : Real.exp (c * t) ≤ 2 := (Real.exp_le_exp.2 hct).trans hexp
    have hE : A.energy n₀ ⇑(α t) ≤ 2 * A.energy n₀ φ + 1 := by
      rw [heq]
      nlinarith
    rw [hclamp t htI hE]
    have h1 := hC₀ hε0 hε1 _ (hsm t htI)
    have h2 : C₀ (A.energy n₀ ⇑(α t)) ≤ C₀ (2 * A.energy n₀ φ + 1) := hC₀m hE
    have h3 : 0 < 1 + A.energy n₀ ⇑(α t) := by linarith [energy_nonneg A n₀ ⇑(α t)]
    calc A.denergy n₀ ⇑(α t) (A.J ε (A.Fop P K k (A.J ε ⇑(α t))))
        ≤ C₀ (A.energy n₀ ⇑(α t)) * (1 + A.energy n₀ ⇑(α t)) := h1
      _ ≤ C₀ (2 * A.energy n₀ φ + 1) * (1 + A.energy n₀ ⇑(α t)) :=
          mul_le_mul_of_nonneg_right h2 h3.le
      _ < c * (1 + A.energy n₀ ⇑(α t)) := mul_lt_mul_of_pos_right hc h3
  have hE : ∀ t ∈ Icc 0 T, A.energy n₀ ⇑(α t) ≤ 2 * A.energy n₀ φ + 1 := by
    intro t ht
    have hct : c * t ≤ c * T := mul_le_mul_of_nonneg_left ht.2 hc0.le
    have hexpt : Real.exp (c * t) ≤ 2 := (Real.exp_le_exp.2 hct).trans hexp
    have := hbar t ht
    nlinarith
  have hcl : ∀ t ∈ Icc 0 T, RF.clampC R (α t) = α t := fun t ht =>
    hclamp t (hIcc t ht) (hE t ht)
  refine ⟨α, hαc, hα0, fun t ht => hsm t (hIcc t ht), hE, ?_, ?_, ?_, hjc⟩
  · intro t ht n
    have h := hder t (hIcc t ht) n
    rw [hcl t ht] at h
    exact h
  · intro t ht
    obtain ⟨v, hv1, hv2⟩ := hv t (hIcc t ht)
    refine ⟨v, hv1, ?_⟩
    rw [hv2, hcl t ht]
    rfl
  · intro t ht x
    rw [hint t (hIcc t ht) x]
    have hEq : EqOn (fun s => A.J ε (A.Fop P K k (A.J ε ⇑(RF.clampC R (α s)))) x)
        (fun s => A.Gr P K k ε ⇑(α s) x) (uIcc 0 t) := by
      intro s hs
      have hs' : s ∈ Icc 0 T := by
        rw [uIcc_of_le ht.1] at hs
        exact ⟨hs.1, hs.2.trans ht.2⟩
      simp only [hcl s hs']
      rfl
    rw [intervalIntegral.integral_congr hEq]

/-- The energies of every order are bounded, uniformly in the scale, by induction on the order. -/
private theorem energy_all (P : EllOp A) (hP : P.Compatible) (K : M → ℝ) (hK : A.Smooth K)
    (k : ℝ) (φ : M → ℝ) {T : ℝ} (α : ℝ → ℝ → C(M, ℝ)) (B₀ : ℝ)
    (hα0 : ∀ ε ∈ Ioc (0 : ℝ) 1, ⇑(α ε 0) = φ)
    (hsm : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, A.Smooth ⇑(α ε t))
    (hE0 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, A.energy n₀ ⇑(α ε t) ≤ B₀)
    (hder : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ n : ℕ,
      HasDerivAt (fun s => A.energy n ⇑(α ε s)) (A.denergy n ⇑(α ε t) (A.Gr P K k ε ⇑(α ε t))) t) :
    ∀ n : ℕ, ∃ B : ℝ, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, A.energy n ⇑(α ε t) ≤ B := by
  intro n
  induction n with
  | zero =>
    exact ⟨B₀, fun ε hε t ht =>
      (energy_mono A (Nat.zero_le _) _ (hsm ε hε t ht)).trans (hE0 ε hε t ht)⟩
  | succ n ih =>
    by_cases hn : n + 1 ≤ n₀
    · exact ⟨B₀, fun ε hε t ht => (energy_mono A hn _ (hsm ε hε t ht)).trans (hE0 ε hε t ht)⟩
    · push Not at hn
      obtain ⟨B', hB'⟩ := ih
      obtain ⟨C₁, hC₁m, hC₁⟩ := energy_ineq A P hP K hK k (n + 1) (by change 10 < n + 1 at hn; omega)
      have hmax : max (n + 1 - 1) n₀ = n := by
        rw [Nat.add_sub_cancel]
        exact max_eq_left (by omega)
      rw [hmax] at hC₁
      have hc : 0 < max (C₁ B') 0 + 1 := by positivity
      refine ⟨(1 + A.energy (n + 1) φ) * Real.exp ((max (C₁ B') 0 + 1) * T),
        fun ε hε t ht => ?_⟩
      have hb := RF.barrier_le (f := fun s => A.energy (n + 1) ⇑(α ε s))
        (f' := fun s => A.denergy (n + 1) ⇑(α ε s) (A.Gr P K k ε ⇑(α ε s)))
        (T := T) (a := 1) (b := A.energy (n + 1) φ) (c := max (C₁ B') 0 + 1)
        (fun s hs => hder ε hε s hs (n + 1)) (by rw [hα0 ε hε]) ?_ t ht
      · have hct : (max (C₁ B') 0 + 1) * t ≤ (max (C₁ B') 0 + 1) * T :=
          mul_le_mul_of_nonneg_left ht.2 hc.le
        have hexpt := Real.exp_le_exp.2 hct
        have hb0 : 0 ≤ 1 + A.energy (n + 1) φ := by linarith [energy_nonneg A (n + 1) φ]
        have := mul_le_mul_of_nonneg_left hexpt hb0
        linarith
      · intro s hs _
        have hsI : s ∈ Icc 0 T := Ico_subset_Icc_self hs
        have h1 := hC₁ hε.1 hε.2 _ (hsm ε hε s hsI)
        have h2 : C₁ (A.energy n ⇑(α ε s)) ≤ C₁ B' := hC₁m (hB' ε hε s hsI)
        have h3 : 0 < 1 + A.energy (n + 1) ⇑(α ε s) := by
          linarith [energy_nonneg A (n + 1) ⇑(α ε s)]
        calc A.denergy (n + 1) ⇑(α ε s) (A.Gr P K k ε ⇑(α ε s))
            ≤ C₁ (A.energy n ⇑(α ε s)) * (1 + A.energy (n + 1) ⇑(α ε s)) := h1
          _ ≤ max (C₁ B') 0 * (1 + A.energy (n + 1) ⇑(α ε s)) :=
              mul_le_mul_of_nonneg_right (h2.trans (le_max_left _ _)) h3.le
          _ < (max (C₁ B') 0 + 1) * (1 + A.energy (n + 1) ⇑(α ε s)) := by nlinarith

/-- The `L²` Cauchy estimate. -/
private theorem l2_all (P : EllOp A) (hP : P.Compatible) (K : M → ℝ) (hK : A.Smooth K)
    (k : ℝ) (φ : M → ℝ) {T : ℝ} (α : ℝ → ℝ → C(M, ℝ)) (B₀ : ℝ)
    (hα0 : ∀ ε ∈ Ioc (0 : ℝ) 1, ⇑(α ε 0) = φ)
    (hsm : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, A.Smooth ⇑(α ε t))
    (hE0 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, A.energy n₀ ⇑(α ε t) ≤ B₀)
    (hv : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∃ v : C(M, ℝ),
      HasDerivAt (α ε) v t ∧ ⇑v = A.Gr P K k ε ⇑(α ε t)) :
    ∃ C : ℝ, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T,
      A.integral ((⇑(α ε t) - ⇑(α δ t)) ^ 2) ≤ C * (ε + δ) := by
  obtain ⟨CL, hCLm, hCL⟩ := l2_diff A P hP K hK k
  have hc : 0 < max (CL B₀) 0 + 1 := by positivity
  refine ⟨Real.exp ((max (CL B₀) 0 + 1) * T), fun ε hε δ hδ t ht => ?_⟩
  have hD : ∀ s ∈ Icc 0 T, HasDerivAt (fun s => A.integral ((⇑(α ε s) - ⇑(α δ s)) ^ 2))
      (2 * A.integral ((⇑(α ε s) - ⇑(α δ s)) *
        (A.Gr P K k ε ⇑(α ε s) - A.Gr P K k δ ⇑(α δ s)))) s := by
    intro s hs
    obtain ⟨u', hu', hu'e⟩ := hv ε hε s hs
    obtain ⟨v', hv', hv'e⟩ := hv δ hδ s hs
    have h := RF.hasDerivAt_integral_sq A (α ε) (α δ) u' v' s hu' hv'
    rw [hu'e, hv'e] at h
    exact h
  have hI0 : A.integral (0 : M → ℝ) = 0 := by
    have h := integral_smul A (0 : ℝ) (0 : M → ℝ)
    rwa [zero_smul, zero_mul] at h
  have hDnn : ∀ s, 0 ≤ A.integral ((⇑(α ε s) - ⇑(α δ s)) ^ 2) := fun s =>
    integral_nonneg A _ (fun x => by simp only [Pi.pow_apply]; positivity)
  have hb := RF.barrier_le hD (a := ε + δ) (b := 0) (c := max (CL B₀) 0 + 1)
    (by rw [hα0 ε hε, hα0 δ hδ, sub_self]; simp [hI0]) ?_ t ht
  · have hct : (max (CL B₀) 0 + 1) * t ≤ (max (CL B₀) 0 + 1) * T :=
      mul_le_mul_of_nonneg_left ht.2 hc.le
    have hexpt := Real.exp_le_exp.2 hct
    have hεδ : 0 < ε + δ := add_pos hε.1 hδ.1
    have := mul_le_mul_of_nonneg_left hexpt hεδ.le
    nlinarith
  · intro s hs _
    have hsI : s ∈ Icc 0 T := Ico_subset_Icc_self hs
    have h1 := hCL hε.1 hε.2 hδ.1 hδ.2 _ _ (hsm ε hε s hsI) (hsm δ hδ s hsI)
    have h2 : CL (max (A.energy n₀ ⇑(α ε s)) (A.energy n₀ ⇑(α δ s))) ≤ CL B₀ :=
      hCLm (max_le (hE0 ε hε s hsI) (hE0 δ hδ s hsI))
    have h3 : 0 < A.integral ((⇑(α ε s) - ⇑(α δ s)) ^ 2) + ε + δ := by
      linarith [hDnn s, hε.1, hδ.1]
    calc 2 * A.integral ((⇑(α ε s) - ⇑(α δ s)) *
          (A.Gr P K k ε ⇑(α ε s) - A.Gr P K k δ ⇑(α δ s)))
        ≤ CL (max (A.energy n₀ ⇑(α ε s)) (A.energy n₀ ⇑(α δ s))) *
          (A.integral ((⇑(α ε s) - ⇑(α δ s)) ^ 2) + ε + δ) := h1
      _ ≤ max (CL B₀) 0 * (A.integral ((⇑(α ε s) - ⇑(α δ s)) ^ 2) + ε + δ) :=
          mul_le_mul_of_nonneg_right (h2.trans (le_max_left _ _)) h3.le
      _ < (max (CL B₀) 0 + 1) * (ε + δ + A.integral ((⇑(α ε s) - ⇑(α δ s)) ^ 2)) := by
          nlinarith

theorem reg_family (P : EllOp A) (hP : P.Compatible) (K : M → ℝ) (hK : A.Smooth K) (k : ℝ)
    (φ : M → ℝ) (hφ : A.Smooth φ) :
    ∃ T₀ > (0 : ℝ), ∃ W : ℝ → ℝ → M → ℝ,
      (∀ ε, W ε 0 = φ) ∧
      (∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T₀, A.Smooth (W ε t) ∧ Continuous (W ε t)) ∧
      (∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T₀, ∀ x,
        W ε t x = φ x + ∫ s in (0 : ℝ)..t, A.Gr P K k ε (W ε s) x) ∧
      (∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T₀,
        TendstoUniformly (fun s => W ε s) (W ε t) (𝓝[Icc 0 T₀] t)) ∧
      (∀ ε ∈ Ioc (0 : ℝ) 1, ∀ i, ∀ m : ℕ, ContinuousOn
        (fun p : ℝ × R2 => iteratedFDeriv ℝ m (A.hat i (W ε p.1)) p.2)
        (Icc 0 T₀ ×ˢ (A.ch i).target)) ∧
      (∀ n : ℕ, ∃ B : ℝ, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T₀, A.energy n (W ε t) ≤ B) ∧
      (∃ C : ℝ, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T₀,
        A.integral ((W ε t - W δ t) ^ 2) ≤ C * (ε + δ)) := by
  classical
  -- constants, independent of the scale
  obtain ⟨C₀, hC₀m, hC₀'⟩ := energy_ineq A P hP K hK k n₀ (by decide)
  have hmax : max (n₀ - 1) n₀ = n₀ := by decide
  rw [hmax] at hC₀'
  obtain ⟨CS, hCS0, hCS⟩ := sobolev0 A
  have he₀ : 0 ≤ A.energy n₀ φ := energy_nonneg A n₀ φ
  have hc₀ : 0 < max (C₀ (2 * A.energy n₀ φ + 1)) 0 + 1 := by positivity
  have hc₀lt : C₀ (2 * A.energy n₀ φ + 1) < max (C₀ (2 * A.energy n₀ φ + 1)) 0 + 1 := by
    linarith [le_max_left (C₀ (2 * A.energy n₀ φ + 1)) 0]
  obtain ⟨T₀, hT₀def⟩ : ∃ T₀ : ℝ, T₀ = Real.log 2 / (max (C₀ (2 * A.energy n₀ φ + 1)) 0 + 1) :=
    ⟨_, rfl⟩
  have hT₀ : 0 < T₀ := by
    rw [hT₀def]
    exact div_pos (Real.log_pos one_lt_two) hc₀
  have hexp : Real.exp ((max (C₀ (2 * A.energy n₀ φ + 1)) 0 + 1) * T₀) ≤ 2 := by
    rw [hT₀def, mul_div_cancel₀ _ hc₀.ne', Real.exp_log two_pos]
  have hR : CS * Real.sqrt (2 * A.energy n₀ φ + 1) <
      CS * Real.sqrt (2 * A.energy n₀ φ + 1) + 1 := by linarith
  -- the solutions, for every scale
  have hex : ∀ ε : ℝ, ∃ α : ℝ → C(M, ℝ), ε ∈ Ioc (0 : ℝ) 1 →
      (Continuous α ∧ ⇑(α 0) = φ ∧
      (∀ t ∈ Icc 0 T₀, A.Smooth ⇑(α t)) ∧
      (∀ t ∈ Icc 0 T₀, A.energy n₀ ⇑(α t) ≤ 2 * A.energy n₀ φ + 1) ∧
      (∀ t ∈ Icc 0 T₀, ∀ n : ℕ, HasDerivAt (fun s => A.energy n ⇑(α s))
        (A.denergy n ⇑(α t) (A.Gr P K k ε ⇑(α t))) t) ∧
      (∀ t ∈ Icc 0 T₀, ∃ v : C(M, ℝ), HasDerivAt α v t ∧ ⇑v = A.Gr P K k ε ⇑(α t)) ∧
      (∀ t ∈ Icc 0 T₀, ∀ x, α t x = φ x + ∫ s in (0 : ℝ)..t, A.Gr P K k ε ⇑(α s) x) ∧
      (∀ i m, ContinuousOn (fun p : ℝ × R2 => iteratedFDeriv ℝ m (A.hat i ⇑(α p.1)) p.2)
        (Icc 0 T₀ ×ˢ (A.ch i).target))) := by
    intro ε
    by_cases hε : ε ∈ Ioc (0 : ℝ) 1
    · obtain ⟨α, hα⟩ := per_eps A P K hK k φ hφ C₀ hC₀m hC₀' CS hCS0 hCS hT₀.le hc₀ hc₀lt
        hexp hR hε
      exact ⟨α, fun _ => hα⟩
    · exact ⟨fun _ => 0, fun h => absurd h hε⟩
  choose α hα using hex
  have hW : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t,
      (if ε ∈ Ioc (0 : ℝ) 1 then ⇑(α ε t) else φ) = ⇑(α ε t) := fun ε hε t => ite_eq_left hε
  refine ⟨T₀, hT₀, fun ε t => if ε ∈ Ioc (0 : ℝ) 1 then ⇑(α ε t) else φ, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · -- initial value
    intro ε
    show (if ε ∈ Ioc (0 : ℝ) 1 then ⇑(α ε 0) else φ) = φ
    by_cases hε : ε ∈ Ioc (0 : ℝ) 1
    · rw [ite_eq_left hε]
      exact (hα ε hε).2.1
    · rw [ite_eq_right hε]
  · -- smoothness and continuity
    intro ε hε t ht
    simp only [hW ε hε]
    exact ⟨(hα ε hε).2.2.1 t ht, (α ε t).continuous⟩
  · -- the integral equation
    intro ε hε t ht x
    simp only [hW ε hε]
    exact (hα ε hε).2.2.2.2.2.2.1 t ht x
  · -- uniform continuity in time
    intro ε hε t _
    simp only [hW ε hε]
    exact ContinuousMap.tendsto_iff_tendstoUniformly.1
      (((hα ε hε).1.tendsto t).mono_left nhdsWithin_le_nhds)
  · -- joint continuity of the chart derivatives
    intro ε hε i m
    simp only [hW ε hε]
    exact (hα ε hε).2.2.2.2.2.2.2 i m
  · -- the energies
    intro n
    obtain ⟨B, hB⟩ := energy_all A P hP K hK k φ α (2 * A.energy n₀ φ + 1)
      (fun ε hε => (hα ε hε).2.1) (fun ε hε => (hα ε hε).2.2.1)
      (fun ε hε => (hα ε hε).2.2.2.1) (fun ε hε => (hα ε hε).2.2.2.2.1) n
    refine ⟨B, fun ε hε t ht => ?_⟩
    simp only [hW ε hε]
    exact hB ε hε t ht
  · -- the `L²` estimate
    obtain ⟨C, hC⟩ := l2_all A P hP K hK k φ α (2 * A.energy n₀ φ + 1)
      (fun ε hε => (hα ε hε).2.1) (fun ε hε => (hα ε hε).2.2.1)
      (fun ε hε => (hα ε hε).2.2.2.1) (fun ε hε => (hα ε hε).2.2.2.2.2.1)
    refine ⟨C, fun ε hε δ hδ t ht => ?_⟩
    simp only [hW ε hε, hW δ hδ]
    exact hC ε hε δ hδ t ht

end Submission.Obl.SphereFlow__SurfaceParabolic__short_time
