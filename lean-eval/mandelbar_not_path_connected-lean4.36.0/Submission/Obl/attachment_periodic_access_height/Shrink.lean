import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.Rays
import Submission.Obl.attachment_periodic_access_height.ExteriorTopology
import Submission.LeanPool.RiemannMappingTheorem.Montel

/-!
# The fundamental segments of a periodic ray shrink

Let `b` be a Böttcher conjugacy (`Bottcher c b`). Write the ray of angle `k / 1023` near its
potential-`1024^(-n)` end through the rescaled maps
`scaled b k n ζ = b⁻¹ (exp (ζ / 1024^n + 2 π i k / 1023))`, holomorphic on `Re ζ > 0`:
`ray b k (u - n) = scaled b k n (1024 ^ u)`. On a fixed disk `U` around `[1, 1024^2]` these
maps are uniformly bounded, so (Montel, `LeanPool.RiemannMappingTheorem`) they accumulate
on holomorphic limits. A limit takes values in the frontier of the escaping set (the potential
`Re ζ / 1024^n` tends to `0`), which has empty interior; by the open mapping theorem the limit is
constant. Hence the oscillation of `scaled b k n` on `[1, 1024^2]` tends to `0`.
-/

open Complex Filter Topology Set Function Metric UniformConvergence
open scoped ComplexConjugate Real
open LeanEval.ComplexAnalysis

namespace Submission.Obl.attachment_periodic_access_height

/-- The rescaled ray maps. -/
noncomputable def scaled (b : OpenPartialHomeomorph ℂ ℂ) (k : ℤ) (n : ℕ) (ζ : ℂ) : ℂ :=
  b.symm (exp (ζ * (((1024 : ℝ) ^ n)⁻¹ : ℝ) + ((2 * π * k / 1023 : ℝ) : ℂ) * I))

theorem norm_exp_scaled (k : ℤ) (n : ℕ) (ζ : ℂ) :
    ‖exp (ζ * (((1024 : ℝ) ^ n)⁻¹ : ℝ) + ((2 * π * k / 1023 : ℝ) : ℂ) * I)‖ =
      Real.exp (ζ.re * ((1024 : ℝ) ^ n)⁻¹) := by
  rw [norm_exp, add_re, Complex.re_mul_ofReal, Complex.re_ofReal_mul, I_re, mul_zero, add_zero]

theorem ray_eq_scaled (b : OpenPartialHomeomorph ℂ ℂ) (k : ℤ) (n : ℕ) (u : ℝ) :
    ray b k (u - n) = scaled b k n ((1024 : ℝ) ^ u : ℝ) := by
  rw [ray, scaled, rayPoint]
  congr 2
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 1024), Real.rpow_natCast]
  push_cast
  ring

namespace Bottcher

variable {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}

/-- `b⁻¹` is bounded on bounded parts of the target. -/
theorem symm_bounded (h : Bottcher c b) (X : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w ∈ b.target, ‖w‖ ≤ X → ‖b.symm w‖ ≤ C :=
  normalized_symm_bounded b h.2.2.2.2.2 X

theorem exp_scaled_mem_target (h : Bottcher c b) (k : ℤ) (n : ℕ) {ζ : ℂ} (hζ : 0 < ζ.re) :
    exp (ζ * (((1024 : ℝ) ^ n)⁻¹ : ℝ) + ((2 * π * k / 1023 : ℝ) : ℂ) * I) ∈ b.target := by
  rw [h.2.1]
  show 1 < ‖exp (ζ * (((1024 : ℝ) ^ n)⁻¹ : ℝ) + ((2 * π * k / 1023 : ℝ) : ℂ) * I)‖
  rw [norm_exp_scaled]
  apply Real.one_lt_exp_iff.mpr
  positivity

theorem b_scaled (h : Bottcher c b) (k : ℤ) (n : ℕ) {ζ : ℂ} (hζ : 0 < ζ.re) :
    b (scaled b k n ζ) = exp (ζ * (((1024 : ℝ) ^ n)⁻¹ : ℝ) + ((2 * π * k / 1023 : ℝ) : ℂ) * I) :=
  b.right_inv (h.exp_scaled_mem_target k n hζ)

theorem scaled_mem_source (h : Bottcher c b) (k : ℤ) (n : ℕ) {ζ : ℂ} (hζ : 0 < ζ.re) :
    scaled b k n ζ ∈ b.source :=
  b.map_target (h.exp_scaled_mem_target k n hζ)

theorem differentiableAt_scaled (h : Bottcher c b) (k : ℤ) (n : ℕ) {ζ : ℂ} (hζ : 0 < ζ.re) :
    DifferentiableAt ℂ (scaled b k n) ζ := by
  have h1 : DifferentiableAt ℂ (fun w => b.symm w)
      (exp (ζ * (((1024 : ℝ) ^ n)⁻¹ : ℝ) + ((2 * π * k / 1023 : ℝ) : ℂ) * I)) :=
    (h.2.2.2.1 _ (h.exp_scaled_mem_target k n hζ)).differentiableAt
  have h2 : DifferentiableAt ℂ
      (fun ζ : ℂ => exp (ζ * (((1024 : ℝ) ^ n)⁻¹ : ℝ) + ((2 * π * k / 1023 : ℝ) : ℂ) * I)) ζ := by
    fun_prop
  exact h1.comp ζ h2

/-- The oscillation of the rescaled maps on `[1, 1024^2]` tends to zero. -/
theorem segment_shrink (h : Bottcher c b) (k : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc (1 : ℝ) 1048576, ∀ y ∈ Icc (1 : ℝ) 1048576,
      ‖scaled b k n (x : ℂ) - scaled b k n (y : ℂ)‖ < ε := by
  by_contra hcon
  rw [not_eventually] at hcon
  -- the disk
  set U : Set ℂ := ball ((1048577 / 2 : ℝ) : ℂ) (1048575 / 2 + 1 / 4) with hU
  have hUo : IsOpen U := isOpen_ball
  have hUre : ∀ ζ ∈ U, 3 / 4 < ζ.re ∧ ζ.re < 1048577 := by
    intro ζ hζ
    rw [hU, mem_ball, dist_eq_norm] at hζ
    have h1 := Complex.abs_re_le_norm (ζ - ((1048577 / 2 : ℝ) : ℂ))
    simp only [sub_re, ofReal_re] at h1
    constructor
    · have := abs_lt.mp (lt_of_le_of_lt h1 hζ); linarith [this.1]
    · have := abs_lt.mp (lt_of_le_of_lt h1 hζ); linarith [this.2]
  have hUpos : ∀ ζ ∈ U, 0 < ζ.re := fun ζ hζ => by linarith [(hUre ζ hζ).1]
  have hIU : ∀ x ∈ Icc (1 : ℝ) 1048576, (x : ℂ) ∈ U := by
    intro x hx
    rw [hU, mem_ball, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  -- uniform bound
  obtain ⟨C, hC, hCb⟩ := h.symm_bounded (Real.exp 1048577)
  have hbound : ∀ n : ℕ, ∀ ζ ∈ U, ‖scaled b k n ζ‖ ≤ C := by
    intro n ζ hζ
    apply hCb _ (h.exp_scaled_mem_target k n (hUpos ζ hζ))
    rw [norm_exp_scaled, Real.exp_le_exp]
    have h1 : ((1024 : ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have h2 : 0 < ((1024 : ℝ) ^ n)⁻¹ := by positivity
    nlinarith [(hUre ζ hζ).1, (hUre ζ hζ).2]
  -- compactness
  set A : Set (𝓒 U) := 𝓑 U (fun _ => closedBall (0 : ℂ) C) with hA
  have hAc : IsCompact A := isCompact_𝓑 hUo (fun _ _ => isCompact_closedBall 0 C)
  set u : ℕ → 𝓒 U := fun n => UniformOnFun.ofFun (compacts U) (scaled b k n) with hu
  have huA : ∀ n, u n ∈ A := by
    intro n
    rw [hA, 𝓑_const]
    refine ⟨fun ζ hζ => (h.differentiableAt_scaled k n (hUpos ζ hζ)).differentiableWithinAt,
      fun ζ hζ => ?_⟩
    rw [mem_closedBall, dist_zero_right]
    exact hbound n ζ hζ
  set bad : ℕ → Prop := fun n => ¬ ∀ x ∈ Icc (1 : ℝ) 1048576, ∀ y ∈ Icc (1 : ℝ) 1048576,
      ‖scaled b k n (x : ℂ) - scaled b k n (y : ℂ)‖ < ε with hbad
  set l : Filter ℕ := atTop ⊓ 𝓟 {n | bad n} with hl
  haveI : l.NeBot := frequently_iff_neBot.mp hcon
  obtain ⟨f, hfA, hf⟩ := hAc.exists_mapClusterPt_of_frequently (l := l) (f := u)
    (Frequently.of_forall huA)
  have hfd : DifferentiableOn ℂ (f : ℂ → ℂ) U := by
    rw [hA, 𝓑_const] at hfA
    exact hfA.1
  -- evaluation is continuous on `𝓒 U`
  have heval : ∀ ζ ∈ U, Continuous (fun g : 𝓒 U => (UniformOnFun.toFun (compacts U) g) ζ) :=
    fun ζ hζ => (UniformOnFun.uniformContinuous_eval_of_mem ℂ (compacts U) (mem_singleton ζ)
      ⟨singleton_subset_iff.2 hζ, isCompact_singleton⟩).continuous
  -- the limit takes no escaping value
  have hnotesc : ∀ ζ ∈ U, (f : ℂ → ℂ) ζ ∉ b.source := by
    intro ζ hζ hfs
    have hb1 : 1 < ‖b (f ζ)‖ := by
      have := b.map_source hfs
      rw [h.2.1] at this
      exact this
    set δ : ℝ := (‖b (f ζ)‖ - 1) / 2 with hδ
    have hδpos : 0 < δ := by rw [hδ]; linarith
    have hcont : ContinuousAt (fun x => ‖b x‖) (f ζ) :=
      (b.continuousAt hfs).norm
    have hnear : ∀ᶠ x in 𝓝 (f ζ), 1 + δ < ‖b x‖ := by
      have := hcont.eventually (lt_mem_nhds (show 1 + δ < ‖b (f ζ)‖ by rw [hδ]; linarith))
      exact this
    have hfreq : ∃ᶠ n in l, 1 + δ < ‖b (scaled b k n ζ)‖ := by
      have hmem : {g : 𝓒 U | 1 + δ < ‖b ((UniformOnFun.toFun (compacts U) g) ζ)‖} ∈ 𝓝 f :=
        (heval ζ hζ).continuousAt.preimage_mem_nhds hnear
      exact (mapClusterPt_iff_frequently.mp hf _ hmem)
    have hsmall : ∀ᶠ n in l, ‖b (scaled b k n ζ)‖ < 1 + δ := by
      apply Filter.Eventually.filter_mono inf_le_left
      have ht : Tendsto (fun n : ℕ => Real.exp (ζ.re * ((1024 : ℝ) ^ n)⁻¹)) atTop
          (𝓝 (Real.exp (ζ.re * 0))) := by
        apply (Real.continuous_exp.tendsto _).comp
        apply Tendsto.const_mul
        exact tendsto_inv_atTop_zero.comp
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 1024))
      rw [mul_zero, Real.exp_zero] at ht
      filter_upwards [ht.eventually (gt_mem_nhds (show (1 : ℝ) < 1 + δ by linarith))]
        with n hn
      rw [h.b_scaled k n (hUpos ζ hζ), norm_exp_scaled]
      exact hn
    obtain ⟨n, hn1, hn2⟩ := (hfreq.and_eventually hsmall).exists
    linarith
  -- the limit takes values in the closure of the escaping set
  have hclos : ∀ ζ ∈ U, (f : ℂ → ℂ) ζ ∈ closure b.source := by
    intro ζ hζ
    rw [mem_closure_iff_nhds]
    intro N hN
    have hmem : {g : 𝓒 U | (UniformOnFun.toFun (compacts U) g) ζ ∈ N} ∈ 𝓝 f :=
      (heval ζ hζ).continuousAt.preimage_mem_nhds hN
    obtain ⟨n, hn⟩ := (mapClusterPt_iff_frequently.mp hf _ hmem).exists
    exact ⟨_, hn, h.scaled_mem_source k n (hUpos ζ hζ)⟩
  -- the limit is not constant
  have hK : ((fun x : ℝ => (x : ℂ)) '' Icc (1 : ℝ) 1048576) ∈ compacts U :=
    ⟨fun _ ⟨x, hx, hxe⟩ => hxe ▸ hIU x hx,
      isCompact_Icc.image continuous_ofReal⟩
  have hnc : ∃ x ∈ U, ∃ y ∈ U, (f : ℂ → ℂ) x ≠ (f : ℂ → ℂ) y := by
    have hmem := UniformOnFun.gen_mem_nhds ℂ (compacts U) f hK
      (Metric.dist_mem_uniformity (show (0 : ℝ) < ε / 3 by positivity))
    have hfr := mapClusterPt_iff_frequently.mp hf _ hmem
    have hbadl : ∀ᶠ n in l, bad n := by
      rw [hl]
      exact eventually_inf_principal.mpr (Eventually.of_forall fun n hn => hn)
    obtain ⟨n, hn1, hn2⟩ := (hfr.and_eventually hbadl).exists
    simp only [hbad, not_forall, not_lt] at hn2
    obtain ⟨x, hx, y, hy, hxy⟩ := hn2
    have hx' := hn1 (x : ℂ) ⟨x, hx, rfl⟩
    have hy' := hn1 (y : ℂ) ⟨y, hy, rfl⟩
    simp only [mem_setOf_eq, dist_eq_norm] at hx' hy'
    refine ⟨x, hIU x hx, y, hIU y hy, fun he => ?_⟩
    have : ‖scaled b k n (x : ℂ) - scaled b k n (y : ℂ)‖ < ε := by
      have e1 : ‖(f : ℂ → ℂ) x - scaled b k n (x : ℂ)‖ < ε / 3 := hx'
      have e2 : ‖(f : ℂ → ℂ) y - scaled b k n (y : ℂ)‖ < ε / 3 := hy'
      rw [he] at e1
      calc ‖scaled b k n (x : ℂ) - scaled b k n (y : ℂ)‖
          = ‖((f : ℂ → ℂ) y - scaled b k n (y : ℂ)) - ((f : ℂ → ℂ) y - scaled b k n (x : ℂ))‖ := by
            congr 1; ring
        _ ≤ ‖(f : ℂ → ℂ) y - scaled b k n (y : ℂ)‖ + ‖(f : ℂ → ℂ) y - scaled b k n (x : ℂ)‖ :=
            norm_sub_le _ _
        _ < ε := by linarith
    linarith
  -- open mapping: contradiction
  have hfa : AnalyticOnNhd ℂ (f : ℂ → ℂ) U := hfd.analyticOnNhd hUo
  rcases hfa.is_constant_or_isOpen (convex_ball _ _).isPreconnected with ⟨w, hw⟩ | hopen
  · obtain ⟨x, hx, y, hy, hxy⟩ := hnc
    exact hxy ((hw x hx).trans (hw y hy).symm)
  · have hO := hopen U subset_rfl hUo
    have hcen : ((1048577 / 2 : ℝ) : ℂ) ∈ U := mem_ball_self (by norm_num)
    have hp := hclos _ hcen
    rw [mem_closure_iff_nhds] at hp
    obtain ⟨q, hq1, hq2⟩ := hp _ (hO.mem_nhds (mem_image_of_mem _ hcen))
    obtain ⟨ζ, hζ, rfl⟩ := hq1
    exact hnotesc ζ hζ hq2

end Bottcher

end Submission.Obl.attachment_periodic_access_height
