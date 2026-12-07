import Submission.P2M.Context_abe8262739f8477e92df83c9df82e8a5
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.ContinuousOn
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Tactic
                                             
                                       
                                    
                                         
                     

open Topology Filter Metric Set Function

theorem _root_.P2M_Sol_e056c8be7489413190a50ac496e8f3a0.solution
    {X 𝕜 : Type*} [TopologicalSpace X] [NormedField 𝕜]
    (f : X ≃ₜ X) (φ : 𝕜 → X) (r : ℝ) (hr : 0 < r)
    (hφ : ContinuousOn φ (ball 0 r)) (hφinj : InjOn φ (ball 0 r))
    (μ : 𝕜) (hμ : μ ≠ 0) (hμnorm : ‖μ‖ < 1)
    (hscale : ∀ z ∈ ball (0 : 𝕜) r, φ (μ * z) = f (φ z)) :
    ∃ Φ : 𝕜 → X,
      Continuous Φ ∧ Injective Φ ∧ EqOn Φ φ (ball 0 r) ∧
      (∀ z, Φ (μ * z) = f (Φ z)) ∧
      (∀ z n, μ ^ n * z ∈ ball (0 : 𝕜) r →
        Φ z = (f.symm^[n]) (φ (μ ^ n * z))) ∧
      range Φ = {x | ∃ n : ℕ, (f^[n]) x ∈ φ '' ball (0 : 𝕜) r} ∧
      (∀ Ψ : 𝕜 → X, EqOn Ψ φ (ball 0 r) →
        (∀ z, Ψ (μ * z) = f (Ψ z)) → Ψ = Φ) := by
  classical
  have hmul (z : 𝕜) (hz : z ∈ ball (0 : 𝕜) r) : μ * z ∈ ball (0 : 𝕜) r := by
    simp only [mem_ball, dist_zero_right] at hz ⊢
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg z) hμnorm.le).trans_lt hz
  have hpowmem (z : 𝕜) (hz : z ∈ ball (0 : 𝕜) r) (n : ℕ) :
      μ ^ n * z ∈ ball (0 : 𝕜) r := by
    induction n with
    | zero => simpa using hz
    | succ n ih => simpa only [pow_succ', mul_assoc] using hmul _ ih
  have hpoweq (z : 𝕜) (hz : z ∈ ball (0 : 𝕜) r) (n : ℕ) :
      φ (μ ^ n * z) = (f^[n]) (φ z) := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ', mul_assoc, hscale _ (hpowmem z hz n), ih, iterate_succ_apply']
  have hleft (n : ℕ) (x : X) : (f.symm^[n]) ((f^[n]) x) = x :=
    (f.left_inv.iterate n) x
  have hright (n : ℕ) (x : X) : (f^[n]) ((f.symm^[n]) x) = x :=
    (f.right_inv.iterate n) x
  have hentry (z : 𝕜) : ∃ n : ℕ, μ ^ n * z ∈ ball (0 : 𝕜) r := by
    have ht : Tendsto (fun n : ℕ => μ ^ n * z) atTop (𝓝 (0 : 𝕜)) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hμnorm).mul_const z
    exact (ht.eventually (ball_mem_nhds 0 hr)).exists
  have hconsistent (z : 𝕜) (n m : ℕ)
      (hn : μ ^ n * z ∈ ball (0 : 𝕜) r) (hm : μ ^ m * z ∈ ball (0 : 𝕜) r) :
      (f.symm^[n]) (φ (μ ^ n * z)) = (f.symm^[m]) (φ (μ ^ m * z)) := by
    wlog hnm : n ≤ m generalizing n m
    · exact (this m n hm hn (le_of_not_ge hnm)).symm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have hp : μ ^ (n + k) * z = μ ^ k * (μ ^ n * z) := by rw [pow_add]; ring
    rw [hp, hpoweq _ hn k, iterate_add_apply, hleft]
  choose N hN using hentry
  let Φ : 𝕜 → X := fun z => (f.symm^[N z]) (φ (μ ^ N z * z))
  have hformula (z : 𝕜) (n : ℕ) (hn : μ ^ n * z ∈ ball (0 : 𝕜) r) :
      Φ z = (f.symm^[n]) (φ (μ ^ n * z)) := hconsistent z (N z) n (hN z) hn
  have hlocaleq : EqOn Φ φ (ball 0 r) := by
    intro z hz
    simpa using hformula z 0 (by simpa using hz)
  have hglobal_scale (z : 𝕜) : Φ (μ * z) = f (Φ z) := by
    have hz : μ ^ N z * (μ * z) ∈ ball (0 : 𝕜) r := by
      have hp : μ ^ N z * (μ * z) = μ * (μ ^ N z * z) := by ring
      rw [hp]
      exact hmul _ (hN z)
    rw [hformula (μ * z) (N z) hz, hformula z (N z) (hN z)]
    have hp : μ ^ N z * (μ * z) = μ * (μ ^ N z * z) := by ring
    rw [hp, hscale _ (hN z)]
    apply f.injective
    have hcomm (n : ℕ) (x : X) : (f.symm^[n]) (f x) = f ((f.symm^[n]) x) := by
      induction n generalizing x with
      | zero => rfl
      | succ n ih =>
          rw [iterate_succ_apply, f.symm_apply_apply,
            iterate_succ_apply', f.apply_symm_apply]
    exact congrArg f (hcomm (N z) _)
  have hcont : Continuous Φ := by
    rw [continuous_iff_continuousAt]
    intro z
    let n := N z
    have heq : Φ =ᶠ[𝓝 z] fun w => (f.symm^[n]) (φ (μ ^ n * w)) := by
      filter_upwards [(continuous_const.mul continuous_id).continuousAt.eventually
        (isOpen_ball.mem_nhds (hN z))] with w hw
      exact hformula w n hw
    have hc : ContinuousAt (fun w => (f.symm^[n]) (φ (μ ^ n * w))) z :=
      (f.symm.continuous.iterate n).continuousAt.comp
        (((hφ _ (hN z)).continuousAt (isOpen_ball.mem_nhds (hN z))).comp
          (continuous_const.mul continuous_id).continuousAt)
    exact hc.congr heq.symm
  have hinj : Injective Φ := by
    intro z w hzw
    let n := N z + N w
    have hzn : μ ^ n * z ∈ ball (0 : 𝕜) r := by
      have hp : μ ^ n * z = μ ^ N w * (μ ^ N z * z) := by dsimp [n]; rw [pow_add]; ring
      rw [hp]
      exact hpowmem _ (hN z) _
    have hwn : μ ^ n * w ∈ ball (0 : 𝕜) r := by
      rw [show n = N z + N w from rfl, pow_add, mul_assoc]
      exact hpowmem _ (hN w) _
    rw [hformula z n hzn, hformula w n hwn] at hzw
    exact mul_left_cancel₀ (pow_ne_zero n hμ)
      (hφinj hzn hwn ((f.symm.injective.iterate n) hzw))
  refine ⟨Φ, hcont, hinj, hlocaleq, hglobal_scale, hformula, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨N z, μ ^ N z * z, hN z, ?_⟩
      rw [hformula z (N z) (hN z), hright]
    · rintro ⟨n, z, hz, hzx⟩
      refine ⟨(μ ^ n)⁻¹ * z, ?_⟩
      have hp : μ ^ n * ((μ ^ n)⁻¹ * z) = z := by simp [pow_ne_zero _ hμ]
      rw [hformula _ n (by simpa only [hp] using hz), hp, hzx, hleft]
  · intro Ψ hΨlocal hΨscale
    have hΨiter (z : 𝕜) (n : ℕ) : Ψ (μ ^ n * z) = (f^[n]) (Ψ z) := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_assoc, hΨscale, ih, iterate_succ_apply']
    funext z
    rw [hformula z (N z) (hN z), ← hΨlocal (hN z), hΨiter, hleft]

