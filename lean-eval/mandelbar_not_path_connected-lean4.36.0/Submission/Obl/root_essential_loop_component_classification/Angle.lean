import Submission.Port.RealIrreducible
import Submission.Obl.root_essential_loop_component_classification.Boettcher
-- v4.36 port: heartbeats
set_option maxHeartbeats 4000000

/-!
# The external angle of an essential loop

Let `ℓ` be a loop in the repelling coordinate with `ℓ 1 = ℓ 0 + 1`, `Re ℓ < -R - 1`, and
`Ψ ∘ ℓ` escaping. Put `u_k s = b (Ψ (ℓ s - k))`. Then `u_k = u_(k+1) ^ 1024` (translation
identity `F ∘ Ψ = Ψ (· + 1)` and `b ∘ F = b ^ 1024`). Take a continuous logarithm `L` of
`u_0` along `[0,1]` (path lifting through `Complex.isCoveringMap_exp`). Since
`ℓ 1 - 0 = ℓ 0 + 1`, `exp (L 1) = exp (1024 L 0)`, so `L 1 = 1024 L 0 - 2π i m` for an
integer `m`. Put `ζ = L - 2π i m / 1023`; then `ζ 1 = 1024 ζ 0` and `Re ζ = log ‖u_0‖ > 0`.
Put `v_k s = exp (2π i m/1023 + ζ s / 1024^k)`; then `v_(k+1) ^ 1024 = v_k`. By induction on
`k`, `u_k = v_k`: if `u_k = v_k`, then `u_(k+1) / v_(k+1)` is a continuous function on the
connected `[0,1]` with values in the (finite, hence discrete) set of `1024`-th roots of unity,
so it is constant; at `s = 1` it equals `1` by the junction `ℓ 1 - (k+1) = ℓ 0 - k` and
`ζ 1 / 1024^(k+1) = ζ 0 / 1024^k`. Apply `b.symm`.
-/

open Complex Filter Topology Set
open scoped ComplexConjugate

namespace Submission.Obl.root_essential_loop_component_classification

open LeanEval.ComplexAnalysis

variable {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ} {b : OpenPartialHomeomorph ℂ ℂ}

/-- The loop `τ ∘ ℓ`. -/
noncomputable def tauLoop (ℓ : C(unitInterval, ℂ)) : C(unitInterval, ℂ) :=
  ⟨fun s => tau (ℓ s), by unfold tau; fun_prop⟩

/-! ## Auxiliary lemmas -/

/-- A continuous logarithm of a nonvanishing continuous function on `[0,1]`. -/
theorem angle_exists_log_lift (u : C(unitInterval, ℂ)) (hu : ∀ s, u s ≠ 0) :
    ∃ L : C(unitInterval, ℂ), ∀ s, Complex.exp (L s) = u s := by
  let γ : C(unitInterval, {w : ℂ // w ≠ 0}) := ⟨fun s => ⟨u s, hu s⟩, by fun_prop⟩
  obtain ⟨Γ, hΓ, -⟩ := Complex.isCoveringMap_exp.exists_path_lifts γ (Complex.log (u 0))
    (by ext; simp [γ, Complex.exp_log (hu 0)])
  refine ⟨Γ, fun s => ?_⟩
  have := congrArg Subtype.val (congrFun hΓ s)
  simpa [γ] using this

/-- A continuous function on `[0,1]` whose values are `n`-th roots of unity is constant. -/
theorem angle_eq_of_pow_eq_one {w : unitInterval → ℂ} (hw : Continuous w) {n : ℕ}
    (hn : 0 < n) (h : ∀ s, w s ^ n = 1) (s t : unitInterval) : w s = w t := by
  have hT : IsDiscrete (↑(Polynomial.nthRootsFinset n (1 : ℂ)) : Set ℂ) :=
    (Finset.finite_toSet _).isDiscrete
  exact isPreconnected_univ.constant_of_mapsTo hT hw.continuousOn
    (fun x _ => by
      simp only [Finset.mem_coe]
      exact (Polynomial.mem_nthRootsFinset hn 1).mpr (h x))
    (mem_univ s) (mem_univ t)

theorem angle_re_sub_nat_lt {ξ : ℂ} (hξ : ξ.re < -R - 1) (k : ℕ) : (ξ - k).re < -R - 1 := by
  simp only [sub_re, natCast_re]
  linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]

/-- Backward translates of an escaping point (in the repelling coordinate) escape. -/
theorem angle_psi_sub_nat_not_mem (hRep : RepHyp c z Ψ R) {ξ : ℂ} (hξ : ξ.re < -R - 1)
    (hesc : Ψ ξ ∉ Kset c) (k : ℕ) : Ψ (ξ - k) ∉ Kset c := by
  induction k with
  | zero => simpa using hesc
  | succ k ih =>
    have h := iterate_ten_Ψ hRep (angle_re_sub_nat_lt hξ (k + 1))
    have he : ξ - ((k + 1 : ℕ) : ℂ) + 1 = ξ - k := by push_cast; ring
    rw [he] at h
    rw [← iterate_mem_Kset_iff c _ 10, h]
    exact ih

/-- `u_k = u_(k+1) ^ 1024` for `u_k = b (Ψ (ξ - k))`. -/
theorem angle_b_psi_sub_nat (hRep : RepHyp c z Ψ R) (hB : BoettcherHyp c b) {ξ : ℂ}
    (hξ : ξ.re < -R - 1) (hesc : Ψ ξ ∉ Kset c) (k : ℕ) :
    b (Ψ (ξ - k)) = (b (Ψ (ξ - ((k + 1 : ℕ) : ℂ)))) ^ 1024 := by
  have h := iterate_ten_Ψ hRep (angle_re_sub_nat_lt hξ (k + 1))
  have he : ξ - ((k + 1 : ℕ) : ℂ) + 1 = ξ - k := by push_cast; ring
  rw [he] at h
  rw [← h, b_iterate_ten hB (angle_psi_sub_nat_not_mem hRep hξ hesc (k + 1))]

theorem angle_continuous_b_psi (hRep : RepHyp c z Ψ R) (hB : BoettcherHyp c b)
    {γ : unitInterval → ℂ} (hγ : Continuous γ) (hre : ∀ s, (γ s).re < -R)
    (hesc : ∀ s, Ψ (γ s) ∉ Kset c) : Continuous (fun s => b (Ψ (γ s))) := by
  have h1 : ContinuousOn (fun w => b w) (Kset c)ᶜ := by
    rw [← source_eq hB]; exact b.continuousOn
  have h2 : Continuous (fun s => Ψ (γ s)) :=
    (continuousOn_Ψ hRep).comp_continuous hγ hre
  exact h1.comp_continuous h2 hesc

/-- The points `exp (2π i m/1023 + w/1024^k)` with `Re w > 0` lie in the target of `b`. -/
theorem angle_one_lt_norm_exp {w : ℂ} (hw : 0 < w.re) (m : ℤ) (k : ℕ) :
    1 < ‖Complex.exp (2 * (Real.pi : ℂ) * I * ((m : ℂ) / 1023) + w / 1024 ^ k)‖ := by
  rw [Complex.norm_exp, Real.one_lt_exp_iff]
  have h : (1024 : ℂ) ^ k = (((1024 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rfl
  have : (2 * (Real.pi : ℂ) * I * ((m : ℂ) / 1023) + w / 1024 ^ k).re = w.re / 1024 ^ k := by
    rw [h, add_re, Complex.div_ofReal_re]
    simp
  rw [this]
  positivity

/-! ## The angle of a loop -/

theorem exists_hasAngle (hRep : RepHyp c z Ψ R) (hB : BoettcherHyp c b)
    (ℓ : C(unitInterval, ℂ)) (h1 : ℓ 1 = ℓ 0 + 1)
    (hℓ : ∀ s, (ℓ s).re < -R - 1 ∧ Ψ (ℓ s) ∉ Kset c) :
    ∃ m : ℤ, HasAngle Ψ b ℓ m := by
  have hre : ∀ s (k : ℕ), (ℓ s - k).re < -R - 1 := fun s k => angle_re_sub_nat_lt (hℓ s).1 k
  have hesc : ∀ s (k : ℕ), Ψ (ℓ s - k) ∉ Kset c := fun s k =>
    angle_psi_sub_nat_not_mem hRep (hℓ s).1 (hℓ s).2 k
  have hpow : ∀ s (k : ℕ), b (Ψ (ℓ s - k)) = (b (Ψ (ℓ s - ((k + 1 : ℕ) : ℂ)))) ^ 1024 :=
    fun s k => angle_b_psi_sub_nat hRep hB (hℓ s).1 (hℓ s).2 k
  have hcont : ∀ k : ℕ, Continuous (fun s => b (Ψ (ℓ s - k))) := fun k =>
    angle_continuous_b_psi hRep hB (by fun_prop) (fun s => by linarith [hre s k])
      (fun s => hesc s k)
  have hjun : ∀ k : ℕ, ℓ 1 - ((k + 1 : ℕ) : ℂ) = ℓ 0 - k := by
    intro k; rw [h1]; push_cast; ring
  have hne : ∀ s, b (Ψ (ℓ s - ((0 : ℕ) : ℂ))) ≠ 0 := fun s => by
    have := one_lt_norm_b hB (hesc s 0)
    intro h; rw [h, norm_zero] at this; linarith
  -- a continuous logarithm of `u 0`
  obtain ⟨L, hL⟩ := angle_exists_log_lift ⟨fun s => b (Ψ (ℓ s - ((0 : ℕ) : ℂ))), hcont 0⟩ hne
  simp only [ContinuousMap.coe_mk] at hL
  -- the endpoint relation `exp (L 1) = exp (1024 L 0)`
  have hend : Complex.exp (L 1) = Complex.exp (1024 * L 0) := by
    rw [hL, hpow 1 0, hjun 0, ← hL]
    rw [show (1024 : ℂ) * L 0 = ((1024 : ℕ) : ℂ) * L 0 by norm_num, Complex.exp_nat_mul]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hend
  set ζ : C(unitInterval, ℂ) :=
    ⟨fun s => L s + 2 * (Real.pi : ℂ) * I * (n / 1023), by fun_prop⟩ with hζ
  have hζ1 : ζ 1 = 1024 * ζ 0 := by
    simp only [hζ, ContinuousMap.coe_mk]; rw [hn]; ring
  obtain ⟨V, hV⟩ : ∃ V : ℕ → unitInterval → ℂ, ∀ j s,
      V j s = 2 * (Real.pi : ℂ) * I * (((-n : ℤ) : ℂ) / 1023) + ζ s / 1024 ^ j :=
    ⟨_, fun _ _ => rfl⟩
  have hVrel : ∀ (j : ℕ) s, ((1024 : ℕ) : ℂ) * V (j + 1) s =
      V j s + ((-n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) := by
    intro j s
    rw [hV, hV, pow_succ]
    push_cast
    field_simp
    ring
  have hV1 : ∀ j : ℕ, V (j + 1) 1 = V j 0 := by
    intro j
    rw [hV, hV, hζ1, pow_succ]
    field_simp
  have hVc : ∀ j : ℕ, Continuous (V j) := by
    intro j
    have : V j = fun s => 2 * (Real.pi : ℂ) * I * (((-n : ℤ) : ℂ) / 1023) + ζ s / 1024 ^ j :=
      funext (hV j)
    rw [this]
    fun_prop
  -- the key claim: `u_k = v_k` for all `k`
  have key : ∀ (k : ℕ) (s : unitInterval), b (Ψ (ℓ s - k)) = Complex.exp (V k s) := by
    intro k
    induction k with
    | zero =>
      intro s
      rw [← hL s, hV]
      congr 1
      simp only [hζ, ContinuousMap.coe_mk]
      push_cast
      ring
    | succ k ih =>
      have hwc : Continuous (fun s => b (Ψ (ℓ s - ((k + 1 : ℕ) : ℂ))) /
          Complex.exp (V (k + 1) s)) :=
        (hcont (k + 1)).div (Complex.continuous_exp.comp (hVc (k + 1)))
          (fun s => Complex.exp_ne_zero _)
      have hw : ∀ s, (b (Ψ (ℓ s - ((k + 1 : ℕ) : ℂ))) / Complex.exp (V (k + 1) s)) ^ 1024
          = 1 := by
        intro s
        rw [div_pow, ← hpow s k, ih s, ← Complex.exp_nat_mul, hVrel k s, Complex.exp_add,
          Complex.exp_int_mul_two_pi_mul_I, mul_one, div_self (Complex.exp_ne_zero _)]
      have hw1 : b (Ψ (ℓ 1 - ((k + 1 : ℕ) : ℂ))) / Complex.exp (V (k + 1) 1) = 1 := by
        rw [hjun k, ih 0, hV1, div_self (Complex.exp_ne_zero _)]
      intro s
      have := angle_eq_of_pow_eq_one hwc (by norm_num) hw s 1
      rw [hw1, div_eq_one_iff_eq (Complex.exp_ne_zero _)] at this
      exact this
  refine ⟨-n, ζ, ?_, hζ1, ?_⟩
  · intro s
    have h := one_lt_norm_b hB (hesc s 0)
    rw [← hL s, Complex.norm_exp] at h
    have h' := Real.one_lt_exp_iff.mp h
    simp only [hζ, ContinuousMap.coe_mk]
    simpa using h'
  · intro s k
    rw [← hV, ← key k s, symm_b_apply hB (hesc s k)]

/-- The angle class is well defined modulo `1023`. -/
theorem hasAngle_unique (hB : BoettcherHyp c b) {ℓ : C(unitInterval, ℂ)} {m₁ m₂ : ℤ}
    (h₁ : HasAngle Ψ b ℓ m₁) (h₂ : HasAngle Ψ b ℓ m₂) : (m₁ : ZMod 1023) = m₂ := by
  obtain ⟨ζ₁, hpos₁, -, hζ₁⟩ := h₁
  obtain ⟨ζ₂, hpos₂, -, hζ₂⟩ := h₂
  have hT : ∀ (w : ℂ), 0 < w.re → ∀ (m : ℤ) (k : ℕ),
      Complex.exp (2 * (Real.pi : ℂ) * I * ((m : ℂ) / 1023) + w / 1024 ^ k) ∈ b.symm.source := by
    intro w hw m k
    rw [OpenPartialHomeomorph.symm_source, hB.2.1]
    exact angle_one_lt_norm_exp hw m k
  have hn : ∀ k : ℕ, ∃ n : ℤ, 2 * (Real.pi : ℂ) * I * ((m₁ : ℂ) / 1023) + ζ₁ 0 / 1024 ^ k =
      2 * (Real.pi : ℂ) * I * ((m₂ : ℂ) / 1023) + ζ₂ 0 / 1024 ^ k +
        n * (2 * (Real.pi : ℂ) * I) := by
    intro k
    apply Complex.exp_eq_exp_iff_exists_int.mp
    exact b.symm.injOn (hT _ (hpos₁ 0) m₁ k) (hT _ (hpos₂ 0) m₂ k)
      ((hζ₁ 0 k).symm.trans (hζ₂ 0 k))
  choose n hn using hn
  have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero]
  -- the integer `1023 n_0 - (m₁ - m₂)` is divisible by every power of `1024`
  have hE : ∀ k : ℕ, 1023 * n 0 - (m₁ - m₂) = 1024 ^ k * (1023 * n k - (m₁ - m₂)) := by
    intro k
    have h0 := hn 0
    have hk := hn k
    have h1024 : (1024 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    have hk1 : (ζ₁ 0 - ζ₂ 0) / 1024 ^ k = n k * (2 * (Real.pi : ℂ) * I) -
        2 * (Real.pi : ℂ) * I * ((m₁ : ℂ) / 1023) +
          2 * (Real.pi : ℂ) * I * ((m₂ : ℂ) / 1023) := by
      linear_combination hk
    rw [div_eq_iff h1024] at hk1
    have : ((1023 * n 0 - (m₁ - m₂) : ℤ) : ℂ) =
        ((1024 ^ k * (1023 * n k - (m₁ - m₂)) : ℤ) : ℂ) := by
      push_cast
      apply mul_left_cancel₀ hpi
      linear_combination (-1023) * h0 + 1023 * hk1
    exact_mod_cast this
  have hE0 : 1023 * n 0 - (m₁ - m₂) = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (d := 1024 ^ (1023 * n 0 - (m₁ - m₂)).natAbs) ⟨_, hE _⟩
    rw [Int.natAbs_pow]
    exact Nat.lt_pow_self (by norm_num)
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  exact ⟨-n 0, by push_cast; linarith⟩

theorem hasAngle_of_modEq {ℓ : C(unitInterval, ℂ)} {m₁ m₂ : ℤ} (h₁ : HasAngle Ψ b ℓ m₁)
    (h : (m₁ : ZMod 1023) = m₂) : HasAngle Ψ b ℓ m₂ := by
  obtain ⟨ζ, hpos, h1, hζ⟩ := h₁
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub m₁ m₂ 1023).mp h
  refine ⟨ζ, hpos, h1, fun s k => ?_⟩
  rw [hζ s k]
  congr 1
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨-t, ?_⟩
  have ht' : m₂ = m₁ + 1023 * t := by push_cast at ht; linarith
  rw [ht']
  push_cast
  ring

/-- The half-return acts on angles by `θ ↦ -32 θ`. -/
theorem hasAngle_tauLoop (hRep : RepHyp c z Ψ R) (hB : BoettcherHyp c b)
    {ℓ : C(unitInterval, ℂ)} (hℓ : ∀ s, (ℓ s).re < -R - 1) {m : ℤ}
    (h : HasAngle Ψ b ℓ m) : HasAngle Ψ b (tauLoop ℓ) (-32 * m) := by
  obtain ⟨ζ, hpos, h1, hζ⟩ := h
  refine ⟨⟨fun s => 32 * conj (ζ s), by fun_prop⟩, ?_, ?_, ?_⟩
  · intro s
    simp only [ContinuousMap.coe_mk]
    simp [hpos s]
  · simp only [ContinuousMap.coe_mk, h1, map_mul]
    rw [map_ofNat]
    ring
  · intro s k
    have hξ : (ℓ s - k).re < -R - 1 := angle_re_sub_nat_lt (hℓ s) k
    have e1 : tauLoop ℓ s - k = conj (ℓ s - k) + 1 / 2 := by
      simp only [tauLoop, tau, ContinuousMap.coe_mk, map_sub, map_natCast]; ring
    rw [e1, ← hRep.2.2.1 _ hξ, hζ s k]
    have hAre := angle_one_lt_norm_exp (hpos s) m k
    have hw := symm_not_mem_Kset hB hAre
    have hw5 : (Tantibar c)^[5] (b.symm (Complex.exp
        (2 * (Real.pi : ℂ) * I * ((m : ℂ) / 1023) + ζ s / 1024 ^ k))) ∉ Kset c := by
      exact (iterate_mem_Kset_iff c _ 5).not.mpr hw
    rw [← symm_b_apply hB hw5, b_iterate_five hB hw, b_symm_apply hB hAre]
    refine congrArg (fun u => b.symm u) ?_
    rw [← Complex.exp_conj, ← Complex.exp_nat_mul]
    refine congrArg Complex.exp ?_
    simp only [ContinuousMap.coe_mk, map_add, map_mul, map_div₀, map_pow, Complex.conj_ofReal,
      Complex.conj_I, map_ofNat, map_intCast]
    push_cast
    ring

end Submission.Obl.root_essential_loop_component_classification
