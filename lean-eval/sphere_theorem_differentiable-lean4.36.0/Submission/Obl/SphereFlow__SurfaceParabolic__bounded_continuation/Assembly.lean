import Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation.Global
import Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation.Interior
import Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation.Glue
import Submission.Obl.SphereFlow__SurfaceParabolic__maximal_lifetime
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time

/-!
# Assembly: continuation of a bounded solution past its finite lifetime

Steps, for a solution `w` on `[0, T)` with `|w| ≤ C`:

1. `global_bounds`: `|dw|²` and `Δw` are bounded on `[T/2, T) × M` (in every chart).
2. `interior_estimates` on a chart ball around every point of `M`: all spatial derivatives are
   bounded on `[T/2, T)` (the gradient bound comes from the bound on `gradSq` and the uniform
   positivity of the inverse metric on a compact ball, `asm_uniform_pos`, `asm_fderiv_bound`).
3. `terminal_limit`: `w(t) → ψ` as `t → T⁻` with all spatial jets; `ψ` is smooth on `M`
   (`asm_local_terminal`, then `ψ` is read off pointwise).
4. `short_time` (o071) with initial profile `ψ`: a solution `u` on `[0, τ)`, smooth up to `0`.
5. `v := w` on `[0, T)`, `v := u(· - T)` on `[T, T + τ)`. In each chart, `jet_representation`
   on both sides and the continuity of spatial jets across `t = T` (`terminal_limit`,
   `jet_continuousOn_of_within`) let `glue_contDiffOn` give smoothness across `t = T`
   (`asm_glue_chart`).
6. `v` solves the equation on `(0, T + τ)` (at `t = T` by continuity of the right-hand side,
   `asm_pde_at`) and agrees with `w` on `[0, T)` (`asm_extend`).
-/

open Set Filter Topology Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation

open Submission.Obl.SphereFlow__SurfaceParabolic__maximal_lifetime

/-! ### One-variable calculus -/

/-- A derivative on a punctured neighbourhood extends to the puncture when the function and the
candidate derivative are continuous there. -/
theorem asm_hasDerivAt_of_punctured {f g : ℝ → ℝ} {x ε : ℝ} (hε : 0 < ε)
    (f_diff : ∀ y, y ≠ x → |y - x| < ε → HasDerivAt f (g y) y) (hf : ContinuousAt f x)
    (hg : ContinuousAt g x) : HasDerivAt f (g x) x := by
  have hR : ∀ y ∈ Ioo x (x + ε), HasDerivAt f (g y) y := fun y hy =>
    f_diff y (ne_of_gt hy.1) (by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2])
  have hL : ∀ y ∈ Ioo (x - ε) x, HasDerivAt f (g y) y := fun y hy =>
    f_diff y (ne_of_lt hy.2) (by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2])
  have A : HasDerivWithinAt f (g x) (Ici x) x := by
    have diff : DifferentiableOn ℝ f (Ioo x (x + ε)) := fun y hy =>
      (hR y hy).differentiableAt.differentiableWithinAt
    apply hasDerivWithinAt_Ici_of_tendsto_deriv diff hf.continuousWithinAt
      (Ioo_mem_nhdsGT (by linarith))
    have : Tendsto g (𝓝[>] x) (𝓝 (g x)) := tendsto_inf_left hg
    apply this.congr'
    filter_upwards [Ioo_mem_nhdsGT (show x < x + ε by linarith)] with y hy
    exact (hR y hy).deriv.symm
  have B : HasDerivWithinAt f (g x) (Iic x) x := by
    have diff : DifferentiableOn ℝ f (Ioo (x - ε) x) := fun y hy =>
      (hL y hy).differentiableAt.differentiableWithinAt
    apply hasDerivWithinAt_Iic_of_tendsto_deriv diff hf.continuousWithinAt
      (Ioo_mem_nhdsLT (by linarith))
    have : Tendsto g (𝓝[<] x) (𝓝 (g x)) := tendsto_inf_left hg
    apply this.congr'
    filter_upwards [Ioo_mem_nhdsLT (show x - ε < x by linarith)] with y hy
    exact (hL y hy).deriv.symm
  simpa using B.union A

/-! ### Chart lemmas -/

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Uniform positivity of the inverse metric on a compact subset. -/
theorem asm_uniform_pos {b : Module.Basis (Fin 2) ℝ E} {P : Fin 2 → Fin 2 → E → ℝ}
    {Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ} {Ω : Set E} (hc : CoeffHyp b P Γ Ω) {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ l : ℝ, 0 < l ∧ ∀ z ∈ K, ∀ ξ : Fin 2 → ℝ, l * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, P i j z * ξ i * ξ j := by
  let Q : E × (Fin 2 → ℝ) → ℝ := fun p => ∑ i, ∑ j, P i j p.1 * p.2 i * p.2 j
  have hQc : ContinuousOn Q (K ×ˢ Metric.sphere (0 : Fin 2 → ℝ) 1) := by
    have hP : ∀ i j, ContinuousOn (fun p : E × (Fin 2 → ℝ) => P i j p.1)
        (K ×ˢ Metric.sphere (0 : Fin 2 → ℝ) 1) := fun i j =>
      ((hc.P_smooth i j).continuousOn.mono hKΩ).comp continuous_fst.continuousOn
        (fun p hp => hp.1)
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    exact ((hP i j).mul ((continuous_apply i).comp continuous_snd).continuousOn).mul
      ((continuous_apply j).comp continuous_snd).continuousOn
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · exact ⟨1, one_pos, by simp [hKe]⟩
  have hsph : (Metric.sphere (0 : Fin 2 → ℝ) 1).Nonempty := by
    refine ⟨fun _ => 1, ?_⟩
    simp
  obtain ⟨p₀, hp₀, hmin⟩ := (hK.prod (isCompact_sphere (0 : Fin 2 → ℝ) 1)).exists_isMinOn
    (hKne.prod hsph) hQc
  have hp₀ne : p₀.2 ≠ 0 := by
    intro h
    have := hp₀.2
    rw [h, mem_sphere_iff_norm, sub_zero, norm_zero] at this
    exact zero_ne_one this
  have hl : 0 < Q p₀ := hc.P_pos p₀.1 (hKΩ hp₀.1) p₀.2 hp₀ne
  refine ⟨Q p₀, hl, fun z hz ξ => ?_⟩
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  set η : Fin 2 → ℝ := ‖ξ‖⁻¹ • ξ with hη
  have hηs : η ∈ Metric.sphere (0 : Fin 2 → ℝ) 1 := by
    rw [mem_sphere_iff_norm, sub_zero, hη, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hn.ne']
  have h1 := hmin (show (z, η) ∈ K ×ˢ Metric.sphere (0 : Fin 2 → ℝ) 1 from ⟨hz, hηs⟩)
  have hξη : ξ = ‖ξ‖ • η := by
    rw [hη, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hQ : ∑ i, ∑ j, P i j z * ξ i * ξ j = ‖ξ‖ ^ 2 * Q (z, η) := by
    simp only [Q]
    conv_lhs => rw [hξη]
    simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
    ring
  rw [hQ]
  have : Q p₀ ≤ Q (z, η) := h1
  nlinarith [sq_nonneg ‖ξ‖]

omit [FiniteDimensional ℝ E] in
/-- A bound on `gradSq` gives a bound on the derivative where the inverse metric is uniformly
positive. -/
theorem asm_fderiv_bound (b : Module.Basis (Fin 2) ℝ E) :
    ∃ Cb : ℝ, 0 < Cb ∧ ∀ (P : Fin 2 → Fin 2 → E → ℝ) (f : E → ℝ) (z : E) (l P₁ : ℝ), 0 < l →
      (∀ ξ : Fin 2 → ℝ, l * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, P i j z * ξ i * ξ j) →
      gradSq b P f z ≤ P₁ → ‖fderiv ℝ f z‖ ≤ Cb * Real.sqrt (P₁ / l) := by
  obtain ⟨Cb, hCb, hb⟩ := b.exists_opNorm_le (F := ℝ)
  refine ⟨Cb, hCb, fun P f z l P₁ hl hpos hg => ?_⟩
  set ξ : Fin 2 → ℝ := fun i => fderiv ℝ f z (b i) with hξ
  have hgs : gradSq b P f z = ∑ i, ∑ j, P i j z * ξ i * ξ j := rfl
  have h1 : l * ‖ξ‖ ^ 2 ≤ P₁ := (hpos ξ).trans (hgs ▸ hg)
  have h2 : ‖ξ‖ ^ 2 ≤ P₁ / l := by
    rw [le_div_iff₀ hl]; linarith
  apply hb (Real.sqrt_nonneg _)
  intro i
  have h3 : ‖ξ i‖ ≤ ‖ξ‖ := norm_le_pi_norm ξ i
  have h4 : (ξ i) ^ 2 ≤ P₁ / l := by
    have : ‖ξ i‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by gcongr
    rw [Real.norm_eq_abs, sq_abs] at this
    linarith
  rw [Real.norm_eq_abs]
  exact Real.abs_le_sqrt h4

omit [FiniteDimensional ℝ E] in
/-- Time translation of a chart solution. -/
theorem asm_chartSol_shift {b : Module.Basis (Fin 2) ℝ E} {P : Fin 2 → Fin 2 → E → ℝ}
    {Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ} {κ : E → ℝ} {k : ℝ} {Ω : Set E} {a T c : ℝ}
    {W : ℝ → E → ℝ} (hW : ChartSol b P Γ κ k Ω a T W) :
    ChartSol b P Γ κ k Ω (a + c) (T + c) (fun t z => W (t - c) z) := by
  refine ⟨?_, ?_⟩
  · have hmap : ContDiff ℝ ∞ (fun q : ℝ × E => (q.1 - c, q.2)) :=
      (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
    exact hW.1.comp hmap.contDiffOn
      (fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩)
  · intro t ht z hz
    have h := hW.2 (t - c) ⟨by linarith [ht.1], by linarith [ht.2]⟩ z hz
    have h' := h.comp t ((hasDerivAt_id t).sub_const c)
    simpa only [Function.comp_def, id_eq, mul_one] using h'

/-- Spatial jets of a function smooth on `[c, c + τ) × Ω` are continuous there. -/
theorem asm_jet_continuousOn_shift {W : ℝ → E → ℝ} {c τ : ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hW : ContDiffOn ℝ ∞ (fun q : ℝ × E => W q.1 q.2) (Ico c (c + τ) ×ˢ Ω)) (r : ℕ) :
    ContinuousOn (fun q : ℝ × E => jet r (W q.1) q.2) (Ico c (c + τ) ×ˢ Ω) := by
  have hmap : ContDiff ℝ ∞ (fun q : ℝ × E => (q.1 + c, q.2)) :=
    (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  have hu : ContDiffOn ℝ ∞ (fun q : ℝ × E => W (q.1 + c) q.2) (Ico 0 τ ×ˢ Ω) :=
    hW.comp hmap.contDiffOn
      (fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩)
  have h := jet_continuousOn_of_within (u := fun s z => W (s + c) z) hΩ hu r
  have hmap2 : Continuous (fun q : ℝ × E => (q.1 - c, q.2)) := by fun_prop
  have hmaps : MapsTo (fun q : ℝ × E => (q.1 - c, q.2)) (Ico c (c + τ) ×ˢ Ω) (Ico 0 τ ×ˢ Ω) :=
    fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩
  have h2 := h.comp hmap2.continuousOn hmaps
  refine h2.congr (fun q _ => ?_)
  simp only [Function.comp_def, sub_add_cancel]

omit [FiniteDimensional ℝ E] in
/-- The operator `lapOp` through the second and first iterated derivatives. -/
theorem asm_lapOp_eq (b : Module.Basis (Fin 2) ℝ E) (P : Fin 2 → Fin 2 → E → ℝ)
    (Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ) {f : E → ℝ} {z : E} (hf : ContDiffAt ℝ 2 f z) :
    lapOp b P Γ f z = ∑ i, ∑ j, P i j z * (iteratedFDeriv ℝ 2 f z ![b i, b j] -
      ∑ k, Γ i j k z * iteratedFDeriv ℝ 1 f z ![b k]) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2 : ∀ u v : E, dd (dd f v) u z = iteratedFDeriv ℝ 2 f z ![u, v] := by
    intro u v
    rw [iteratedFDeriv_two_apply]
    show fderiv ℝ (fun y => fderiv ℝ f y v) z u = _
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  have h1 : ∀ v : E, dd f v z = iteratedFDeriv ℝ 1 f z ![v] := by
    intro v
    rw [iteratedFDeriv_one_apply]
    rfl
  simp only [lapOp, h2, h1]

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 20000000 in
/-- Continuity in time of `lapOp` of the slices of a smooth function, given continuity of the
spatial iterated derivatives. -/
theorem asm_lapOp_continuousAt (b : Module.Basis (Fin 2) ℝ E) (P : Fin 2 → Fin 2 → E → ℝ)
    (Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ) {V : ℝ → E → ℝ} {S : Set (ℝ × E)} (hS : IsOpen S)
    {t₀ : ℝ} {z₀ : E} (h₀ : (t₀, z₀) ∈ S)
    (hV : ContDiffOn ℝ ∞ (fun q : ℝ × E => V q.1 q.2) S)
    (hI : ∀ i : ℕ, ContinuousOn (fun q : ℝ × E => iteratedFDeriv ℝ i (V q.1) q.2) S) :
    ContinuousAt (fun t => lapOp b P Γ (V t) z₀) t₀ := by
  have hcont : Continuous (fun t : ℝ => ((t, z₀) : ℝ × E)) := by fun_prop
  have hev : ∀ᶠ t in 𝓝 t₀, ((t, z₀) : ℝ × E) ∈ S :=
    hcont.continuousAt.preimage_mem_nhds (hS.mem_nhds h₀)
  have heq : (fun t => lapOp b P Γ (V t) z₀) =ᶠ[𝓝 t₀] fun t => ∑ i, ∑ j, P i j z₀ *
      (iteratedFDeriv ℝ 2 (V t) z₀ ![b i, b j] -
        ∑ k, Γ i j k z₀ * iteratedFDeriv ℝ 1 (V t) z₀ ![b k]) := by
    filter_upwards [hev] with t ht
    apply asm_lapOp_eq
    have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × E => V q.1 q.2) (t, z₀) :=
      hV.contDiffAt (hS.mem_nhds ht)
    have h2 : ContDiffAt ℝ ∞ (fun z : E => ((t, z) : ℝ × E)) z₀ :=
      (contDiff_const.prodMk contDiff_id).contDiffAt
    exact (h1.comp z₀ h2).of_le (by simp)
  refine ContinuousAt.congr ?_ heq.symm
  have hc : ∀ i (m : Fin i → E), ContinuousAt (fun t => iteratedFDeriv ℝ i (V t) z₀ m) t₀ := by
    intro i m
    have hJ : ContinuousAt (fun q : ℝ × E => iteratedFDeriv ℝ i (V q.1) q.2) (t₀, z₀) :=
      (hI i).continuousAt (hS.mem_nhds h₀)
    exact (continuous_eval_const m).continuousAt.comp
      (hJ.comp (f := fun t : ℝ => ((t, z₀) : ℝ × E)) (x := t₀) hcont.continuousAt)
  simp only [Fin.sum_univ_two]
  have c2 := fun m => hc 2 m
  have c1 := fun m => hc 1 m
  fun_prop

/-- Gluing in a chart: a chart solution on `(0, T)` followed by the time translate of a chart
solution on `(0, τ)` that is smooth up to time `0` and starts from the terminal profile of the
first one, is smooth across `t = T`, with continuous spatial derivatives. -/
theorem asm_glue_chart {b : Module.Basis (Fin 2) ℝ E} {P : Fin 2 → Fin 2 → E → ℝ}
    {Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ} {Ω : Set E} (hc : CoeffHyp b P Γ Ω)
    {κ : E → ℝ} (hκ : ContDiffOn ℝ ∞ κ Ω) {k T τ ε : ℝ} (hε : 0 < ε) (hεT : ε < T)
    (hετ : ε ≤ τ) {W U V : ℝ → E → ℝ} (hW : ChartSol b P Γ κ k Ω 0 T W)
    (hU : ChartSol b P Γ κ k Ω 0 τ U)
    (hUs : ContDiffOn ℝ ∞ (fun q : ℝ × E => U q.1 q.2) (Ico 0 τ ×ˢ Ω))
    (hVl : ∀ t, t < T → V t = W t) (hVr : ∀ t, T ≤ t → V t = U (t - T))
    {B : Set E} (hB : IsOpen B) (hBc : Convex ℝ B) (hBΩ : B ⊆ Ω) {ψ₀ : E → ℝ}
    (hψ₀ : ∀ z ∈ B, U 0 z = ψ₀ z)
    (hlim : ∀ r : ℕ, ∀ z ∈ B, Tendsto (fun q : ℝ × E => jet r (W q.1) q.2)
      (𝓝[Iio T ×ˢ univ] (T, z)) (𝓝 (jet r ψ₀ z))) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E => V q.1 q.2) (Ioo (T - ε) (T + ε) ×ˢ B) ∧
      ∀ i : ℕ, ContinuousOn (fun q : ℝ × E => iteratedFDeriv ℝ i (V q.1) q.2)
        (Ioo (T - ε) (T + ε) ×ˢ B) := by
  set S := Ioo (T - ε) (T + ε) ×ˢ B with hS
  -- smoothness on the closed-open halves
  have hVsl : ContDiffOn ℝ ∞ (fun q : ℝ × E => V q.1 q.2) (Ico (T - ε) T ×ˢ B) := by
    refine (hW.1.mono ?_).congr ?_
    · intro q hq
      exact ⟨⟨by linarith [hq.1.1], hq.1.2⟩, hBΩ hq.2⟩
    · intro q hq
      simp only [hVl q.1 hq.1.2]
  have hVsr : ContDiffOn ℝ ∞ (fun q : ℝ × E => V q.1 q.2) (Ico T (T + ε) ×ˢ B) := by
    have hmap : ContDiff ℝ ∞ (fun q : ℝ × E => (q.1 - T, q.2)) :=
      (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
    have hmaps : MapsTo (fun q : ℝ × E => (q.1 - T, q.2)) (Ico T (T + ε) ×ˢ B)
        (Ico 0 τ ×ˢ Ω) :=
      fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hBΩ hq.2⟩
    refine (hUs.comp hmap.contDiffOn hmaps).congr ?_
    intro q hq
    simp only [Function.comp_def, hVr q.1 hq.1.1]
  -- continuity of the spatial jets on the closed-open halves
  have hJl : ∀ r : ℕ, ContinuousOn (fun q : ℝ × E => jet r (V q.1) q.2)
      (Ico (T - ε) T ×ˢ B) := by
    intro r
    have h := asm_jet_continuousOn_shift (W := V) (c := T - ε) (τ := ε) hB
      (by simpa only [sub_add_cancel] using hVsl) r
    simpa only [sub_add_cancel] using h
  have hJr : ∀ r : ℕ, ContinuousOn (fun q : ℝ × E => jet r (V q.1) q.2)
      (Ico T (T + ε) ×ˢ B) := fun r => asm_jet_continuousOn_shift hB hVsr r
  -- the value at `T`
  have hVT : ∀ z ∈ B, ∀ r : ℕ, jet r (V T) z = jet r ψ₀ z := by
    intro z hz r
    have heq : V T =ᶠ[𝓝 z] ψ₀ := by
      filter_upwards [hB.mem_nhds hz] with z' hz'
      rw [hVr T le_rfl, sub_self]
      exact hψ₀ z' hz'
    funext i
    exact (heq.iteratedFDeriv ℝ i).eq_of_nhds
  -- continuity of the spatial jets across `T`
  have hJ : ∀ r : ℕ, ContinuousOn (fun q : ℝ × E => jet r (V q.1) q.2) S := by
    intro r q hq
    rcases lt_trichotomy q.1 T with h | h | h
    · have hnhds : Ico (T - ε) T ×ˢ B ∈ 𝓝 q := by
        apply mem_of_superset ((isOpen_Ioo.prod hB).mem_nhds ⟨⟨hq.1.1, h⟩, hq.2⟩)
        exact prod_mono Ioo_subset_Ico_self subset_rfl
      exact ((hJl r).continuousAt hnhds).continuousWithinAt
    · have hq' : q = (T, q.2) := Prod.ext h rfl
      rw [hq']
      have hR : ContinuousWithinAt (fun q : ℝ × E => jet r (V q.1) q.2)
          (Ico T (T + ε) ×ˢ B) (T, q.2) :=
        hJr r _ ⟨⟨le_rfl, by linarith⟩, hq.2⟩
      have hL : ContinuousWithinAt (fun q : ℝ × E => jet r (V q.1) q.2)
          (Ioo (T - ε) T ×ˢ B) (T, q.2) := by
        show Tendsto (fun q : ℝ × E => jet r (V q.1) q.2) _ (𝓝 (jet r (V T) q.2))
        rw [hVT q.2 hq.2 r]
        have hsub : Ioo (T - ε) T ×ˢ B ⊆ Iio T ×ˢ (univ : Set E) :=
          prod_mono (fun s hs => hs.2) (subset_univ B)
        refine ((hlim r q.2 hq.2).mono_left (nhdsWithin_mono _ hsub)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with p hp
        rw [hVl p.1 hp.1.2]
      refine (hL.union hR).mono ?_
      intro p hp
      rcases lt_or_ge p.1 T with h' | h'
      · exact Or.inl ⟨⟨hp.1.1, h'⟩, hp.2⟩
      · exact Or.inr ⟨⟨h', hp.1.2⟩, hp.2⟩
    · have hnhds : Ico T (T + ε) ×ˢ B ∈ 𝓝 q := by
        apply mem_of_superset ((isOpen_Ioo.prod hB).mem_nhds ⟨⟨h, hq.1.2⟩, hq.2⟩)
        exact prod_mono Ioo_subset_Ico_self subset_rfl
      exact ((hJr r).continuousAt hnhds).continuousWithinAt
  -- continuity of the iterated spatial derivatives
  have hI : ∀ i : ℕ, ContinuousOn (fun q : ℝ × E => iteratedFDeriv ℝ i (V q.1) q.2) S :=
    fun i => (continuous_apply (Fin.last i)).comp_continuousOn (hJ i)
  have hf : ContinuousOn (fun q : ℝ × E => V q.1 q.2) S := by
    have h := (continuousMultilinearCurryFin0 ℝ E ℝ).continuous.comp_continuousOn (hI 0)
    exact h.congr (fun q _ => rfl)
  -- the derivatives of every order through the jets
  have hg : ∀ n : ℕ, ∃ g : ℝ × E → ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ × E) ℝ,
      ContinuousOn g S ∧
        ∀ q ∈ S, q.1 ≠ T → iteratedFDeriv ℝ n (fun q : ℝ × E => V q.1 q.2) q = g q := by
    intro n
    obtain ⟨r, Ψ, hΨ, hrep⟩ := jet_representation hc hκ k n
    refine ⟨fun q => Ψ q.2 (jet r (V q.1) q.2), ?_, ?_⟩
    · have h1 : ContinuousOn (fun q : ℝ × E => (q.2, jet r (V q.1) q.2)) S :=
        continuous_snd.continuousOn.prodMk (hJ r)
      exact hΨ.continuousOn.comp h1 (fun q hq => ⟨hBΩ hq.2, mem_univ _⟩)
    · rintro ⟨t, z⟩ hq hne
      rcases lt_or_gt_of_ne hne with h | h
      · have heq : (fun q : ℝ × E => V q.1 q.2) =ᶠ[𝓝 (t, z)]
            (fun q : ℝ × E => W q.1 q.2) := by
          filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds
            (show (t, z) ∈ Prod.fst ⁻¹' Iio T from h)] with p hp
          rw [hVl p.1 hp]
        have h2 := hrep 0 T W hW t ⟨by linarith [hq.1.1], h⟩ z (hBΩ hq.2)
        rw [(heq.iteratedFDeriv ℝ n).eq_of_nhds, h2]
        simp only [hVl t h]
      · have hU' := asm_chartSol_shift (c := T) hU
        have heq : (fun q : ℝ × E => V q.1 q.2) =ᶠ[𝓝 (t, z)]
            (fun q : ℝ × E => U (q.1 - T) q.2) := by
          filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds
            (show (t, z) ∈ Prod.fst ⁻¹' Ioi T from h)] with p hp
          rw [hVr p.1 (le_of_lt hp)]
        have h2 := hrep (0 + T) (τ + T) _ hU' t ⟨by linarith, by linarith [hq.1.2]⟩ z
          (hBΩ hq.2)
        rw [(heq.iteratedFDeriv ℝ n).eq_of_nhds]
        refine h2.trans ?_
        simp only [hVr t h.le]
  refine ⟨glue_contDiffOn hB hBc hf
    (hVsl.mono (prod_mono Ioo_subset_Ico_self subset_rfl))
    (hVsr.mono (prod_mono Ioo_subset_Ico_self subset_rfl)) hg, hI⟩

/-- Near every point of the chart domain, the interior estimates and the terminal limit give a
smooth terminal profile with convergence of all spatial jets. -/
theorem asm_local_terminal {b : Module.Basis (Fin 2) ℝ E} {P : Fin 2 → Fin 2 → E → ℝ}
    {Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ} {Ω : Set E} (hc : CoeffHyp b P Γ Ω)
    {κ : E → ℝ} (hκ : ContDiffOn ℝ ∞ κ Ω) {k T : ℝ} (hT : 0 < T) {W : ℝ → E → ℝ}
    (hW : ChartSol b P Γ κ k Ω 0 T W) {z₀ : E} (hz₀ : z₀ ∈ Ω) {C P₁ Λ : ℝ}
    (hC : ∀ t ∈ Ico (T / 2) T, ∀ z ∈ Ω, |W t z| ≤ C)
    (hP : ∀ t ∈ Ico (T / 2) T, ∀ z ∈ Ω,
      gradSq b P (W t) z ≤ P₁ ∧ |lapOp b P Γ (W t) z| ≤ Λ) :
    ∃ R : ℝ, 0 < R ∧ ∃ ψ₀ : E → ℝ, Metric.ball z₀ R ⊆ Ω ∧
      ContDiffOn ℝ ∞ ψ₀ (Metric.ball z₀ R) ∧
      (∀ z ∈ Metric.ball z₀ R, Tendsto (fun t => W t z) (𝓝[<] T) (𝓝 (ψ₀ z))) ∧
      ∀ r : ℕ, ∀ z ∈ Metric.ball z₀ R, Tendsto (fun q : ℝ × E => jet r (W q.1) q.2)
        (𝓝[Iio T ×ˢ univ] (T, z)) (𝓝 (jet r ψ₀ z)) := by
  obtain ⟨R₀, hR₀, hball⟩ := Metric.isOpen_iff.mp hc.isOpen z₀ hz₀
  have hRpos : 0 < R₀ / 2 := by positivity
  have hcb : Metric.closedBall z₀ (R₀ / 2) ⊆ Ω :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨l, hl, hpos⟩ := asm_uniform_pos hc (isCompact_closedBall z₀ (R₀ / 2)) hcb
  obtain ⟨Cb, -, hfb⟩ := asm_fderiv_bound (E := E) b
  have h1 : ∀ t ∈ Ico (T / 2) T, ∀ z ∈ Metric.closedBall z₀ (R₀ / 2),
      ‖fderiv ℝ (W t) z‖ ≤ Cb * Real.sqrt (P₁ / l) :=
    fun t ht z hz => hfb P (W t) z l P₁ hl (hpos z hz) (hP t ht z (hcb hz)).1
  have hbd := interior_estimates hc hκ (half_pos hT) (half_lt_self hT) hW hRpos hcb
    (fun t ht z hz => hC t ht z (hcb hz)) h1 (fun t ht z hz => (hP t ht z (hcb hz)).2)
  have hcb2 : Metric.closedBall z₀ (R₀ / 2 / 2) ⊆ Ω :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hcb
  obtain ⟨ψ₀, hψ₀, hlim0, hlim⟩ :=
    terminal_limit hc hκ (half_pos hT) (half_lt_self hT) hW (half_pos hRpos) hcb2 hbd
  exact ⟨R₀ / 2 / 2, half_pos hRpos, ψ₀, Metric.ball_subset_closedBall.trans hcb2, hψ₀,
    hlim0, hlim⟩

end Chart

/-! ### Manifold lemmas -/

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space M] in
/-- A function smooth on a time slab of `ℝ × M`, read in a chart, is smooth on the slab times the
chart target. -/
theorem asm_contDiffOn_chart {f : ℝ × M → ℝ} {A : Set ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ f {p | p.1 ∈ A}) (y : M) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E => f (q.1, (extChartAt I y).symm q.2))
      (A ×ˢ (extChartAt I y).target) := by
  have hφ : ContMDiffOn 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod I) ∞
      (fun q : ℝ × E => (q.1, (extChartAt I y).symm q.2)) (A ×ˢ (extChartAt I y).target) := by
    refine (contDiff_fst.contMDiff.contMDiffOn).prodMk ?_
    exact (contMDiffOn_extChartAt_symm y).comp contDiff_snd.contMDiff.contMDiffOn
      (fun q hq => hq.2)
  exact (hf.comp hφ (fun q hq => hq.1)).contDiffOn

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M] in
/-- Smoothness read in a chart near `(t, y)` gives smoothness at `(t, y)`. -/
theorem asm_contMDiffAt_of_chart {f : ℝ × M → ℝ} (y : M) {t : ℝ} {S : Set (ℝ × E)}
    (hS : S ∈ 𝓝 (t, extChartAt I y y))
    (hF : ContDiffOn ℝ ∞ (fun q : ℝ × E => f (q.1, (extChartAt I y).symm q.2)) S) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ f (t, y) := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × E => f (q.1, (extChartAt I y).symm q.2)) (t, extChartAt I y y) :=
    (hF.contDiffAt hS).contMDiffAt
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × E) ∞
      (fun p : ℝ × M => (p.1, extChartAt I y p.2)) (t, y) := by
    refine ContMDiffAt.prodMk_space ?_ ?_
    · exact contMDiffAt_fst
    · exact contMDiffAt_extChartAt.comp (t, y) contMDiffAt_snd
  have h3 := h1.comp (t, y) h2
  apply h3.congr_of_eventuallyEq
  have hsrc : {p : ℝ × M | p.2 ∈ (extChartAt I y).source} ∈ 𝓝 (t, y) :=
    ((isOpen_extChartAt_source y).preimage continuous_snd).mem_nhds (mem_extChartAt_source y)
  filter_upwards [hsrc] with p hp
  simp only [Function.comp, (extChartAt I y).left_inv hp]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M] in
/-- A time slice of a function smooth on a set containing the whole slice is smooth. -/
theorem asm_slice {f : ℝ → M → ℝ} {A : Set (ℝ × M)}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => f p.1 p.2) A) {s : ℝ}
    (hs : ∀ y, (s, y) ∈ A) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f s) :=
  hf.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) hs

/-- The equation at the gluing time: the time derivative exists by continuity of the right-hand
side, which is continuous in time since it is a chart operator of a smooth function. -/
theorem asm_pde_at (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : cov.ContMDiffCovariantDerivative ∞) (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g₀) cov) (k : ℝ) {v : ℝ → M → ℝ} {T ε ρ : ℝ} (hε : 0 < ε)
    (hρ : 0 < ρ) (x : M)
    (hslice : ∀ s, |s - T| < ε → ContMDiff I 𝓘(ℝ, ℝ) ∞ (v s))
    (hsmooth : ContDiffOn ℝ ∞ (fun q : ℝ × E => v q.1 ((extChartAt I x).symm q.2))
      (Ioo (T - ε) (T + ε) ×ˢ Metric.ball (extChartAt I x x) ρ))
    (hI : ∀ i : ℕ, ContinuousOn (fun q : ℝ × E =>
      iteratedFDeriv ℝ i (fun z => v q.1 ((extChartAt I x).symm z)) q.2)
      (Ioo (T - ε) (T + ε) ×ˢ Metric.ball (extChartAt I x x) ρ))
    (X Y : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun x : M => TotalSpace.mk' E x (X x)))
    (hY : ContMDiff I I.tangent ∞ (fun x : M => TotalSpace.mk' E x (Y x)))
    (hXX : g₀.inner x (X x) (X x) = 1) (hYY : g₀.inner x (Y x) (Y x) = 1)
    (hXY : g₀.inner x (X x) (Y x) = 0)
    (hd : ∀ s, s ≠ T → |s - T| < ε → HasDerivAt (fun s : ℝ => v s x)
      (k + Real.exp (-2 * v s x) *
        (((mvfderiv I (fun y : M => mvfderiv I (v s) y (X y)) x (X x)
            - mvfderiv I (v s) x (cov X x (X x)))
          + (mvfderiv I (fun y : M => mvfderiv I (v s) y (Y y)) x (Y x)
            - mvfderiv I (v s) x (cov Y x (Y x))))
          - g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x))) s) :
    HasDerivAt (fun s : ℝ => v s x)
      (k + Real.exp (-2 * v T x) *
        (((mvfderiv I (fun y : M => mvfderiv I (v T) y (X y)) x (X x)
            - mvfderiv I (v T) x (cov X x (X x)))
          + (mvfderiv I (fun y : M => mvfderiv I (v T) y (Y y)) x (Y x)
            - mvfderiv I (v T) x (cov Y x (Y x))))
          - g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x))) T := by
  have hSo : IsOpen (Ioo (T - ε) (T + ε) ×ˢ Metric.ball (extChartAt I x x) ρ) :=
    isOpen_Ioo.prod Metric.isOpen_ball
  have hT0 : ((T, extChartAt I x x) : ℝ × E) ∈
      Ioo (T - ε) (T + ε) ×ˢ Metric.ball (extChartAt I x x) ρ :=
    ⟨⟨by linarith, by linarith⟩, Metric.mem_ball_self hρ⟩
  have hcont : Continuous (fun s : ℝ => ((s, extChartAt I x x) : ℝ × E)) := by fun_prop
  -- continuity of `s ↦ v s x`
  have hvc : ContinuousAt (fun s : ℝ => v s x) T := by
    have hF : ContinuousAt (fun q : ℝ × E => v q.1 ((extChartAt I x).symm q.2))
        (T, extChartAt I x x) :=
      hsmooth.continuousOn.continuousAt (hSo.mem_nhds hT0)
    have h2 := hF.comp (f := fun s : ℝ => ((s, extChartAt I x x) : ℝ × E)) (x := T)
      hcont.continuousAt
    simpa only [Function.comp_def, extChartAt_to_inv] using h2
  -- continuity of the chart operator
  have hlc : ContinuousAt (fun s => lapOp (chartBasis hdim) (chartP g₀ hdim x)
      (chartΓ cov hdim x) (fun z => v s ((extChartAt I x).symm z)) (extChartAt I x x)) T :=
    asm_lapOp_continuousAt (V := fun t z => v t ((extChartAt I x).symm z)) _ _ _ hSo hT0
      hsmooth hI
  have hLap : ContinuousAt (fun s =>
      ((mvfderiv I (fun y : M => mvfderiv I (v s) y (X y)) x (X x)
          - mvfderiv I (v s) x (cov X x (X x)))
        + (mvfderiv I (fun y : M => mvfderiv I (v s) y (Y y)) x (Y x)
          - mvfderiv I (v s) x (cov Y x (Y x))))) T := by
    refine hlc.congr ?_
    filter_upwards [Ioo_mem_nhds (show T - ε < T by linarith) (show T < T + ε by linarith)]
      with s hs
    have hs' : |s - T| < ε := by
      rw [abs_lt]; constructor <;> linarith [hs.1, hs.2]
    rw [chart_lap g₀ hdim hg cov hcov htor hmet x (hslice s hs') (mem_extChartAt_source x)
      X Y hX hY hXX hYY hXY]
    rfl
  refine asm_hasDerivAt_of_punctured hε hd hvc ?_
  exact continuousAt_const.add ((Real.continuous_exp.continuousAt.comp
    (continuousAt_const.mul hvc)).mul (hLap.sub continuousAt_const))

/-- Continuation by a solution `u` started from the terminal profile `ψ`, assuming the local
terminal data in every chart. -/
theorem asm_extend (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : cov.ContMDiffCovariantDerivative ∞) (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g₀) cov) (k : ℝ) {phi ψ : M → ℝ} {T τ : ℝ} (hT : 0 < T)
    (hτ : 0 < τ) {w u : ℝ → M → ℝ}
    (hw : Solution g₀ cov k phi (T : WithTop ℝ) w)
    (hu : Solution g₀ cov k ψ (τ : WithTop ℝ) u)
    (hus : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => u p.1 p.2)
      {p : ℝ × M | 0 ≤ p.1 ∧ p.1 < τ})
    (hloc : ∀ y : M, ∃ R : ℝ, 0 < R ∧ ∃ ψ₀ : E → ℝ,
      Metric.ball (extChartAt I y y) R ⊆ (extChartAt I y).target ∧
      (∀ z ∈ Metric.ball (extChartAt I y y) R, ψ ((extChartAt I y).symm z) = ψ₀ z) ∧
      ∀ r : ℕ, ∀ z ∈ Metric.ball (extChartAt I y y) R,
        Tendsto (fun q : ℝ × E => jet r (fun z' => w q.1 ((extChartAt I y).symm z')) q.2)
          (𝓝[Iio T ×ˢ univ] (T, z)) (𝓝 (jet r ψ₀ z))) :
    Solution g₀ cov k phi ((T + τ : ℝ) : WithTop ℝ)
      (fun t x => if t < T then w t x else u (t - T) x) := by
  set v : ℝ → M → ℝ := fun t x => if t < T then w t x else u (t - T) x with hv
  have hvl : ∀ t, t < T → v t = w t := fun t ht => by
    funext x
    simp only [hv, ite_eq_left ht]
  have hvr : ∀ t, T ≤ t → v t = u (t - T) := fun t ht => by
    funext x
    simp only [hv, ite_eq_right (not_lt.mpr ht)]
  have hws : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => w p.1 p.2)
      {p : ℝ × M | 0 < p.1 ∧ p.1 < T} := by
    simpa only [WithTop.coe_lt_coe] using hw.2.1
  have hus' : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => u p.1 p.2)
      {p : ℝ × M | 0 < p.1 ∧ p.1 < τ} := by
    simpa only [WithTop.coe_lt_coe] using hu.2.1
  set ε := min (T / 2) τ with hεdef
  have hε : 0 < ε := lt_min (half_pos hT) hτ
  have hεT : ε < T := (min_le_left _ _).trans_lt (half_lt_self hT)
  have hετ : ε ≤ τ := min_le_right _ _
  -- smoothness across `T`, read in charts
  have hchart : ∀ y : M, ∃ ρ : ℝ, 0 < ρ ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × E => v q.1 ((extChartAt I y).symm q.2))
        (Ioo (T - ε) (T + ε) ×ˢ Metric.ball (extChartAt I y y) ρ) ∧
      ∀ i : ℕ, ContinuousOn (fun q : ℝ × E =>
        iteratedFDeriv ℝ i (fun z => v q.1 ((extChartAt I y).symm z)) q.2)
        (Ioo (T - ε) (T + ε) ×ˢ Metric.ball (extChartAt I y y) ρ) := by
    intro y
    obtain ⟨R, hR, ψ₀, hball, hψ, hlim⟩ := hloc y
    have hcw := chartSol_of_solution g₀ hdim hg cov hcov htor hmet k hT hws
      (fun t ht htT => hw.2.2.2 t ht (WithTop.coe_lt_coe.mpr htT)) y
    have hcu := chartSol_of_solution g₀ hdim hg cov hcov htor hmet k hτ hus'
      (fun t ht htT => hu.2.2.2 t ht (WithTop.coe_lt_coe.mpr htT)) y
    have hUs : ContDiffOn ℝ ∞ (fun q : ℝ × E => u q.1 ((extChartAt I y).symm q.2))
        (Ico 0 τ ×ˢ (extChartAt I y).target) :=
      asm_contDiffOn_chart (f := fun p : ℝ × M => u p.1 p.2) (A := Ico 0 τ) hus y
    obtain ⟨h1, h2⟩ := asm_glue_chart (chart_coeffHyp g₀ hdim hg cov hcov htor hmet y) hcw.2
      hε hεT hετ hcw.1 hcu.1 hUs (V := fun t z => v t ((extChartAt I y).symm z))
      (fun t ht => by funext z; simp only [hvl t ht])
      (fun t ht => by funext z; simp only [hvr t ht])
      Metric.isOpen_ball (convex_ball _ _) hball (ψ₀ := ψ₀)
      (fun z hz => by simp only [hu.2.2.1, hψ z hz]) hlim
    exact ⟨R, hR, h1, h2⟩
  -- smoothness at every positive time
  have hsm : ∀ p : ℝ × M, 0 < p.1 → p.1 < T + τ →
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => v p.1 p.2) p := by
    rintro ⟨t, y⟩ ht htS
    simp only at ht htS
    rcases lt_trichotomy t T with h | h | h
    · have hopen : IsOpen {p : ℝ × M | 0 < p.1 ∧ p.1 < T} :=
        isOpen_Ioo.preimage continuous_fst
      apply (hws.contMDiffAt (hopen.mem_nhds ⟨ht, h⟩)).congr_of_eventuallyEq
      filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds
        (show (t, y) ∈ Prod.fst ⁻¹' Iio T from h)] with p hp
      simp only [hvl p.1 hp]
    · obtain ⟨ρ, hρ, hsmooth, -⟩ := hchart y
      rw [h]
      exact asm_contMDiffAt_of_chart y ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds
        ⟨⟨by linarith, by linarith⟩, Metric.mem_ball_self hρ⟩) hsmooth
    · have hmap : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
          (fun p : ℝ × M => (p.1 - T, p.2)) :=
        (contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd
      have hls : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => u (p.1 - T) p.2)
          {p : ℝ × M | T < p.1 ∧ p.1 < T + τ} :=
        hus'.comp hmap.contMDiffOn fun p hp => ⟨sub_pos.mpr hp.1, by linarith [hp.2]⟩
      have hopen : IsOpen {p : ℝ × M | T < p.1 ∧ p.1 < T + τ} :=
        isOpen_Ioo.preimage continuous_fst
      apply (hls.contMDiffAt (hopen.mem_nhds ⟨h, htS⟩)).congr_of_eventuallyEq
      filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds
        (show (t, y) ∈ Prod.fst ⁻¹' Ioi T from h)] with p hp
      simp only [hvr p.1 (le_of_lt hp)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- continuity
    intro p hp
    have hp1 : p.1 < T + τ := WithTop.coe_lt_coe.mp hp.2
    by_cases h : p.1 < T
    · have hU : {q : ℝ × M | q.1 < T} ∈ 𝓝 p :=
        (isOpen_Iio.preimage continuous_fst).mem_nhds h
      rw [← continuousWithinAt_inter hU]
      have hw1 : ContinuousWithinAt (fun q : ℝ × M => w q.1 q.2)
          {q : ℝ × M | 0 ≤ q.1 ∧ (q.1 : WithTop ℝ) < (T : WithTop ℝ)} p :=
        hw.1 p ⟨hp.1, WithTop.coe_lt_coe.mpr h⟩
      refine (hw1.mono ?_).congr ?_ ?_
      · intro q hq
        exact ⟨hq.1.1, WithTop.coe_lt_coe.mpr hq.2⟩
      · intro q hq
        simp only [hvl q.1 hq.2]
      · simp only [hvl p.1 h]
    · exact (hsm p (by linarith [not_lt.mp h]) hp1).continuousAt.continuousWithinAt
  · -- smoothness
    intro p hp
    exact (hsm p hp.1 (WithTop.coe_lt_coe.mp hp.2)).contMDiffWithinAt
  · -- initial value
    intro x
    rw [hvl 0 hT]
    exact hw.2.2.1 x
  · -- the equation
    intro t ht htS X Y hX hY x hXX hYY hXY
    have htS' : t < T + τ := WithTop.coe_lt_coe.mp htS
    have hd : ∀ s, 0 < s → s < T + τ → s ≠ T → HasDerivAt (fun s : ℝ => v s x)
        (k + Real.exp (-2 * v s x) *
          (((mvfderiv I (fun y : M => mvfderiv I (v s) y (X y)) x (X x)
              - mvfderiv I (v s) x (cov X x (X x)))
            + (mvfderiv I (fun y : M => mvfderiv I (v s) y (Y y)) x (Y x)
              - mvfderiv I (v s) x (cov Y x (Y x))))
            - g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x))) s := by
      intro s hs hsS hne
      rcases lt_or_gt_of_ne hne with h | h
      · have heq : (fun s' : ℝ => v s' x) =ᶠ[𝓝 s] (fun s' : ℝ => w s' x) := by
          filter_upwards [Iio_mem_nhds h] with s' hs'
          rw [hvl s' hs']
        have hd := (hw.2.2.2 s hs (WithTop.coe_lt_coe.mpr h) X Y hX hY x hXX hYY
          hXY).congr_of_eventuallyEq heq
        rw [hvl s h]
        exact hd
      · have hd := hu.2.2.2 (s - T) (sub_pos.mpr h) (WithTop.coe_lt_coe.mpr (by linarith))
          X Y hX hY x hXX hYY hXY
        have hd' := hd.comp s ((hasDerivAt_id s).sub_const T)
        have heq : (fun s' : ℝ => v s' x) =ᶠ[𝓝 s] (fun s' : ℝ => u (s' - T) x) := by
          filter_upwards [Ioi_mem_nhds h] with s' hs'
          rw [hvr s' hs'.le]
        have hd'' := hd'.congr_of_eventuallyEq heq
        simpa only [Function.comp_def, id_eq, mul_one, hvr s h.le] using hd''
    rcases lt_trichotomy t T with h | h | h
    · exact hd t ht htS' (ne_of_lt h)
    · rw [h]
      obtain ⟨ρ, hρ, hsmooth, hI⟩ := hchart x
      have hslice : ∀ s, |s - T| < ε → ContMDiff I 𝓘(ℝ, ℝ) ∞ (v s) := by
        intro s hs
        rw [abs_lt] at hs
        rcases lt_or_ge s T with h' | h'
        · rw [hvl s h']
          exact asm_slice hws (fun y => ⟨by linarith [hs.1], h'⟩)
        · rw [hvr s h']
          exact asm_slice hus (fun y => ⟨by linarith, by linarith [hs.2]⟩)
      refine asm_pde_at g₀ hdim hg cov hcov htor hmet k hε hρ x hslice hsmooth hI X Y hX hY
        hXX hYY hXY (fun s hne hs => ?_)
      rw [abs_lt] at hs
      exact hd s (by linarith [hs.1]) (by linarith [hs.2]) hne
    · exact hd t ht htS' (ne_of_gt h)

end Manifold

/-! ### The continuation theorem -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

theorem continuation_real (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : cov.ContMDiffCovariantDerivative ∞) (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g₀) cov) (k : ℝ) (phi : M → ℝ)
    (hphi : ContMDiff I 𝓘(ℝ, ℝ) ∞ phi) {T : ℝ} (hT : 0 < T) {w : ℝ → M → ℝ}
    (hw : Solution g₀ cov k phi (T : WithTop ℝ) w)
    {C : ℝ} (hC : ∀ t : ℝ, 0 ≤ t → t < T → ∀ x : M, |w t x| ≤ C) :
    ∃ (S : WithTop ℝ) (v : ℝ → M → ℝ), (T : WithTop ℝ) < S ∧ Solution g₀ cov k phi S v ∧
      ∀ t : ℝ, 0 ≤ t → t < T → ∀ x : M, v t x = w t x := by
  have hws : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => w p.1 p.2)
      {p : ℝ × M | 0 < p.1 ∧ p.1 < T} := by
    simpa only [WithTop.coe_lt_coe] using hw.2.1
  -- Step 1: global bounds on `|dw|²` and `Δw` near the end time
  obtain ⟨P₁, Λ, hPΛ⟩ := global_bounds g₀ hdim hg cov hcov htor hmet k hT hws
    (fun t ht htT => hw.2.2.2 t ht (WithTop.coe_lt_coe.mpr htT))
    (fun t ht htT x => hC t ht.le htT x) (half_pos hT) (half_lt_self hT)
  -- Steps 2-3: in every chart, interior estimates and the terminal limit
  have hloc : ∀ y : M, ∃ R : ℝ, 0 < R ∧ ∃ ψ₀ : E → ℝ,
      Metric.ball (extChartAt I y y) R ⊆ (extChartAt I y).target ∧
      ContDiffOn ℝ ∞ ψ₀ (Metric.ball (extChartAt I y y) R) ∧
      (∀ z ∈ Metric.ball (extChartAt I y y) R,
        Tendsto (fun t => w t ((extChartAt I y).symm z)) (𝓝[<] T) (𝓝 (ψ₀ z))) ∧
      ∀ r : ℕ, ∀ z ∈ Metric.ball (extChartAt I y y) R,
        Tendsto (fun q : ℝ × E => jet r (fun z' => w q.1 ((extChartAt I y).symm z')) q.2)
          (𝓝[Iio T ×ˢ univ] (T, z)) (𝓝 (jet r ψ₀ z)) := by
    intro y
    have hcw := chartSol_of_solution g₀ hdim hg cov hcov htor hmet k hT hws
      (fun t ht htT => hw.2.2.2 t ht (WithTop.coe_lt_coe.mpr htT)) y
    exact asm_local_terminal (chart_coeffHyp g₀ hdim hg cov hcov htor hmet y) hcw.2 hT hcw.1
      (mem_extChartAt_target y)
      (fun t ht z _ => hC t (by linarith [ht.1]) ht.2 _) (fun t ht z hz => hPΛ t ht y z hz)
  choose R hR ψ₀ hball hψ₀s hψ₀lim hψ₀jet using hloc
  -- the terminal profile
  set ψ : M → ℝ := fun y => ψ₀ y (extChartAt I y y) with hψdef
  have hψlim : ∀ y, Tendsto (fun t => w t y) (𝓝[<] T) (𝓝 (ψ y)) := by
    intro y
    have h := hψ₀lim y (extChartAt I y y) (Metric.mem_ball_self (hR y))
    simpa only [extChartAt_to_inv] using h
  have hψeq : ∀ y, ∀ z ∈ Metric.ball (extChartAt I y y) (R y),
      ψ ((extChartAt I y).symm z) = ψ₀ y z := fun y z hz =>
    tendsto_nhds_unique (hψlim _) (hψ₀lim y z hz)
  have hψs : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ := by
    intro y
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (ψ₀ y) (extChartAt I y y) :=
      ((hψ₀s y).contDiffAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hR y)))).contMDiffAt
    have h2 := h1.comp y (contMDiffAt_extChartAt (I := I) (x := y))
    apply h2.congr_of_eventuallyEq
    have hb : extChartAt I y ⁻¹' Metric.ball (extChartAt I y y) (R y) ∈ 𝓝 y :=
      (continuousAt_extChartAt y).preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hR y)))
    filter_upwards [hb, extChartAt_source_mem_nhds (I := I) y] with y' hy' hs'
    rw [Function.comp_apply, ← hψeq y _ hy', (extChartAt I y).left_inv hs']
  -- Step 4: short-time existence from the terminal profile
  obtain ⟨τ, u, hτ, hu, hus⟩ : ∃ (τ : ℝ) (u : ℝ → M → ℝ), 0 < τ ∧
      Solution g₀ cov k ψ (τ : WithTop ℝ) u ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => u p.1 p.2)
        {p : ℝ × M | 0 ≤ p.1 ∧ p.1 < τ} :=
    Submission.SphereFlow.SurfaceParabolic.short_time g₀ hdim hg cov hcov htor hmet k ψ hψs
  -- Steps 5-6: the glued solution
  refine ⟨((T + τ : ℝ) : WithTop ℝ), fun t x => if t < T then w t x else u (t - T) x,
    WithTop.coe_lt_coe.mpr (by linarith), ?_, fun t _ htT x => by simp only [ite_eq_left htT]⟩
  exact asm_extend g₀ hdim hg cov hcov htor hmet k hT hτ hw hu hus
    (fun y => ⟨R y, hR y, ψ₀ y, hball y, hψeq y, hψ₀jet y⟩)

end Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation
