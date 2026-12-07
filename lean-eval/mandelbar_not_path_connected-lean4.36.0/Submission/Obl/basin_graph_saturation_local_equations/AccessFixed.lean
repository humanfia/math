import Submission.Port.RealIrreducible
import Submission.Obl.basin_graph_saturation_local_equations.SquareRoot

/-!
# The square root fixes every fixed access, so the access exponent is one

A fixed ray `s ↦ b⁻¹ (ρ s ξ)` (`ρ (s + 1) = ρ s ^ 1024`) is an access of the return map. Its
lift `η` to the repelling coordinate satisfies `η (s + 1) = η s + 1` (accepted o066), and meets
its half-translate (`Rotation.lean`). Since `h = f^5 ∘ conj ∘ E` is the half translation
(`SquareRoot.lean`), `h` maps a point of the ray to a point of the same ray. In Böttcher
coordinates `h` is `ξ e^Z ↦ e^{32 (l Z + κ)}` on the access, so `e^{32 κ} = ξ`, and `h ∘ h = f^10`
forces `(32 l)² = 1024`, i.e. `l = 1`.
-/

namespace Submission.Obl.basin_graph_saturation_local_equations

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate
open Submission.Obl.root_parabolic_basin_boettcher (Escapes escapes_apply_iff escapes_iterate_iff)
open Submission.Obl.periodic_escaping_access_fundamental_loop
  (Petal Outgoing Access exists_lift)

/-- The radial parameter of a ray, with `rayRadius (s + 1) = rayRadius s ^ 1024`. -/
noncomputable def rayRadius (s : ℝ) : ℝ := Real.exp ((1024 : ℝ) ^ s)

lemma rayRadius_pos_log (s : ℝ) : 0 < (1024 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s

lemma one_lt_rayRadius (s : ℝ) : 1 < rayRadius s :=
  Real.one_lt_exp_iff.2 (rayRadius_pos_log s)

lemma rayRadius_add_one (s : ℝ) : rayRadius (s + 1) = rayRadius s ^ 1024 := by
  unfold rayRadius
  rw [Real.rpow_add (by norm_num), Real.rpow_one, ← Real.exp_nat_mul]
  push_cast
  ring_nf

lemma continuous_rayRadius : Continuous rayRadius :=
  Real.continuous_exp.comp (continuous_const.rpow continuous_id (fun _ => Or.inl (by norm_num)))

lemma strictMono_rayRadius : StrictMono rayRadius := fun _ _ h =>
  Real.exp_lt_exp.2 (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h)

lemma tendsto_rayRadius : Tendsto rayRadius atBot (𝓝[>] 1) := by
  apply tendsto_nhdsWithin_iff.2
  refine ⟨?_, Eventually.of_forall one_lt_rayRadius⟩
  have h1 : Tendsto (fun s : ℝ => (1024 : ℝ) ^ s) atBot (𝓝 0) :=
    tendsto_rpow_atBot_of_base_gt_one _ (by norm_num)
  have h2 := (Real.continuous_exp.tendsto 0).comp h1
  rw [Real.exp_zero] at h2
  exact h2

/-- The ray of direction `ξ`, radially parametrized. -/
noncomputable def rayCurve (b : OpenPartialHomeomorph ℂ ℂ) (ξ : ℂ) (s : ℝ) : ℂ :=
  b.symm ((rayRadius s : ℂ) * ξ)

variable {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}

lemma norm_rayRadius_mul {ξ : ℂ} (hξ : ‖ξ‖ = 1) (s : ℝ) : 1 < ‖(rayRadius s : ℂ) * ξ‖ := by
  rw [norm_mul, hξ, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith [one_lt_rayRadius s])]
  exact one_lt_rayRadius s

/-- A fixed ray landing at `z` is an access of the return map. -/
theorem rayCurve_access (hb : IsBoettcher c b) {z ξ : ℂ} (hξ : ‖ξ‖ = 1) (hξD : ξ ^ 1024 = ξ)
    (hland : Tendsto (fun s : ℝ => b.symm ((s : ℂ) * ξ)) (𝓝[>] 1) (𝓝 z))
    (hz : ¬ Escapes c z) :
    Access ((Tantibar c)^[5]) z (rayCurve b ξ) := by
  have hξ0 : ξ ≠ 0 := by intro h; rw [h, norm_zero] at hξ; exact zero_ne_one hξ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hb.symm_continuousOn.comp_continuous
      ((Complex.continuous_ofReal.comp continuous_rayRadius).mul continuous_const)
      (fun s => norm_rayRadius_mul hξ s)
  · intro s t hst
    have h1 := congrArg b hst
    simp only [rayCurve] at h1
    rw [hb.apply_symm (norm_rayRadius_mul hξ s), hb.apply_symm (norm_rayRadius_mul hξ t)] at h1
    have h2 : (rayRadius s : ℂ) = rayRadius t := mul_right_cancel₀ hξ0 h1
    exact strictMono_rayRadius.injective (Complex.ofReal_injective h2)
  · exact hland.comp tendsto_rayRadius
  · intro s
    rw [← iterate_add_apply]
    simp only [rayCurve]
    rw [hb.ten_symm (norm_rayRadius_mul hξ s), mul_pow, hξD, rayRadius_add_one]
    push_cast; ring_nf
  · intro s h
    exact hz (h ▸ hb.symm_escapes (norm_rayRadius_mul hξ s))

/-- Five steps of the inverse Böttcher coordinate: `f^5` becomes `ζ ↦ conj ζ ^ 32`. -/
lemma IsBoettcher.five_symm (hb : IsBoettcher c b) {ζ : ℂ} (hζ : 1 < ‖ζ‖) :
    (Tantibar c)^[5] (b.symm ζ) = b.symm ((conj ζ) ^ 32) := by
  have h16 : 1 < ‖ζ ^ 16‖ := by rw [norm_pow]; exact one_lt_pow₀ hζ (by norm_num)
  have h4 := hb.tantibar_iterate_symm 2 hζ
  rw [show 2 * 2 = 4 from rfl, show (4 : ℕ) ^ 2 = 16 from rfl] at h4
  rw [show (5 : ℕ) = 1 + 4 from rfl, iterate_add_apply, h4, iterate_one,
    hb.tantibar_symm h16, map_pow, ← pow_mul]

lemma IsBoettcher.apply_five (hb : IsBoettcher c b) {w : ℂ} (hw : Escapes c w) :
    b ((Tantibar c)^[5] w) = (conj (b w)) ^ 32 := by
  have hbw := hb.one_lt_norm hw
  have hw' : b.symm (b w) = w := b.left_inv (hb.mem_source hw)
  have h := hb.five_symm hbw
  rw [hw'] at h
  rw [h, hb.apply_symm]
  rw [norm_pow, Complex.norm_conj]; exact one_lt_pow₀ hbw (by norm_num)

/-- **The square root meets every fixed ray in itself**, arbitrarily close to `z`. -/
theorem square_root_meets_ray {z : ℂ}
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (hconv : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    {E : ℂ → ℂ} {D : Set ℂ} (hDo : IsOpen D) (hzD : z ∈ D)
    (hEd : DifferentiableOn ℂ E D) (hEz : E z = conj z)
    (hcomm : ∀ w ∈ D, conj (E ((Tantibar c)^[5] w)) = (Tantibar c)^[5] (conj (E w)))
    (hinv : ∀ w ∈ D, conj (E (conj (E w))) = w)
    (hb : IsBoettcher c b) {ξ : ℂ} (hξ : ‖ξ‖ = 1) (hξD : ξ ^ 1024 = ξ)
    (hland : Tendsto (fun s : ℝ => b.symm ((s : ℂ) * ξ)) (𝓝[>] 1) (𝓝 z))
    (hz : ¬ Escapes c z) (s₀ : ℝ) :
    ∃ s t : ℝ, s ≤ s₀ ∧ t ≤ s₀ ∧
      (Tantibar c)^[5] (conj (E (rayCurve b ξ t))) = rayCurve b ξ s := by
  obtain ⟨P⟩ := nonempty_returnPetal hfix hd1 hd2
  obtain ⟨Ψ, R, hΨ⟩ := exists_outgoing hinj hfix hd1 hd2 hconv
  obtain ⟨S, hS⟩ := square_root_translates hDo hzD hEd hEz hcomm hinv hfix hΨ P
  have hTc : Continuous ((Tantibar c)^[5]) :=
    Submission.Obl.parabolic_boundary_conjugacy_germs.continuous_tantibar_iterate c 5
  obtain ⟨a, η, hηc, hη1, -, hηΨ⟩ :=
    exists_lift hTc hfix P hΨ (rayCurve_access hb hξ hξD hland hz)
  obtain ⟨s, t, hst⟩ := exists_half_translate hηc hη1
  -- shift far down
  obtain ⟨N, hN⟩ := exists_nat_gt (|s| + |t| + |a| + |s₀| + |(η t).re| + |S| + 1)
  have hA1 := le_abs_self s
  have hA2 := le_abs_self t
  have hA3 := neg_abs_le a
  have hA4 := neg_abs_le s₀
  have hB1 := abs_nonneg s
  have hB2 := abs_nonneg t
  have hB3 := abs_nonneg a
  have hB4 := abs_nonneg s₀
  have hB5 := abs_nonneg (η t).re
  have hB6 := abs_nonneg S
  have hsN : s - N ≤ min a s₀ := by apply le_min <;> linarith
  have htN : t - N ≤ min a s₀ := by apply le_min <;> linarith
  have e1 : η (s - N) = η (t - N) + 1 / 2 := by
    have h1 := add_int_of_add_one hη1 s (-(N : ℤ))
    have h2 := add_int_of_add_one hη1 t (-(N : ℤ))
    push_cast at h1 h2
    rw [sub_eq_add_neg, h1, sub_eq_add_neg, h2, hst]; ring
  have hre : (η (t - N)).re < -S := by
    have h2 := add_int_of_add_one hη1 t (-(N : ℤ))
    push_cast at h2
    rw [sub_eq_add_neg, h2]
    simp only [Complex.add_re, Complex.neg_re, Complex.natCast_re]
    have hc1 := le_abs_self (η t).re
    have hc2 := le_abs_self S
    linarith
  refine ⟨s - N, t - N, (hsN.trans (min_le_right _ _)), (htN.trans (min_le_right _ _)), ?_⟩
  rw [← (hηΨ _ (htN.trans (min_le_left _ _))).2, hS _ hre, ← e1,
    (hηΨ _ (hsN.trans (min_le_left _ _))).2]

end Submission.Obl.basin_graph_saturation_local_equations

namespace Submission.Obl.basin_graph_saturation_local_equations

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate
open Submission.Obl.root_parabolic_basin_boettcher (Escapes escapes_apply_iff escapes_iterate_iff)

variable {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}

/-- Escaping for `conj c` at `y` is escaping for `c` at `conj y`. -/
lemma escapes_conj_iff {y : ℂ} : Escapes c (conj y) ↔ Escapes (conj c) y := by
  have h : ∀ n : ℕ, ‖(Tantibar c)^[n] (conj y)‖ = ‖(Tantibar (conj c))^[n] y‖ := by
    intro n
    have := Submission.Obl.parabolic_boundary_conjugacy_germs.conj_tantibar_iterate (conj c) n y
    rw [Complex.conj_conj] at this
    rw [this, Complex.norm_conj]
  simp only [Escapes, h]

/-- Points of a ray near its landing point, parametrized by the logarithmic radius. -/
lemma eventually_ray_mem {z ξ : ℂ}
    (hland : Tendsto (fun s : ℝ => b.symm ((s : ℂ) * ξ)) (𝓝[>] 1) (𝓝 z)) {N : Set ℂ}
    (hN : N ∈ 𝓝 z) : ∃ δ > (0 : ℝ), ∀ t : ℝ, 0 < t → t < δ →
      b.symm (ξ * Complex.exp (t : ℂ)) ∈ N := by
  have h1 : Tendsto Real.exp (𝓝[>] 0) (𝓝[>] 1) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_, ?_⟩
    · have := (Real.continuous_exp.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [Real.exp_zero] at this
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Real.one_lt_exp_iff.2 ht
  have h2 := (hland.comp h1).eventually hN
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h2
  refine ⟨u, hu, fun t ht htu => ?_⟩
  have := hsub ⟨ht, htu⟩
  simp only [mem_preimage, Function.comp_apply] at this
  rwa [show ξ * Complex.exp (t : ℂ) = ((Real.exp t : ℝ) : ℂ) * ξ by
    rw [Complex.ofReal_exp, mul_comm]]

lemma ray_ten {ξ : ℂ} (hb : IsBoettcher c b) (hξ : ‖ξ‖ = 1) (hξD : ξ ^ 1024 = ξ) (t : ℝ)
    (ht : 0 < t) :
    (Tantibar c)^[10] (b.symm (ξ * Complex.exp (t : ℂ))) =
      b.symm (ξ * Complex.exp ((1024 * t : ℝ) : ℂ)) := by
  have hn : 1 < ‖ξ * Complex.exp (t : ℂ)‖ := by
    rw [norm_mul, hξ, one_mul, Complex.norm_exp, Complex.ofReal_re]
    exact Real.one_lt_exp_iff.2 ht
  rw [hb.ten_symm hn, mul_pow, hξD, ← Complex.exp_nat_mul]
  push_cast; ring_nf

lemma mem_horodisc_of_real {r t : ℝ} (ht : 0 < t) (htr : t < 2 * r) :
    (t : ℂ) ∈ ball (r : ℂ) r := by
  rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_lt]
  constructor <;> linarith

/-- **The exponent of a fixed access is one.** On a fixed access the conjugacy is a Böttcher
rotation: `b' ∘ E = θ · b` with `θ ^ 1023 = 1`. -/
theorem access_exponent_one {z : ℂ}
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (hconv : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    {E : ℂ → ℂ} {D : Set ℂ} (hDo : IsOpen D) (hzD : z ∈ D)
    (hEd : DifferentiableOn ℂ E D) (hEz : E z = conj z)
    (hcomm : ∀ w ∈ D, conj (E ((Tantibar c)^[5] w)) = (Tantibar c)^[5] (conj (E w)))
    (hinv : ∀ w ∈ D, conj (E (conj (E w))) = w)
    (hEF : ∀ w ∈ D, E ((Tantibar c)^[10] w) = (Tantibar (conj c))^[10] (E w))
    (hesc : ∀ w ∈ D, Escapes c w → Escapes (conj c) (E w))
    (hb : IsBoettcher c b) {b' : OpenPartialHomeomorph ℂ ℂ} (hb' : IsBoettcher (conj c) b')
    (hbb' : ∀ y, Escapes (conj c) y → b (conj y) = conj (b' y))
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) (hξD : ξ ^ 1024 = ξ)
    (hland : Tendsto (fun s : ℝ => b.symm ((s : ℂ) * ξ)) (𝓝[>] 1) (𝓝 z))
    (hz : ¬ Escapes c z)
    {r l : ℝ} {κ : ℂ} (hr : 0 < r)
    (hacc : ∀ Z ∈ ball (r : ℂ) r,
      b' (E (b.symm (ξ * Complex.exp Z))) = Complex.exp (l * Z + κ)) :
    ∃ θ : ℂ, θ ^ 1023 = 1 ∧ ∀ Z ∈ ball (r : ℂ) r,
      b' (E (b.symm (ξ * Complex.exp Z))) = θ * (ξ * Complex.exp Z) := by
  set T := (Tantibar c)^[5] with hT
  set w : ℝ → ℂ := fun t => b.symm (ξ * Complex.exp (t : ℂ)) with hw
  have hξ0 : ξ ≠ 0 := by intro h; rw [h, norm_zero] at hξ; exact zero_ne_one hξ
  have hwn : ∀ t : ℝ, 0 < t → 1 < ‖ξ * Complex.exp (t : ℂ)‖ := by
    intro t ht
    rw [norm_mul, hξ, one_mul, Complex.norm_exp, Complex.ofReal_re]
    exact Real.one_lt_exp_iff.2 ht
  have hwesc : ∀ t : ℝ, 0 < t → Escapes c (w t) := fun t ht => hb.symm_escapes (hwn t ht)
  have hbw : ∀ t : ℝ, 0 < t → b (w t) = ξ * Complex.exp (t : ℂ) := fun t ht =>
    hb.apply_symm (hwn t ht)
  -- the neighbourhood where `w`, `conj (E w)` lie in `D`
  have hEc : ContinuousOn E D := hEd.continuousOn
  have hιc : ContinuousOn (fun w => conj (E w)) D := Complex.continuous_conj.comp_continuousOn hEc
  set D' := D ∩ (fun w => conj (E w)) ⁻¹' D with hD'
  have hD'o : IsOpen D' := hιc.isOpen_inter_preimage hDo hDo
  have hzD' : z ∈ D' := ⟨hzD, by simp only [mem_preimage, hEz, Complex.conj_conj]; exact hzD⟩
  obtain ⟨δ, hδ, hδD⟩ := eventually_ray_mem hland (hD'o.mem_nhds hzD')
  -- `b' ∘ E` on the access at real parameters
  have hacc' : ∀ t : ℝ, 0 < t → t < 2 * r →
      b' (E (w t)) = Complex.exp (l * t + κ) := fun t ht htr =>
    hacc _ (mem_horodisc_of_real ht htr)
  -- the square root on the access
  have hsq : ∀ t : ℝ, 0 < t → t < δ → t < 2 * r →
      b (T (conj (E (w t)))) = Complex.exp (32 * (l * t + κ)) := by
    intro t ht htδ htr
    have hEw := hesc _ (hδD t ht htδ).1 (hwesc t ht)
    rw [hb.apply_five (escapes_conj_iff.2 hEw), hbb' _ hEw, Complex.conj_conj,
      hacc' t ht htr, ← Complex.exp_nat_mul]
    push_cast; ring_nf
  -- Step 1: `exp (1023 κ) = 1`
  set t₁ : ℝ := min (δ / 2) (r / 1024) with ht₁
  have ht₁0 : 0 < t₁ := lt_min (by linarith) (by positivity)
  have ht₁δ : t₁ < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ht₁r : 1024 * t₁ < 2 * r := by
    have := min_le_right (δ / 2) (r / 1024); linarith
  have hexp1023 : Complex.exp (1023 * κ) = 1 := by
    have hw1 := (hδD t₁ ht₁0 ht₁δ).1
    have hE1 := hEF _ hw1
    have hEw := hesc _ hw1 (hwesc t₁ ht₁0)
    have h1 : b' (E ((Tantibar c)^[10] (w t₁))) = Complex.exp (l * (1024 * t₁ : ℝ) + κ) := by
      simp only [hw]; rw [ray_ten hb hξ hξD t₁ ht₁0]
      exact hacc' _ (by positivity) ht₁r
    rw [hE1, hb'.apply_ten hEw, hacc' t₁ ht₁0 (by linarith), ← Complex.exp_nat_mul] at h1
    have h2 : Complex.exp (1023 * κ) * Complex.exp (l * (1024 * t₁ : ℝ) + κ) =
        Complex.exp (l * (1024 * t₁ : ℝ) + κ) := by
      rw [← Complex.exp_add, ← h1]; congr 1; push_cast; ring
    exact (mul_eq_right₀ (Complex.exp_ne_zero _)).1 h2
  have hκ1 : ‖Complex.exp κ‖ = 1 := by
    have h := congrArg norm hexp1023
    rw [show (1023 : ℂ) * κ = ((1023 : ℕ) : ℂ) * κ by norm_num, Complex.exp_nat_mul, norm_pow,
      norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h
  have hκre : κ.re = 0 := by
    rw [Complex.norm_exp] at hκ1
    exact Real.exp_eq_one_iff _ |>.1 hκ1
  -- Step 2: `l > 0`
  have hl : 0 < l := by
    have hw1 := (hδD t₁ ht₁0 ht₁δ).1
    have hEw := hesc _ hw1 (hwesc t₁ ht₁0)
    have h1 := hb'.one_lt_norm hEw
    rw [hacc' t₁ ht₁0 (by linarith), Complex.norm_exp] at h1
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, hκre, add_zero] at h1
    have := Real.one_lt_exp_iff.1 h1
    nlinarith
  -- Step 3: the square root fixes the access, so `exp (32 κ) = ξ`
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, (1024 : ℝ) ^ s₀ < min δ (2 * r) := by
    have h := (tendsto_rpow_atBot_of_base_gt_one (1024 : ℝ) (by norm_num)).eventually
      (gt_mem_nhds (lt_min hδ (by linarith) : (0 : ℝ) < min δ (2 * r)))
    exact h.exists
  obtain ⟨s, t', hs, ht', hmeet⟩ := square_root_meets_ray hinj hfix hd1 hd2 hconv hDo hzD hEd
    hEz hcomm hinv hb hξ hξD hland hz s₀
  set τ : ℝ := (1024 : ℝ) ^ t' with hτ
  have hτ0 : 0 < τ := rayRadius_pos_log t'
  have hτs : τ < min δ (2 * r) :=
    lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le (by norm_num) ht') hs₀
  have hray : ∀ u : ℝ, rayCurve b ξ u = w ((1024 : ℝ) ^ u) := by
    intro u
    simp only [rayCurve, hw, rayRadius, Complex.ofReal_exp, mul_comm]
  have h32 : Complex.exp (32 * κ) = ξ := by
    have h1 := congrArg b hmeet
    rw [hray t', hsq τ hτ0 (lt_of_lt_of_le hτs (min_le_left _ _))
      (lt_of_lt_of_le hτs (min_le_right _ _))] at h1
    simp only [rayCurve] at h1
    rw [hb.apply_symm (norm_rayRadius_mul hξ s)] at h1
    -- compare moduli, then cancel
    have hmod := congrArg norm h1
    rw [Complex.norm_exp, norm_mul, hξ, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith [one_lt_rayRadius s])] at hmod
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, hκre,
      mul_zero, sub_zero, add_zero, Complex.re_ofNat, Complex.im_ofNat, zero_mul] at hmod
    have h2 : Complex.exp (32 * (l * τ + κ)) =
        ((Real.exp (32 * (l * τ)) : ℝ) : ℂ) * Complex.exp (32 * κ) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [h2, ← hmod] at h1
    have hne : ((Real.exp (32 * (l * τ)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.exp_pos _).ne'
    exact mul_left_cancel₀ hne h1
  -- Step 4: `h ∘ h = f^10` forces `l = 1`
  have hstep : ∀ t : ℝ, 0 < t → t < δ → t < 2 * r →
      T (conj (E (w t))) = w (32 * l * t) := by
    intro t ht htδ htr
    have hesc' : Escapes c (T (conj (E (w t)))) := by
      rw [hT, escapes_iterate_iff, escapes_conj_iff]
      exact hesc _ (hδD t ht htδ).1 (hwesc t ht)
    have h1 := hsq t ht htδ htr
    have h2 : Complex.exp (32 * (l * t + κ)) = ξ * Complex.exp ((32 * l * t : ℝ) : ℂ) := by
      rw [← h32, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [h2] at h1
    rw [← b.left_inv (hb.mem_source hesc'), h1]
  set m : ℝ := min (δ / 2) (r / 1024) with hmdef
  have hpos : 0 < m := lt_min (by linarith) (by positivity)
  have hm : m ≤ δ / 2 := min_le_left _ _
  have hm' : m ≤ r / 1024 := min_le_right _ _
  have hl1 : 0 < 32 * l + 1 := by linarith
  set t₂ : ℝ := m / (32 * l + 1) with ht₂
  have ht₂0 : 0 < t₂ := by positivity
  have hle1 : 32 * l * t₂ ≤ m := by
    rw [ht₂, mul_div_assoc', div_le_iff₀ hl1]
    nlinarith
  have hle2 : t₂ ≤ m := div_le_self hpos.le (by linarith)
  have hA1 : t₂ < δ := by linarith
  have hA2 : t₂ < 2 * r := by linarith
  have hB1 : 32 * l * t₂ < δ := by linarith
  have hB2 : 32 * l * t₂ < 2 * r := by linarith
  have hB0 : 0 < 32 * l * t₂ := by positivity
  have hsquare : T (T (w t₂)) = w (32 * l * (32 * l * t₂)) := by
    have hD2 := hδD t₂ ht₂0 hA1
    have e1 : T (conj (E (T (conj (E (w t₂)))))) = T (T (w t₂)) := by
      rw [hcomm _ hD2.2, hinv _ hD2.1]
    rw [← e1, hstep t₂ ht₂0 hA1 hA2, hstep _ hB0 hB1 hB2]
  have hF : T (T (w t₂)) = w (1024 * t₂) := by
    rw [hT, ← iterate_add_apply]
    exact ray_ten hb hξ hξD t₂ ht₂0
  rw [hF] at hsquare
  have hbq := congrArg b hsquare
  rw [hbw _ (by positivity), hbw _ (by positivity)] at hbq
  have hexp := mul_left_cancel₀ hξ0 hbq
  rw [← Complex.ofReal_exp, ← Complex.ofReal_exp] at hexp
  have hreal := Real.exp_injective (Complex.ofReal_injective hexp)
  have hl2 : l * l = 1 := by
    have : 1024 * t₂ * (1 - l * l) = 0 := by linear_combination hreal
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by positivity)
    · linarith
  have hl1' : l = 1 := by nlinarith
  -- conclusion
  refine ⟨Complex.exp κ / ξ, ?_, fun Z hZ => ?_⟩
  · rw [div_pow, ← Complex.exp_nat_mul]
    have hξ1023 : ξ ^ 1023 = 1 := by
      have : ξ * ξ ^ 1023 = ξ * 1 := by rw [mul_one, ← pow_succ']; exact hξD
      exact mul_left_cancel₀ hξ0 this
    push_cast
    rw [hexp1023, hξ1023, div_one]
  · rw [hacc Z hZ, hl1', Complex.ofReal_one, one_mul, Complex.exp_add]
    field_simp

end Submission.Obl.basin_graph_saturation_local_equations
