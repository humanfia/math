import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.RaySeparation

/-!
# Root separation: two rays landing together cut the filled Julia set

Every open sector between two angles contains, in its closure, points of the filled Julia set
other than any given point: an even iterate `f_c^(2m)` maps the sector onto the whole escaping
set (`b ∘ f_c^(2m) = b ^ (4^m)` multiplies angles by `4^m`), iterates are closed maps, and the
closure of the escaping set meets the filled Julia set in at least the two points `±m` of
maximal modulus. With `RaySeparation.lean` this gives

* `not_isPreconnected_of_two_rays`: if two rays of distinct angles land at `p`, then
  `K_c \ {p}` is not preconnected;
* `not_isPreconnected_of_ray_period_five`: if the ray of angle `k / 1023` (`31 ∤ k`) lands at a
  fixed point `p` of `f_c^5`, then the ray of angle `-32 k / 1023 = f_c^5 (ray k)` lands there
  too, and `K_c \ {p}` is not preconnected (the conjunct `Root` of o064).
-/

open Complex Set Filter Topology Metric
open scoped Real ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.attachment_periodic_access_height

section filled

variable {c : ℂ}

lemma tantibar_neg (c w : ℂ) : Tantibar c (-w) = Tantibar c w := by
  show conj (-w) ^ 2 + c = conj w ^ 2 + c
  rw [map_neg, neg_sq]

lemma neg_mem_filled {w : ℂ} (hw : w ∈ filled c) : -w ∈ filled c := by
  obtain ⟨M, hM⟩ := hw
  refine ⟨M, fun n => ?_⟩
  cases n with
  | zero => simpa using hM 0
  | succ n =>
    rw [Function.iterate_succ_apply, tantibar_neg, ← Function.iterate_succ_apply]
    exact hM (n + 1)

lemma isClosed_filled (c : ℂ) : IsClosed (filled c) := by
  have : filled c = (fun z => green c z) ⁻¹' {0} := by
    ext z
    rw [mem_filled_iff_green]
    rfl
  rw [this]
  exact isClosed_singleton.preimage (continuous_green_left c)

lemma isCompact_filled (c : ℂ) : IsCompact (filled c) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_filled c)
    ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := escR c)).subset (fun z hz => by
      rw [mem_closedBall_zero_iff]
      exact (norm_lt_escR_of_mem_filled hz).le))

lemma zero_mem_filled (hc : c ∈ Mandelbar) : (0 : ℂ) ∈ filled c :=
  (mem_filled_iff_green c 0).mpr (green_zero_of_mem hc)

lemma exists_ne_zero_mem_filled (hc : c ∈ Mandelbar) : ∃ z ∈ filled c, z ≠ 0 := by
  by_cases h : c = 0
  · subst h
    have hfix : ∀ n, (Tantibar 0)^[n] 1 = 1 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih]
        show conj (1 : ℂ) ^ 2 + 0 = 1
        simp
    exact ⟨1, ⟨1, fun n => by rw [hfix]; simp⟩, one_ne_zero⟩
  · refine ⟨c, ?_, h⟩
    obtain ⟨M, hM⟩ := zero_mem_filled hc
    refine ⟨M, fun n => ?_⟩
    have h0 : Tantibar c 0 = c := by
      show conj (0 : ℂ) ^ 2 + c = c
      simp
    have : (Tantibar c)^[n] c = (Tantibar c)^[n + 1] 0 := by
      rw [Function.iterate_succ_apply, h0]
    rw [this]
    exact hM (n + 1)

/-- A point of maximal modulus of the filled Julia set and its opposite are two distinct points
of the closure of the escaping set. -/
lemma exists_extremal (hc : c ∈ Mandelbar) :
    ∃ m ∈ filled c, m ≠ 0 ∧ m ∈ closure (filled c)ᶜ ∧ -m ∈ closure (filled c)ᶜ := by
  obtain ⟨z, hz, hz0⟩ := exists_ne_zero_mem_filled hc
  obtain ⟨m, hm, hmax⟩ := (isCompact_filled c).exists_isMaxOn ⟨z, hz⟩
    continuous_norm.continuousOn
  have hmax' := isMaxOn_iff.mp hmax
  have hm0 : m ≠ 0 := by
    intro h
    have h1 := hmax' z hz
    rw [h, norm_zero] at h1
    exact hz0 (norm_eq_zero.mp (le_antisymm h1 (norm_nonneg _)))
  have hmpos : 0 < ‖m‖ := norm_pos_iff.mpr hm0
  have hout : ∀ μ : ℂ, ‖μ‖ = ‖m‖ → μ ∈ closure (filled c)ᶜ := by
    intro μ hμ
    have ht : Tendsto (fun ε : ℝ => ((1 + ε : ℝ) : ℂ) * μ) (𝓝[>] 0) (𝓝 μ) := by
      have h1 : Tendsto (fun ε : ℝ => ((1 + ε : ℝ) : ℂ) * μ) (𝓝 0)
          (𝓝 (((1 + 0 : ℝ) : ℂ) * μ)) := by
        apply Continuous.tendsto
        fun_prop
      simpa using h1.mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with ε hε
    intro hmem
    have h1 := hmax' _ hmem
    have hε' : (0 : ℝ) < ε := hε
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), hμ] at h1
    nlinarith
  exact ⟨m, hm, hm0, hout m rfl, hout (-m) (norm_neg m)⟩

end filled

/-! ### Iterates are closed maps -/

lemma exists_norm_iterate_gt (c : ℂ) (n : ℕ) (B : ℝ) :
    ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → B < ‖(Tantibar c)^[n] z‖ := by
  induction n generalizing B with
  | zero => exact ⟨B, fun z hz => by simpa using hz⟩
  | succ n ih =>
    obtain ⟨R, hR⟩ := ih (max 1 (B + ‖c‖))
    refine ⟨R, fun z hz => ?_⟩
    have h1 := hR z hz
    rw [Function.iterate_succ_apply']
    have h2 := Submission.Seed.Mandelbar.norm_sq_sub_norm_le_norm_tantibar c
      ((Tantibar c)^[n] z)
    have h3 : 1 < ‖(Tantibar c)^[n] z‖ := lt_of_le_of_lt (le_max_left _ _) h1
    have h4 : B + ‖c‖ < ‖(Tantibar c)^[n] z‖ := lt_of_le_of_lt (le_max_right _ _) h1
    nlinarith

lemma continuous_iterate_tantibar' (c : ℂ) (n : ℕ) : Continuous ((Tantibar c)^[n]) := by
  have h := Submission.Seed.Mandelbar.continuous_iterate_tantibar n
  have : (Tantibar c)^[n] = (fun p : ℂ × ℂ => (Tantibar p.1)^[n] p.2) ∘ (fun z => (c, z)) := rfl
  rw [this]
  exact h.comp (continuous_const.prodMk continuous_id)

lemma closure_image_iterate_subset (c : ℂ) (n : ℕ) (A : Set ℂ) :
    closure ((Tantibar c)^[n] '' A) ⊆ (Tantibar c)^[n] '' closure A := by
  intro y hy
  have hF := continuous_iterate_tantibar' c n
  obtain ⟨R, hR⟩ := exists_norm_iterate_gt c n (‖y‖ + 1)
  have h1 : y ∈ closure ((Tantibar c)^[n] '' (A ∩ closedBall 0 R)) := by
    rw [mem_closure_iff_nhds] at hy ⊢
    intro t ht
    obtain ⟨_, ⟨hyt, hyb⟩, ⟨a, ha, rfl⟩⟩ := hy (t ∩ ball y 1) (inter_mem ht (ball_mem_nhds y one_pos))
    refine ⟨(Tantibar c)^[n] a, hyt, a, ⟨ha, ?_⟩, rfl⟩
    rw [mem_closedBall_zero_iff]
    by_contra hcon
    push Not at hcon
    have h2 := hR a hcon
    rw [mem_ball, dist_eq_norm] at hyb
    have h3 := norm_sub_norm_le ((Tantibar c)^[n] a) y
    linarith
  have hcpt : IsCompact (closure (A ∩ closedBall 0 R)) :=
    (isCompact_closedBall 0 R).closure_of_subset inter_subset_right
  have h2 : closure ((Tantibar c)^[n] '' (A ∩ closedBall 0 R)) ⊆
      (Tantibar c)^[n] '' closure (A ∩ closedBall 0 R) :=
    closure_minimal (image_mono subset_closure) (hcpt.image hF).isClosed
  obtain ⟨a, ha, rfl⟩ := h2 h1
  exact ⟨a, closure_mono inter_subset_left ha, rfl⟩

/-! ### Even iterates map every sector onto the escaping set -/

lemma rpt_pow (a φ : ℝ) (n : ℕ) : rpt a φ ^ n = rpt (n * a) (n * φ) := by
  rw [rpt, rpt, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma escaping_subset_image_sector {c : ℂ} (hc : c ∈ Mandelbar) {φ₀ φ₁ : ℝ} {m : ℕ}
    (hm : 1 < (4 : ℝ) ^ m * (φ₁ - φ₀)) :
    (filled c)ᶜ ⊆
      (Tantibar c)^[2 * m] '' {z | ∃ u, 0 < u ∧ ∃ φ, φ₀ < φ ∧ φ < φ₁ ∧ z = bpt c u φ} := by
  intro z hz
  have hb := bchart_bottcher hc
  have hzs : z ∈ (bchart c).source := by rw [hb.1]; exact hz
  have hwt : bchart c z ∈ (bchart c).target := (bchart c).map_source hzs
  have hw1 : 1 < ‖bchart c z‖ := by
    have := hwt
    rw [hb.2.1] at this
    exact this
  have hw0 : bchart c z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hw1
    linarith
  set u₀ := Real.log ‖bchart c z‖ with hu₀def
  have hu₀ : 0 < u₀ := Real.log_pos hw1
  set ψ := arg (bchart c z) / (2 * π) with hψdef
  have hwr : bchart c z = rpt u₀ ψ := by
    rw [rpt]
    conv_lhs => rw [← Complex.exp_log hw0]
    congr 1
    rw [Complex.log, hu₀def, hψdef]
    push_cast
    field_simp
  set N : ℝ := (4 : ℝ) ^ m with hNdef
  have hN : 0 < N := by positivity
  set k : ℤ := ⌊N * φ₀ - ψ⌋ + 1 with hkdef
  have hk1 : N * φ₀ - ψ < k := by
    rw [hkdef]
    push_cast
    exact Int.lt_floor_add_one _
  have hk2 : (k : ℝ) ≤ N * φ₀ - ψ + 1 := by
    rw [hkdef]
    push_cast
    linarith [Int.floor_le (N * φ₀ - ψ)]
  set φ := (ψ + k) / N with hφdef
  have hφ₀ : φ₀ < φ := by
    rw [hφdef, lt_div_iff₀ hN]
    linarith
  have hφ₁ : φ < φ₁ := by
    rw [hφdef, div_lt_iff₀ hN]
    nlinarith
  have hu : 0 < u₀ / N := div_pos hu₀ hN
  refine ⟨bpt c (u₀ / N) φ, ⟨u₀ / N, hu, φ, hφ₀, hφ₁, rfl⟩, ?_⟩
  have hy : bpt c (u₀ / N) φ ∈ Escaping c := by
    have h := bpt_mem_source hc hu φ
    rw [hb.1] at h
    exact h
  have hFy : (Tantibar c)^[2 * m] (bpt c (u₀ / N) φ) ∈ (bchart c).source := by
    rw [hb.1]
    exact escaping_iterate hy _
  apply (bchart c).injOn hFy hzs
  rw [hb.conj_even hy m, bchart_bpt hc hu, rpt_pow, hwr]
  have e1 : ((4 ^ m : ℕ) : ℝ) * (u₀ / N) = u₀ := by
    rw [hNdef]
    push_cast
    field_simp
  have e2 : ((4 ^ m : ℕ) : ℝ) * φ = ψ + k := by
    rw [hφdef, hNdef]
    push_cast
    field_simp
  rw [e1, e2, rpt_add_int]

/-- Every open sector reaches the filled Julia set away from any given point. -/
theorem exists_filled_mem_closure_sector {c : ℂ} (hc : c ∈ Mandelbar) {φ₀ φ₁ : ℝ}
    (h : φ₀ < φ₁) (q : ℂ) :
    ∃ x ∈ closure {z | ∃ u, 0 < u ∧ ∃ φ, φ₀ < φ ∧ φ < φ₁ ∧ z = bpt c u φ},
      x ∈ filled c ∧ x ≠ q := by
  have hpos : 0 < φ₁ - φ₀ := by linarith
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / (φ₁ - φ₀)) (by norm_num : (1 : ℝ) < 4)
  have hm' : 1 < (4 : ℝ) ^ m * (φ₁ - φ₀) := by
    rw [div_lt_iff₀ hpos] at hm
    linarith
  obtain ⟨μ, hμ, hμ0, hμc, hμc'⟩ := exists_extremal hc
  set A := {z | ∃ u, 0 < u ∧ ∃ φ, φ₀ < φ ∧ φ < φ₁ ∧ z = bpt c u φ} with hA
  have hsub : closure (filled c)ᶜ ⊆ (Tantibar c)^[2 * m] '' closure A :=
    (closure_mono (escaping_subset_image_sector hc hm')).trans
      (closure_image_iterate_subset c _ A)
  by_contra hcon
  push Not at hcon
  have key : ∀ ν ∈ closure (filled c)ᶜ, ν ∈ filled c → ν = (Tantibar c)^[2 * m] q := by
    intro ν hν hνf
    obtain ⟨y, hy, rfl⟩ := hsub hν
    have hyf : y ∈ filled c := by
      by_contra hyf
      exact (escaping_iterate (show y ∈ Escaping c from hyf) (2 * m)) hνf
    rw [hcon y hy hyf]
  have h1 := key μ hμc hμ
  have h2 := key (-μ) hμc' (neg_mem_filled hμ)
  apply hμ0
  have : μ = -μ := h1.trans h2.symm
  linear_combination (1 / 2 : ℂ) * this

/-- **Root separation.** If two rays of distinct angles land at the same point `p`, then the
filled Julia set minus `p` is not preconnected. -/
theorem not_isPreconnected_of_two_rays {c : ℂ} (hc : c ∈ Mandelbar) {θ₁ θ₂ : ℝ}
    (h12 : θ₁ < θ₂) (h21 : θ₂ < θ₁ + 1) {p : ℂ}
    (hl₁ : Tendsto (fun u => bpt c u θ₁) (𝓝[>] 0) (𝓝 p))
    (hl₂ : Tendsto (fun u => bpt c u θ₂) (𝓝[>] 0) (𝓝 p)) :
    ¬ IsPreconnected ({w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M} \ {p}) := by
  obtain ⟨x₁, hx₁, hK₁, hp₁⟩ := exists_filled_mem_closure_sector hc h12 p
  obtain ⟨x₂, hx₂, hK₂, hp₂⟩ := exists_filled_mem_closure_sector hc h21 p
  exact not_isPreconnected_of_sectors hc h12 h21 hl₁ hl₂ hx₁ hx₂ hK₁ hK₂ hp₁ hp₂

/-! ### The rays of angle `k / 1023` -/

lemma rayPoint_eq_rpt (k : ℤ) (s : ℝ) : rayPoint k s = rpt ((1024 : ℝ) ^ s) (k / 1023) := by
  unfold rayPoint rpt
  congr 1
  push_cast
  ring

lemma ray_bchart_eq_bpt (c : ℂ) (k : ℤ) (s : ℝ) :
    ray (bchart c) k s = bpt c ((1024 : ℝ) ^ s) (k / 1023) := by
  rw [ray, rayPoint_eq_rpt, bpt]

/-- Landing of a ray in the time parametrization gives landing in the potential
parametrization. -/
lemma tendsto_bpt_of_ray {c p : ℂ} {k : ℤ} (hl : Tendsto (ray (bchart c) k) atBot (𝓝 p)) :
    Tendsto (fun u => bpt c u (k / 1023)) (𝓝[>] 0) (𝓝 p) := by
  have hlog : Tendsto (fun u : ℝ => Real.logb 1024 u) (𝓝[>] 0) atBot := by
    have h := Real.tendsto_log_nhdsGT_zero
    have hpos : 0 < Real.log 1024 := Real.log_pos (by norm_num)
    exact h.atBot_div_const hpos
  refine (hl.comp hlog).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  simp only [Function.comp_apply, ray_bchart_eq_bpt]
  rw [Real.rpow_logb (by norm_num) (by norm_num) hu]

lemma rpow_1024_half : (1024 : ℝ) ^ (1 / 2 : ℝ) = 32 := by
  rw [show (1024 : ℝ) = 32 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

lemma conj_rayPoint_pow (k : ℤ) (s : ℝ) :
    conj (rayPoint k s) ^ 32 = rayPoint (-32 * k) (s + 1 / 2) := by
  rw [rayPoint, rayPoint, ← Complex.exp_conj, ← Complex.exp_nat_mul,
    Real.rpow_add (by norm_num), rpow_1024_half]
  congr 1
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- `f_c^5` maps the ray of angle `k / 1023` onto the ray of angle `-32 k / 1023`. -/
lemma iterate_five_ray {c : ℂ} (hc : c ∈ Mandelbar) (k : ℤ) (s : ℝ) :
    (Tantibar c)^[5] (ray (bchart c) k s) = ray (bchart c) (-32 * k) (s + 1 / 2) := by
  have hb := bchart_bottcher hc
  have h1 : (Tantibar c)^[5] (ray (bchart c) k s) ∈ (bchart c).source := by
    rw [hb.1]
    exact escaping_iterate (hb.ray_mem k s) 5
  have h2 : ray (bchart c) (-32 * k) (s + 1 / 2) ∈ (bchart c).source := by
    rw [hb.1]
    exact hb.ray_mem _ _
  apply (bchart c).injOn h1 h2
  rw [hb.conj_five (hb.ray_mem k s), hb.b_ray, hb.b_ray, conj_rayPoint_pow]

/-- **Root separation at a periodic access.** If the ray of angle `k / 1023` (with `31 ∤ k`)
lands at a fixed point `p` of `f_c^5`, then the filled Julia set minus `p` is not
preconnected. -/
theorem not_isPreconnected_of_ray_period_five {c : ℂ} (hc : c ∈ Mandelbar) {k : ℤ}
    (hk : ¬ (31 : ℤ) ∣ k) {p : ℂ} (hl : Tendsto (ray (bchart c) k) atBot (𝓝 p))
    (hp : (Tantibar c)^[5] p = p) :
    ¬ IsPreconnected ({w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M} \ {p}) := by
  -- the image ray lands at `f^5 p = p`
  have hl' : Tendsto (ray (bchart c) (-32 * k)) atBot (𝓝 p) := by
    have h1 : Tendsto (fun s => (Tantibar c)^[5] (ray (bchart c) k (s - 1 / 2))) atBot
        (𝓝 ((Tantibar c)^[5] p)) :=
      ((continuous_iterate_tantibar' c 5).tendsto p).comp
        (hl.comp (tendsto_atBot_add_const_right _ (-(1 / 2)) tendsto_id))
    rw [hp] at h1
    refine h1.congr (fun s => ?_)
    rw [iterate_five_ray hc]
    congr 1
    ring
  have hb₁ := tendsto_bpt_of_ray hl
  have hb₂ := tendsto_bpt_of_ray hl'
  -- normalize the second angle into `(θ₁, θ₁ + 1)`
  set θ₁ : ℝ := (k : ℝ) / 1023 with hθ₁
  set θ' : ℝ := ((-32 * k : ℤ) : ℝ) / 1023 with hθ'
  set n : ℤ := ⌊θ' - θ₁⌋ with hn
  have hnot : θ' - θ₁ ≠ n := by
    intro h
    have h33 : ((-33 * k : ℤ) : ℝ) = ((1023 * n : ℤ) : ℝ) := by
      push_cast
      rw [hθ', hθ₁] at h
      push_cast at h
      field_simp at h
      linarith
    have h33' := Int.cast_injective h33
    apply hk
    exact ⟨-n, by omega⟩
  have hlo : θ₁ < θ' - n := by
    have := Int.floor_le (θ' - θ₁)
    rw [← hn] at this
    have : (n : ℝ) ≠ θ' - θ₁ := fun h => hnot h.symm
    rcases lt_or_eq_of_le (Int.floor_le (θ' - θ₁)) with h | h
    · rw [← hn] at h
      linarith
    · rw [← hn] at h
      exact absurd h this
  have hhi : θ' - n < θ₁ + 1 := by
    have := Int.lt_floor_add_one (θ' - θ₁)
    rw [← hn] at this
    linarith
  have hb₂' : Tendsto (fun u => bpt c u (θ' - n)) (𝓝[>] 0) (𝓝 p) := by
    have : (fun u => bpt c u (θ' - n)) = fun u => bpt c u (((-32 * k : ℤ) : ℝ) / 1023) := by
      funext u
      rw [show θ' - n = θ' + ((-n : ℤ) : ℝ) by push_cast; ring, bpt_add_int]
    rw [this]
    exact hb₂
  exact not_isPreconnected_of_two_rays hc hlo hhi hb₁ hb₂'

/-- **Root and access from a period-five landing.** For any Böttcher coordinate `b` of a
Mandelbar parameter (for instance the one of o067), if the ray of angle `k / 1023` (`31 ∤ k`)
lands at a fixed point `z` of `f_c^5`, then `K_c \ {z}` is not preconnected and the ray is a
periodic escaping access to `z`: the conjuncts `Root` and `Access` of o064. -/
theorem root_access_of_ray_period_five {c : ℂ} (hc : c ∈ Mandelbar)
    {b : OpenPartialHomeomorph ℂ ℂ} (hb : Bottcher c b) {k : ℤ} (hk : ¬ (31 : ℤ) ∣ k) {z : ℂ}
    (hl : Tendsto (ray b k) atBot (𝓝 z)) (hz : (Tantibar c)^[5] z = z) :
    ¬ IsPreconnected ({w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M} \ {z}) ∧
      Access c z (ray b k) := by
  have hrays := ray_eq_bchart_ray hc hb k
  rw [hrays] at hl
  refine ⟨not_isPreconnected_of_ray_period_five hc hk hl hz, ?_⟩
  rw [hrays]
  exact (bchart_bottcher hc).access_of_ray hk hl

end Submission.Obl.attachment_periodic_access_height
