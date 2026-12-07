import Submission.Lib.BR3CollisionGain.Endpoint
import Submission.Lib.BR3CollisionGain.Eventually
import Submission.Lib.BR3CollisionGain.Budgets

/-!
# Collision or gain, with all parameters chosen

Own code of session x0514 (o141).

`collision_or_gain`: assume incidence rates `Rate s d t` and `Rate s' d t'` (accepted
`BR3TwoSided.Rate`) with `s < s'`, `t < t'` and `s' - s < ζ`. Then there are `β ∈ (0,1/2]`,
`η₀ > 0` and `D₀ > 0` with the following property. Every two-sided configuration at
`ρ < D₀`, `η ≤ η₀` with `#⋃T < ρ^(-(t + (t'-t)/4)) m` carries spatial collision
`ρ^(b(s+ζ)) ≤ W(ρ^b, ρ^(1-b))` at some `b ∈ [β, 1/2]`. Here
`W = conditionalCollision · · · (slopeLabel (ρ^b)) (spatialLabel (ρ^(1-b)))` is the
frozen statistic. The configuration is arbitrary: no source is selected, and the
conclusion is about the configuration given.
-/

namespace Submission.Lib.BR3CollisionGain

open Finset Filter Topology
open Submission.Lib.BR3TwoSided (Plane Configuration Lower Upper Rate)
open Submission.Lib.BR3SpreadBush (ZCfg)

theorem configuration_of_zcfg {ρ η s d : ℝ} {P : Finset Plane} {m : ℕ}
    {T : Plane → Finset Plane} (h : ZCfg ρ η s d P m T) : Configuration ρ η s d P m T :=
  ⟨h.nonempty, h.box, h.sep, h.frost, h.mpos, h.fiber⟩


/-- **Collision or gain**, with an explicit dyadic level: the witness scale is
`h = 2^j √ρ ≤ ρ^β`, with spatial mesh `√ρ / 2^j`. -/
theorem collision_or_gain_dyadic {s d t s' t' ζ : ℝ} (hs : 0 < s) (hss' : s < s')
    (hd0 : 0 ≤ d) (hd2 : d ≤ 2) (htt' : t < t') (hζ : s' - s < ζ)
    (hR : Rate s d t) (hR' : Rate s' d t') :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 2 ∧ ∃ η₀ D₀ : ℝ, 0 < η₀ ∧ 0 < D₀ ∧
      ∀ ρ η : ℝ, 0 < ρ → ρ < D₀ → 0 ≤ η → η ≤ η₀ →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        Configuration ρ η s d P m T → Lower ρ η d P → (∀ x ∈ P, Lower ρ η s (T x)) →
        ((P.biUnion T).card : ℝ) < ρ ^ (-(t + (t' - t) / 4)) * m →
        ∃ j : ℕ, (2 : ℝ) ^ j * Real.sqrt ρ ≤ ρ ^ β ∧
          ((2 : ℝ) ^ j * Real.sqrt ρ) ^ (s + ζ) ≤
            conditionalCollision P m T (slopeLabel ((2 : ℝ) ^ j * Real.sqrt ρ))
              (spatialLabel (Real.sqrt ρ / 2 ^ j)) := by
  classical
  -- exponents
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = t' - t := ⟨_, rfl⟩
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = s' - s := ⟨_, rfl⟩
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = ζ - σ := ⟨_, rfl⟩
  have hG : 0 < G := by rw [hGdef]; linarith
  have hσ : 0 < σ := by rw [hσdef]; linarith
  have hε : 0 < ε := by rw [hεdef, hσdef]; linarith
  have hα : 0 < G / 16 := by positivity
  obtain ⟨ηR, DR, cR, hηR, hDR, hcR, hRb⟩ := hR (G / 16) hα
  obtain ⟨ηR', DR', cR', hηR', hDR', hcR', hRb'⟩ := hR' (G / 16) hα
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = min (1 / 2) (ηR' / (8 * σ)) := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβdef]; exact lt_min (by norm_num) (by positivity)
  have hβ12 : β ≤ 1 / 2 := by rw [hβdef]; exact min_le_left _ _
  have hβσ : β * σ ≤ ηR' / 8 := by
    have : β ≤ ηR' / (8 * σ) := by rw [hβdef]; exact min_le_right _ _
    calc β * σ ≤ ηR' / (8 * σ) * σ := mul_le_mul_of_nonneg_right this hσ.le
      _ = ηR' / 8 := by field_simp
  obtain ⟨η₀, hη₀def⟩ : ∃ η₀ : ℝ,
      η₀ = min (min (G / 32) (s / 4)) (min (min (ηR / 12) (ηR' / 8)) 1) := ⟨_, rfl⟩
  have hη₀ : 0 < η₀ := by
    rw [hη₀def]
    exact lt_min (lt_min (by positivity) (by positivity))
      (lt_min (lt_min (by positivity) (by positivity)) one_pos)
  -- constants of the small-scale conditions
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = d + s + 2 := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hcdef]; linarith
  obtain ⟨b0, hb0def⟩ : ∃ b0 : ℝ, b0 = c / Real.log 2 := ⟨_, rfl⟩
  have hb0 : 0 ≤ b0 := by rw [hb0def]; exact div_nonneg hc0 (Real.log_nonneg (by norm_num))
  obtain ⟨C1, hC1def⟩ : ∃ C1 : ℝ,
      C1 = 6 + 32 * 2 ^ s' * (2 * 4 ^ s' + 8 ^ s * 4 ^ σ) := ⟨_, rfl⟩
  obtain ⟨C3, hC3def⟩ : ∃ C3 : ℝ,
      C3 = cR * cR' * 5 ^ (-t' + G / 16) / (2592 * 864 * 2 ^ s) := ⟨_, rfl⟩
  have hC3 : 0 < C3 := by rw [hC3def]; positivity
  have E : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ ∧ ρ < 1 / 64 ∧ ρ < DR ^ 2 ∧ ρ < (DR' / 5) ^ 2 ∧
      16 * 2 ^ ε / (2 ^ ε - 1) ≤ ρ ^ (-(β * ε)) ∧
      (18 * 48 * 2 ^ s) * (16 + b0 * Real.log ρ⁻¹) ^ 1 ≤ ρ ^ (-(s / 4)) ∧
      (864 * 18 ^ s) * (16 + b0 * Real.log ρ⁻¹) ^ 1 ≤ ρ ^ (-(ηR / 4)) ∧
      (9 * 2026 * 16 * 72 * 3) * (16 + b0 * Real.log ρ⁻¹) ^ 1 ≤ ρ ^ (-(ηR / 3)) ∧
      (288 * C1 * 5 ^ ηR') * (16 + b0 * Real.log ρ⁻¹) ^ 3 ≤ ρ ^ (-(ηR' / 4)) ∧
      (1 / C3) * (16 + b0 * Real.log ρ⁻¹) ^ 1 ≤ ρ ^ (-(G / 8)) ∧
      2 ≤ ρ ^ (-(3 * s / 4)) := by
    filter_upwards [eventually_pos_nhdsGT, eventually_lt_nhdsGT (by norm_num : (0 : ℝ) < 1 / 64),
      eventually_lt_nhdsGT (by positivity : (0 : ℝ) < DR ^ 2),
      eventually_lt_nhdsGT (by positivity : (0 : ℝ) < (DR' / 5) ^ 2),
      eventually_le_rpow_neg (16 * 2 ^ ε / (2 ^ ε - 1)) (by positivity : 0 < β * ε),
      eventually_log_pow_le (18 * 48 * 2 ^ s) 16 b0 1 (by positivity : 0 < s / 4)
        (by norm_num) hb0,
      eventually_log_pow_le (864 * 18 ^ s) 16 b0 1 (by positivity : 0 < ηR / 4)
        (by norm_num) hb0,
      eventually_log_pow_le (9 * 2026 * 16 * 72 * 3) 16 b0 1 (by positivity : 0 < ηR / 3)
        (by norm_num) hb0,
      eventually_log_pow_le (288 * C1 * 5 ^ ηR') 16 b0 3 (by positivity : 0 < ηR' / 4)
        (by norm_num) hb0,
      eventually_log_pow_le (1 / C3) 16 b0 1 (by positivity : 0 < G / 8) (by norm_num) hb0,
      eventually_le_rpow_neg 2 (by positivity : 0 < 3 * s / 4)]
      with ρ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  obtain ⟨D₀, hD₀, hcond⟩ := exists_threshold E
  refine ⟨β, hβ0, hβ12, η₀, D₀, hη₀, hD₀, ?_⟩
  intro ρ η hρ hρD hη hηη₀ P m T hC hL hLT hbad
  obtain ⟨-, hρ64, hρDR, hρDR', hbud, hc4, hc5, hc6, hc7, hc8, hc9⟩ := hcond ρ hρ hρD
  by_contra hno
  push Not at hno
  -- basic facts
  have hρ1 : ρ < 1 := by linarith only [hρ64]
  have hηG : η ≤ G / 32 := hηη₀.trans (by rw [hη₀def]; exact (min_le_left _ _).trans (min_le_left _ _))
  have hηs : η ≤ s / 4 := hηη₀.trans (by rw [hη₀def]; exact (min_le_left _ _).trans (min_le_right _ _))
  have hηR12 : η ≤ ηR / 12 := hηη₀.trans (by
    rw [hη₀def]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hηR'8 : η ≤ ηR' / 8 := hηη₀.trans (by
    rw [hη₀def]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hη1 : η ≤ 1 := hηη₀.trans (by
    rw [hη₀def]; exact (min_le_right _ _).trans (min_le_right _ _))
  have rle : ∀ a b : ℝ, b ≤ a → ρ ^ a ≤ ρ ^ b := fun a b hab =>
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le hab
  -- the mesh
  obtain ⟨Δ, hΔdef⟩ : ∃ Δ : ℝ, Δ = Real.sqrt ρ := ⟨_, rfl⟩
  have hΔ : 0 < Δ := by rw [hΔdef]; exact Real.sqrt_pos.mpr hρ
  have hΔρ : Δ * Δ = ρ := by rw [hΔdef]; exact Real.mul_self_sqrt hρ.le
  have hΔpow : ∀ y : ℝ, Δ ^ y = ρ ^ (y / 2) := by
    intro y
    rw [hΔdef, Real.sqrt_eq_rpow, ← Real.rpow_mul hρ.le]
    ring_nf
  have hΔsmall : Δ ≤ 1 / 8 := by nlinarith only [hΔρ, hρ64, hΔ]
  have hΔa : Δ < DR := by nlinarith only [hΔρ, hρDR, hΔ, hDR]
  have h5a : 5 * Δ < DR' := by nlinarith only [hΔρ, hρDR', hΔ, hDR']
  -- the configuration
  have hC' := hC
  obtain ⟨hPne, hPbox, hPsep, hPU, hm, hT⟩ := hC'
  have hPpop := Submission.Lib.BR3TwoSided.population_bounds hρ hρ1.le hPne hPsep hPU hL
  obtain ⟨x0, hx0⟩ := hPne
  have hT0 := hT x0 hx0
  have hTne : (T x0).Nonempty := card_pos.mp (by rw [hT0.1]; exact hm)
  have hmpop := Submission.Lib.BR3TwoSided.population_bounds hρ hρ1.le hTne hT0.2.2.1
    hT0.2.2.2.1 (hLT x0 hx0)
  rw [hT0.1] at hmpop
  have hm2 : 2 ≤ m := by
    have h1 : ρ ^ (-(3 * s / 4)) ≤ ρ ^ (η - s) := rle _ _ (by linarith only [hηs])
    have : (2 : ℝ) ≤ m := hc9.trans (h1.trans hmpop.1)
    exact_mod_cast this
  -- the logarithmic size
  obtain ⟨J, hJdef⟩ : ∃ J : ℕ, J = ⌈c * Real.logb 2 ρ⁻¹ + 15⌉₊ := ⟨_, rfl⟩
  have hJb := log_size hρ hρ1 hc0
  rw [← hJdef] at hJb
  have hJle : (J : ℝ) ≤ 16 + b0 * Real.log ρ⁻¹ := by rw [hb0def]; exact hJb.2
  have hlog0 : 0 ≤ Real.log ρ⁻¹ := Real.log_nonneg (one_le_inv_iff₀.mpr ⟨hρ, hρ1.le⟩)
  have hJ0 : (0 : ℝ) ≤ J := by positivity
  have hJ1 : (1 : ℝ) ≤ J := by
    have h15 : (15 : ℝ) ≤ c * Real.logb 2 ρ⁻¹ + 15 := by
      have : 0 ≤ Real.logb 2 ρ⁻¹ := Real.logb_nonneg (by norm_num)
        (one_le_inv_iff₀.mpr ⟨hρ, hρ1.le⟩)
      nlinarith only [hc0, this]
    have := Nat.le_ceil (c * Real.logb 2 ρ⁻¹ + 15)
    rw [← hJdef] at this
    linarith only [h15, this]
  have hJPm : P.card * m < 2 ^ J := by
    have h1 : ((P.card : ℝ) * m) ≤ (100 * ρ ^ (-d - η)) * (100 * ρ ^ (-s - η)) :=
      mul_le_mul hPpop.2 hmpop.2 (by positivity) (by positivity)
    have h2 : (100 * ρ ^ (-d - η)) * (100 * ρ ^ (-s - η)) ≤ 10000 * ρ ^ (-c) := by
      rw [show (100 * ρ ^ (-d - η)) * (100 * ρ ^ (-s - η)) =
        10000 * (ρ ^ (-d - η) * ρ ^ (-s - η)) by ring, ← Real.rpow_add hρ]
      apply mul_le_mul_of_nonneg_left (rle _ _ (by rw [hcdef]; linarith)) (by norm_num)
    have h3 : (10000 : ℝ) * ρ ^ (-c) < 2 ^ 15 * ρ ^ (-c) := by
      have : 0 < ρ ^ (-c) := Real.rpow_pos_of_pos hρ _
      nlinarith only [this]
    have h4 : ((P.card * m : ℕ) : ℝ) < ((2 ^ J : ℕ) : ℝ) := by
      push_cast
      linarith [hJb.1]
    exact_mod_cast h4
  -- the dyadic levels
  have hΔhalf : Δ = ρ ^ ((1 : ℝ) / 2) := by rw [← hΔpow 1, Real.rpow_one]
  have hρβ : Δ ≤ ρ ^ β := by rw [hΔhalf]; exact rle _ _ (by linarith only [hβ12])
  have hX1 : 1 ≤ ρ ^ β / Δ := (one_le_div hΔ).mpr hρβ
  obtain ⟨J₀, hJ₀def⟩ : ∃ J₀ : ℕ, J₀ = ⌊Real.logb 2 (ρ ^ β / Δ)⌋₊ := ⟨_, rfl⟩
  have hlev := dyadic_top hX1
  rw [← hJ₀def] at hlev
  have hlevA : 2 ^ J₀ * Δ ≤ ρ ^ β := (le_div_iff₀ hΔ).mp hlev.1
  have hlevB : ρ ^ β < 2 ^ (J₀ + 1) * Δ := (div_lt_iff₀ hΔ).mp hlev.2
  obtain ⟨R₀, hR₀def⟩ : ∃ R₀ : ℝ, R₀ = 2 ^ J₀ * Δ / 2 := ⟨_, rfl⟩
  have h2J : (1 : ℝ) ≤ 2 ^ J₀ := one_le_pow₀ (by norm_num)
  have hR₀ : 0 < R₀ := by rw [hR₀def]; positivity
  have hρR₀ : ρ ≤ R₀ := by rw [hR₀def, ← hΔρ]; nlinarith only [h2J, hΔsmall, hΔ]
  have hρβ1 : ρ ^ β ≤ 1 := Real.rpow_le_one hρ.le hρ1.le hβ0.le
  have hR₀1 : R₀ ≤ 1 := by rw [hR₀def]; linarith only [hlevA, hρβ1]
  have hR₀low : ρ ^ β / 4 < R₀ := by
    rw [hR₀def]
    have : (2 : ℝ) ^ (J₀ + 1) * Δ = 2 * (2 ^ J₀ * Δ) := by ring
    linarith only [hlevB, this]
  -- low collision at every level
  have hlowj : ∀ j ∈ range (J₀ + 1), conditionalCollision P m T (slopeLabel (2 ^ j * Δ))
      (spatialLabel (Δ / 2 ^ j)) ≤ ((2 : ℝ) ^ j * Δ) ^ (s + ζ) := by
    intro j hj
    have hjJ : j ≤ J₀ := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hnβ : ((2 ^ j : ℕ) : ℝ) * Δ ≤ ρ ^ β := by
      push_cast
      calc (2 : ℝ) ^ j * Δ ≤ 2 ^ J₀ * Δ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hjJ) hΔ.le
        _ ≤ ρ ^ β := hlevA
    push_cast at hnβ
    rw [hΔdef] at hnβ ⊢
    exact (hno j hnβ).le
  have hbudget : ∑ j ∈ range (J₀ + 1), conditionalCollision P m T (slopeLabel (2 ^ j * Δ))
      (spatialLabel (Δ / 2 ^ j)) / (1 * (2 ^ j * Δ) ^ s') ≤ 1 / 16 := by
    have hpos2 : (0 : ℝ) < 2 ^ ε - 1 := by
      have : (1 : ℝ) < 2 ^ ε := Real.one_lt_rpow (by norm_num) hε
      linarith only [this]
    calc _ ≤ ∑ j ∈ range (J₀ + 1), ((2 : ℝ) ^ j * Δ) ^ ε := by
          apply sum_le_sum
          intro j hj
          have hpos : (0 : ℝ) < 2 ^ j * Δ := by positivity
          rw [one_mul, div_le_iff₀ (Real.rpow_pos_of_pos hpos _)]
          calc _ ≤ ((2 : ℝ) ^ j * Δ) ^ (s + ζ) := hlowj j hj
            _ = ((2 : ℝ) ^ j * Δ) ^ ε * ((2 : ℝ) ^ j * Δ) ^ s' := by
                rw [← Real.rpow_add hpos]; congr 1; rw [hεdef, hσdef]; ring
      _ ≤ ((2 : ℝ) ^ (J₀ + 1) * Δ) ^ ε / ((2 : ℝ) ^ ε - 1) := geom_budget_le hΔ hε J₀
      _ ≤ (2 * ρ ^ β) ^ ε / ((2 : ℝ) ^ ε - 1) := by
          apply div_le_div_of_nonneg_right _ hpos2.le
          apply Real.rpow_le_rpow (by positivity) _ hε.le
          rw [pow_succ]; linarith only [hlevA]
      _ = 2 ^ ε * ρ ^ (β * ε) / ((2 : ℝ) ^ ε - 1) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hρ.le]
      _ ≤ 1 / 16 := by
          have hk : 0 < ρ ^ (β * ε) := Real.rpow_pos_of_pos hρ _
          have hinv : ρ ^ (-(β * ε)) * ρ ^ (β * ε) = 1 := by
            rw [← Real.rpow_add hρ]; simp
          have := mul_le_mul_of_nonneg_right hbud hk.le
          rw [hinv] at this
          rw [div_le_iff₀ hpos2]
          have e : 16 * 2 ^ ε / (2 ^ ε - 1) * ρ ^ (β * ε) =
              16 * (2 ^ ε * ρ ^ (β * ε)) / (2 ^ ε - 1) := by ring
          rw [e, div_le_iff₀ hpos2] at this
          linarith only [this]
  -- the zoom fibre size
  have hm2' := half_bounds hm2
  obtain ⟨m', hm'def⟩ : ∃ m' : ℕ, m' = m / 2 := ⟨_, rfl⟩
  rw [← hm'def] at hm2'
  have hmpos : (0 : ℝ) ≤ m := by positivity
  have hJpos : (0 : ℝ) < J := by linarith only [hJ1]
  have hJpow : ∀ (C : ℝ) (k : ℕ), 0 ≤ C →
      C * (J : ℝ) ^ k ≤ C * (16 + b0 * Real.log ρ⁻¹) ^ k :=
    fun C k hC => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hJ0 hJle k) hC
  have hJc4 : 18 * 48 * 2 ^ s * (J : ℝ) ≤ ρ ^ (-(s / 4)) := by
    have := (hJpow (18 * 48 * 2 ^ s) 1 (by positivity)).trans hc4; rwa [pow_one] at this
  have hJc5 : 864 * 18 ^ s * (J : ℝ) ≤ ρ ^ (-(ηR / 4)) := by
    have := (hJpow (864 * 18 ^ s) 1 (by positivity)).trans hc5; rwa [pow_one] at this
  have hJc6 : (9 * 2026 * 16 * 72 * 3) * (J : ℝ) ≤ ρ ^ (-(ηR / 3)) := by
    have := (hJpow (9 * 2026 * 16 * 72 * 3) 1 (by norm_num)).trans hc6; rwa [pow_one] at this
  have hC10 : 0 ≤ C1 := by rw [hC1def]; positivity
  have hJc7 : (288 * C1 * 5 ^ ηR') * (J : ℝ) ^ 3 ≤ ρ ^ (-(ηR' / 4)) :=
    (hJpow _ 3 (by positivity)).trans hc7
  have hJc8 : 1 / C3 * (J : ℝ) ≤ ρ ^ (-(G / 8)) := by
    have := (hJpow (1 / C3) 1 (by positivity)).trans hc8; rwa [pow_one] at this
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = ρ ^ η / (48 * J * (2 ^ s * Δ ^ s)) := ⟨_, rfl⟩
  have hx18 : 18 ≤ x := by
    rw [hxdef]; exact budget_x18 hρ hρ1 hηs hJpos rfl (hΔpow s) hJc4
  obtain ⟨n0, hn0def⟩ : ∃ n0 : ℕ, n0 = ⌊x⌋₊ := ⟨_, rfl⟩
  have hfl := floor_bounds hx18
  rw [← hn0def] at hfl
  have hmz : 0 < n0 / 9 := Nat.div_pos hfl.1 (by norm_num)
  have hu0 : 0 < ρ ^ η := Real.rpow_pos_of_pos hρ η
  have hv0 : 0 < Δ ^ s := Real.rpow_pos_of_pos hΔ s
  have hρnegη : ρ ^ (-η) = (ρ ^ η)⁻¹ := Real.rpow_neg hρ.le η
  have hn0 : (n0 : ℝ) * (16 * J * (ρ ^ (-η) * (2 * Δ) ^ s * m)) ≤ m' := by
    rw [hρnegη, Real.mul_rpow (by norm_num) hΔ.le]
    exact budget_n0 hJpos hu0 hv0 hmpos hxdef hfl.2.2 hm2'.2.2
  have hconstS : ρ ^ (-η) * 9 ^ s * ρ ^ (-η) * Δ ^ (-s) ≤ Δ ^ (-ηR) * ((n0 / 9 : ℕ) : ℝ) := by
    rw [hρnegη, Real.rpow_neg hΔ.le s, hΔpow (-ηR)]
    exact budget_constS hρ hρ1 hJpos rfl hv0 hηR12 rfl hxdef hfl.2.1 hJc5
  have hconstP : ρ ^ (-η) * 3 ^ d * 2026 * (16 * J * m) * 72 ≤ Δ ^ (-ηR) * (m' * ρ ^ η) := by
    rw [hρnegη, hΔpow (-ηR)]
    exact budget_constP hρ hρ1 hJ0 rfl hmpos hηR12 hd2 rfl hm2'.2.2 hJc6
  -- the coarse budget
  obtain ⟨Ac, hAcdef⟩ : ∃ Ac : ℝ, Ac = ρ ^ (-η) * 4 * J + 8 * J * (4 * max (2 * 1 * 4 ^ s')
      (8 ^ s * ρ ^ (-η) * R₀ ^ (s - s'))) * 2 ^ s' + 2 := ⟨_, rfl⟩
  have hmax0 : 0 ≤ max (2 * 1 * 4 ^ s') (8 ^ s * ρ ^ (-η) * R₀ ^ (s - s')) :=
    le_max_of_le_left (by positivity)
  have hb1 : 0 ≤ 8 * (J : ℝ) * (4 * max (2 * 1 * 4 ^ s')
      (8 ^ s * ρ ^ (-η) * R₀ ^ (s - s'))) * 2 ^ s' := by positivity
  have hb2 : 0 ≤ ρ ^ (-η) * 4 * (J : ℝ) := by positivity
  have hAc1 : ρ ^ (-η) * 4 * J ≤ Ac := by rw [hAcdef]; linarith only [hb1]
  have hAc2 : 8 * J * (4 * max (2 * 1 * 4 ^ s') (8 ^ s * ρ ^ (-η) * R₀ ^ (s - s'))) * 2 ^ s'
      ≤ Ac := by rw [hAcdef]; linarith only [hb2]
  have hAc3 : 2 ≤ Ac := by rw [hAcdef]; linarith only [hb1, hb2]
  have hloss : 288 * ((J : ℝ) * J) * Ac ≤ (5 * Δ) ^ (-ηR') := by
    rw [hAcdef]
    exact budget_loss hρ hρ1 hη hβ0 hσ (by linarith only [hηR'8, hβσ]) hR₀low
      (by rw [hσdef]; ring) hJ1 hC1def hJc7 hΔ hΔpow
  -- the gain contradicts near-extremality
  have key := low_collision_gain
    (fun ρ' h1 h2 P' m'' T' hz => hRb ρ' h1 h2 P' m'' T' (configuration_of_zcfg hz))
    (fun ρ' h1 h2 P' m'' T' hz => hRb' ρ' h1 h2 P' m'' T' (configuration_of_zcfg hz))
    hcR hcR'.le hs.le hss'.le hd0 hd2 hρ hΔ hΔρ hΔa h5a hΔsmall hη P m T hC hL hLT
    hR₀ hρR₀ hR₀1 (le_of_eq hR₀def) one_pos le_rfl hbudget hJPm hm2'.1 hm2'.2.1 hn0 hmz
    hconstS hconstP hAc1 hAc2 hAc3 hloss
  have hfin := budget_final hρ hρ1 hΔ hΔpow hGdef hηG hcR hcR' hJpos hmpos hC3def hxdef
    hfl.2.1 hJc8
  rw [← hGdef] at hbad
  linarith only [hfin, key, hbad]

/-- **Collision or gain.** Every two-sided near-extremal configuration has the frozen
spatial collision `ρ^(b(s+ζ)) ≤ W(ρ^b, ρ^(1-b))` at some `b ∈ [β, 1/2]`. -/
theorem collision_or_gain {s d t s' t' ζ : ℝ} (hs : 0 < s) (hss' : s < s') (hd0 : 0 ≤ d)
    (hd2 : d ≤ 2) (htt' : t < t') (hζ : s' - s < ζ)
    (hR : Rate s d t) (hR' : Rate s' d t') :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 2 ∧ ∃ η₀ D₀ : ℝ, 0 < η₀ ∧ 0 < D₀ ∧
      ∀ ρ η : ℝ, 0 < ρ → ρ < D₀ → 0 ≤ η → η ≤ η₀ →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        Configuration ρ η s d P m T → Lower ρ η d P → (∀ x ∈ P, Lower ρ η s (T x)) →
        ((P.biUnion T).card : ℝ) < ρ ^ (-(t + (t' - t) / 4)) * m →
        ∃ b : ℝ, β ≤ b ∧ b ≤ 1 / 2 ∧
          ρ ^ (b * (s + ζ)) ≤
            conditionalCollision P m T (slopeLabel (ρ ^ b)) (spatialLabel (ρ ^ (1 - b))) := by
  obtain ⟨β, hβ0, hβ12, η₀, D₀, hη₀, hD₀, hmain⟩ :=
    collision_or_gain_dyadic hs hss' hd0 hd2 htt' hζ hR hR'
  refine ⟨β, hβ0, hβ12, η₀, min D₀ 1, hη₀, lt_min hD₀ one_pos, ?_⟩
  intro ρ η hρ hρD hη hηη₀ P m T hC hL hLT hbad
  obtain ⟨j, hjβ, hj⟩ := hmain ρ η hρ (hρD.trans_le (min_le_left _ _)) hη hηη₀ P m T hC hL
    hLT hbad
  have hρ1 : ρ < 1 := hρD.trans_le (min_le_right _ _)
  have hΔ : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ
  have hΔρ : Real.sqrt ρ * Real.sqrt ρ = ρ := Real.mul_self_sqrt hρ.le
  have hnβ : ((2 ^ j : ℕ) : ℝ) * Real.sqrt ρ ≤ ρ ^ β := by push_cast; exact hjβ
  obtain ⟨b, hb1, hb2, hρb, hρ1b⟩ :=
    exists_level_exponent hρ hρ1 hΔ hΔρ Nat.one_le_two_pow hnβ
  push_cast at hρb hρ1b
  refine ⟨b, hb1, hb2, ?_⟩
  rw [Real.rpow_mul hρ.le, hρb, hρ1b]
  exact hj

end Submission.Lib.BR3CollisionGain
