import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.GateColanding

/-!
# If the height bound fails, the characteristic rays land together beyond the gate

Let `c ∈ Mandelbar` be simple parabolic (`Data c z`, `Att c z Φ U`, `Rep c z Ψ R`) with the rays
`371/1023` and `404/1023` landing at `z`. If the height conclusion of the frozen statement fails for
the ray `371/1023` (`¬ HeightBound`), the tail of that ray in `Ψ`-coordinates stays at heights
`≤ L < |t|`, `t` the critical height (`tail_height_lt_of_not_heightBound`). The ray `404/1023` is the
image under `f^5`, i.e. `ξ ↦ ξ̄ + 1/2` in `Ψ`-coordinates (`ray_five`), so it has the same heights.
Given the single-parameter strip package of half-height `|t|`, every open-gate `a ∈ Mandelbar` near `c`
therefore has the two rays landing together (`colanding_of_not_heightBound`).
-/

open Complex Filter Topology Set Function Metric
open scoped ComplexConjugate Real
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

/-- `f^5` maps the ray of angle `k / 1023` to the ray of angle `k' / 1023`, `k' ≡ -32 k`, with the
time shifted by `1/2`. -/
theorem Bottcher.ray_five {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ} (h : Bottcher c b) {k k' : ℤ}
    (hk : (1023 : ℤ) ∣ k' + 32 * k) (s : ℝ) :
    (Tantibar c)^[5] (ray b k s) = ray b k' (s + 1 / 2) := by
  have h1 : (Tantibar c)^[5] (ray b k s) ∈ b.source := by
    rw [h.source_eq]; exact escaping_iterate (h.ray_mem k s) 5
  have h2 : ray b k' (s + 1 / 2) ∈ b.source := by rw [h.source_eq]; exact h.ray_mem k' _
  apply b.injOn h1 h2
  rw [h.conj_five (h.ray_mem k s), h.b_ray, h.b_ray]
  obtain ⟨m, hm⟩ := hk
  rw [rayPoint, rayPoint, ← Complex.exp_conj, ← Complex.exp_nat_mul,
    Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-m, ?_⟩
  have hpow : ((1024 : ℝ) ^ (s + 1 / 2) : ℝ) = 32 * (1024 : ℝ) ^ s := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 1024)]
    rw [show (1024 : ℝ) ^ ((1 : ℝ) / 2) = 32 by
      rw [show (1024 : ℝ) = 32 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num]
    ring
  have hk' : (k' : ℝ) = 1023 * m - 32 * k := by
    have : (k' : ℤ) = 1023 * m - 32 * k := by linarith
    exact_mod_cast this
  rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, hpow, hk']
  push_cast
  ring

/-- The critical height is eventually constant. -/
lemma eventually_im_const {c z : ℂ} {Φ : ℂ → ℂ} {U : Set ℂ} (hA : Att c z Φ U) :
    ∃ t₀ : ℝ, ∀ᶠ n : ℕ in atTop, (Φ ((Tantibar c)^[10 * n] c)).im = t₀ := by
  obtain ⟨-, -, hU5, -, -, -, hΦ5, -, hev⟩ := hA
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hF : ∀ w ∈ U, Φ ((Tantibar c)^[10] w) = Φ w + 1 := by
    intro w hw
    have h1 := hU5 hw
    rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply, hΦ5 _ h1, hΦ5 w hw]
    simp only [map_add, Complex.conj_conj, map_div₀, map_one, map_ofNat]
    ring
  refine ⟨(Φ ((Tantibar c)^[10 * N] c)).im, eventually_atTop.mpr ⟨N, fun n hn => ?_⟩⟩
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [show 10 * (n + 1) = 10 + 10 * n by ring, Function.iterate_add_apply,
      hF _ (hN n hn), Complex.add_im, Complex.one_im, add_zero, ih]

/-- **Tail heights below the critical height.** -/
theorem tail_height_lt_of_not_heightBound {c z : ℂ} {Φ Ψ : ℂ → ℂ} {R : ℝ}
    (hD : Data c z) (hR : Rep c z Ψ R) {γ : ℝ → ℂ} (hγ : Access c z γ) {t₀ : ℝ}
    (ht₀ : ∀ᶠ n : ℕ in atTop, (Φ ((Tantibar c)^[10 * n] c)).im = t₀)
    (hnot : ¬ HeightBound c z γ Φ Ψ R) :
    ∃ L < |t₀|, ∃ a₀ : ℝ, ∀ q : ℝ, q < a₀ → ∀ ξ : ℂ, ξ.re < -R - 2 → Ψ ξ = γ q →
      |ξ.im| ≤ L := by
  have h1 : ∃ a₁ : ℝ, ∀ q : ℝ, q < a₁ → ∀ ξ : ℂ, ξ.re < -R - 2 → Ψ ξ = γ q →
      |ξ.im| < |t₀| := by
    by_contra hcon
    push Not at hcon
    exact hnot ⟨t₀, ht₀, fun a => by
      obtain ⟨q, hq, ξ, hξ1, hξ2, hξ3⟩ := hcon a
      exact ⟨q, ξ, hq, hξ1, hξ2, hξ3⟩⟩
  obtain ⟨a₁, ha₁⟩ := h1
  obtain ⟨-, -, hz5, -, hd1, hd2, -⟩ := hD
  obtain ⟨a, η, hηc, hη, hηper⟩ := access_lift hz5 hd1 hd2 hγ hR (R + 2)
  set s₁ : ℝ := min a a₁ - 1 with hs₁
  have hs₁a : s₁ < a := by have := min_le_left a a₁; linarith
  have hs₁a₁ : s₁ < a₁ := by have := min_le_right a a₁; linarith
  -- the maximal height on a fundamental interval
  have hcont : ContinuousOn (fun q => |(η q).im|) (Icc (s₁ - 1) s₁) :=
    (continuous_abs.comp Complex.continuous_im).comp_continuousOn
      (hηc.mono fun q hq => show q < a by linarith [hq.2])
  obtain ⟨qm, hqm, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith : s₁ - 1 ≤ s₁)) hcont
  have hLlt : |(η qm).im| < |t₀| := by
    obtain ⟨h2, h3⟩ := hη qm (by linarith [hqm.2])
    exact ha₁ qm (by linarith [hqm.2]) (η qm) (by linarith) h3
  refine ⟨|(η qm).im|, hLlt, s₁, fun q hq ξ hξ1 hξ2 => ?_⟩
  -- move `q` into the fundamental interval
  set j : ℕ := ⌈s₁ - 1 - q⌉₊ with hj
  have hj1 : s₁ - 1 - q ≤ j := Nat.le_ceil _
  have hj2 : q + j ≤ s₁ := by
    rcases le_or_gt (s₁ - 1 - q) 0 with h | h
    · have : j = 0 := Nat.ceil_eq_zero.mpr h
      rw [this, Nat.cast_zero, add_zero]
      linarith
    · have := Nat.ceil_lt_add_one h.le
      linarith
  have hper : ∀ i : ℕ, ∀ p : ℝ, p < a → η (p - i) = η p - i := by
    intro i
    induction i with
    | zero => intro p _; simp
    | succ i ih =>
      intro p hp
      have := hηper (p - i) (by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith)
      push_cast
      rw [show p - (i + 1) = p - i - 1 by ring, this, ih p hp]
      ring
  have hqI : q + j ∈ Icc (s₁ - 1) s₁ := ⟨by linarith, by linarith⟩
  have he := hper j (q + j) (by linarith [hqI.2])
  rw [add_sub_cancel_right] at he
  -- `ξ` is the lifted point
  obtain ⟨hηq1, hηq2⟩ := hη q (by linarith)
  have hξη : ξ = η q := hR.2.1 (show ξ.re < -R by linarith)
    (show (η q).re < -R by linarith) (by rw [hξ2, hηq2])
  rw [hξη, he]
  simp only [Complex.sub_im, Complex.natCast_im, sub_zero]
  exact hmax hqI

/-- **Co-landing when the height bound fails**, for a pair of rays `k₁`, `k₂ ≡ -32 k₁` landing at
`z`. -/
theorem colanding_of_not_heightBound_pair {c z P : ℂ} {Φ Ψ : ℂ → ℂ} {U : Set ℂ} {R : ℝ}
    (hD : Data c z) (hA : Att c z Φ U) (hR : Rep c z Ψ R) (hc : c ∈ Mandelbar)
    {k₁ k₂ : ℤ} (hk : (1023 : ℤ) ∣ k₂ + 32 * k₁)
    (hγ₁ : Access c z (ray (bchart c) k₁)) (hγ₂ : Access c z (ray (bchart c) k₂))
    {t₀ : ℝ} (ht₀ : ∀ᶠ n : ℕ in atTop, (Φ ((Tantibar c)^[10 * n] c)).im = t₀)
    (hnot : ¬ HeightBound c z (ray (bchart c) k₁) Φ Ψ R)
    (hP : (Tantibar c)^[10] P = P) (hrep : 1 < ‖deriv ((Tantibar c)^[10]) P‖)
    {χ : ℂ → ℂ} {S : Set ℂ} (hSo : IsOpen S) (hχd : DifferentiableOn ℂ χ S)
    (hχi : InjOn χ S) (hχF : ∀ ζ ∈ S, ζ + 1 ∈ S → (Tantibar c)^[10] (χ ζ) = χ (ζ + 1))
    (hS : ∀ ζ : ℂ, |ζ.im| < |t₀| → ζ ∈ S)
    (hlim : ∀ h' < |t₀|, ∀ ε > 0, ∃ x₀ : ℝ, ∀ ζ : ℂ, ζ.re ≤ x₀ → |ζ.im| ≤ h' →
      ‖χ ζ - P‖ < ε)
    (hχΦ : ∃ R₁ : ℝ, ∀ ζ : ℂ, R₁ < ζ.re → |ζ.im| < |t₀| → χ ζ ∈ U ∧ Φ (χ ζ) = ζ) :
    ∀ ρ > 0, ∀ᶠ a in 𝓝 c, OpenGate z ρ a → a ∈ Mandelbar →
      ∃ q : ℂ, Tendsto (ray (bchart a) k₁) atBot (𝓝 q) ∧
        Tendsto (ray (bchart a) k₂) atBot (𝓝 q) := by
  obtain ⟨L, hLt, a₀, ha₀⟩ := tail_height_lt_of_not_heightBound hD hR hγ₁ ht₀ hnot
  have hbc := bchart_bottcher hc
  -- the ray `404` is the `f^5`-image of the ray `371`
  have h5 : ∀ s : ℝ, (Tantibar c)^[5] (ray (bchart c) k₁ s) = ray (bchart c) k₂ (s + 1 / 2) :=
    fun s => hbc.ray_five hk s
  have hh₂ : ∃ a₀ : ℝ, ∀ q : ℝ, q < a₀ → ∀ ξ : ℂ, ξ.re < -R - 2 →
      Ψ ξ = ray (bchart c) k₂ q → |ξ.im| ≤ L := by
    obtain ⟨-, -, hz5, -, hd1, hd2, -⟩ := hD
    obtain ⟨a, η, -, hη, -⟩ := access_lift hz5 hd1 hd2 hγ₁ hR (R + 3)
    refine ⟨min (a₀ + 1 / 2) (a + 1 / 2), fun q hq ξ hξ1 hξ2 => ?_⟩
    have hq1 : q - 1 / 2 < a₀ := by have := min_le_left (a₀ + 1 / 2) (a + 1 / 2); linarith
    have hq2 : q - 1 / 2 < a := by have := min_le_right (a₀ + 1 / 2) (a + 1 / 2); linarith
    obtain ⟨hη1, hη2⟩ := hη (q - 1 / 2) hq2
    have hb := ha₀ (q - 1 / 2) hq1 (η (q - 1 / 2)) (by linarith) hη2
    -- in `Ψ`-coordinates `f^5` is `ξ ↦ ξ̄ + 1/2`
    have he : ray (bchart c) k₂ q = Ψ (conj (η (q - 1 / 2)) + 1 / 2) := by
      rw [← hR.2.2.1 (η (q - 1 / 2)) (by linarith), hη2, h5, sub_add_cancel]
    have hξeq : ξ = conj (η (q - 1 / 2)) + 1 / 2 := by
      apply hR.2.1 (show ξ.re < -R by linarith)
      · show (conj (η (q - 1 / 2)) + 1 / 2).re < -R
        simp only [Complex.add_re, Complex.conj_re]
        norm_num
        linarith
      · rw [hξ2, he]
    rw [hξeq]
    simp only [Complex.add_im, Complex.conj_im]
    norm_num
    exact hb
  have hh₁ : ∃ a₀ : ℝ, ∀ q : ℝ, q < a₀ → ∀ ξ : ℂ, ξ.re < -R - 2 →
      Ψ ξ = ray (bchart c) k₁ q → |ξ.im| ≤ L := ⟨a₀, ha₀⟩
  -- a strip height strictly between the ray heights and the critical height
  set h₂ : ℝ := (L + |t₀|) / 2 with hh₂def
  have hLh₂ : L < h₂ := by rw [hh₂def]; linarith
  have hh₂t : h₂ < |t₀| := by rw [hh₂def]; linarith
  have hS' : ∀ ζ : ℂ, |ζ.im| < h₂ → ζ ∈ S := fun ζ hζ => hS ζ (by linarith)
  have hlim' : ∀ ε > 0, ∃ x₀ : ℝ, ∀ ζ : ℂ, ζ.re ≤ x₀ → |ζ.im| < h₂ → ‖χ ζ - P‖ < ε := by
    intro ε hε
    obtain ⟨x₀, hx₀⟩ := hlim h₂ hh₂t ε hε
    exact ⟨x₀, fun ζ h1 h2 => hx₀ ζ h1 h2.le⟩
  have hχΦ' : ∃ R₁ : ℝ, ∀ ζ : ℂ, R₁ < ζ.re → |ζ.im| < h₂ → χ ζ ∈ U ∧ Φ (χ ζ) = ζ := by
    obtain ⟨R₁, hR₁⟩ := hχΦ
    exact ⟨R₁, fun ζ h1 h2 => hR₁ ζ h1 (by linarith)⟩
  exact colanding_of_open_gate hD hA hR hc hP hrep hSo hχd hχi hχF hS' hlim' hχΦ' hLh₂ k₁ k₂
    hγ₁ hγ₂ hh₁ hh₂

/-- **Co-landing when the height bound fails.** -/
theorem colanding_of_not_heightBound {c z P : ℂ} {Φ Ψ : ℂ → ℂ} {U : Set ℂ} {R : ℝ}
    (hD : Data c z) (hA : Att c z Φ U) (hR : Rep c z Ψ R) (hc : c ∈ Mandelbar)
    (hγ₁ : Access c z (ray (bchart c) 371)) (hγ₂ : Access c z (ray (bchart c) 404))
    {t₀ : ℝ} (ht₀ : ∀ᶠ n : ℕ in atTop, (Φ ((Tantibar c)^[10 * n] c)).im = t₀)
    (hnot : ¬ HeightBound c z (ray (bchart c) 371) Φ Ψ R)
    (hP : (Tantibar c)^[10] P = P) (hrep : 1 < ‖deriv ((Tantibar c)^[10]) P‖)
    {χ : ℂ → ℂ} {S : Set ℂ} (hSo : IsOpen S) (hχd : DifferentiableOn ℂ χ S)
    (hχi : InjOn χ S) (hχF : ∀ ζ ∈ S, ζ + 1 ∈ S → (Tantibar c)^[10] (χ ζ) = χ (ζ + 1))
    (hS : ∀ ζ : ℂ, |ζ.im| < |t₀| → ζ ∈ S)
    (hlim : ∀ h' < |t₀|, ∀ ε > 0, ∃ x₀ : ℝ, ∀ ζ : ℂ, ζ.re ≤ x₀ → |ζ.im| ≤ h' →
      ‖χ ζ - P‖ < ε)
    (hχΦ : ∃ R₁ : ℝ, ∀ ζ : ℂ, R₁ < ζ.re → |ζ.im| < |t₀| → χ ζ ∈ U ∧ Φ (χ ζ) = ζ) :
    ∀ ρ > 0, ∀ᶠ a in 𝓝 c, OpenGate z ρ a → a ∈ Mandelbar →
      ∃ q : ℂ, Tendsto (ray (bchart a) 371) atBot (𝓝 q) ∧
        Tendsto (ray (bchart a) 404) atBot (𝓝 q) :=
  colanding_of_not_heightBound_pair hD hA hR hc (by norm_num) hγ₁ hγ₂ ht₀ hnot hP hrep hSo hχd
    hχi hχF hS hlim hχΦ

end Submission.Obl.attachment_periodic_access_height
