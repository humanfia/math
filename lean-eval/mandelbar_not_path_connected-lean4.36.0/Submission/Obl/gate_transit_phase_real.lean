import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.gate_transit_phase_real`

The transit preserves Écalle heights: under the transit property TP(τ, M) the phase satisfies
`Im τ(a) → 0` as `a → c` on the gate side.

Proof (HS Def. 4.5). Take `w₀ = Φ⁻¹(x_in + 1/4)` and `w₁ = g_a(w₀)`, `g_a = f_a^5`. As `a → c`,
`Φ(w₁) → Φ(g_c w₀) = x_in + 3/4`. The landing `F_a^{n₀}(w₀) = Ψ(ξ₀)` is sent by `g_a ≈ g_c` to a
point `Ψ(ξ₀')` with `ξ₀' ≈ conj ξ₀ + 1/2` (uniform openness of `Ψ` on a compact window), and this
is the time-`n₀` visit of `w₁`, since `F_a^n ∘ g_a = g_a ∘ F_a^n`. The landing of `w₁` is not more
than two steps before `n₀`: otherwise `g_a` of it is a visit of `w₀` at time `n₁ + 1 ≤ n₀ - 2`,
whose real part would be both `≥ x_out + 1/2 - ε` and `< x_out + 2ε`. So both visit clauses apply
to `ξ₀'`, giving `ξ₀' ≈ conj(Φ w₀ + n₀ + τ) + 1/2` and `ξ₀' ≈ Φ(w₁) + n₀ + τ`; the imaginary
parts give `|Im τ(a)| < 2ε`.
-/

open LeanEval.ComplexAnalysis

namespace Submission.Obl.gate_transit_phase_real

/-- Joint continuity of `(a, w) ↦ f_a^n(w)`. -/
theorem continuous_iterate (n : ℕ) :
    Continuous fun p : ℂ × ℂ => (Tantibar p.1)^[n] p.2 := by
  induction n with
  | zero => simpa using continuous_snd
  | succ n ih =>
      simp only [Function.iterate_succ_apply', Tantibar]
      exact ((Complex.continuous_conj.comp ih).pow 2).add continuous_fst

/-- A jointly continuous family is uniformly close to its value at `c` on a compact set. -/
theorem uniform_close {G : ℂ × ℂ → ℂ} (hG : Continuous G) (c : ℂ) {S : Set ℂ}
    (hS : IsCompact S) {δ' : ℝ} (hδ' : 0 < δ') :
    ∃ δ > 0, ∀ a : ℂ, dist a c < δ → ∀ w ∈ S, dist (G (a, w)) (G (c, w)) < δ' := by
  have hK : IsCompact (Metric.closedBall c 1 ×ˢ S) := (isCompact_closedBall c 1).prod hS
  have huc := hK.uniformContinuousOn_of_continuous hG.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, h⟩ := huc δ' hδ'
  refine ⟨min δ 1, lt_min hδ one_pos, fun a ha w hw => ?_⟩
  refine h (a, w) ⟨?_, hw⟩ (c, w) ⟨Metric.mem_closedBall_self zero_le_one, hw⟩ ?_
  · exact Metric.mem_closedBall.2 (le_of_lt (lt_of_lt_of_le ha (min_le_right _ _)))
  · rw [Prod.dist_eq, dist_self]
    simpa using lt_of_lt_of_le ha (min_le_left _ _)

/-- An injective continuous open map is uniformly open on a compact set. -/
theorem uniform_open {Ψ : ℂ → ℂ} {D : Set ℂ} (hDo : IsOpen D)
    (hopen : ∀ s ⊆ D, IsOpen s → IsOpen (Ψ '' s))
    (hinj : Set.InjOn Ψ D) (hcont : ContinuousOn Ψ D) {K : Set ℂ} (hK : IsCompact K)
    (hKD : K ⊆ D) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ζ ∈ K, ∀ w, dist w (Ψ ζ) < δ → ∃ ζ' ∈ D, dist ζ' ζ < ε ∧ Ψ ζ' = w := by
  have hcomp : IsCompact (Ψ '' K) := hK.image_of_continuousOn (hcont.mono hKD)
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hcomp
    (c := fun i : ℂ => Ψ '' (Metric.ball i (ε / 2) ∩ D))
    (fun i => hopen _ Set.inter_subset_right (Metric.isOpen_ball.inter hDo)) (by
      rintro x ⟨ζ, hζ, rfl⟩
      exact Set.mem_iUnion.2 ⟨ζ, ζ, ⟨Metric.mem_ball_self (half_pos hε), hKD hζ⟩, rfl⟩)
  refine ⟨δ, hδ, fun ζ hζ w hw => ?_⟩
  obtain ⟨i, hi⟩ := hleb (Ψ ζ) ⟨ζ, hζ, rfl⟩
  obtain ⟨ζ₁, ⟨hζ₁b, hζ₁D⟩, hζ₁eq⟩ := hi (Metric.mem_ball_self hδ)
  obtain ⟨ζ', ⟨hζ'b, hζ'D⟩, hζ'eq⟩ := hi (Metric.mem_ball.2 hw)
  have h1 : ζ₁ = ζ := hinj hζ₁D (hKD hζ) hζ₁eq
  subst h1
  refine ⟨ζ', hζ'D, ?_, hζ'eq⟩
  rw [Metric.mem_ball] at hζ₁b hζ'b
  calc dist ζ' ζ₁ ≤ dist ζ' i + dist ζ₁ i := dist_triangle_right _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hζ'b hζ₁b
    _ = ε := by ring

theorem re_im_lt {u : ℂ} {ε : ℝ} (h : ‖u‖ < ε) : |u.re| < ε ∧ |u.im| < ε :=
  ⟨lt_of_le_of_lt (Complex.abs_re_le_norm u) h, lt_of_le_of_lt (Complex.abs_im_le_norm u) h⟩

/-- The open mapping property of an injective holomorphic map on a left half-plane. -/
theorem halfplane_open {Ψ : ℂ → ℂ} {R : ℝ} (hΨd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hΨinj : Set.InjOn Ψ {ξ : ℂ | ξ.re < -R}) :
    ∀ s ⊆ {ξ : ℂ | ξ.re < -R}, IsOpen s → IsOpen (Ψ '' s) := by
  have hDo : IsOpen {ξ : ℂ | ξ.re < -R} := isOpen_lt Complex.continuous_re continuous_const
  refine ((hΨd.analyticOnNhd hDo).is_constant_or_isOpen
    (convex_halfSpace_re_lt (-R)).isPreconnected).resolve_left ?_
  rintro ⟨w, hw⟩
  have h1 : ((-R - 1 : ℝ) : ℂ) ∈ {ξ : ℂ | ξ.re < -R} := by
    simp only [Set.mem_ofPred_eq, Complex.ofReal_re]; linarith
  have h2 : ((-R - 2 : ℝ) : ℂ) ∈ {ξ : ℂ | ξ.re < -R} := by
    simp only [Set.mem_ofPred_eq, Complex.ofReal_re]; linarith
  have h3 := congrArg Complex.re (hΨinj h1 h2 ((hw _ h1).trans (hw _ h2).symm))
  simp only [Complex.ofReal_re] at h3
  linarith

/-- The iterate identity `F_a^n ∘ g_a = g_a ∘ F_a^n`. -/
theorem iterate_comm (f : ℂ → ℂ) (n : ℕ) (w : ℂ) :
    f^[10 * n] (f^[5] w) = f^[5] (f^[10 * n] w) := by
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm]

/-- The iterate identity `g_a ∘ F_a^n ∘ g_a = F_a^(n+1)`. -/
theorem iterate_succ_eq (f : ℂ → ℂ) (n : ℕ) (w : ℂ) :
    f^[10 * (n + 1)] w = f^[5] (f^[10 * n] (f^[5] w)) := by
  have h : 10 * (n + 1) = 5 + (10 * n + 5) := by ring
  rw [h, Function.iterate_add_apply, Function.iterate_add_apply]

/-- Continuity of `a ↦ f_a^n(w)`. -/
theorem continuous_iterate_param (n : ℕ) (w : ℂ) :
    Continuous fun a : ℂ => (Tantibar a)^[n] w :=
  (continuous_iterate n).comp (continuous_id.prodMk continuous_const)

/-- `g_a` is uniformly close to `g_c` on a compact set when `a` is close to `c`. -/
theorem uniform_close_iterate (n : ℕ) (c : ℂ) {S : Set ℂ} (hS : IsCompact S) {δ' : ℝ}
    (hδ' : 0 < δ') : ∃ δ > 0, ∀ a : ℂ, dist a c < δ → ∀ w ∈ S,
      dist ((Tantibar a)^[n] w) ((Tantibar c)^[n] w) < δ' :=
  uniform_close (continuous_iterate n) c hS hδ'

/-- The heart of the proof, with only the hypotheses it uses. -/
theorem core {c z : ℂ} {Φ Ψ : ℂ → ℂ} {U : Set ℂ} {R : ℝ} {τ : ℂ → ℂ} {M : ℝ}
    (hUo : IsOpen U) (hUmaps : Set.MapsTo ((Tantibar c)^[5]) U U)
    (hΦd : DifferentiableOn ℂ Φ U)
    (hΦeq : ∀ w ∈ U, Φ ((Tantibar c)^[5] w) = starRingEnd ℂ (Φ w) + 1 / 2)
    (R₀ : ℝ) (hR₀ : ∀ ξ : ℂ, R₀ < ξ.re → ∃ w ∈ U, Φ w = ξ)
    (hΨd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R}) (hΨinj : Set.InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (hΨeq : ∀ ξ : ℂ, ξ.re < -R - 1 → (Tantibar c)^[5] (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2))
    (hTP : ∀ ρ H ε : ℝ, 0 < ρ → 0 < H → 0 < ε → ∃ X : ℝ, ∀ xin xout : ℝ, X ≤ xin → xout ≤ -X →
      ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℂ, dist a c < δ →
        (∀ v : ℂ, dist v z < ρ → (Tantibar a)^[5] v ≠ v) →
        |(τ a).im| ≤ M ∧ ∀ w ∈ U, xin ≤ (Φ w).re → (Φ w).re ≤ xin + 1 → |(Φ w).im| ≤ H →
          ∃ n₀ : ℕ, ∃ ξ₀ : ℂ, xout ≤ ξ₀.re ∧ ξ₀.re < xout + 2 ∧ (Tantibar a)^[10 * n₀] w = Ψ ξ₀ ∧
            ‖ξ₀ - (Φ w + (n₀ : ℂ) + τ a)‖ < ε ∧
            ∀ n : ℕ, n ≤ n₀ + 2 → ∀ ξ : ℂ, xout - 1 ≤ ξ.re → ξ.re ≤ xout + 3 →
              |ξ.im| ≤ H + M + 2 → (Tantibar a)^[10 * n] w = Ψ ξ →
              ‖ξ - (Φ w + (n : ℂ) + τ a)‖ < ε)
    {ρ : ℝ} (hρ : 0 < ρ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℂ, dist a c < δ →
      (∀ v : ℂ, dist v z < ρ → (Tantibar a)^[5] v ≠ v) → |(τ a).im| < η := by
  -- the constants
  obtain ⟨ε, hε, hε6, hεη⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 6 ∧ ε ≤ η / 2 :=
    ⟨min (η / 2) (1 / 6), lt_min (half_pos hη) (by norm_num), min_le_right _ _, min_le_left _ _⟩
  obtain ⟨X, hX⟩ := hTP ρ 1 ε hρ one_pos hε
  obtain ⟨xin, hxinX, hxinR⟩ : ∃ xin : ℝ, X ≤ xin ∧ R₀ ≤ xin :=
    ⟨max X R₀, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨xout, hxoutX, hxout⟩ : ∃ xout : ℝ, xout ≤ -X ∧ xout ≤ -R - 5 :=
    ⟨min (-X) (-R - 5), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨δ₁, hδ₁, hTPa⟩ := hX xin xout hxinX hxoutX
  -- the base point `w₀ = Φ⁻¹(x_in + 1/4)` and its image `g_c(w₀)`
  obtain ⟨w₀, hw₀U, hΦw₀⟩ := hR₀ ((xin + 1 / 4 : ℝ) : ℂ) (by
    rw [Complex.ofReal_re]; linarith)
  have hw₁U : (Tantibar c)^[5] w₀ ∈ U := hUmaps hw₀U
  have hΦw₁ : Φ ((Tantibar c)^[5] w₀) = ((xin + 3 / 4 : ℝ) : ℂ) := by
    rw [hΦeq w₀ hw₀U, hΦw₀, Complex.conj_ofReal]
    push_cast
    ring
  -- continuity of `a ↦ Φ (g_a w₀)` at `c`
  have hgcont : Continuous fun a : ℂ => (Tantibar a)^[5] w₀ := continuous_iterate_param 5 w₀
  have hev1 : ∀ᶠ a in nhds c, (Tantibar a)^[5] w₀ ∈ U :=
    hgcont.continuousAt.preimage_mem_nhds (hUo.mem_nhds hw₁U)
  have hΦcont : Filter.Tendsto (fun a : ℂ => Φ ((Tantibar a)^[5] w₀)) (nhds c)
      (nhds (Φ ((Tantibar c)^[5] w₀))) :=
    ((hΦd.continuousOn.continuousAt (hUo.mem_nhds hw₁U)).tendsto).comp hgcont.continuousAt.tendsto
  have hev2 : ∀ᶠ a in nhds c,
      dist (Φ ((Tantibar a)^[5] w₀)) (Φ ((Tantibar c)^[5] w₀)) < ε :=
    (Metric.tendsto_nhds.1 hΦcont) ε hε
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := Metric.eventually_nhds_iff.1 (hev1.and hev2)
  -- the domain `D` of `Ψ` and its open mapping property
  have hDo : IsOpen {ξ : ℂ | ξ.re < -R} := isOpen_lt Complex.continuous_re continuous_const
  have hopen := halfplane_open hΨd hΨinj
  -- the compact window `K`
  have hK : IsCompact (Set.Icc (xout - 1) (xout + 3) ×ℂ Set.Icc (-(|M| + 1)) (|M| + 1)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hKD : Set.Icc (xout - 1) (xout + 3) ×ℂ Set.Icc (-(|M| + 1)) (|M| + 1) ⊆
      {ξ : ℂ | ξ.re < -R} := by
    intro ξ hξ
    rw [Complex.mem_reProdIm] at hξ
    show ξ.re < -R
    linarith [hξ.1.2]
  obtain ⟨δ', hδ', hunif⟩ := uniform_open hDo hopen hΨinj hΨd.continuousOn hK hKD hε
  obtain ⟨δ₃, hδ₃, hclose⟩ := uniform_close_iterate 5 c
    (hK.image_of_continuousOn (hΨd.continuousOn.mono hKD)) hδ'
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), ?_⟩
  intro a ha hgate
  have ha₁ : dist a c < δ₁ := lt_of_lt_of_le ha (min_le_left _ _)
  have ha₂ : dist a c < δ₂ := lt_of_lt_of_le ha ((min_le_right _ _).trans (min_le_left _ _))
  have ha₃ : dist a c < δ₃ := lt_of_lt_of_le ha ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hτM, hland⟩ := hTPa a ha₁ hgate
  obtain ⟨hw₁aU, hw₁dist⟩ := hδ₂' ha₂
  rw [hΦw₁, Complex.dist_eq] at hw₁dist
  obtain ⟨hw₁re, hw₁im⟩ := re_im_lt hw₁dist
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    sub_zero] at hw₁re hw₁im
  rw [abs_lt] at hw₁re hw₁im
  rw [abs_le] at hτM
  -- the transport of a landing by `g_a`
  have transport : ∀ ξ : ℂ, xout ≤ ξ.re → ξ.re < xout + 2 → |ξ.im| ≤ |M| + 1 / 2 →
      ∃ ξ' : ℂ, ‖ξ' - (starRingEnd ℂ ξ + 1 / 2)‖ < ε ∧
        Ψ ξ' = (Tantibar a)^[5] (Ψ ξ) := by
    intro ξ h1 h2 h3
    rw [abs_le] at h3
    have hξK : ξ ∈ Set.Icc (xout - 1) (xout + 3) ×ℂ Set.Icc (-(|M| + 1)) (|M| + 1) := by
      rw [Complex.mem_reProdIm]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hξ'K : starRingEnd ℂ ξ + 1 / 2 ∈
        Set.Icc (xout - 1) (xout + 3) ×ℂ Set.Icc (-(|M| + 1)) (|M| + 1) := by
      rw [Complex.mem_reProdIm]
      have hre : (starRingEnd ℂ ξ + 1 / 2).re = ξ.re + 1 / 2 := by simp
      have him : (starRingEnd ℂ ξ + 1 / 2).im = -ξ.im := by simp
      rw [hre, him]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hfe : (Tantibar c)^[5] (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2) := hΨeq ξ (by linarith)
    have hcl := hclose a ha₃ (Ψ ξ) ⟨ξ, hξK, rfl⟩
    rw [hfe] at hcl
    obtain ⟨ξ', -, hd, heq⟩ := hunif _ hξ'K _ hcl
    exact ⟨ξ', by rwa [← Complex.dist_eq], heq⟩
  -- the landing of `w₀`
  obtain ⟨n₀, ξ₀, h₀a, h₀b, h₀c, h₀d, h₀e⟩ := hland w₀ hw₀U
    (by rw [hΦw₀, Complex.ofReal_re]; linarith) (by rw [hΦw₀, Complex.ofReal_re]; linarith)
    (by rw [hΦw₀, Complex.ofReal_im, abs_zero]; exact zero_le_one)
  -- the landing of `w₁ = g_a(w₀)`
  obtain ⟨n₁, ξ₁, h₁a, h₁b, h₁c, h₁d, h₁e⟩ := hland ((Tantibar a)^[5] w₀) hw₁aU
    (by linarith) (by linarith) (by rw [abs_le]; constructor <;> linarith)
  rw [hΦw₀] at h₀d h₀e
  obtain ⟨h₀re, h₀im⟩ := re_im_lt h₀d
  obtain ⟨h₁re, h₁im⟩ := re_im_lt h₁d
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im] at h₀re h₀im h₁re h₁im
  rw [abs_lt] at h₀re h₀im h₁re h₁im
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (abs_le.2 hτM)
  have hMabs : |M| = M := abs_of_nonneg hM
  -- transport both landings
  obtain ⟨ξ₀', h₀'d, h₀'eq⟩ := transport ξ₀ h₀a h₀b (by
    rw [abs_le, hMabs]; constructor <;> linarith)
  obtain ⟨ξ₁', h₁'d, h₁'eq⟩ := transport ξ₁ h₁a h₁b (by
    rw [abs_le, hMabs]; constructor <;> linarith)
  obtain ⟨h₀'re, h₀'im⟩ := re_im_lt h₀'d
  obtain ⟨h₁'re, h₁'im⟩ := re_im_lt h₁'d
  have hre0 : (ξ₀' - (starRingEnd ℂ ξ₀ + 1 / 2)).re = ξ₀'.re - ξ₀.re - 1 / 2 := by simp; ring
  have him0 : (ξ₀' - (starRingEnd ℂ ξ₀ + 1 / 2)).im = ξ₀'.im + ξ₀.im := by simp
  have hre1 : (ξ₁' - (starRingEnd ℂ ξ₁ + 1 / 2)).re = ξ₁'.re - ξ₁.re - 1 / 2 := by simp; ring
  have him1 : (ξ₁' - (starRingEnd ℂ ξ₁ + 1 / 2)).im = ξ₁'.im + ξ₁.im := by simp
  rw [hre0] at h₀'re
  rw [him0] at h₀'im
  rw [hre1] at h₁'re
  rw [him1] at h₁'im
  rw [abs_lt] at h₀'re h₀'im h₁'re h₁'im
  -- `ξ₀'` is the time-`n₀` visit of `w₁`
  have hvis₀ : (Tantibar a)^[10 * n₀] ((Tantibar a)^[5] w₀) = Ψ ξ₀' := by
    rw [h₀'eq, ← h₀c, iterate_comm]
  -- `ξ₁'` is the time-`(n₁ + 1)` visit of `w₀`
  have hvis₁ : (Tantibar a)^[10 * (n₁ + 1)] w₀ = Ψ ξ₁' := by
    rw [h₁'eq, ← h₁c, iterate_succ_eq]
  -- the landing of `w₁` comes no earlier than `n₀ - 2`
  have hn : n₀ ≤ n₁ + 2 := by
    by_contra hcon
    rw [not_le] at hcon
    have hv := h₀e (n₁ + 1) (by omega) ξ₁' (by linarith) (by linarith)
      (by rw [abs_le]; constructor <;> linarith) hvis₁
    obtain ⟨hvre, -⟩ := re_im_lt hv
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.natCast_re] at hvre
    rw [abs_lt] at hvre
    have hcast : ((n₁ : ℝ) + 3) ≤ (n₀ : ℝ) := by exact_mod_cast hcon
    push_cast at hvre
    linarith
  -- compare the two descriptions of the visit `ξ₀'`
  have hv := h₁e n₀ hn ξ₀' (by linarith) (by linarith)
    (by rw [abs_le]; constructor <;> linarith) hvis₀
  obtain ⟨-, hvim⟩ := re_im_lt hv
  simp only [Complex.sub_im, Complex.add_im, Complex.natCast_im] at hvim
  rw [abs_lt] at hvim
  rw [abs_lt]
  constructor <;> linarith

end Submission.Obl.gate_transit_phase_real

open Submission.Obl.gate_transit_phase_real in
theorem Submission.gate_transit_phase_real : ∀ (c z : ℂ) (Φ Ψ : ℂ → ℂ) (U : Set ℂ) (R : ℝ) (τ : ℂ → ℂ) (M : ℝ), Complex.im (c ^ 3) ≠ 0 → Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (0)) → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (z) = z → (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (z) ≠ z) → deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 → deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 → Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) Filter.atTop (nhds z) → (IsOpen U ∧ IsPreconnected U ∧ Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5) U U ∧ (∀ w ∈ U, Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (w)) Filter.atTop (nhds z)) ∧ DifferentiableOn ℂ Φ U ∧ Set.InjOn Φ U ∧ (∀ w ∈ U, Φ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (w)) = starRingEnd ℂ (Φ w) + 1 / 2) ∧ (∃ R₀ : ℝ, ∀ ξ : ℂ, R₀ < ξ.re → ∃ w ∈ U, Φ w = ξ) ∧ Filter.Eventually (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (c) ∈ U) Filter.atTop) → (DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R} ∧ Set.InjOn Ψ {ξ : ℂ | ξ.re < -R} ∧ (∀ ξ : ℂ, ξ.re < -R - 1 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2)) ∧ Filter.Tendsto Ψ (Filter.cocompact ℂ ⊓ Filter.principal {ξ : ℂ | ξ.re < -R}) (nhds z)) → (∀ ρ H ε : ℝ, 0 < ρ → 0 < H → 0 < ε → ∃ X : ℝ, ∀ xin xout : ℝ, X ≤ xin → xout ≤ -X → ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℂ, dist a c < δ → (∀ v : ℂ, dist v z < ρ → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) 5 v ≠ v) → |(τ a).im| ≤ M ∧ ∀ w ∈ U, xin ≤ (Φ w).re → (Φ w).re ≤ xin + 1 → |(Φ w).im| ≤ H → ∃ n₀ : ℕ, ∃ ξ₀ : ℂ, xout ≤ ξ₀.re ∧ ξ₀.re < xout + 2 ∧ Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) (10 * n₀) w = Ψ ξ₀ ∧ ‖ξ₀ - (Φ w + (n₀ : ℂ) + τ a)‖ < ε ∧ ∀ n : ℕ, n ≤ n₀ + 2 → ∀ ξ : ℂ, xout - 1 ≤ ξ.re → ξ.re ≤ xout + 3 → |ξ.im| ≤ H + M + 2 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) (10 * n) w = Ψ ξ → ‖ξ - (Φ w + (n : ℂ) + τ a)‖ < ε) → ∀ ρ : ℝ, 0 < ρ → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℂ, dist a c < δ → (∀ v : ℂ, dist v z < ρ → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) 5 v ≠ v) → |(τ a).im| < η := by
  intro c z Φ Ψ U R τ M _ _ _ _ _ _ _ hU hΨ hTP ρ hρ η hη
  obtain ⟨hUo, -, hUmaps, -, hΦd, -, hΦeq, ⟨R₀, hR₀⟩, -⟩ := hU
  obtain ⟨hΨd, hΨinj, hΨeq, -⟩ := hΨ
  exact core hUo hUmaps hΦd hΦeq R₀ hR₀ hΨd hΨinj hΨeq hTP hρ hη
