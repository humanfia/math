import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.ChartConjugacy
import Submission.Obl.attachment_periodic_access_height.NearTranslationInverse
import Submission.Obl.attachment_periodic_access_height.RepellingContinuation
import Submission.Obl.attachment_periodic_access_height.GluedTail

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Pulling a curve back along a strip to a repelling fixed point, for nearby parameters

Single-parameter input at `c`: a chart `χ`, injective holomorphic on an open set `S` containing
the strip `{|Im ζ| < h}`, with `F_c ∘ χ = χ ∘ (· + 1)` (`F = f^10`), such that
`χ ζ → P` as `Re ζ → -∞` uniformly in the strip, where `P` is a repelling fixed point of `F_c`.
(For a simple parabolic parameter, `χ` is the inverse Fatou coordinate continued along the strip
between the two critical heights and `P` is the end of that strip.)

Conclusion (`strip_tail`): for every `a` near `c` there is a fixed point `q` of `F_a` near `P`, the
only one in a fixed disc around `P`, such that every
continuous arc `σ` on `[u₀, u₀ + 1]` with values in `χ (rect x₁ x₂ h')`, `h' < h`, and
`F_a (σ u₀) = σ (u₀ + 1)`, extends to a continuous curve `η` on `(-∞, u₀ + 1]` with
`F_a (η t) = η (t + 1)` and `η t → q` as `t → -∞`.

Proof: `K₀` steps of the chart translation bring the rectangle into the disc around `P` where
`F_a` has a contracting inverse branch `G` (`exists_repelling_inverse`); in the chart, `F_a^{K₀}` is
a near-translation by `K₀` (`chart_near_conjugacy`), hence invertible (`near_translation_inverse`);
the pulled back arc `β` is glued along `G` (`glued_tail`) and pushed forward again by `F_a^{K₀}`.
-/

open Complex Filter Topology Set Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.attachment_periodic_access_height

/-- The closed rectangle `[α, β] × [-h, h]`. -/
def rect (α β h : ℝ) : Set ℂ := {ζ : ℂ | α ≤ ζ.re ∧ ζ.re ≤ β ∧ |ζ.im| ≤ h}

lemma convex_rect (α β h : ℝ) : Convex ℝ (rect α β h) := by
  have e : rect α β h = Complex.reLm ⁻¹' Icc α β ∩ Complex.imLm ⁻¹' Icc (-h) h := by
    ext ζ
    simp only [rect, mem_ofPred_eq, mem_inter_iff, mem_preimage, Complex.reLm_coe,
      Complex.imLm_coe, mem_Icc, abs_le]
    tauto
  rw [e]
  exact ((convex_Icc α β).linear_preimage _).inter ((convex_Icc _ _).linear_preimage _)

lemma isCompact_rect (α β h : ℝ) : IsCompact (rect α β h) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · apply IsClosed.and (isClosed_le continuous_const Complex.continuous_re)
    apply IsClosed.and (isClosed_le Complex.continuous_re continuous_const)
    exact isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨|α| + |β| + |h|, fun ζ hζ => ?_⟩
    rw [mem_closedBall, dist_zero_right]
    obtain ⟨h1, h2, h3⟩ := hζ
    have hre : |ζ.re| ≤ |α| + |β| := by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le α, abs_nonneg β]
      · linarith [le_abs_self β, abs_nonneg α]
    calc ‖ζ‖ ≤ |ζ.re| + |ζ.im| := Complex.norm_le_abs_re_add_abs_im ζ
      _ ≤ |α| + |β| + |h| := by linarith [le_abs_self h]

lemma mem_rect_of_mem_thickening {α β h δ : ℝ} {ζ : ℂ} (hζ : ζ ∈ thickening δ (rect α β h)) :
    ζ ∈ rect (α - δ) (β + δ) (h + δ) := by
  rw [mem_thickening_iff] at hζ
  obtain ⟨z, ⟨hz1, hz2, hz3⟩, hd⟩ := hζ
  rw [dist_eq_norm] at hd
  have hre := (Complex.abs_re_le_norm (ζ - z)).trans hd.le
  have him := (Complex.abs_im_le_norm (ζ - z)).trans hd.le
  simp only [Complex.sub_re, Complex.sub_im] at hre him
  rw [abs_le] at hre him hz3
  refine ⟨by linarith, by linarith, ?_⟩
  rw [abs_le]
  constructor <;> linarith

/-- Iterating the chart conjugacy. -/
lemma chart_iterate {c : ℂ} {χ : ℂ → ℂ} {S : Set ℂ}
    (hχF : ∀ ζ ∈ S, ζ + 1 ∈ S → (Tantibar c)^[10] (χ ζ) = χ (ζ + 1)) :
    ∀ j : ℕ, ∀ ζ : ℂ, (∀ i : ℕ, i ≤ j → ζ + i ∈ S) →
      (Tantibar c)^[10 * j] (χ ζ) = χ (ζ + j) := by
  intro j
  induction j with
  | zero => intro ζ _; simp
  | succ j ih =>
    intro ζ hS
    rw [show 10 * (j + 1) = 10 + 10 * j by ring, Function.iterate_add_apply,
      ih ζ (fun i hi => hS i (by omega)), hχF _ (hS j (by omega)) (by
        have := hS (j + 1) le_rfl
        push_cast at this
        rwa [add_assoc])]
    push_cast
    ring_nf

theorem strip_tail {c P : ℂ} (hP : (Tantibar c)^[10] P = P)
    (hrep : 1 < ‖deriv ((Tantibar c)^[10]) P‖)
    {χ : ℂ → ℂ} {S : Set ℂ} (hSo : IsOpen S) (hχd : DifferentiableOn ℂ χ S) (hχi : InjOn χ S)
    (hχF : ∀ ζ ∈ S, ζ + 1 ∈ S → (Tantibar c)^[10] (χ ζ) = χ (ζ + 1))
    {h : ℝ} (hS : ∀ ζ : ℂ, |ζ.im| < h → ζ ∈ S)
    (hlim : ∀ ε > 0, ∃ x₀ : ℝ, ∀ ζ : ℂ, ζ.re ≤ x₀ → |ζ.im| < h → ‖χ ζ - P‖ < ε) :
    ∃ r₀ > 0, ∀ (x₁ x₂ h' : ℝ), h' < h → ∀ ε > 0, ∀ᶠ a in 𝓝 c, ∃ q : ℂ,
      (Tantibar a)^[10] q = q ∧ ‖q - P‖ < ε ∧
      (∀ q' : ℂ, (Tantibar a)^[10] q' = q' → ‖q' - P‖ ≤ r₀ → q' = q) ∧
      ∀ (σ : ℝ → ℂ) (u₀ : ℝ), ContinuousOn σ (Icc u₀ (u₀ + 1)) →
        (∀ t ∈ Icc u₀ (u₀ + 1), σ t ∈ χ '' rect x₁ x₂ h') →
        (Tantibar a)^[10] (σ u₀) = σ (u₀ + 1) →
        ∃ η : ℝ → ℂ, ContinuousOn η (Iic (u₀ + 1)) ∧ (∀ t ∈ Icc u₀ (u₀ + 1), η t = σ t) ∧
          (∀ t ≤ u₀, (Tantibar a)^[10] (η t) = η (t + 1)) ∧ Tendsto η atBot (𝓝 q) := by
  -- the contracting inverse branch near `P`
  obtain ⟨r, hr, μ, hμ, hrev⟩ := exists_repelling_inverse hP hrep
  refine ⟨r, hr, fun x₁ x₂ h' hh' εq hεq => ?_⟩
  have hFP : ∀ᶠ a in 𝓝 c, ‖(Tantibar a)^[10] P - P‖ < (μ - 1) * εq := by
    have hcont : ContinuousAt (fun a : ℂ => (Tantibar a)^[10] P - P) c :=
      ((Submission.Seed.Mandelbar.continuous_iterate_tantibar 10).comp
        (continuous_id.prodMk continuous_const)).continuousAt.sub continuousAt_const
    have h0 : ‖(fun a : ℂ => (Tantibar a)^[10] P - P) c‖ < (μ - 1) * εq := by
      simp only [hP, sub_self, norm_zero]
      exact mul_pos (by linarith) hεq
    exact hcont.norm.eventually_lt continuousAt_const h0
  obtain ⟨Θ, hΘo, hΘS, hΘχ, hχΘ, hΘd⟩ := exists_holomorphic_inverse hSo hχd hχi
  -- constants
  set δ : ℝ := min 1 ((h - h') / 2) with hδdef
  have hδ : 0 < δ := lt_min one_pos (by linarith)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδh : δ ≤ (h - h') / 2 := min_le_right _ _
  set ε₁ : ℝ := δ / 16 with hε₁
  have hε₁pos : 0 < ε₁ := by positivity
  obtain ⟨x₀, hx₀⟩ := hlim (r / 2) (half_pos hr)
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge (max 1 (x₂ + 2 - x₀))
  have hK₀1 : (1 : ℝ) ≤ K₀ := (le_max_left _ _).trans hK₀
  have hK₀2 : x₂ + 2 - x₀ ≤ K₀ := (le_max_right _ _).trans hK₀
  have hK₀1' : 1 ≤ K₀ := by exact_mod_cast hK₀1
  set Rin : Set ℂ := rect x₁ x₂ h' with hRin
  set Rdeep : Set ℂ := rect (x₁ - K₀) (x₂ - K₀) h' with hRdeep
  set Kbig : Set ℂ := rect (x₁ - K₀ - δ) (x₂ - K₀ + δ) (h' + δ) with hKbig
  have hthKbig : thickening δ Rdeep ⊆ Kbig := fun ζ hζ => by
    have := mem_rect_of_mem_thickening hζ
    simpa [hKbig, rect] using this
  have hth2 : thickening (δ / 2) Rdeep ⊆ Kbig :=
    (thickening_mono (by linarith) Rdeep).trans hthKbig
  -- membership in `S` and depth
  have hKbigS : ∀ ζ ∈ Kbig, ∀ i : ℕ, i ≤ K₀ → ζ + i ∈ S := by
    intro ζ hζ i hi
    obtain ⟨h1, h2, h3⟩ := hζ
    have hi' : (i : ℝ) ≤ K₀ := by exact_mod_cast hi
    apply hS
    simp only [Complex.add_im, Complex.natCast_im, add_zero]; linarith
  have hKbigdeep : ∀ ζ ∈ Kbig, ‖χ ζ - P‖ < r / 2 := by
    intro ζ hζ
    obtain ⟨h1, h2, h3⟩ := hζ
    exact hx₀ ζ (by linarith) (by linarith)
  have hRinS : ∀ ζ ∈ Rin, ζ ∈ S ∧ ζ + 1 ∈ S := by
    intro ζ hζ
    obtain ⟨h1, h2, h3⟩ := hζ
    refine ⟨hS ζ (by linarith), hS _ ?_⟩
    simp only [Complex.add_im, Complex.one_im, add_zero]; linarith
  have hKbigS1 : ∀ ζ ∈ Kbig, ζ ∈ S ∧ ζ + 1 ∈ S := by
    intro ζ hζ
    have h0 := hKbigS ζ hζ 0 (Nat.zero_le _)
    have h1 := hKbigS ζ hζ 1 hK₀1'
    simp only [Nat.cast_zero, add_zero, Nat.cast_one] at h0 h1
    exact ⟨h0, h1⟩
  have hKbigsubS : Kbig ⊆ S := fun ζ hζ => (hKbigS1 ζ hζ).1
  have hRinsubS : Rin ⊆ S := fun ζ hζ => (hRinS ζ hζ).1
  have hχcont : ContinuousOn χ S := hχd.continuousOn
  -- the near-conjugacies
  have hconjK : ∀ ζ ∈ Kbig, (Tantibar c)^[10 * K₀] (χ ζ) = χ (ζ + K₀) := fun ζ hζ =>
    chart_iterate hχF K₀ ζ (hKbigS ζ hζ)
  have hN1 := chart_near_conjugacy hSo hχd hχi (isCompact_rect _ _ _)
    (hχcont.mono hKbigsubS) (fun ζ hζ => hKbigS ζ hζ K₀ le_rfl) hconjK hε₁pos
  have hN2 := chart_near_conjugacy (m := 10) (v := 1) hSo hχd hχi (isCompact_rect x₁ x₂ h')
    (hχcont.mono hRinsubS) (fun ζ hζ => (hRinS ζ hζ).2)
    (fun ζ hζ => hχF ζ (hRinS ζ hζ).1 (hRinS ζ hζ).2) hε₁pos
  have hN3 := chart_near_conjugacy (m := 10) (v := 1) hSo hχd hχi
    (isCompact_rect (x₁ - K₀ - δ) (x₂ - K₀ + δ) (h' + δ))
    (hχcont.mono hKbigsubS) (fun ζ hζ => (hKbigS1 ζ hζ).2)
    (fun ζ hζ => hχF ζ (hKbigS1 ζ hζ).1 (hKbigS1 ζ hζ).2) hε₁pos
  filter_upwards [hrev, hN1, hN2, hN3, hFP] with a ⟨hexp, _, G, hG, hcon⟩ hn1 hn2 hn3 hFPa
  obtain ⟨q, hqB, hGq, hiter⟩ := exists_fixed_of_contracting hμ
    (fun v hv => ball_subset_closedBall (hG v hv).1) hcon (mem_closedBall_self hr.le)
  have hFq : (Tantibar a)^[10] q = q := by
    have := (hG q hqB).2
    rwa [hGq] at this
  have hqP : ‖q - P‖ < εq := by
    have h1 := hexp q hqB P (mem_closedBall_self hr.le)
    rw [hFq] at h1
    have h2 : ‖q - (Tantibar a)^[10] P‖ ≤ ‖q - P‖ + ‖(Tantibar a)^[10] P - P‖ := by
      calc ‖q - (Tantibar a)^[10] P‖ = ‖(q - P) - ((Tantibar a)^[10] P - P)‖ := by ring_nf
        _ ≤ ‖q - P‖ + ‖(Tantibar a)^[10] P - P‖ := norm_sub_le _ _
    have h3 : (μ - 1) * ‖q - P‖ < (μ - 1) * εq := by nlinarith
    exact lt_of_mul_lt_mul_left h3 (by linarith)
  have hquniq : ∀ q' : ℂ, (Tantibar a)^[10] q' = q' → ‖q' - P‖ ≤ r → q' = q := by
    intro q' hq' hq'r
    have hq'B : q' ∈ closedBall P r := by rw [mem_closedBall, dist_eq_norm]; exact hq'r
    have h1 := hexp q' hq'B q hqB
    rw [hq', hFq] at h1
    have h2 : ‖q' - q‖ = 0 := by
      have := norm_nonneg (q' - q)
      nlinarith
    rwa [norm_eq_zero, sub_eq_zero] at h2
  refine ⟨q, hFq, hqP, hquniq, ?_⟩
  intro σ u₀ hσc hσR hjunc
  -- the chart map of `F_a^{K₀}` and its inverse
  set g : ℂ → ℂ := fun ζ => Θ ((Tantibar a)^[10 * K₀] (χ ζ)) with hgdef
  have hdiffK : Differentiable ℂ ((Tantibar a)^[10 * K₀]) := by
    rw [show 10 * K₀ = 2 * (5 * K₀) by ring]
    exact differentiable_iterate_two_mul a (5 * K₀)
  have hcomm : ∀ x, (Tantibar a)^[10 * K₀] ((Tantibar a)^[10] x) =
      (Tantibar a)^[10] ((Tantibar a)^[10 * K₀] x) := by
    intro x
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm]
  have hgval : ∀ ζ ∈ Kbig, ∃ ζ' ∈ S, (Tantibar a)^[10 * K₀] (χ ζ) = χ ζ' ∧ g ζ = ζ' ∧
      ‖ζ' - (ζ + K₀)‖ < ε₁ := by
    intro ζ hζ
    obtain ⟨ζ', hζ'S, he, hd⟩ := hn1 ζ hζ
    refine ⟨ζ', hζ'S, he, ?_, hd⟩
    simp only [hgdef]
    rw [he, hΘχ ζ' hζ'S]
  have hgd : DifferentiableOn ℂ g (thickening δ Rdeep) := by
    intro ζ hζ
    have hζK := hthKbig hζ
    obtain ⟨ζ', hζ'S, he, -, -⟩ := hgval ζ hζK
    have h1 : DifferentiableAt ℂ χ ζ :=
      (hχd ζ (hKbigsubS hζK)).differentiableAt (hSo.mem_nhds (hKbigsubS hζK))
    have hmem : (Tantibar a)^[10 * K₀] (χ ζ) ∈ χ '' S := by rw [he]; exact ⟨ζ', hζ'S, rfl⟩
    have h3 : DifferentiableAt ℂ Θ ((Tantibar a)^[10 * K₀] (χ ζ)) :=
      (hΘd _ hmem).differentiableAt (hΘo.mem_nhds hmem)
    exact (h3.comp ζ ((hdiffK _).comp ζ h1)).differentiableWithinAt
  have hgclose : ∀ ζ ∈ thickening δ Rdeep, ‖g ζ - (ζ + K₀)‖ ≤ ε₁ := by
    intro ζ hζ
    obtain ⟨ζ', -, -, hg, hd⟩ := hgval ζ (hthKbig hζ)
    rw [hg]
    exact hd.le
  obtain ⟨hginj, ginv, -, hginvd, hgcover, hginvprop, -⟩ :=
    near_translation_inverse (convex_rect _ _ _) hδ hε₁pos.le (by linarith) hgd hgclose
  -- the chart points of the arc
  have hZ : ∀ t ∈ Icc u₀ (u₀ + 1), Θ (σ t) ∈ Rin ∧ χ (Θ (σ t)) = σ t := by
    intro t ht
    obtain ⟨ζ, hζ, he⟩ := hσR t ht
    rw [← he, hΘχ ζ (hRinsubS hζ)]
    exact ⟨hζ, rfl⟩
  have hZcover : ∀ t ∈ Icc u₀ (u₀ + 1), Θ (σ t) ∈ g '' thickening (δ / 2) Rdeep := by
    intro t ht
    apply hgcover
    obtain ⟨h1, h2, h3⟩ := (hZ t ht).1
    refine ⟨?_, ?_, ?_⟩
    · simp only [Complex.sub_re, Complex.natCast_re]; linarith
    · simp only [Complex.sub_re, Complex.natCast_re]; linarith
    · simpa only [Complex.sub_im, Complex.natCast_im, sub_zero] using h3
  -- the pulled back arc
  set β : ℝ → ℂ := fun t => χ (ginv (Θ (σ t))) with hβ
  have hβdeep : ∀ t ∈ Icc u₀ (u₀ + 1), ginv (Θ (σ t)) ∈ thickening (δ / 2) Rdeep :=
    fun t ht => (hginvprop _ (hZcover t ht)).1
  have hβB : ∀ t ∈ Icc u₀ (u₀ + 1), β t ∈ closedBall P r := by
    intro t ht
    rw [mem_closedBall, dist_eq_norm]
    have := hKbigdeep _ (hth2 (hβdeep t ht))
    linarith
  have hβF : ∀ t ∈ Icc u₀ (u₀ + 1), (Tantibar a)^[10 * K₀] (β t) = σ t := by
    intro t ht
    obtain ⟨ζ', -, he, hg, -⟩ := hgval _ (hth2 (hβdeep t ht))
    have h2 := (hginvprop _ (hZcover t ht)).2.1
    simp only [hβ]
    rw [he, ← hg, h2]
    exact (hZ t ht).2
  have hβc : ContinuousOn β (Icc u₀ (u₀ + 1)) := by
    have h1 : ContinuousOn (fun t => Θ (σ t)) (Icc u₀ (u₀ + 1)) :=
      hΘd.continuousOn.comp hσc (fun t ht => by
        obtain ⟨ζ, hζ, he⟩ := hσR t ht
        exact ⟨ζ, hRinsubS hζ, he⟩)
    have h2 : ContinuousOn (fun t => ginv (Θ (σ t))) (Icc u₀ (u₀ + 1)) :=
      hginvd.continuousOn.comp h1 (fun t ht => hZcover t ht)
    exact hχcont.comp h2 (fun t ht => hKbigsubS (hth2 (hβdeep t ht)))
  -- the junction: `F_a (β u₀) = β (u₀ + 1)`
  have hu₀ : u₀ ∈ Icc u₀ (u₀ + 1) := ⟨le_rfl, by linarith⟩
  have hu₁ : u₀ + 1 ∈ Icc u₀ (u₀ + 1) := ⟨by linarith, le_rfl⟩
  have hFβ : (Tantibar a)^[10] (β u₀) = β (u₀ + 1) := by
    set ζ₀ := ginv (Θ (σ u₀)) with hζ₀
    have hζ₀K : ζ₀ ∈ Kbig := hth2 (hβdeep u₀ hu₀)
    obtain ⟨ζ'', hζ''S, he'', hd''⟩ := hn3 ζ₀ hζ₀K
    obtain ⟨ζ₃, hζ₃S, he₃, hd₃⟩ := hn2 _ (hZ u₀ hu₀).1
    have hζ₃ : ζ₃ = Θ (σ (u₀ + 1)) := by
      apply hχi hζ₃S (hRinsubS (hZ (u₀ + 1) hu₁).1)
      rw [← he₃, (hZ u₀ hu₀).2, hjunc, (hZ (u₀ + 1) hu₁).2]
    rw [hζ₃] at hd₃
    have hd₀ := (hginvprop _ (hZcover u₀ hu₀)).2.2
    have hmem : ζ'' ∈ thickening (δ / 2) Rdeep := by
      rw [mem_thickening_iff]
      refine ⟨Θ (σ (u₀ + 1)) - K₀, ?_, ?_⟩
      · obtain ⟨h1, h2, h3⟩ := (hZ (u₀ + 1) hu₁).1
        refine ⟨?_, ?_, ?_⟩
        · simp only [Complex.sub_re, Complex.natCast_re]; linarith
        · simp only [Complex.sub_re, Complex.natCast_re]; linarith
        · simpa only [Complex.sub_im, Complex.natCast_im, sub_zero] using h3
      · rw [dist_eq_norm]
        calc ‖ζ'' - (Θ (σ (u₀ + 1)) - K₀)‖
            = ‖(ζ'' - (ζ₀ + 1)) + (ζ₀ - (Θ (σ u₀) - K₀)) +
                ((Θ (σ u₀) + 1) - Θ (σ (u₀ + 1)))‖ := by ring_nf
          _ ≤ ‖ζ'' - (ζ₀ + 1)‖ + ‖ζ₀ - (Θ (σ u₀) - K₀)‖ +
                ‖(Θ (σ u₀) + 1) - Θ (σ (u₀ + 1))‖ := norm_add₃_le
          _ < δ / 2 := by
            have h3 : ‖(Θ (σ u₀) + 1) - Θ (σ (u₀ + 1))‖ < ε₁ := by
              rw [← norm_neg]; convert hd₃ using 2; ring
            linarith
    have hgζ'' : g ζ'' = Θ (σ (u₀ + 1)) := by
      simp only [hgdef]
      rw [← he'', hcomm]
      have : (Tantibar a)^[10 * K₀] (χ ζ₀) = σ u₀ := hβF u₀ hu₀
      rw [this, hjunc]
    have hgg := (hginvprop _ (hZcover (u₀ + 1) hu₁)).2.1
    have heq : ζ'' = ginv (Θ (σ (u₀ + 1))) :=
      hginj hmem (hβdeep (u₀ + 1) hu₁) (by rw [hgζ'', hgg])
    show (Tantibar a)^[10] (χ ζ₀) = χ (ginv (Θ (σ (u₀ + 1))))
    rw [he'', heq]
  have hglue : G (β (u₀ + 1)) = β u₀ := by
    have h1 := hG (β (u₀ + 1)) (hβB (u₀ + 1) hu₁)
    have h2 := hexp (G (β (u₀ + 1))) (ball_subset_closedBall h1.1) (β u₀) (hβB u₀ hu₀)
    rw [h1.2, hFβ, sub_self, norm_zero] at h2
    have h3 : ‖G (β (u₀ + 1)) - β u₀‖ = 0 := by
      have := norm_nonneg (G (β (u₀ + 1)) - β u₀)
      nlinarith
    rwa [norm_eq_zero, sub_eq_zero] at h3
  -- gluing along `G`
  have hGc : ContinuousOn G (closedBall P r) := by
    rw [Metric.continuousOn_iff]
    intro b hb ε hε
    refine ⟨ε, hε, fun x hx hxb => ?_⟩
    have := hcon x hx b hb
    rw [dist_eq_norm] at hxb ⊢
    nlinarith [norm_nonneg (G x - G b)]
  have hGD : MapsTo G (closedBall P r) (closedBall P r) := fun v hv =>
    ball_subset_closedBall (hG v hv).1
  have hconv : TendstoUniformlyOn (fun n : ℕ => G^[n]) (fun _ => q) atTop (closedBall P r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 * r / ε) hμ
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn v hv => ?_⟩
    have h1 := hiter n v hv
    have hvq : ‖v - q‖ ≤ 2 * r := by
      rw [mem_closedBall, dist_eq_norm] at hv hqB
      calc ‖v - q‖ = ‖(v - P) - (q - P)‖ := by ring_nf
        _ ≤ ‖v - P‖ + ‖q - P‖ := norm_sub_le _ _
        _ ≤ 2 * r := by linarith
    have hμn : μ ^ N ≤ μ ^ n := pow_le_pow_right₀ hμ.le hn
    have hμN : 0 < μ ^ N := pow_pos (by linarith) N
    rw [div_lt_iff₀ hε] at hN
    rw [dist_comm, dist_eq_norm]
    nlinarith [norm_nonneg (G^[n] v - q)]
  obtain ⟨γ, hγc, hγeq, hγG, hγD, hγlim, -⟩ := glued_tail hGc hGD hconv
    (ψ := β) (S := u₀ + 1) (by rw [add_sub_cancel_right]; exact hβc)
    (by rw [add_sub_cancel_right]; exact hβB) (by rw [add_sub_cancel_right]; exact hglue)
  rw [add_sub_cancel_right] at hγeq hγG
  -- pushing forward by `F_a^{K₀}`
  refine ⟨fun t => (Tantibar a)^[10 * K₀] (γ t), hdiffK.continuous.comp_continuousOn hγc,
    fun t ht => ?_, fun t ht => ?_, ?_⟩
  · show (Tantibar a)^[10 * K₀] (γ t) = σ t
    rw [hγeq t ht]
    exact hβF t ht
  · show (Tantibar a)^[10] ((Tantibar a)^[10 * K₀] (γ t)) = (Tantibar a)^[10 * K₀] (γ (t + 1))
    rw [← hcomm, hγG t ht,
      (hG _ (hγD (t + 1) (by linarith))).2]
  · have hfix : (Tantibar a)^[10 * K₀] q = q := by
      rw [Function.iterate_mul]
      exact Function.iterate_fixed hFq K₀
    have := (hdiffK.continuous.tendsto q).comp hγlim
    rwa [hfix] at this

end Submission.Obl.attachment_periodic_access_height
