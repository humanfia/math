/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/CrossTimeApertures.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o063, branch x0237, commit bdcfae2.
Source: Submission/Obl/br3_compact_positive_aspect_rate_improvement/CrossTimeApertures.lean. Written in this workspace by x0237.
Original attributions retained below; relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ClockShapeConversion
import Submission.Obl.br3_selected_profile_affine_block_laws.SameTimeApertures

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open scoped Classical
open Finset MeasureTheory
open Submission.Lib.BR3Transport
open Submission.Lib.BR3RootSupremum
open Submission.Lib.BR3ApertureCoherence
open Submission.Lib.BR3PacketFinite.Information

/-- Earlier and later actual apertures on one original particle law.
The coarse clock is retained by the later label, as for nested binary
prefixes. No new particle variable is introduced in the conversion. -/
structure CrossTimeAperturePair (ρ r t L br er bt et : ℝ) where
  n : ℕ
  N : ℕ
  M : ℕ
  K : ℕ
  kc : ℕ
  kf : ℕ
  p : Fin N → ℝ
  T : Fin N → Fin n
  left : Fin N → Fin M
  right : Fin N → Fin K
  time : Fin N → Fin kc
  leftTime : Fin M → Fin kc
  fineTime : Fin K → Fin kf
  coarsen : Fin kf → Fin kc
  coarsePhysical : Fin kc → ℝ
  finePhysical : Fin kf → ℝ
  V : Fin n → ℂ
  A₀ : Fin n → ℂ
  r₁ : Fin M → ℂ
  z₁ : Fin M → ℂ
  w₁ : Fin M → ℂ
  r₂ : Fin K → ℂ
  z₂ : Fin K → ℂ
  w₂ : Fin K → ℂ
  nonneg : ∀ ω, 0 ≤ p ω
  prob : ∑ ω, p ω = 1
  norm : ∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2
  frame₁ : ∀ j, ‖r₁ j‖ = 1
  frame₂ : ∀ j, ‖r₂ j‖ = 1
  shape₁ : 0 ≤ br ∧ 0 ≤ er ∧ br + er + r ≤ L
  shape₂ : 0 ≤ bt ∧ 0 ≤ et ∧ bt + et + t ≤ L
  coarse_injective : Function.Injective coarsePhysical
  fine_injective : Function.Injective finePhysical
  coarse_bounds : ∀ j, coarsePhysical j ∈ Set.Icc (0 : ℝ) 1
  coarse_sep : ∀ j l, coarsePhysical j ≠ coarsePhysical l → ρ ^ r ≤ |coarsePhysical j - coarsePhysical l|
  fine_sep : ∀ j l, finePhysical j ≠ finePhysical l → ρ ^ t ≤ |finePhysical j - finePhysical l|
  left_time : ∀ ω, 0 < p ω → time ω = leftTime (left ω)
  coarse_time : ∀ ω, 0 < p ω → time ω = coarsen (fineTime (right ω))
  clock_close : ∀ ω, 0 < p ω →
    |coarsePhysical (coarsen (fineTime (right ω))) - finePhysical (fineTime (right ω))| ≤ ρ ^ r
  compat₁ : ∀ ω, 0 < p ω →
    InRectangle (V (T ω)) (z₁ (left ω)) (r₁ (left ω)) (ρ ^ br) (ρ ^ (br + er)) ∧
      InRectangle (A₀ (T ω) + coarsePhysical (time ω) • V (T ω)) (w₁ (left ω)) (r₁ (left ω))
        (ρ ^ (br + r)) (ρ ^ (br + er + r))
  compat₂ : ∀ ω, 0 < p ω →
    InRectangle (V (T ω)) (z₂ (right ω)) (r₂ (right ω)) (ρ ^ bt) (ρ ^ (bt + et)) ∧
      InRectangle (A₀ (T ω) + finePhysical (fineTime (right ω)) • V (T ω)) (w₂ (right ω)) (r₂ (right ω))
        (ρ ^ (bt + t)) (ρ ^ (bt + et + t))

namespace CrossTimeAperturePair

variable {ρ r t L br er bt et : ℝ} (S : CrossTimeAperturePair ρ r t L br er bt et)

/-- Every normalized law on the original support has the same geometric
conversion code. This permits selection or conditioning before conversion. -/
noncomputable abbrev reweight (q : Fin S.N → ℝ) (hq : ∀ ω, 0 ≤ q ω) (hprob : ∑ ω, q ω = 1)
    (hsupport : ∀ ω, 0 < q ω → 0 < S.p ω) : CrossTimeAperturePair ρ r t L br er bt et :=
  { S with
    p := q
    nonneg := hq
    prob := hprob
    left_time := fun ω hω => S.left_time ω (hsupport ω hω)
    coarse_time := fun ω hω => S.coarse_time ω (hsupport ω hω)
    clock_close := fun ω hω => S.clock_close ω (hsupport ω hω)
    compat₁ := fun ω hω => S.compat₁ ω (hsupport ω hω)
    compat₂ := fun ω hω => S.compat₂ ω (hsupport ω hω) }

noncomputable def coarsePosition (ω : Fin S.N) : ℂ :=
  S.A₀ (S.T ω) + S.coarsePhysical (S.coarsen (S.fineTime (S.right ω))) • S.V (S.T ω)

noncomputable def convertedCode :=
  makeClockShapeCode (ρ ^ br) (ρ ^ (br + er)) (ρ ^ r) S.right
    (targetFrame ρ br (br + er) S.r₂) (fun ω => S.V (S.T ω)) S.coarsePosition

theorem reweight_convertedCode (q : Fin S.N → ℝ) (hq : ∀ ω, 0 ≤ q ω) (hprob : ∑ ω, q ω = 1)
    (hsupport : ∀ ω, 0 < q ω → 0 < S.p ω) :
    (S.reweight q hq hprob hsupport).convertedCode = S.convertedCode := rfl

/-- The target code yields a genuine same-time, same-shape pair. Its
law, particle map and all physical coordinates are the original ones. -/
noncomputable abbrev convertedPair (hρ : 0 < ρ) : SameTimeAperturePair ρ r L br er where
  n := S.n
  N := S.N
  M := S.M
  K := S.convertedCode.m
  k := S.kc
  p := S.p
  T := S.T
  left := S.left
  right := S.convertedCode.obs
  time := S.time
  leftTime := S.leftTime
  rightTime := S.coarsen ∘ S.fineTime ∘ S.convertedCode.oldLabel
  physical := S.coarsePhysical
  V := S.V
  A₀ := S.A₀
  r₁ := S.r₁
  z₁ := S.z₁
  w₁ := S.w₁
  r₂ := (targetFrame ρ br (br + er) S.r₂) ∘ S.convertedCode.oldLabel
  z₂ := S.convertedCode.velocityCenter
  w₂ := S.convertedCode.positionCenter
  nonneg := S.nonneg
  prob := S.prob
  norm := S.norm
  frame₁ := S.frame₁
  frame₂ := fun _ => targetFrame_norm ρ br (br + er) S.r₂ S.frame₂ _
  shape := S.shape₁
  physical_injective := S.coarse_injective
  physical_bounds := S.coarse_bounds
  sep := S.coarse_sep
  left_time := S.left_time
  right_time := fun ω hω => by
    simpa only [Function.comp_def, S.convertedCode.old_eq] using S.coarse_time ω hω
  compat := fun ω hω => by
    refine ⟨S.compat₁ ω hω, ?_⟩
    have hh := S.convertedCode.compat (Real.rpow_pos_of_pos hρ br)
      (Real.rpow_pos_of_pos hρ (br + er)) (Real.rpow_pos_of_pos hρ r)
      (targetFrame_norm ρ br (br + er) S.r₂ S.frame₂) ω
    simpa only [coarsePosition, Function.comp_def, S.convertedCode.old_eq, ← S.coarse_time ω hω,
      Real.rpow_add hρ] using hh

noncomputable def originalSine (ω : Fin S.N) : ℝ :=
  |(S.r₂ (S.right ω) * star (S.r₁ (S.left ω))).im|

/-- Rounding the later frame at the target aperture precision changes
the actual angular sine by at most the target normal width factor. -/
theorem convertedPair_sine_error (hρ : 0 < ρ) (ω : Fin S.N) :
    |(S.convertedPair hρ).sine ω - S.originalSine ω| ≤ 32 * ρ ^ er := by
  have hclose : ‖targetFrame ρ br (br + er) S.r₂ (S.right ω) - S.r₂ (S.right ω)‖ ≤ 32 * ρ ^ er := by
    simpa only [add_sub_cancel_left] using targetFrame_close (br := br) (ar := br + er) hρ S.r₂ (S.right ω)
  have hnorm : ‖(targetFrame ρ br (br + er) S.r₂ (S.right ω) - S.r₂ (S.right ω)) *
      star (S.r₁ (S.left ω))‖ = ‖targetFrame ρ br (br + er) S.r₂ (S.right ω) - S.r₂ (S.right ω)‖ := by
    rw [norm_mul, norm_star, S.frame₁ _, mul_one]
  change |abs (((targetFrame ρ br (br + er) S.r₂ ∘ S.convertedCode.oldLabel) (S.convertedCode.obs ω) *
      star (S.r₁ (S.left ω))).im) - abs ((S.r₂ (S.right ω) * star (S.r₁ (S.left ω))).im)| ≤ _
  simp only [Function.comp_def, S.convertedCode.old_eq]
  calc
    _ ≤ |(targetFrame ρ br (br + er) S.r₂ (S.right ω) * star (S.r₁ (S.left ω))).im -
        (S.r₂ (S.right ω) * star (S.r₁ (S.left ω))).im| := abs_abs_sub_abs_le_abs_sub _ _
    _ = |((targetFrame ρ br (br + er) S.r₂ (S.right ω) - S.r₂ (S.right ω)) *
        star (S.r₁ (S.left ω))).im| := by rw [sub_mul, Complex.sub_im]
    _ ≤ ‖(targetFrame ρ br (br + er) S.r₂ (S.right ω) - S.r₂ (S.right ω)) *
        star (S.r₁ (S.left ω))‖ := Complex.abs_im_le_norm _
    _ ≤ 32 * ρ ^ er := by rw [hnorm]; exact hclose

theorem reweight_sine (q : Fin S.N → ℝ) (hq : ∀ ω, 0 ≤ q ω) (hprob : ∑ ω, q ω = 1)
    (hsupport : ∀ ω, 0 < q ω → 0 < S.p ω) (hρ : 0 < ρ) (ω : Fin S.N) :
    ((S.reweight q hq hprob hsupport).convertedPair hρ).sine ω = (S.convertedPair hρ).sine ω := rfl

/-- An original-frame separation event is contained in the converted
one after paying only the explicit rounding width. -/
theorem original_angle_event_mass_le_converted {δ δ' : ℝ} (hρ : 0 < ρ)
    (hscale : δ' + 32 * ρ ^ er ≤ δ) :
    (∑ ω, if δ ≤ S.originalSine ω then S.p ω else 0) ≤
      ∑ ω, if δ' ≤ (S.convertedPair hρ).sine ω then S.p ω else 0 := by
  apply sum_le_sum
  intro ω _
  by_cases hb : δ ≤ S.originalSine ω
  · have herr := (abs_le.mp (S.convertedPair_sine_error hρ ω)).1
    have hb' : δ' ≤ (S.convertedPair hρ).sine ω := by linarith only [hb, herr, hscale]
    simp only [ite_eq_left hb, ite_eq_left hb', le_refl]
  · simp only [ite_eq_right hb]
    split_ifs
    · exact S.nonneg ω
    · exact le_rfl

noncomputable def root (γ : ℝ) : ℝ :=
  rootSupremum ρ γ L (Submission.Lib.BR3PacketFinite.Information.fiberMass S.p S.T) S.V S.A₀

noncomputable def leftScore (γ : ℝ) : ℝ :=
  apertureWeight γ br (br + er) - mutualInformation (tableMeasure S.p) S.T S.left / Real.log (1 / ρ) +
    2 * conditional (tableMeasure S.p) S.time S.T / Real.log (1 / ρ)

noncomputable def rightScore (γ : ℝ) : ℝ :=
  apertureWeight γ bt (bt + et) - mutualInformation (tableMeasure S.p) S.T S.right / Real.log (1 / ρ) +
    2 * conditional (tableMeasure S.p) (S.fineTime ∘ S.right) S.T / Real.log (1 / ρ)

/-- The conversion cost is uniform on every normalized restriction of
the original sample law; in particular it is paid inside angular bands. -/
noncomputable def conversionLoss (_S : CrossTimeAperturePair ρ r t L br er bt et) : ℝ :=
  6 * (|br - bt| + |br + er - (bt + et)|) + 2 * (t - r) +
    (4 * Real.log 265 + 2 * Real.log 4) / Real.log (1 / ρ)

theorem reweight_conversionLoss (q : Fin S.N → ℝ) (hq : ∀ ω, 0 ≤ q ω) (hprob : ∑ ω, q ω = 1)
    (hsupport : ∀ ω, 0 < q ω → 0 < S.p ω) :
    (S.reweight q hq hprob hsupport).conversionLoss = S.conversionLoss := rfl

theorem convertedPair_root (hρ : 0 < ρ) (γ : ℝ) : (S.convertedPair hρ).root γ = S.root γ := rfl

theorem convertedPair_leftScore (hρ : 0 < ρ) (γ : ℝ) :
    (S.convertedPair hρ).observationScore γ br (br + er) (S.convertedPair hρ).left = S.leftScore γ := rfl

/-- The later observation and its converted code carry exactly the same
conditional dependence with the earlier observation given the particle. -/
theorem convertedPair_information (hρ : 0 < ρ) :
    information (tableMeasure S.p) (S.convertedPair hρ).left (S.convertedPair hρ).right S.T =
      information (tableMeasure S.p) S.left S.right S.T := by
  exact S.convertedCode.information_eq_old S.p S.T S.right (targetFrame ρ br (br + er) S.r₂)
    S.V (fun i j => S.A₀ i + S.coarsePhysical (S.coarsen (S.fineTime j)) • S.V i)
    S.nonneg S.prob S.left

/-- The converted observation has the earlier score, up to the uniform
conversion loss. Both scores are evaluated on the actual current law. -/
theorem convertedPair_rightScore {γ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hrt : r ≤ t) :
    S.rightScore γ - S.conversionLoss ≤
      (S.convertedPair hρ).observationScore γ br (br + er) (S.convertedPair hρ).right := by
  have hh := S.convertedCode.actual_score_lower_of_separated_clocks (bt := bt) (aₜ := bt + et)
    hρ hρ1 hγ hγ1 (by linarith [S.shape₂.2.1]) hrt S.shape₁.1
    (by linarith [S.shape₁.2.1]) S.shape₁.2.2 S.p S.T S.right S.fineTime (S.coarsen ∘ S.fineTime)
    S.finePhysical S.coarsePhysical S.fine_injective S.coarse_injective S.V S.A₀ S.r₂ S.z₂ S.w₂
    S.frame₂ S.nonneg S.prob S.norm S.coarse_bounds S.fine_sep S.coarse_sep S.clock_close S.compat₂
  rw [S.convertedCode.toAperture_score hρ hρ1 S.shape₁.1 (by linarith [S.shape₁.2.1]) S.shape₁.2.2
    S.p S.T S.right (S.coarsen ∘ S.fineTime) S.coarsePhysical S.coarse_injective S.V S.A₀
    (targetFrame ρ br (br + er) S.r₂) S.nonneg S.prob S.norm
    (targetFrame_norm ρ br (br + er) S.r₂ S.frame₂) S.coarse_bounds S.coarse_sep] at hh
  have hclock : conditional (tableMeasure S.p) ((S.coarsen ∘ S.fineTime) ∘ S.right) S.T =
      conditional (tableMeasure S.p) S.time S.T := by
    apply conditional_congr_ae (tableMeasure S.p) _ Filter.EventuallyEq.rfl
    filter_upwards [Submission.Lib.BR3PacketAssembly.Information.tableMeasure_ae_positive S.p S.nonneg] with ω hω
    exact (S.coarse_time ω hω).symm
  rw [hclock] at hh
  change S.rightScore γ - S.conversionLoss ≤
    apertureWeight γ br (br + er) - mutualInformation (tableMeasure S.p) S.T S.convertedCode.obs / Real.log (1 / ρ) +
      2 * conditional (tableMeasure S.p) S.time S.T / Real.log (1 / ρ)
  unfold rightScore conversionLoss
  convert hh using 1
  ring

end CrossTimeAperturePair

/-- Cross-time angular-band comparison from the original two scores.
The uniform conversion loss is inside the band inequality, so later
averaging charges it only on the event being estimated. -/
theorem finiteBound_uniform_cross_time_band {γ β K τ κ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hβ : 0 ≤ β)
    (hτ : 0 < τ) (hτK : τ ≤ K) (hκ : 0 < κ)
    (Hbase : ∀ E : ℝ, 0 ≤ E → Submission.Lib.BR3RateModel.FiniteBound γ β E) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ < min ρ₀ 1 →
      ∀ r t L : ℝ, τ ≤ r → r ≤ t → r ≤ L → L ≤ K → ∀ br er bt et : ℝ,
      ∀ S : CrossTimeAperturePair ρ r t L br er bt et,
      ∀ d ξ : ℝ, 0 ≤ d → 0 ≤ ξ → d + ξ ≤ er →
      (∀ ω, 0 < S.p ω → ρ ^ (d + ξ) ≤ (S.convertedPair hρ).sine ω) →
      (∀ ω, 0 < S.p ω → (S.convertedPair hρ).sine ω ≤ ρ ^ d) →
      ∀ dep ηL ηR : ℝ,
      information (tableMeasure S.p) S.left S.right S.T ≤
        conditional (tableMeasure S.p) S.time S.T + dep →
      S.root γ + β * r - ηL ≤ S.leftScore γ →
      S.root γ + β * t - ηR ≤ S.rightScore γ →
      2 * γ * (er - d) ≤ ηL + ηR + S.conversionLoss + 2 * κ + (1 + γ) * ξ +
        (Real.log 64 + 2 * Real.log (3543122 * 256 ^ 4 : ℕ) + dep) / Real.log (1 / ρ) := by
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := finiteBound_uniform_same_time_band hγ hγ1 hτ hτK hκ Hbase
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ hρ hsmall r t L hτr hrt hrL hLK br er bt et S d ξ hd hξ hde hlower hupper dep ηL ηR hdep hleft hright
  have hρ1 : ρ < 1 := hsmall.trans_le (min_le_right _ _)
  have hconverted := S.convertedPair_rightScore hρ hρ1 hγ.le hγ1.le hrt
  have hbetadt := mul_nonneg hβ (sub_nonneg.mpr hrt)
  have hright' : (S.convertedPair hρ).root γ + β * r - (ηR + S.conversionLoss) ≤
      (S.convertedPair hρ).observationScore γ br (br + er) (S.convertedPair hρ).right := by
    rw [S.convertedPair_root]
    linarith only [hright, hconverted, hbetadt]
  have hleft' : (S.convertedPair hρ).root γ + β * r - ηL ≤
      (S.convertedPair hρ).observationScore γ br (br + er) (S.convertedPair hρ).left := by
    rwa [S.convertedPair_root, S.convertedPair_leftScore]
  have hdep' : information (tableMeasure (S.convertedPair hρ).p)
      (S.convertedPair hρ).left (S.convertedPair hρ).right (S.convertedPair hρ).T ≤
        conditional (tableMeasure (S.convertedPair hρ).p) (S.convertedPair hρ).time (S.convertedPair hρ).T + dep := by
    change information (tableMeasure S.p) (S.convertedPair hρ).left (S.convertedPair hρ).right S.T ≤
      conditional (tableMeasure S.p) S.time S.T + dep
    rw [S.convertedPair_information]
    exact hdep
  have hh := Hρ ρ hρ hsmall r L hτr hrL hLK br er (S.convertedPair hρ)
    d ξ hd hξ hde hlower hupper dep ηL (ηR + S.conversionLoss) hdep' hleft' hright'
  linarith only [hh]

end Submission.Obl.br3_selected_profile_affine_block_laws
