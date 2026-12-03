/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/SameTimeApertures.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o063, branch x0237, commit bdcfae2.
Source: Submission/Obl/br3_compact_positive_aspect_rate_improvement/SameTimeApertures.lean. Written in this workspace by x0237.
Original attributions retained below; relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.CommonApertureCode
import Submission.Obl.br3_selected_profile_affine_block_laws.IntersectionAperture
import Submission.Obl.br3_selected_profile_affine_block_laws.ApertureStandardization
import Submission.Lib.BR3ApertureCoherence

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open scoped Classical
open Finset MeasureTheory
open Submission.Lib.BR3Transport
open Submission.Lib.BR3RootSupremum
open Submission.Lib.BR3ApertureCoherence
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_near_extremizer_coarse_angle_selection (inRectangle_mono unit_div_eq)

/-- Two aperture observations on one actual finite law, with the original
particle coordinates and one shared physical-time statistic. -/
structure SameTimeAperturePair (ρ t L b e : ℝ) where
  n : ℕ
  N : ℕ
  M : ℕ
  K : ℕ
  k : ℕ
  p : Fin N → ℝ
  T : Fin N → Fin n
  left : Fin N → Fin M
  right : Fin N → Fin K
  time : Fin N → Fin k
  leftTime : Fin M → Fin k
  rightTime : Fin K → Fin k
  physical : Fin k → ℝ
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
  shape : 0 ≤ b ∧ 0 ≤ e ∧ b + e + t ≤ L
  physical_injective : Function.Injective physical
  physical_bounds : ∀ j, physical j ∈ Set.Icc (0 : ℝ) 1
  sep : ∀ j l, physical j ≠ physical l → ρ ^ t ≤ |physical j - physical l|
  left_time : ∀ ω, 0 < p ω → time ω = leftTime (left ω)
  right_time : ∀ ω, 0 < p ω → time ω = rightTime (right ω)
  compat : ∀ ω, 0 < p ω →
    (InRectangle (V (T ω)) (z₁ (left ω)) (r₁ (left ω)) (ρ ^ b) (ρ ^ (b + e)) ∧
      InRectangle (A₀ (T ω) + physical (time ω) • V (T ω)) (w₁ (left ω)) (r₁ (left ω))
        (ρ ^ (b + t)) (ρ ^ (b + e + t))) ∧
    (InRectangle (V (T ω)) (z₂ (right ω)) (r₂ (right ω)) (ρ ^ b) (ρ ^ (b + e)) ∧
      InRectangle (A₀ (T ω) + physical (time ω) • V (T ω)) (w₂ (right ω)) (r₂ (right ω))
        (ρ ^ (b + t)) (ρ ^ (b + e + t)))

namespace SameTimeAperturePair

variable {ρ t L b e : ℝ} (S : SameTimeAperturePair ρ t L b e)

noncomputable def position (ω : Fin S.N) : ℂ := S.A₀ (S.T ω) + S.physical (S.time ω) • S.V (S.T ω)

noncomputable def sine (ω : Fin S.N) : ℝ := |(S.r₂ (S.right ω) * star (S.r₁ (S.left ω))).im|

noncomputable def particleLaw : Fin S.n → ℝ :=
  Submission.Lib.BR3PacketFinite.Information.fiberMass S.p S.T

noncomputable def root (γ : ℝ) : ℝ := rootSupremum ρ γ L S.particleLaw S.V S.A₀

/-- All four observed apertures are scored on this same finite law. -/
noncomputable def observationScore {m : ℕ} (γ bi ai : ℝ) (obs : Fin S.N → Fin m) : ℝ :=
  apertureWeight γ bi ai - mutualInformation (tableMeasure S.p) S.T obs / Real.log (1 / ρ) +
    2 * conditional (tableMeasure S.p) S.time S.T / Real.log (1 / ρ)

noncomputable def commonCode (d : ℝ) (hρ : 0 < ρ) :=
  makeCommonApertureCode (Real.rpow_pos_of_pos hρ d) (Real.rpow_pos_of_pos hρ b)
    (Real.rpow_pos_of_pos hρ (b + t))
    (fun ω => S.r₁ (S.left ω)) (fun ω => S.V (S.T ω)) S.position
    (fun _ => S.frame₁ _) S.time

theorem commonGeometry {d : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hde : d ≤ e)
    (ω : Fin S.N) (hω : 0 < S.p ω) :
    (InRectangle (S.V (S.T ω)) (S.z₁ (S.left ω)) (S.r₁ (S.left ω))
        (ρ ^ b) (ρ ^ b * ρ ^ d) ∧
      InRectangle (S.position ω) (S.w₁ (S.left ω)) (S.r₁ (S.left ω))
        (ρ ^ (b + t)) (ρ ^ (b + t) * ρ ^ d)) ∧
    (InRectangle (S.V (S.T ω)) (S.z₂ (S.right ω)) (S.r₂ (S.right ω))
        (ρ ^ b) (ρ ^ b * ρ ^ d) ∧
      InRectangle (S.position ω) (S.w₂ (S.right ω)) (S.r₂ (S.right ω))
        (ρ ^ (b + t)) (ρ ^ (b + t) * ρ ^ d)) := by
  have hvel : ρ ^ (b + e) ≤ ρ ^ b * ρ ^ d := by
    rw [← Real.rpow_add hρ]
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
  have hpos : ρ ^ (b + e + t) ≤ ρ ^ (b + t) * ρ ^ d := by
    rw [← Real.rpow_add hρ]
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
  have hh := S.compat ω hω
  exact ⟨⟨inRectangle_mono hh.1.1 le_rfl hvel, inRectangle_mono hh.1.2 le_rfl hpos⟩,
    ⟨inRectangle_mono hh.2.1 le_rfl hvel, inRectangle_mono hh.2.2 le_rfl hpos⟩⟩

noncomputable def commonData {d : ℝ} (hρ : 0 < ρ) (hd : 0 ≤ d) (hde : d ≤ e) :
    ApertureData ρ t L :=
  (S.commonCode d hρ).toAperture hρ S.shape.1 hd (by linarith [S.shape.2.2])
    S.p S.T S.time S.physical S.V S.A₀ (fun ω => S.r₁ (S.left ω)) S.nonneg S.prob
    S.norm (fun ω => S.frame₁ _) S.physical_bounds S.sep

theorem commonData_score {d γ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hd : 0 ≤ d) (hde : d ≤ e) :
    (S.commonData hρ hd hde).score γ =
      S.observationScore γ b (b + d) (S.commonCode d hρ).obs := by
  exact CommonApertureCode.toAperture_score hρ hρ1 S.shape.1 hd _ S.p S.T S.time
    S.physical S.physical_injective S.V S.A₀ (fun ω => S.r₁ (S.left ω)) S.nonneg S.prob
    S.norm (fun ω => S.frame₁ _) S.physical_bounds S.sep (S.commonCode d hρ)

theorem commonEntropy_left {d : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hd : 0 ≤ d) (hde : d ≤ e) :
    conditional (tableMeasure S.p) (S.commonCode d hρ).obs S.left ≤
      Real.log (3543122 * 256 ^ 4 : ℕ) := by
  have : IsProbabilityMeasure (tableMeasure S.p) := tableMeasure_probability S.p S.nonneg S.prob
  apply (S.commonCode d hρ).conditional_entropy (tableMeasure S.p)
    (Real.rpow_pos_of_pos hρ d) (Real.rpow_le_one hρ.le hρ1 hd)
    (Real.rpow_pos_of_pos hρ b) (Real.rpow_pos_of_pos hρ (b + t))
    (fun ω => S.frame₁ _) S.left S.leftTime S.r₁ S.z₁ S.w₁ S.frame₁
  · filter_upwards [Submission.Lib.BR3PacketAssembly.Information.tableMeasure_ae_positive S.p S.nonneg] with ω hω
    exact S.left_time ω hω
  · filter_upwards [Submission.Lib.BR3PacketAssembly.Information.tableMeasure_ae_positive S.p S.nonneg] with ω hω
    refine ⟨?_, (S.commonGeometry hρ hρ1 hde ω hω).1⟩
    have hz : (S.r₁ (S.left ω) * star (S.r₁ (S.left ω))).im = 0 := by
      simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [hz, abs_zero]
    positivity

theorem commonEntropy_right {d : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hd : 0 ≤ d) (hde : d ≤ e)
    (hupper : ∀ ω, 0 < S.p ω → S.sine ω ≤ ρ ^ d) :
    conditional (tableMeasure S.p) (S.commonCode d hρ).obs S.right ≤
      Real.log (3543122 * 256 ^ 4 : ℕ) := by
  have : IsProbabilityMeasure (tableMeasure S.p) := tableMeasure_probability S.p S.nonneg S.prob
  apply (S.commonCode d hρ).conditional_entropy (tableMeasure S.p)
    (Real.rpow_pos_of_pos hρ d) (Real.rpow_le_one hρ.le hρ1 hd)
    (Real.rpow_pos_of_pos hρ b) (Real.rpow_pos_of_pos hρ (b + t))
    (fun ω => S.frame₁ _) S.right S.rightTime S.r₂ S.z₂ S.w₂ S.frame₂
  · filter_upwards [Submission.Lib.BR3PacketAssembly.Information.tableMeasure_ae_positive S.p S.nonneg] with ω hω
    exact S.right_time ω hω
  · filter_upwards [Submission.Lib.BR3PacketAssembly.Information.tableMeasure_ae_positive S.p S.nonneg] with ω hω
    refine ⟨?_, (S.commonGeometry hρ hρ1 hde ω hω).2⟩
    change S.sine ω ≤ 16 * ρ ^ d
    linarith [hupper ω hω, Real.rpow_pos_of_pos hρ d]

noncomputable def intersectionCode {d ξ : ℝ} (hρ : 0 < ρ)
    (hlower : ∀ ω, 0 < S.p ω → ρ ^ (d + ξ) ≤ S.sine ω) :
    IntersectionApertureCode (ρ ^ (b + e - (d + ξ))) (ρ ^ (b + e)) (ρ ^ t)
      S.p S.left S.right (fun ω => S.V (S.T ω)) S.position S.r₁ := by
  have hangle (ω : Fin S.N) (hω : 0 < S.p ω) :
      ρ ^ (d + ξ) ≤ |(S.r₂ (S.right ω) / S.r₁ (S.left ω)).im| := by
    simpa only [sine, unit_div_eq (S.frame₁ _)] using hlower ω hω
  have hgeom (ω : Fin S.N) (hω : 0 < S.p ω) :
      (InRectangle (S.V (S.T ω)) (S.z₁ (S.left ω)) (S.r₁ (S.left ω)) (ρ ^ b) (ρ ^ (b + e)) ∧
        InRectangle (S.position ω) (S.w₁ (S.left ω)) (S.r₁ (S.left ω))
          (ρ ^ b * ρ ^ t) (ρ ^ (b + e) * ρ ^ t)) ∧
      (InRectangle (S.V (S.T ω)) (S.z₂ (S.right ω)) (S.r₂ (S.right ω)) (ρ ^ b) (ρ ^ (b + e)) ∧
        InRectangle (S.position ω) (S.w₂ (S.right ω)) (S.r₂ (S.right ω))
          (ρ ^ b * ρ ^ t) (ρ ^ (b + e) * ρ ^ t)) := by
    simpa only [position, Real.rpow_add hρ] using S.compat ω hω
  have C := makeIntersectionApertureCode (Real.rpow_pos_of_pos hρ (b + e))
    (Real.rpow_pos_of_pos hρ t) (Real.rpow_pos_of_pos hρ (d + ξ))
    S.p S.left S.right (fun ω => S.V (S.T ω)) S.position
    S.r₁ S.z₁ S.w₁ S.r₂ S.z₂ S.w₂ S.frame₁ S.frame₂ hangle hgeom
  simpa only [← Real.rpow_sub hρ] using C

noncomputable def intersectionData {d ξ : ℝ} (hρ : 0 < ρ)
    (hd : 0 ≤ d) (hξ : 0 ≤ ξ) (hde : d + ξ ≤ e)
    (hlower : ∀ ω, 0 < S.p ω → ρ ^ (d + ξ) ≤ S.sine ω) : ApertureData ρ t L :=
  (S.intersectionCode hρ hlower).toAperture hρ (by linarith [S.shape.1]) (by linarith)
    S.shape.2.2 S.p S.T S.left S.right S.time S.leftTime S.physical S.V S.A₀ S.r₁
    S.nonneg S.prob S.norm S.frame₁ S.physical_bounds S.sep S.left_time

theorem intersectionData_score {d ξ γ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hd : 0 ≤ d) (hξ : 0 ≤ ξ) (hde : d + ξ ≤ e)
    (hlower : ∀ ω, 0 < S.p ω → ρ ^ (d + ξ) ≤ S.sine ω) :
    (S.intersectionData hρ hd hξ hde hlower).score γ =
      S.observationScore γ (b + e - (d + ξ)) (b + e) (S.intersectionCode hρ hlower).obs := by
  exact IntersectionApertureCode.toAperture_score hρ hρ1 _ _ _ S.p S.T S.left S.right
    S.time S.leftTime S.physical S.physical_injective S.V S.A₀ S.r₁ S.nonneg S.prob S.norm S.frame₁
    S.physical_bounds S.sep S.left_time (S.intersectionCode hρ hlower)

theorem intersectionEntropy {d ξ : ℝ} (hρ : 0 < ρ)
    (hlower : ∀ ω, 0 < S.p ω → ρ ^ (d + ξ) ≤ S.sine ω) :
    conditional (tableMeasure S.p) (S.intersectionCode hρ hlower).obs
      (fun ω => (S.left ω, S.right ω)) ≤ Real.log 64 := by
  have : IsProbabilityMeasure (tableMeasure S.p) := tableMeasure_probability S.p S.nonneg S.prob
  exact (S.intersectionCode hρ hlower).conditional_entropy (tableMeasure S.p)

theorem commonData_particleLaw {d : ℝ} (hρ : 0 < ρ) (hd : 0 ≤ d) (hde : d ≤ e) :
    (S.commonData hρ hd hde).μ = S.particleLaw := by
  funext i
  unfold commonData CommonApertureCode.toAperture
  exact apertureOfFiniteLaw_particle_marginal ..

theorem intersectionData_particleLaw {d ξ : ℝ} (hρ : 0 < ρ)
    (hd : 0 ≤ d) (hξ : 0 ≤ ξ) (hde : d + ξ ≤ e)
    (hlower : ∀ ω, 0 < S.p ω → ρ ^ (d + ξ) ≤ S.sine ω) :
    (S.intersectionData hρ hd hξ hde hlower).μ = S.particleLaw := by
  funext i
  unfold intersectionData IntersectionApertureCode.toAperture
  exact apertureOfFiniteLaw_particle_marginal ..

theorem actualRootBound {γ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    RootBound ρ γ L S.particleLaw S.V S.A₀ (S.root γ) := by
  have hμ (i : Fin S.n) : 0 ≤ S.particleLaw i := by
    unfold particleLaw Submission.Lib.BR3PacketFinite.Information.fiberMass
    exact sum_nonneg fun ω _ => by split_ifs <;> simp [S.nonneg ω]
  have hμsum : ∑ i, S.particleLaw i = 1 := by
    have hh := fiber_sum_mul S.p S.T (fun _ => (1 : ℝ))
    simpa only [particleLaw, mul_one, S.prob] using hh
  exact rootBound_rootSupremum (rootBound_of_probability hρ hρ1 hγ hγ1 hμ hμsum)

theorem commonData_upper {d γ β κ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hd : 0 ≤ d) (hde : d ≤ e)
    (Hap : ∀ F : ApertureData ρ t L, ∀ h : ℝ,
      RootBound ρ γ L F.μ F.V F.A₀ h → F.score γ ≤ h + β * t + κ) :
    (S.commonData hρ hd hde).score γ ≤ S.root γ + β * t + κ := by
  apply Hap
  rw [S.commonData_particleLaw hρ hd hde]
  exact S.actualRootBound hρ hρ1 hγ hγ1

theorem intersectionData_upper {d ξ γ β κ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hd : 0 ≤ d) (hξ : 0 ≤ ξ) (hde : d + ξ ≤ e)
    (hlower : ∀ ω, 0 < S.p ω → ρ ^ (d + ξ) ≤ S.sine ω)
    (Hap : ∀ F : ApertureData ρ t L, ∀ h : ℝ,
      RootBound ρ γ L F.μ F.V F.A₀ h → F.score γ ≤ h + β * t + κ) :
    (S.intersectionData hρ hd hξ hde hlower).score γ ≤ S.root γ + β * t + κ := by
  apply Hap
  rw [S.intersectionData_particleLaw hρ hd hξ hde hlower]
  exact S.actualRootBound hρ hρ1 hγ hγ1

/-- The exact common and intersection observations force the angular
gain deficit on the CURRENT law. The dependence error includes any
preceding event restriction or dominated stochastic kernel extension. -/
theorem band_defect {d ξ γ β h ηL ηR κC κI dep : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hd : 0 ≤ d) (hξ : 0 ≤ ξ) (hde : d + ξ ≤ e)
    (hlower : ∀ ω, 0 < S.p ω → ρ ^ (d + ξ) ≤ S.sine ω)
    (hupper : ∀ ω, 0 < S.p ω → S.sine ω ≤ ρ ^ d)
    (hdep : information (tableMeasure S.p) S.left S.right S.T ≤
      conditional (tableMeasure S.p) S.time S.T + dep)
    (hleft : h + β * t - ηL ≤ S.observationScore γ b (b + e) S.left)
    (hright : h + β * t - ηR ≤ S.observationScore γ b (b + e) S.right)
    (hcommon : (S.commonData hρ hd (by linarith)).score γ ≤ h + β * t + κC)
    (hinter : (S.intersectionData hρ hd hξ hde hlower).score γ ≤ h + β * t + κI) :
    2 * γ * (e - d) ≤ ηL + ηR + κC + κI + (1 + γ) * ξ +
      (Real.log 64 + 2 * Real.log (3543122 * 256 ^ 4 : ℕ) + dep) / Real.log (1 / ρ) := by
  have : IsProbabilityMeasure (tableMeasure S.p) := tableMeasure_probability S.p S.nonneg S.prob
  let C := S.commonCode d hρ
  let I := S.intersectionCode hρ hlower
  have htime : conditional (tableMeasure S.p) S.time S.T ≤
      conditional (tableMeasure S.p) C.obs S.T := by
    apply conditional_recover_le (tableMeasure S.p) S.time C.obs S.T
      Measurable.of_discrete Measurable.of_discrete C.time
    exact Filter.Eventually.of_forall (fun ω => (C.time_eq ω).symm)
  have hcommonInfo := pair_information_common_bound (tableMeasure S.p) S.T S.left S.right C.obs
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
    (show information (tableMeasure S.p) S.left S.right S.T ≤
      conditional (tableMeasure S.p) C.obs S.T + dep from hdep.trans (add_le_add htime le_rfl))
  have horders := mutual_information_two_orders (tableMeasure S.p) S.T I.obs
    (fun ω => (S.left ω, S.right ω)) Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  have hn := information_nonneg (tableMeasure S.p)
    (Measurable.of_discrete : Measurable S.T)
    (Measurable.of_discrete : Measurable (fun ω => (S.left ω, S.right ω)))
    (Measurable.of_discrete : Measurable I.obs)
  have hIi := Submission.Lib.BR3PacketCut.information_le_first_conditional
    (tableMeasure S.p) I.obs S.T (fun ω => (S.left ω, S.right ω))
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  rw [information_symm (tableMeasure S.p) Measurable.of_discrete
    Measurable.of_discrete Measurable.of_discrete] at hIi
  have hIentropy := S.intersectionEntropy hρ hlower
  have hCleft := S.commonEntropy_left hρ hρ1.le hd (by linarith : d ≤ e)
  have hCright := S.commonEntropy_right hρ hρ1.le hd (by linarith : d ≤ e) hupper
  have hinfo : mutualInformation (tableMeasure S.p) S.T C.obs +
      mutualInformation (tableMeasure S.p) S.T I.obs ≤
      mutualInformation (tableMeasure S.p) S.T S.left + mutualInformation (tableMeasure S.p) S.T S.right +
        (Real.log 64 + 2 * Real.log (3543122 * 256 ^ 4 : ℕ) + dep) := by
    linarith only [hcommonInfo, horders, hn, hIi, hIentropy, hCleft, hCright]
  have hell : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hinfoDiv := div_le_div_of_nonneg_right hinfo hell.le
  simp only [C, I, add_div] at hinfoDiv
  rw [S.commonData_score hρ hρ1 hd (by linarith)] at hcommon
  rw [S.intersectionData_score hρ hρ1 hd hξ hde hlower] at hinter
  unfold observationScore apertureWeight at hleft hright hcommon hinter
  linear_combination hcommon + hinter + hleft + hright + hinfoDiv

end SameTimeAperturePair

/-- The frozen universal finite rate supplies BOTH upper estimates on
the actual constructed apertures. Precision is chosen before every
sample alphabet, particle law, band, duration and horizon. -/
theorem finiteBound_uniform_same_time_band {γ β K τ κ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hτ : 0 < τ) (hτK : τ ≤ K) (hκ : 0 < κ)
    (Hbase : ∀ E : ℝ, 0 ≤ E → Submission.Lib.BR3RateModel.FiniteBound γ β E) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 →
      ∀ t L : ℝ, τ ≤ t → t ≤ L → L ≤ K → ∀ b e : ℝ,
      ∀ S : SameTimeAperturePair ρ t L b e,
      ∀ d ξ : ℝ, 0 ≤ d → 0 ≤ ξ → d + ξ ≤ e →
      (∀ ω, 0 < S.p ω → ρ ^ (d + ξ) ≤ S.sine ω) →
      (∀ ω, 0 < S.p ω → S.sine ω ≤ ρ ^ d) →
      ∀ dep ηL ηR : ℝ,
      information (tableMeasure S.p) S.left S.right S.T ≤
        conditional (tableMeasure S.p) S.time S.T + dep →
      S.root γ + β * t - ηL ≤ S.observationScore γ b (b + e) S.left →
      S.root γ + β * t - ηR ≤ S.observationScore γ b (b + e) S.right →
      2 * γ * (e - d) ≤ ηL + ηR + 2 * κ + (1 + γ) * ξ +
        (Real.log 64 + 2 * Real.log (3543122 * 256 ^ 4 : ℕ) + dep) / Real.log (1 / ρ) := by
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := finiteBound_uniform_aperture_root hγ hγ1 hτ hτK hκ Hbase
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ hρ hsmall t L hτt htL hLK b e S d ξ hd hξ hde hlower hupper dep ηL ηR hdep hleft hright
  have hρ1 : ρ < 1 := hsmall.trans_le (min_le_right _ _)
  have hcommon := S.commonData_upper hρ hρ1 hγ.le hγ1.le hd (by linarith : d ≤ e)
    (Hρ ρ hρ hsmall t L hτt htL hLK)
  have hinter := S.intersectionData_upper hρ hρ1 hγ.le hγ1.le hd hξ hde hlower
    (Hρ ρ hρ hsmall t L hτt htL hLK)
  have hh := S.band_defect hρ hρ1 hd hξ hde hlower hupper hdep hleft hright hcommon hinter
  linarith only [hh]

end Submission.Obl.br3_selected_profile_affine_block_laws
