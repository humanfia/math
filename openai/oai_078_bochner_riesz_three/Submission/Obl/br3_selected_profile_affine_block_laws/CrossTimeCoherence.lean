/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/CrossTimeCoherence.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o063, branch x0237, commit bdcfae2.
Source: Submission/Obl/br3_compact_positive_aspect_rate_improvement/CrossTimeCoherence.lean. Written in this workspace by x0237.
Original attributions retained below; relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.CrossTimeConditioning

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open scoped Classical Topology
open Finset MeasureTheory Filter
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3ApertureCoherence

local instance (k : ℕ) : MeasurableSpace (Option (Fin k)) := ⊤

namespace CrossTimeAperturePair

variable {ρ r t L br er bt et : ℝ} (S : CrossTimeAperturePair ρ r t L br er bt et)

noncomputable def angleTag (hρ : 0 < ρ) (E ξ : ℝ) (ω : Fin S.N) : Option (Fin (⌊E / ξ⌋₊ + 1)) :=
  angleBandTag ρ E ξ ((S.convertedPair hρ).sine ω)

noncomputable def anglePartition (hρ : 0 < ρ) (E ξ : ℝ) : SupportedFinitePartition S.p (S.angleTag hρ E ξ) :=
  makeSupportedFinitePartition S.p (S.angleTag hρ E ξ) S.nonneg S.prob

/-- The exact reference-domination input, evaluated on the constructed
conditional laws of the actual angular partition. -/
def angleConditionalDependence (hρ : 0 < ρ) (E ξ dep : ℝ) : Prop :=
  ∀ j : Fin (⌊E / ξ⌋₊ + 1), 0 < fiberMass S.p (S.angleTag hρ E ξ) (some j) →
    information (tableMeasure ((S.anglePartition hρ E ξ).law (some j))) S.left S.right S.T ≤
      conditional (tableMeasure ((S.anglePartition hρ E ξ).law (some j))) S.time S.T +
        dep + Real.log (1 / fiberMass S.p (S.angleTag hρ E ξ) (some j))

theorem converted_sine_le_one (hρ : 0 < ρ) (ω : Fin S.N) : (S.convertedPair hρ).sine ω ≤ 1 := by
  unfold SameTimeAperturePair.sine
  apply (Complex.abs_im_le_norm _).trans_eq
  rw [norm_mul, norm_star, (S.convertedPair hρ).frame₂ _, (S.convertedPair hρ).frame₁ _, one_mul]

end CrossTimeAperturePair

/-- Original saturation budgets give cross-time coherence in mass. The
conversion loss multiplies only the angular event mass. All geometric
observations, conditional laws, root bounds and rate estimates are built
inside the theorem. The reference-dependence bound is on these actual
conditional laws and retains its exact logarithmic restriction cost. -/
theorem finiteBound_uniform_cross_time_angle_mass {γ β K τ κ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hβ : 0 ≤ β)
    (hτ : 0 < τ) (hτK : τ ≤ K) (hκ : 0 < κ)
    (Hbase : ∀ E : ℝ, 0 ≤ E → Submission.Lib.BR3RateModel.FiniteBound γ β E) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ < min ρ₀ 1 →
      ∀ r t L : ℝ, τ ≤ r → r ≤ t → t ≤ L → L ≤ K → ∀ br er bt et : ℝ,
      ∀ S : CrossTimeAperturePair ρ r t L br er bt et,
      (∀ j, S.finePhysical j ∈ Set.Icc (0 : ℝ) 1) →
      ∀ E ξ : ℝ, 0 ≤ E → 0 < ξ → E + ξ ≤ er → ∀ dep : ℝ,
      S.angleConditionalDependence hρ E ξ dep →
      (2 * γ * (er - E) - S.conversionLoss - (1 + γ) * ξ -
        (Real.log 64 + 2 * Real.log (3543122 * 256 ^ 4 : ℕ) + dep) / Real.log (1 / ρ)) *
        (∑ ω, if ρ ^ E ≤ (S.convertedPair hρ).sine ω then S.p ω else 0) ≤
          S.leftDeficit γ β + S.rightDeficit γ β + 2 * κ +
            7 * Real.log (Fintype.card (Option (Fin (⌊E / ξ⌋₊ + 1)))) / Real.log (1 / ρ) := by
  obtain ⟨ρR, hρR, Hroot⟩ := finiteBound_uniform_aperture_root hγ hγ1 hτ hτK hκ Hbase
  obtain ⟨ρB, hρB, Hband⟩ := finiteBound_uniform_cross_time_band hγ hγ1 hβ hτ hτK hκ Hbase
  refine ⟨min ρR ρB, lt_min hρR hρB, ?_⟩
  intro ρ hρ hsmall r t L hτr hrt htL hLK br er bt et S hfine E ξ hE hξ hEer dep hdep
  obtain ⟨hpre, hρ1⟩ := lt_min_iff.mp hsmall
  obtain ⟨hsmallR, hsmallB⟩ := lt_min_iff.mp hpre
  have hrootSmall := lt_min hsmallR hρ1
  have hbandSmall := lt_min hsmallB hρ1
  have hrL := hrt.trans htL
  have hL : 0 ≤ L := (hτ.le.trans hτr).trans hrL
  have hell : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  let J := Option (Fin (⌊E / ξ⌋₊ + 1))
  let tag := S.angleTag hρ E ξ
  let Q := S.anglePartition hρ E ξ
  let π : J → ℝ := fiberMass S.p tag
  let deficit (j : J) := (S.conditionalPair tag Q j).leftDeficit γ β +
    (S.conditionalPair tag Q j).rightDeficit γ β + 2 * κ
  let B : Finset J := univ.image some
  let error := S.conversionLoss + (1 + γ) * ξ +
    (Real.log 64 + 2 * Real.log (3543122 * 256 ^ 4 : ℕ) + dep) / Real.log (1 / ρ)
  have hπ (j : J) : 0 ≤ π j := fiberMass_nonneg S.p S.nonneg tag j
  have hπsum : ∑ j, π j = 1 := (fiberMass_sum S.p tag).trans S.prob
  have hdeficit (j : J) : 0 ≤ deficit j := by
    have hl := (S.conditionalPair tag Q j).leftScore_upper hρ hρ1 hγ.le hγ1.le
      (Hroot ρ hρ hrootSmall r L hτr hrL hLK)
    have hr := (S.conditionalPair tag Q j).rightScore_upper hρ hρ1 hγ.le hγ1.le hfine
      (Hroot ρ hρ hrootSmall t L (hτr.trans hrt) htL hLK)
    dsimp only [deficit, CrossTimeAperturePair.leftDeficit, CrossTimeAperturePair.rightDeficit]
    linarith only [hl, hr]
  have hbudget : ∑ j, π j * deficit j ≤
      S.leftDeficit γ β + S.rightDeficit γ β + 2 * κ +
        6 * Real.log (Fintype.card J) / Real.log (1 / ρ) :=
    S.deficit_sum_partition_budget hρ hρ1 hγ.le hγ1.le hL tag Q
  have hbands (j : J) (hj : j ∈ B) (hmass : 0 < π j) :
      2 * γ * (er - E) ≤ deficit j + error + Real.log (1 / π j) / Real.log (1 / ρ) := by
    obtain ⟨k, _, rfl⟩ := mem_image.mp hj
    have htag := angleBandTag_conditional_support S.p (fun ω => (S.convertedPair hρ).sine ω)
      ρ E ξ Q.law (fun ω j => by
        have hf := Q.factor ω j
        dsimp only [tag, π, CrossTimeAperturePair.angleTag] at hf ⊢
        apply Eq.trans ?_ hf
        exact congrArg (fun d : Decidable (angleBandTag ρ E ξ ((S.convertedPair hρ).sine ω) = j) =>
          @ite ℝ (angleBandTag ρ E ξ ((S.convertedPair hρ).sine ω) = j) d (S.p ω) 0)
          (Subsingleton.elim _ _)) k hmass
    have hgeom (ω : Fin S.N) (hω : 0 < Q.law (some k) ω) :=
      angleBandTag_geometry hρ hρ1 hξ (S.converted_sine_le_one hρ ω) k (htag ω hω)
    have hex : ∃ ω, 0 < Q.law (some k) ω := by
      by_contra hn
      push Not at hn
      have hs : ∑ ω, Q.law (some k) ω ≤ 0 := sum_nonpos (fun ω _ => hn ω)
      rw [Q.prob] at hs
      norm_num at hs
    obtain ⟨ω₀, hω₀⟩ := hex
    have hd := (hgeom ω₀ hω₀).1
    have hdE := (hgeom ω₀ hω₀).2.1
    have hde : (k.val : ℝ) * ξ + ξ ≤ er := by linarith only [hdE, hEer]
    have hlower (ω : Fin S.N) (hω : 0 < (S.conditionalPair tag Q (some k)).p ω) :
        ρ ^ ((k.val : ℝ) * ξ + ξ) ≤ ((S.conditionalPair tag Q (some k)).convertedPair hρ).sine ω := by
      rw [S.conditionalPair_sine]
      exact (hgeom ω hω).2.2.1
    have hupper (ω : Fin S.N) (hω : 0 < (S.conditionalPair tag Q (some k)).p ω) :
        ((S.conditionalPair tag Q (some k)).convertedPair hρ).sine ω ≤ ρ ^ ((k.val : ℝ) * ξ) := by
      rw [S.conditionalPair_sine]
      exact (hgeom ω hω).2.2.2
    have hleft : (S.conditionalPair tag Q (some k)).root γ + β * r -
        (S.conditionalPair tag Q (some k)).leftDeficit γ β ≤ (S.conditionalPair tag Q (some k)).leftScore γ := by
      simp only [CrossTimeAperturePair.leftDeficit, sub_sub_cancel, le_refl]
    have hright : (S.conditionalPair tag Q (some k)).root γ + β * t -
        (S.conditionalPair tag Q (some k)).rightDeficit γ β ≤ (S.conditionalPair tag Q (some k)).rightScore γ := by
      simp only [CrossTimeAperturePair.rightDeficit, sub_sub_cancel, le_refl]
    have hh := Hband ρ hρ hbandSmall r t L hτr hrt hrL hLK br er bt et
      (S.conditionalPair tag Q (some k)) ((k.val : ℝ) * ξ) ξ hd hξ.le hde hlower hupper
      (dep + Real.log (1 / π (some k)))
      ((S.conditionalPair tag Q (some k)).leftDeficit γ β) ((S.conditionalPair tag Q (some k)).rightDeficit γ β)
    have hb := hh (by
      simpa +instances only [CrossTimeAperturePair.conditionalPair, CrossTimeAperturePair.reweight,
        tag, Q, π, add_assoc] using hdep k hmass) hleft hright
    rw [S.conditionalPair_conversionLoss] at hb
    have hfrac : (Real.log 64 + 2 * Real.log (3543122 * 256 ^ 4 : ℕ) +
        (dep + Real.log (1 / π (some k)))) / Real.log (1 / ρ) =
        (Real.log 64 + 2 * Real.log (3543122 * 256 ^ 4 : ℕ) + dep) / Real.log (1 / ρ) +
          Real.log (1 / π (some k)) / Real.log (1 / ρ) := by ring
    rw [hfrac] at hb
    have hdepth := mul_nonneg (by linarith : 0 ≤ 2 * γ) (sub_nonneg.mpr hdE)
    dsimp only [deficit, error]
    linarith only [hb, hdepth]
  have hmass : (∑ j ∈ B, π j) =
      ∑ ω, if ρ ^ E ≤ (S.convertedPair hρ).sine ω then S.p ω else 0 := by
    dsimp only [B]
    rw [sum_image (by intro a _ b _ h; exact Option.some.inj h)]
    exact angleBandTag_event_mass S.p (fun ω => (S.convertedPair hρ).sine ω) ρ E ξ
  have hh := weighted_band_mass_bound π deficit hπ hπsum hdeficit B hell hbudget hbands
  rw [hmass] at hh
  dsimp only [error] at hh
  convert hh using 1 <;> ring

end Submission.Obl.br3_selected_profile_affine_block_laws
