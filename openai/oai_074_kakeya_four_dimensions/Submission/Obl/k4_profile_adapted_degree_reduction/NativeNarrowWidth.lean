import Submission.Obl.k4_profile_adapted_degree_reduction.TemplateWidthPowers
import Submission.Obl.k4_profile_adapted_degree_reduction.TemplatePowerMargins
import Submission.Obl.k4_profile_adapted_degree_reduction.NativeTemplateLists
import Submission.Obl.k4_profile_adapted_degree_reduction.NarrowFormatPower

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory Filter
open Submission.Lib.K4PotentialStripAtlas
open Submission.Lib.K4PotentialPlaneMenus
open Submission.Lib.K4ChartLifting

noncomputable section

set_option maxHeartbeats 1000000 in
/-- At the explicit native scales, actual covered original mass gives the
frozen full-gain width exit. All list, nonflatness, format and data budgets
are derived here; the output format is fixed before the later tolerances. -/
theorem eventually_wi_of_native_template_mass (q : ℕ) (hq : 2 ≤ q)
    (Mf Df Mt Mi Di : ℕ) {g t τ α u : ℝ}
    (hg : 0 < g) (hgap : (narrowPowerCost q : ℝ)*g < t)
    (hτ : 0 < τ) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hαg : α ≤ g)
    (hατ : 2*α < τ) (hαg' : 2*α < g) (hu : 0 ≤ u) (hug : u ≤ g)
    (hMi : 40*narrowFormatPower Mf Mt q g ≤ Mi) (hDi : max (max Df q) 1 ≤ Di) :
    ∀ᶠ Nk : ℝ in atTop,
    ∀ {L : ℝ} {W C : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
      {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
      {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ e : ℝ}
      {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
      {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
      {H : Fin W → Set Ev} (d : AtlasData W C),
    d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H →
    0 ≤ L → (∀ w, 0 ≤ B w) → ∀ hj : (∀ b, j (d.Χ b) < 2^T d.i),
    (2 : ℝ)^T d.i ≤ Nk^Mt → g = gain*L → r d.i+2*gain*L ≤ L →
    t ≤ (e/2)*(Real.log ((2 : ℝ)^T d.i)/Real.log Nk) →
    (∀ b, (d.F₂ b).Nonempty →
      δ Nk (r d.i+(e/2)*(Real.log ((2 : ℝ)^T d.i)/Real.log Nk)) <
        4*2^q*Nk^((2*q : ℝ)*α)*d.higherMass T j b) →
    let n := ⌈Nk^(((narrowPowerCost q : ℝ)+1)*g)⌉₊
    let ε := fun b => d.narrowError q hq Nk α e r T j (Nk^(3*u))
      (Nk^(-(narrowPowerCost q : ℝ)*g)) (Nk^(-(narrowPowerCost q : ℝ)*g)) n b
    ENNReal.ofReal (Nk^(-τ)) ≤ ∑ b, ENNReal.ofReal (ω (γ (d.Χ b))) *
      ((ν (γ (d.Χ b))).prod volume) (d.F₂ b ∩ Prod.fst ⁻¹'
        (⋃ i, GaugeTemplateParents.templateSet (d.stripParent T γ j R hj)
          (d.nativePotential T j) q (FiniteSlopePalette.slope n) (fun b _ => ε b) (Nk^(2*g))
          (FiniteSlopePalette.codeRange (Nk^(2*g)) (2*Nk^α)) b i)) →
    wi Nk L W ω ν E B m r T nw gain Mi Di τ := by
  have hNF := eventually_narrow_nonflat q hq (templateMenuConstant_pos q hq) hg hgap
  have hmargin := eventually_template_power_margins q hg hτ hα hατ hαg'
  have hformat := narrow_format_power_bounds Mf Mt q hg.le
  filter_upwards [eventually_ge_atTop (2 : ℝ), hNF, hmargin] with Nk hN2 hNF hmargin
  have hN1 : 1 ≤ Nk := by linarith
  have hN0 : 0 < Nk := by linarith
  intro L W C ω ν E B m s r T nw gain κ e lev γ j R A F H d hd hL hB hj
    hclock hgdef hdepth hfitClock hlarge
  dsimp only
  intro hmass
  let n := ⌈Nk^(((narrowPowerCost q : ℝ)+1)*g)⌉₊
  let ε := fun b => d.narrowError q hq Nk α e r T j (Nk^(3*u))
    (Nk^(-(narrowPowerCost q : ℝ)*g)) (Nk^(-(narrowPowerCost q : ℝ)*g)) n b
  have hn : 0 < n := by
    exact Nat.cast_pos.mp ((Real.rpow_pos_of_pos hN0 _).trans_le (Nat.le_ceil _))
  have hε (b : Fin d.C₂) : 0 ≤ ε b := by
    have hC := (narrowCertificateConstant_pos q hq).le
    have hM : 0 ≤ d.higherMass T j b := coeffL1_nonneg _
    dsimp only [ε, AtlasData.narrowError, AtlasData.originalFitError, δ]
    positivity
  have hK : 1 ≤ Nk^(2*g) := Real.one_le_rpow hN1 (by positivity)
  have hlist := hd.native_template_list_bound hq hN1 hα hj hn hK hmargin.2.1 ε hε
    (fun b hb => hNF d r T j hα hαg hu hug hfitClock b (hlarge b hb))
  have hP : ∀ b i, (d.nativePotential T j b i).totalDegree ≤ q := by
    intro b i
    exact (NormalizedPotentialTests.normPotential_degree _ _).trans
      ((hd.2.2.2.2.2.2.2.2.1 b).2.2.2.2.2.2.1)
  apply hd.wi_of_template_power_budgets hj (by omega) hN2 hL hB hg hgdef hα hα1 hαg
    (by linarith) hτ hformat.1 hformat.2.1 hformat.2.2.2.1
    (hformat.2.2.2.2 Nk hN2).1 (hclock.trans (pow_le_pow_right₀ hN1 hformat.2.2.1))
    (hformat.2.2.2.2 Nk hN2).2 hMi hDi
    hmargin.1 hmargin.2.1 hmargin.2.2.1 hmargin.2.2.2.1 hmargin.2.2.2.2
    (d.nativePotential T j) hP (FiniteSlopePalette.slope n) (fun b _ => ε b)
    hlist hdepth hmass

end
end Submission.Obl.k4_profile_adapted_degree_reduction
