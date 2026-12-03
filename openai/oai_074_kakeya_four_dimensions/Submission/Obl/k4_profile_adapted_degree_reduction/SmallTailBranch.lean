import Submission.Obl.k4_profile_adapted_degree_reduction.AtlasSelection
import Submission.Obl.k4_profile_adapted_degree_reduction.CoefficientBudget
import Submission.Obl.k4_profile_adapted_degree_reduction.FitBudget

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory MvPolynomial
open Submission.Lib.K4ChartLifting
open Submission.Lib.K4PotentialPlaneMenus

noncomputable section

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Mt Df q : ℕ} {α αmid αout e e' : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- A half-mass collection of small-tail labels yields the exact quadratic
atlas. Its coefficient format is fixed independently of both later losses. -/
theorem quadratic_atlas_of_small_tail_half_mass
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 2 ≤ Nk) (hκ : 0 ≤ κ) (hB : ∀ w, 0 ≤ B w)
    (hα : α ≤ αmid) (hα' : αmid ≤ αout) (hmid : 0 ≤ αmid) (he : e' ≤ e) (hq : 2 ≤ q)
    (hgap : 2 ≤ Nk ^ (αmid - α)) (hgap' : 2 ≤ Nk ^ (αout - αmid))
    (hT : (2 : ℝ) ^ T d.i ≤ Nk ^ Mt) (hj : ∀ b, j (d.Χ b) < 2 ^ T d.i)
    (keep : Fin d.C₂ → Prop)
    (hmass : ENNReal.ofReal (Nk ^ (-α) * κ⁻¹ / 32) ≤ (d.mask keep).mass ω ν γ H)
    (hsmall : ∀ b, keep b →
      2 * d.tailError T j Nk αmid q b ≤
        Nk ^ αout * δ Nk (r d.i + e' * (Real.log ((2 : ℝ)^T d.i) / Real.log Nk))) :
    Δ Nk L W ω ν E B m s r T nw gain κ (quadraticFormat Mf Mt q) Df 2 αout e'
      C lev γ j R A F H := by
  have hN1 : 1 ≤ Nk := by linarith
  have hN0 : 0 < Nk := by linarith
  let d' := d.mask keep
  have hdmid := hd.mono_slack hN1 hκ hB hα
  have hd' : d'.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q αmid e C lev γ j R A F H :=
    hdmid.mask hN0.le keep ((half_original_floor hN0 hκ hgap).trans hmass)
  have hold := hd'
  rcases hold with ⟨hi, hslo, hshi, hβ, hβ', hcount, hdisj, hlst, hcharts, hdeeper, hmass'⟩
  have hcu : ∀ b, ‖d'.c₂ b‖ + ‖d'.u₂ b‖ ≤ Nk ^ Mf := fun b => (hcharts b).2.1.2.1
  have hQQ : ∀ b, (∑ a : Fin 2, ∑ a' : Fin 2,
      (|d'.Q₂ b a a'| + |(d'.Q₂ b)⁻¹ a a'|)) ≤ Nk ^ Mf :=
    fun b => (hcharts b).2.1.2.2.1
  have hdeg : ∀ b, (d'.P₂ b).totalDegree ≤ q := fun b => (hcharts b).2.2.2.2.2.2.1
  have hcoef : ∀ b a, |(d'.P₂ b).coeff a| ≤ Nk ^ Mf :=
    fun b => (hcharts b).2.2.2.2.2.2.2.1
  have hz : 0 ≤ Real.log ((2 : ℝ)^T d.i) / Real.log Nk :=
    div_nonneg (Real.log_nonneg (one_le_pow₀ (by norm_num))) (Real.log_pos (by linarith)).le
  have hnew := hd'.quadratic_of_small_tail (e' := e') hN1 hκ hB
    (show Mf ≤ quadraticFormat Mf Mt q by unfold quadraticFormat; omega)
    le_rfl hmid hα' hq hj
    (d'.quadratic_coefficient_budget T γ j R q hN hT hj hcu hQQ hdeg hcoef) ?_
  · exact (atlas_iff_exists_data Nk L W ω ν E B m s r T nw gain κ
      (quadraticFormat Mf Mt q) Df 2 αout e' C lev γ j R A F H).mpr ⟨_, hnew⟩
  · intro b
    apply fit_budget_of_half_tail hN1 hz he (two_mul_rpow_le hN0 hgap')
    classical
    by_cases hk : keep b
    · simpa only [d', AtlasData.tailError, AtlasData.frameOf, AtlasData.mask, ite_eq_left hk]
        using hsmall b hk
    · have hnonneg : 0 ≤ Nk ^ αout * δ Nk
          (r d.i + e' * (Real.log ((2 : ℝ)^T d.i) / Real.log Nk)) := by
        dsimp only [δ]
        positivity
      simpa [d', AtlasData.tailError, AtlasData.frameOf, AtlasData.mask, hk,
        NormalizedPotentialTests.normPotential, PlaneTailTransport.higherPart,
        PlaneTailTransport.lowQuadraticPart, coeffL1_zero] using hnonneg

end
end Submission.Obl.k4_profile_adapted_degree_reduction
