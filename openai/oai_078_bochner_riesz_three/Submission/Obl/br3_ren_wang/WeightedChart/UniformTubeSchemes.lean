-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/UniformTubeSchemes.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.PositivePencilTubePower
import Submission.Obl.br3_ren_wang.WeightedChart.TubeAllowanceEnvelope

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open ProfileSelection (gridLogProfile)
open TubeAllowances
open scoped Classical

/-- ONE positive monotone certificate allowance works for all finite
tube schemes. Above every fixed positive gain floor, ONE source tolerance
before N and ONE cutoff/coefficient after N work for every later scheme,
profile, pencil dimension and original source. All finite errors are the
allowance evaluated at the scheme's OWN reported gain. -/
theorem uniform_certified_tube_schemes {γ s t : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hs1 : s ≤ 1)
    (hbase : Supercritical.GlobalRate γ) (hend : EndpointFamily) (ht : 0 ≤ t) :
    ∃ ψ : ℝ → ℝ, (∀ g, 0 < ψ g) ∧
      (∀ e g : ℝ, 0 < e → e ≤ g → ψ e ≤ ψ g) ∧
      ∀ e : ℝ, 0 < e → ∃ η eGain : ℝ, 0 < η ∧ 0 < eGain ∧
      ∀ N : ℕ, 0 < N → ∃ Δ c : ℝ, 0 < Δ ∧ 0 < c ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
      ∀ n H : ℕ, mesh N n ≤ ρ / 4 → 3 ≤ H → H ≤ n → n ≤ H + 3 → ρ ≤ mesh N H →
      ∀ (d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      d ≤ 2 → Supercritical.Source ρ η s d N n P m T →
      ∀ g α β : ℝ, e ≤ g → g ≤ α → α ≤ 1 → g ≤ β → β ≤ 1 →
      ∀ a k : ℕ, a + k ≤ H → g * H ≤ (H : ℝ) - a - k →
      ∀ x₀ ∈ P,
      (∀ j ≤ k, α * j ≤ gridLogProfile N (T x₀) j - gridLogProfile N (T x₀) 0 + ψ g * H) →
      (∀ u : ℕ, k ≤ u → a + u ≤ H →
        β * (u - k : ℕ) ≤ gridLogProfile N (T x₀) u - gridLogProfile N (T x₀) k + ψ g * H) →
      ∀ (h : ℕ → ℝ) (C : ℝ),
      (∀ j ≤ H, ((N : ℝ) * Real.log 2) * h j =
        Real.log (((P.image (blockGrid N j)).card : ℝ)) - C) →
      (∀ oP oQ u v p q r z : ℕ,
        oP ≤ oQ → oQ ≤ a → u ≤ v → a + v + k ≤ H →
        a + u ≤ p → p ≤ q → q ≤ a + u + k →
        a + v ≤ r → r ≤ z → z ≤ a + v + k →
        (t + g) * H ≤ fullIntegerBallCost h s α γ (β / 2 - γ) H a k oP oQ u v p q r z) →
      c * ρ ^ (-(t + eGain)) * m ≤ ((P.biUnion T).card : ℝ) := by
  have hchoices (i : ℕ) := uniform_positive_pencil_tube_power hγ hs hs1 hbase hend ht (scaleAt_pos i)
  choose η hη hchoices using hchoices
  let ψ := allowance η
  have hψ : ∀ g, 0 < ψ g := allowance_pos hη
  refine ⟨ψ, hψ, (fun _ _ he heg => allowance_mono he heg), ?_⟩
  intro e he
  let M := inverseIndex e
  let eGain := scaleAt M / 2
  have hGain : 0 < eGain := half_pos (scaleAt_pos M)
  refine ⟨ψ e, eGain, hψ e, hGain, ?_⟩
  intro N hN
  have hNchoices (i : ℕ) := hchoices i N hN
  choose Δ hΔ hNchoices using hNchoices
  let Δ₀ := allowance Δ e
  have hΔ₀ : 0 < Δ₀ := allowance_pos hΔ e
  let c := Real.exp (-3 * (t + 1) * ((N : ℝ) * Real.log 2))
  refine ⟨Δ₀, c, hΔ₀, Real.exp_pos _, ?_⟩
  intro ρ hρ hρΔ hρ1 n H hscale hH hHn hnH hρH d P m T hd src
    g α β heg hgα hα1 hgβ hβ1 a k hfit hlength x₀ hx₀ hcoarse htail h C hmatch hgain
  let i := inverseIndex g
  have hiM : i ≤ M := inverseIndex_antitone he heg
  have hsi : scaleAt i ≤ g := scaleAt_index_le (he.trans_le heg)
  have hηsrc : ψ e ≤ η i := allowance_le hiM
  have hηcert : ψ g ≤ η i := allowance_le le_rfl
  have hρΔi : ρ < Δ i := hρΔ.trans_le (allowance_le hiM)
  have hdefect := mul_le_mul_of_nonneg_right hηcert (Nat.cast_nonneg H)
  have hcoarsei : ∀ j ≤ k, α * j ≤
      gridLogProfile N (T x₀) j - gridLogProfile N (T x₀) 0 + η i * H := by
    intro j hj
    linarith only [hcoarse j hj, hdefect]
  have htaili : ∀ u : ℕ, k ≤ u → a + u ≤ H →
      β * (u - k : ℕ) ≤ gridLogProfile N (T x₀) u - gridLogProfile N (T x₀) k + η i * H := by
    intro u hku huH
    linarith only [htail u hku huH, hdefect]
  have hlengthi : scaleAt i * H ≤ (H : ℝ) - a - k :=
    (mul_le_mul_of_nonneg_right hsi (Nat.cast_nonneg H)).trans hlength
  have hgaini : ∀ oP oQ u v p q r z : ℕ,
      oP ≤ oQ → oQ ≤ a → u ≤ v → a + v + k ≤ H →
      a + u ≤ p → p ≤ q → q ≤ a + u + k →
      a + v ≤ r → r ≤ z → z ≤ a + v + k →
      (t + scaleAt i) * H ≤ fullIntegerBallCost h s α γ (β / 2 - γ) H a k oP oQ u v p q r z := by
    intro oP oQ u v p q r z hoPQ hoQa huv hvH hup hpq hq hvr hrz hz
    exact (mul_le_mul_of_nonneg_right (show t + scaleAt i ≤ t + g by linarith only [hsi])
      (Nat.cast_nonneg H)).trans
      (hgain oP oQ u v p q r z hoPQ hoQa huv hvH hup hpq hq hvr hrz hz)
  have hbound := hNchoices i ρ hρ hρΔi hρ1 n H hscale hH hHn hnH hρH d P m T hd
    (src.mono_eta hρ hρ1.le hηsrc) α β (hsi.trans hgα) hα1 (hsi.trans hgβ) hβ1
    a k hfit hlengthi x₀ hx₀ hcoarsei htaili h C hmatch hgaini
  have hscaleMin : scaleAt M ≤ scaleAt i := by
    unfold scaleAt
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.succ_le_succ hiM
  have hsi1 : scaleAt i ≤ 1 := by
    unfold scaleAt
    apply (div_le_one (by positivity : (0 : ℝ) < (i : ℝ) + 1)).mpr
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    linarith only [hi0]
  have hc : c ≤ Real.exp (-3 * (t + 3 * scaleAt i / 4) * ((N : ℝ) * Real.log 2)) := by
    apply Real.exp_le_exp.mpr
    have hB : 0 ≤ (N : ℝ) * Real.log 2 := by positivity
    have hh := mul_le_mul_of_nonneg_right
      (show t + 3 * scaleAt i / 4 ≤ t + 1 by linarith only [hsi1]) hB
    linarith only [hh]
  have hpow : ρ ^ (-(t + eGain)) ≤ ρ ^ (-(t + scaleAt i / 2)) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by dsimp only [eGain]; linarith only [hscaleMin])
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul hc hpow (Real.rpow_nonneg hρ.le _) (Real.exp_pos _).le)
    (Nat.cast_nonneg m)).trans hbound

end Submission.Obl.br3_ren_wang.WeightedChart
