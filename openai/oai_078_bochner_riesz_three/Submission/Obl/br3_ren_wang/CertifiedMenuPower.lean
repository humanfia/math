import Submission.Obl.br3_ren_wang.CertifiedChainPower
import Submission.Obl.br3_ren_wang.WeightedChart.CertifiedTubeScheme

/-! One actual-source realization for the complete finite scheme menu. -/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.FiniteSourceMenu

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open ProfileSelection (gridLogProfile)
open WeightedChart ControlledWindowInformation

theorem tube_scheme_mono_allowance {ψ ψ' : ℝ → ℝ} {e s γ t : ℝ} {H : ℕ}
    {h f : ℕ → ℝ} (hψ : ∀ g, ψ g ≤ ψ' g)
    (hscheme : CertifiedTubeScheme ψ e s γ t H h f) :
    CertifiedTubeScheme ψ' e s γ t H h f := by
  obtain ⟨g, α, β, a, k, heg, hgα, hα1, hgβ, hβ1, hfit, hlength,
    hcoarse, htail, hgain⟩ := hscheme
  have hslack := mul_le_mul_of_nonneg_right (hψ g) (Nat.cast_nonneg H : (0 : ℝ) ≤ H)
  refine ⟨g, α, β, a, k, heg, hgα, hα1, hgβ, hβ1, hfit, hlength, ?_, ?_, hgain⟩
  · intro j hj
    exact (hcoarse j hj).trans (by linarith only [hslack])
  · intro u hku huH
    exact (htail u hku huH).trans (by linarith only [hslack])

theorem chain_scheme_mono_allowance {ψ ψ' : ℝ → ℝ} {rate : ℝ → ℝ}
    {e ε lo hi s γ t : ℝ} {H : ℕ} {h f : ℕ → ℝ} (hψ : ∀ g, ψ g ≤ ψ' g)
    (hscheme : CertifiedChainScheme ψ rate e ε lo hi s γ t H h f) :
    CertifiedChainScheme ψ' rate e ε lo hi s γ t H h f := by
  obtain ⟨g, heg, hscheme⟩ := hscheme
  refine ⟨g, heg, ?_⟩
  rcases hscheme with hfull | hB
  · obtain ⟨α, a, b, hgα, hα1, hab, hbH, hprefix, hgain⟩ := hfull
    refine Or.inl ⟨α, a, b, hgα, hα1, hab, hbH, ?_, hgain⟩
    intro j hj
    have hslack := mul_le_mul_of_nonneg_right (hψ g) (Nat.cast_nonneg H : (0 : ℝ) ≤ H)
    exact (hprefix j hj).trans (by linarith only [hslack])
  · exact Or.inr hB

/-- The complete menu consists of a tube or an ordinary three-window
chain, all on the same original finite arrays. -/
def CertifiedMenuScheme (ψ : ℝ → ℝ) (rate : ℝ → ℝ)
    (e ε lo hi s γ t : ℝ) (H : ℕ) (h f : ℕ → ℝ) : Prop :=
  CertifiedTubeScheme ψ e s γ t H h f ∨
    CertifiedChainScheme ψ rate e ε lo hi s γ t H h f

/-- A common positive monotone allowance is chosen BEFORE the scalar
gain floor, and one source tolerance/output gain BEFORE N realizes every
branch of the complete finite menu on the literal original source. -/
theorem uniform_certified_menu_power {γ s lo hi t : ℝ}
    (hγ : 0 < γ) (hbase : SharpInputs.SoftWindow γ)
    (hs : 0 < s) (hs1 : s < 1) (hγs : γ ≤ s / 2)
    (hlo : s + 2 * γ < lo) (hlohi : lo ≤ hi) (hhi : hi < 2 - s) (ht : 0 ≤ t) :
    ∃ (eB ε : ℝ) (ψ : ℝ → ℝ),
      0 < eB ∧ eB ≤ 1 / 4 ∧ 0 < ε ∧
      (∀ g, 0 < ψ g) ∧ (∀ e g : ℝ, 0 < e → e ≤ g → ψ e ≤ ψ g) ∧
      ∀ e : ℝ, 0 < e → ∃ η eGain : ℝ, 0 < η ∧ 0 < eGain ∧
      ∀ N : ℕ, 0 < N → ∃ Δ c : ℝ, 0 < Δ ∧ 0 < c ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
      ∀ n H : ℕ, mesh N n ≤ ρ / 4 → 3 ≤ H → H ≤ n → n ≤ H + 3 → ρ ≤ mesh N H →
      ∀ (d₀ : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        d₀ ≤ 2 → Supercritical.Source ρ η s d₀ N n P m T →
      ∀ x₀ ∈ P,
        CertifiedMenuScheme ψ (fun v => (v + s) / 2 - γ + eB) e ε lo hi s γ t H
          (fun j => gridLogProfile N P j - gridLogProfile N P 0)
          (fun j => gridLogProfile N (T x₀) j - gridLogProfile N (T x₀) 0) →
        c * ρ ^ (-(t + eGain)) * m ≤ ((P.biUnion T).card : ℝ) := by
  obtain ⟨eB, ε, ψC, heB, heB4, hε, hψC, hmonoC, hCfamily⟩ :=
    uniform_certified_chain_scheme_power hγ hbase hs hs1 hγs hlo hlohi hhi ht
  have hglobal : Supercritical.GlobalRate γ := hbase
  have hend : EndpointFamily := fun u hu hu1 =>
    frozenR_iff_incidenceBound.mpr (SharpInputs.critical_incidence hu hu1)
  obtain ⟨ψT, hψT, hmonoT, hTfamily⟩ :=
    uniform_certified_tube_scheme_power hγ hs hs1.le hglobal hend ht
  let ψ := fun g : ℝ => min (ψT g) (ψC g)
  refine ⟨eB, ε, ψ, heB, heB4, hε, fun g => lt_min (hψT g) (hψC g),
    fun e g he heg => min_le_min (hmonoT e g he heg) (hmonoC e g he heg), ?_⟩
  intro e he
  obtain ⟨ηT, gT, hηT, hgT, hTfamily⟩ := hTfamily e he
  obtain ⟨ηC, gC, hηC, hgC, hCfamily⟩ := hCfamily e he
  refine ⟨min ηT ηC, min gT gC, lt_min hηT hηC, lt_min hgT hgC, ?_⟩
  intro N hN
  obtain ⟨ΔT, cT, hΔT, hcT, hTcount⟩ := hTfamily N hN
  obtain ⟨ΔC, cC, hΔC, hcC, hCcount⟩ := hCfamily N hN
  refine ⟨min ΔT ΔC, min cT cC, lt_min hΔT hΔC, lt_min hcT hcC, ?_⟩
  intro ρ hρ hρΔ hρ1 n H hscale hH hHn hnH hρH d₀ P m T hd src x₀ hx₀ hscheme
  rcases hscheme with hTube | hChain
  · have hTube' := tube_scheme_mono_allowance (fun g => min_le_left (ψT g) (ψC g)) hTube
    have hh := hTcount ρ hρ (hρΔ.trans_le (min_le_left _ _)) hρ1 n H hscale hH hHn hnH hρH
      d₀ P m T hd (src.mono_eta hρ hρ1.le (min_le_left _ _)) x₀ hx₀ hTube'
    have hpow : ρ ^ (-(t + min gT gC)) ≤ ρ ^ (-(t + gT)) :=
      Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith only [min_le_left gT gC])
    have hfirst := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left cT cC)
        (Real.rpow_nonneg hρ.le (-(t + min gT gC))))
      (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    have hsecond := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow hcT.le) (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    exact hfirst.trans (hsecond.trans hh)
  · have hChain' := chain_scheme_mono_allowance (fun g => min_le_right (ψT g) (ψC g)) hChain
    have hh := hCcount ρ hρ (hρΔ.trans_le (min_le_right _ _)) hρ1 n H hscale hH hHn hnH hρH
      d₀ P m T (src.regular.mono_eta hρ hρ1.le (min_le_right _ _)) x₀ hx₀ hChain'
    have hpow : ρ ^ (-(t + min gT gC)) ≤ ρ ^ (-(t + gC)) :=
      Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith only [min_le_right gT gC])
    have hfirst := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right cT cC)
        (Real.rpow_nonneg hρ.le (-(t + min gT gC))))
      (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    have hsecond := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow hcC.le) (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    exact hfirst.trans (hsecond.trans hh)

end Submission.Obl.br3_ren_wang.FiniteSourceMenu
