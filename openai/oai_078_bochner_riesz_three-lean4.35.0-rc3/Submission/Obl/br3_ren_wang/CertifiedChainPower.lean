import Submission.Obl.br3_ren_wang.SoftChainCatalogPower
import Submission.Obl.br3_ren_wang.ArrayChainSchemes

/-! A complete actual-source consumer for finite ordinary-chain schemes. -/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.ControlledWindowInformation

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open ProfileSelection (gridLogProfile)
open ToleranceSchedule

/-- A positive monotone allowance is fixed BEFORE compactness chooses
its gain floor. Every finite S2 scheme on the literal original arrays
then gives an actual original power gain. All source/window estimates,
angle catalogs and pencil certificates are internal. -/
theorem uniform_certified_chain_scheme_power {γ s lo hi t : ℝ}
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
        Supercritical.RegularSource ρ η s d₀ N n P m T →
      ∀ x₀ ∈ P,
        CertifiedChainScheme ψ (fun v => (v + s) / 2 - γ + eB) e ε lo hi s γ t H
          (fun j => gridLogProfile N P j - gridLogProfile N P 0)
          (fun j => gridLogProfile N (T x₀) j - gridLogProfile N (T x₀) 0) →
        c * ρ ^ (-(t + eGain)) * m ≤ ((P.biUnion T).card : ℝ) := by
  obtain ⟨eB, ε, heB, heB4, hε, hfamily⟩ := uniform_soft_chain_catalog_power
    hγ hbase hs hs1 hγs hlo hlohi hhi
  have hchoices (i : ℕ) := hfamily (angleCatalog i) (fun _ hα => angleCatalog_valid hα)
    t (gainLevel i / 2) ht (half_pos (gainLevel_pos i))
  choose η hη hchoices using hchoices
  let ψ := gainAllowance η
  refine ⟨eB, ε, ψ, heB, heB4, hε, fun g => gainAllowance_pos hη g,
    fun e g he heg => gainAllowance_mono η he heg, ?_⟩
  intro e he
  let J := gainIndex e
  let η₀ := prefixAllowance η J
  let eGain := 3 * gainLevel J / 8
  have hη₀ : 0 < η₀ := prefixAllowance_pos hη J
  have heGain : 0 < eGain :=
    div_pos (mul_pos (by norm_num) (gainLevel_pos J)) (by norm_num)
  refine ⟨η₀, eGain, hη₀, heGain, ?_⟩
  intro N hN
  have hNchoices (i : ℕ) := hchoices i N hN
  choose Δ c hΔ hc hNchoices using hNchoices
  refine ⟨prefixAllowance Δ J, prefixAllowance c J,
    prefixAllowance_pos hΔ J, prefixAllowance_pos hc J, ?_⟩
  intro ρ hρ hρΔ hρ1 n H hscale hH hHn hnH hρH d₀ P m T src x₀ hx₀ hscheme
  obtain ⟨g, heg, hscheme⟩ := hscheme
  let i := gainIndex g
  have hiJ : i ≤ J := gainIndex_antitone he heg
  have hlevel : gainLevel i ≤ g := gainLevel_le_gain (he.trans_le heg)
  have hηi : η₀ ≤ η i := prefixAllowance_le hiJ
  have srci := src.mono_eta hρ hρ1.le hηi
  have hcert : FullChainCostCertificate (angleCatalog i) ρ (η i) s γ t (gainLevel i / 2) N H P T ∨
      BChainCostCertificate (fun v => (v + s) / 2 - γ + eB) ε lo hi s γ t
        (gainLevel i / 2) N H P := by
    rcases hscheme with hfull | hcontrolled
    · left
      exact full_array_chain_certificate_at_gain_level srci hN hρ hρH hHn
        (hη i).le (gainAllowance_le η g) hlevel hx₀ _ _
        (fun _ _ => rfl) (fun _ _ => rfl) hfull
    · right
      exact b_array_chain_certificate_at_gain_level P _ (fun _ _ => rfl) hlevel hcontrolled
  have hpower := hNchoices i ρ hρ (hρΔ.trans_le (prefixAllowance_le hiJ)) hρ1
    n H hscale hH hHn hnH hρH d₀ P m T srci hcert
  have hlevelJ : gainLevel J ≤ gainLevel i := gainLevel_antitone hiJ
  have hexp : -(t + 3 * (gainLevel i / 2) / 4) ≤ -(t + eGain) := by
    dsimp only [eGain]
    linarith only [hlevelJ]
  have hpow : ρ ^ (-(t + eGain)) ≤ ρ ^ (-(t + 3 * (gainLevel i / 2) / 4)) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le hexp
  have hcoef : prefixAllowance c J ≤ c i := prefixAllowance_le hiJ
  have hfirst := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hρ.le (-(t + eGain))))
    (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  have hsecond := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow (hc i).le) (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  exact hfirst.trans (hsecond.trans hpower)

end Submission.Obl.br3_ren_wang.ControlledWindowInformation
