import Submission.Obl.br3_ren_wang.OriginalControlledArrays
import Submission.Obl.br3_ren_wang.GainAngleCatalog

/-! Pure finite S2 data and a fixed gain-level angle catalog. -/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.ControlledWindowInformation

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection
open WeightedChart
open ToleranceSchedule

/-- A full-middle chain at a reported gain, before its angles are rounded. -/
def FullArrayChainScheme (ψ s γ t g : ℝ) (H : ℕ) (h f : ℕ → ℝ) : Prop :=
  ∃ (α : ℝ) (a b : ℕ), g ≤ α ∧ α ≤ 1 ∧ a ≤ b ∧ b ≤ H ∧
    (∀ j ≤ b - a, α * j ≤ f j + ψ * H) ∧
    ∀ oP oQ p q u v : ℕ,
      oP ≤ oQ → oQ ≤ a → a ≤ p → p ≤ q → q ≤ b → b ≤ u → u ≤ v → v ≤ H →
      (t + g) * H ≤ fullChainArrayCost H h s γ α a b oP oQ p q u v

/-- A controlled middle at its actual finite-array chord dimension. -/
def BArrayChainScheme (rate : ℝ → ℝ) (ε lo hi s γ t g : ℝ) (H : ℕ) (h : ℕ → ℝ) : Prop :=
  ∃ (D : ℝ) (a b : ℕ), a < b ∧ b ≤ H ∧ g * H ≤ (b : ℝ) - a ∧
    D * ((b : ℝ) - a) = h b - h a ∧ D ∈ Set.Icc lo hi ∧
    (∀ j : ℕ, a ≤ j → j ≤ b →
      |h j - h a - D * ((j : ℝ) - a)| ≤ ε * ((b : ℝ) - a)) ∧
    ∀ oP oQ u v : ℕ, oP ≤ oQ → oQ ≤ a → b ≤ u → u ≤ v → v ≤ H →
      (t + g) * H ≤ bChainArrayCost H h s γ (rate D) a b oP oQ u v

/-- One of the two S2 choices, with an allowance attached to its own
reported gain. The global lower gain is fixed later by compactness. -/
def CertifiedChainScheme (ψ : ℝ → ℝ) (rate : ℝ → ℝ)
    (e ε lo hi s γ t : ℝ) (H : ℕ) (h f : ℕ → ℝ) : Prop :=
  ∃ g : ℝ, e ≤ g ∧
    (FullArrayChainScheme (ψ g) s γ t g H h f ∨
      BArrayChainScheme rate ε lo hi s γ t g H h)

/-- Rounding the full middle angle to a catalog fixed at a gain level
retains half that level as a genuine original finite cost certificate. -/
theorem full_array_chain_certificate_at_gain_level
    {ρ η s d₀ ψ γ t g C : ℝ} {N n H i : ℕ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (src : Supercritical.RegularSource ρ η s d₀ N n P m T)
    (hN : 0 < N) (hρ : 0 < ρ) (hρH : ρ ≤ mesh N H) (hHn : H ≤ n)
    (hη : 0 ≤ η) (hψη : ψ ≤ η) (hlevel : gainLevel i ≤ g)
    {x₀ : Plane} (hx₀ : x₀ ∈ P) (h f : ℕ → ℝ)
    (hpoint : ∀ j ≤ H, h j = gridLogProfile N P j - C)
    (hpencil : ∀ j ≤ H, f j = gridLogProfile N (T x₀) j - gridLogProfile N (T x₀) 0)
    (hscheme : FullArrayChainScheme ψ s γ t g H h f) :
    FullChainCostCertificate (angleCatalog i) ρ η s γ t (gainLevel i / 2) N H P T := by
  obtain ⟨α, a, b, hgα, hα1, hab, hbH, hprefix, hgain⟩ := hscheme
  have hα : 0 < α := (gainLevel_pos i).trans_le (hlevel.trans hgα)
  obtain ⟨β, hβ, hβα, hdiff⟩ := exists_angleCatalog_below (hlevel.trans hgα) hα1
  have hβpos := (angleCatalog_valid hβ).1
  apply full_chain_certificate_of_original_arrays src hN hρ hρH hHn hη hψη
    (angleCatalog i) hβ hab hbH hx₀ h f hpoint hpencil
  · intro j hj
    exact (mul_le_mul_of_nonneg_right hβα (Nat.cast_nonneg j)).trans (hprefix j hj)
  · intro oP oQ p q u v hopq hoqa hap hpq hqb hbu huv hvH
    have hh := hgain oP oQ p q u v hopq hoqa hap hpq hqb hbu huv hvH
    have hL0 : (0 : ℝ) ≤ (q : ℝ) - p := sub_nonneg.mpr (Nat.cast_le.mpr hpq)
    have hLH : (q : ℝ) - p ≤ H := by
      have hqH : (q : ℝ) ≤ H := Nat.cast_le.mpr (hqb.trans hbH)
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      linarith only [hqH, hp0]
    have hcost := cutCost_le_lower_angle (γ := γ) (A := h p - h a)
      (B := h q - h a) (tail := (b : ℝ) - q) hα hβpos hβα hL0
    have hprod := mul_le_mul hdiff hLH hL0
      (div_nonneg (gainLevel_pos i).le (by norm_num : (0 : ℝ) ≤ 64))
    have hgH := mul_le_mul_of_nonneg_right hlevel (Nat.cast_nonneg H : (0 : ℝ) ≤ H)
    have hpositive : 0 ≤ gainLevel i * H := mul_nonneg (gainLevel_pos i).le (Nat.cast_nonneg H)
    unfold fullChainArrayCost at hh ⊢
    nlinarith only [hh, hcost, hprod, hgH, hpositive]

/-- A B scheme can spend only half of any lower gain level, with its
actual chord and whole-window control retained. -/
theorem b_array_chain_certificate_at_gain_level
    {N H i : ℕ} (P : Finset Plane) (rate : ℝ → ℝ)
    {h : ℕ → ℝ} {C ε lo hi s γ t g : ℝ}
    (hpoint : ∀ j ≤ H, h j = gridLogProfile N P j - C)
    (hlevel : gainLevel i ≤ g)
    (hscheme : BArrayChainScheme rate ε lo hi s γ t g H h) :
    BChainCostCertificate rate ε lo hi s γ t (gainLevel i / 2) N H P := by
  obtain ⟨D, a, b, hab, hbH, hlength, hD, hinterval, hchord, hgain⟩ := hscheme
  have hhalf : gainLevel i / 2 ≤ g := by linarith only [hlevel, gainLevel_pos i]
  have hhalfH := mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg H : (0 : ℝ) ≤ H)
  apply b_chain_certificate_of_original_array P rate hab hbH (hhalfH.trans hlength)
    hpoint hD hchord hinterval
  intro oP oQ u v hopq hoqa hbu huv hvH
  have hh := hgain oP oQ u v hopq hoqa hbu huv hvH
  nlinarith only [hh, hhalfH]

end Submission.Obl.br3_ren_wang.ControlledWindowInformation
