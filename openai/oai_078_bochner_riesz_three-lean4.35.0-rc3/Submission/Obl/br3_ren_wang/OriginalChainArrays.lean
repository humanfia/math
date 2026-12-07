import Submission.Obl.br3_ren_wang.ChainCatalogPower
import Submission.Obl.br3_ren_wang.WeightedChart.OriginalPencilCertificates

/-!
Literal finite arrays give the actual full-middle chain certificates.
The finite costs follow this LOT tree, o209/x0827, Scalar/FinShapes.lean,
commit c26e0213 (`windowCostNat`, `finS2Cost`); the declarations are renamed
into the present owned namespace. All conversion proofs below are own.
-/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.ControlledWindowInformation

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3ChartChainCuts (cutCost)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection
open WeightedChart

noncomputable def arrayWindowCost (h : ℕ → ℝ) (k : ℝ) (a b p q : ℕ) : ℝ :=
  (h p + h q) / 2 - h a + k * ((q : ℝ) - p) + ((b : ℝ) - q)

noncomputable def fullChainArrayCost (H : ℕ) (h : ℕ → ℝ) (s γ α : ℝ)
    (a b oP oQ p q u v : ℕ) : ℝ :=
  arrayWindowCost h (s / 2 - γ) 0 a oP oQ +
    cutCost α γ ((q : ℝ) - p) (h p - h a) (h q - h a) ((b : ℝ) - q) +
    arrayWindowCost h (s / 2 - γ) b H u v

/-- Original occupied-root constants cancel in every ordinary array cost. -/
theorem array_window_cost_eq_original {N H a b p q : ℕ}
    (P : Finset Plane) {h : ℕ → ℝ} {C k : ℝ}
    (hmatch : ∀ j ≤ H, h j = gridLogProfile N P j - C)
    (ha : a ≤ H) (hp : p ≤ H) (hq : q ≤ H) :
    originalWindowCost N P k a b p q = ((N : ℝ) * Real.log 2) * arrayWindowCost h k a b p q := by
  have ha' := hmatch a ha
  have hp' := hmatch p hp
  have hq' := hmatch q hq
  unfold originalWindowCost arrayWindowCost
  congr 1
  nlinarith only [ha', hp', hq']

/-- Full cut costs use the same exact original point-array increments. -/
theorem array_full_window_cost_eq_original {N H a b p q : ℕ}
    (hN : 0 < N) (P : Finset Plane) {h : ℕ → ℝ} {C α γ : ℝ}
    (hmatch : ∀ j ≤ H, h j = gridLogProfile N P j - C)
    (ha : a ≤ H) (hp : p ≤ H) (hq : q ≤ H) :
    fullOriginalWindowCost N P α γ a b p q = ((N : ℝ) * Real.log 2) *
      cutCost α γ ((q : ℝ) - p) (h p - h a) (h q - h a) ((b : ℝ) - q) := by
  rw [fullOriginalWindowCost_grid hN]
  have hpa : gridLogProfile N P p - gridLogProfile N P a = h p - h a := by
    nlinarith only [hmatch p hp, hmatch a ha]
  have hqa : gridLogProfile N P q - gridLogProfile N P a = h q - h a := by
    nlinarith only [hmatch q hq, hmatch a ha]
  rw [hpa, hqa]

/-- An all-natural-cut finite gain gives the actual three finite infima,
with no continuous interpolation and no approximation error. -/
theorem full_chain_array_cost_lower {N H a b : ℕ}
    (hN : 0 < N) (hab : a ≤ b) (hbH : b ≤ H) (P : Finset Plane)
    {h : ℕ → ℝ} {C s γ α G : ℝ}
    (hmatch : ∀ j ≤ H, h j = gridLogProfile N P j - C)
    (hgain : ∀ oP oQ p q u v : ℕ,
      oP ≤ oQ → oQ ≤ a → a ≤ p → p ≤ q → q ≤ b → b ≤ u → u ≤ v → v ≤ H →
      G * H ≤ fullChainArrayCost H h s γ α a b oP oQ p q u v) :
    G * ((N : ℝ) * Real.log 2) * H ≤
      originalWindowProfile N P (s / 2 - γ) 0 a +
        fullOriginalWindowProfile N P α γ a (b - a) +
        originalWindowProfile N P (s / 2 - γ) b (H - b) := by
  have haH := hab.trans hbH
  obtain ⟨o, ho, hov⟩ := exists_mem_eq_inf' (originalWindowCuts_nonempty 0 a)
    (fun q : ℕ × ℕ => originalWindowCost N P (s / 2 - γ) 0 (0 + a) q.1 q.2)
  obtain ⟨p, hp, hpv⟩ := exists_mem_eq_inf' (originalWindowCuts_nonempty a (b - a))
    (fun q : ℕ × ℕ => fullOriginalWindowCost N P α γ a (a + (b - a)) q.1 q.2)
  obtain ⟨u, hu, huv⟩ := exists_mem_eq_inf' (originalWindowCuts_nonempty b (H - b))
    (fun q : ℕ × ℕ => originalWindowCost N P (s / 2 - γ) b (b + (H - b)) q.1 q.2)
  obtain ⟨hoprod, hopq⟩ := mem_filter.mp ho
  have hoqa := (mem_Icc.mp (mem_product.mp hoprod).2).2
  simp only [Nat.zero_add] at hoqa
  obtain ⟨hpprod, hpq⟩ := mem_filter.mp hp
  have hap := (mem_Icc.mp (mem_product.mp hpprod).1).1
  have hqb := (mem_Icc.mp (mem_product.mp hpprod).2).2
  rw [Nat.add_sub_of_le hab] at hqb
  obtain ⟨huprod, huv'⟩ := mem_filter.mp hu
  have hbu := (mem_Icc.mp (mem_product.mp huprod).1).1
  have hvH := (mem_Icc.mp (mem_product.mp huprod).2).2
  rw [Nat.add_sub_of_le hbH] at hvH
  have hg := hgain o.1 o.2 p.1 p.2 u.1 u.2 hopq hoqa hap hpq hqb hbu huv' hvH
  have hh := array_window_cost_eq_original (k := s / 2 - γ) (b := a) P hmatch
    (Nat.zero_le H) ((hopq.trans hoqa).trans haH) (hoqa.trans haH)
  have hm := array_full_window_cost_eq_original (α := α) (γ := γ) (b := b) hN P hmatch
    haH ((hpq.trans hqb).trans hbH) (hqb.trans hbH)
  have ht := array_window_cost_eq_original (k := s / 2 - γ) (b := H) P hmatch
    hbH (huv'.trans hvH) hvH
  have hNlog : 0 ≤ (N : ℝ) * Real.log 2 := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hg hNlog
  unfold fullChainArrayCost at hscaled
  rw [mul_add, mul_add, ← hh, ← hm, ← ht] at hscaled
  change originalWindowProfile N P (s / 2 - γ) 0 a = _ at hov
  change fullOriginalWindowProfile N P α γ a (b - a) = _ at hpv
  change originalWindowProfile N P (s / 2 - γ) b (H - b) = _ at huv
  simp only [Nat.zero_add] at hov
  rw [Nat.add_sub_of_le hab] at hpv
  rw [Nat.add_sub_of_le hbH] at huv
  rw [← hov, ← hpv, ← huv] at hscaled
  nlinarith only [hscaled]

/-- The literal point and pencil block arrays give a FullChainCostCertificate.
Pencil regularity transports the one actual pencil array to EVERY source
pencil, and its additive profile slack is paid by the original allowance. -/
theorem full_chain_certificate_of_original_arrays
    {ρ η s d₀ α ψ γ t g C : ℝ} {N n H a b : ℕ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (src : Supercritical.RegularSource ρ η s d₀ N n P m T)
    (hN : 0 < N) (hρ : 0 < ρ) (hρH : ρ ≤ mesh N H) (hHn : H ≤ n)
    (hη : 0 ≤ η) (hψη : ψ ≤ η) (A : Finset ℝ) (hα : α ∈ A)
    (hab : a ≤ b) (hbH : b ≤ H) {x₀ : Plane} (hx₀ : x₀ ∈ P)
    (h f : ℕ → ℝ)
    (hpoint : ∀ j ≤ H, h j = gridLogProfile N P j - C)
    (hpencil : ∀ j ≤ H, f j = gridLogProfile N (T x₀) j - gridLogProfile N (T x₀) 0)
    (hprefix : ∀ j ≤ b - a, α * j ≤ f j + ψ * H)
    (hgain : ∀ oP oQ p q u v : ℕ,
      oP ≤ oQ → oQ ≤ a → a ≤ p → p ≤ q → q ≤ b → b ≤ u → u ≤ v → v ≤ H →
      (t + g) * H ≤ fullChainArrayCost H h s γ α a b oP oQ p q u v) :
    FullChainCostCertificate A ρ η s γ t g N H P T := by
  refine ⟨α, hα, a, b, hab, hbH, ?_, ?_⟩
  · intro x hx j hj
    have hjH : j ≤ H := by omega
    have hlower := hprefix j hj
    rw [hpencil j hjH] at hlower
    have hh := original_pencil_certificate_of_profile_slack (qL := H) (a := 0) (b := j)
      (β := α) (ψ := ψ) (ζ := η) src hN hρ hρH hHn (Nat.zero_le _) hjH hη hψη hx₀
      (by simpa only [Nat.sub_zero] using hlower) x hx
    simpa only [Nat.sub_zero] using hh
  · exact full_chain_array_cost_lower hN hab hbH P hpoint hgain

end Submission.Obl.br3_ren_wang.ControlledWindowInformation
