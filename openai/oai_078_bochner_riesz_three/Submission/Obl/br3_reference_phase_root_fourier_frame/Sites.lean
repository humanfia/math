import Mathlib
import Submission.Obl.br3_reference_phase_root_fourier_frame.Atoms

/-!
# Sites of the reference-phase root frame

Window centers `ctr ρ k = ρ k` (`k ∈ ℤ²`), Fourier modes `n ∈ ℤ²` with modulation frequencies
`fq ρ n = -(2π/5) ρ n`, and positions `X` matched to them through `ζ`. Sites with the same mode
class modulo `q ≥ A` are `ρ`-separated in phase space, and only finitely many sites over a finite
set of windows have positions in a given ball. Also: restricting a summable family on
`ℤ² × ℤ²` to finitely many windows and transporting it to `ℕ`.
-/

open Set
open scoped Real

namespace Submission.Obl.br3_reference_phase_root_fourier_frame.Sites

open Submission.Obl.br3_restricted_root_packet_bounds.GramDecay
open GramPhase Atoms

/-- Window centers. -/
noncomputable def ctr (ρ : ℝ) (k : Fin 2 → ℤ) : E2 := ρ • latt k

/-- Modulation frequencies of the Fourier modes. -/
noncomputable def fq (ρ : ℝ) (n : Fin 2 → ℤ) : E2 := -((2 * π / 5) * ρ) • latt n

@[simp] theorem latt_apply (z : Fin 2 → ℤ) (i : Fin 2) : latt z i = z i := rfl

theorem abs_apply_le_norm (x : E2) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x i
  simpa [Real.norm_eq_abs] using this

theorem one_le_norm_latt_sub {k k' : Fin 2 → ℤ} (h : k ≠ k') : 1 ≤ ‖latt k - latt k'‖ := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp h
  have h1 : (1 : ℝ) ≤ |((k j - k' j : ℤ) : ℝ)| := by
    have : (1 : ℤ) ≤ |k j - k' j| := Int.one_le_abs (sub_ne_zero.mpr hj)
    exact_mod_cast this
  calc (1 : ℝ) ≤ |((k j - k' j : ℤ) : ℝ)| := h1
    _ = |(latt k - latt k') j| := by simp
    _ ≤ ‖latt k - latt k'‖ := abs_apply_le_norm _ _

theorem le_norm_latt_sub_of_dvd {q : ℕ} (hq : 0 < q) {n n' : Fin 2 → ℤ} (h : n ≠ n')
    (hd : ∀ j, (q : ℤ) ∣ n j - n' j) : (q : ℝ) ≤ ‖latt n - latt n'‖ := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp h
  have h1 : (q : ℤ) ≤ |n j - n' j| := by
    by_contra hc
    push Not at hc
    exact sub_ne_zero.mpr hj (Int.eq_zero_of_abs_lt_dvd (hd j) hc)
  have h2 : (q : ℝ) ≤ |((n j - n' j : ℤ) : ℝ)| := by
    have : ((q : ℤ) : ℝ) ≤ ((|n j - n' j| : ℤ) : ℝ) := by exact_mod_cast h1
    simpa using this
  calc (q : ℝ) ≤ |((n j - n' j : ℤ) : ℝ)| := h2
    _ = |(latt n - latt n') j| := by simp
    _ ≤ ‖latt n - latt n'‖ := abs_apply_le_norm _ _

theorem norm_fq (ρ : ℝ) (hρ : 0 ≤ ρ) (n : Fin 2 → ℤ) :
    ‖fq ρ n‖ = (2 * π / 5) * ρ * ‖latt n‖ := by
  rw [fq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]

/-- Same-class sites are `ρ`-separated in phase space. -/
theorem sites_separated {ζ : E2 → E2 → E2} {A ρ : ℝ} (hρ : 0 < ρ)
    (hlip : ∀ v p p', ‖ζ v p - ζ v p'‖ ≤ A * ‖p - p'‖)
    (Xs : (Fin 2 → ℤ) → (Fin 2 → ℤ) → E2)
    (hXs : ∀ k n, ζ (ctr ρ k) (Xs k n - (1 / 2 : ℝ) • ctr ρ k) =
      ζ (ctr ρ k) (-(1 / 2 : ℝ) • ctr ρ k) + fq ρ n)
    {q : ℕ} (hq : 0 < q) (hqA : A ≤ q)
    {k k' n n' : Fin 2 → ℤ} (hne : (k, n) ≠ (k', n')) (hcol : ∀ j, (q : ℤ) ∣ n j - n' j) :
    ρ ≤ ‖ctr ρ k - ctr ρ k'‖ ∨ ρ ≤ ‖Xs k n - Xs k' n'‖ := by
  by_cases hk : k = k'
  · subst hk
    right
    have hn : n ≠ n' := fun h => hne (by rw [h])
    set c := ctr ρ k
    have hdiff : ζ c (Xs k n - (1 / 2 : ℝ) • c) - ζ c (Xs k n' - (1 / 2 : ℝ) • c) =
        fq ρ n - fq ρ n' := by
      rw [hXs, hXs]; abel
    have hfq : fq ρ n - fq ρ n' = -((2 * π / 5) * ρ) • (latt n - latt n') := by
      simp only [fq, smul_sub]
    have hnorm : ‖fq ρ n - fq ρ n'‖ = (2 * π / 5) * ρ * ‖latt n - latt n'‖ := by
      rw [hfq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    have hl := hlip c (Xs k n - (1 / 2 : ℝ) • c) (Xs k n' - (1 / 2 : ℝ) • c)
    rw [hdiff, hnorm, show Xs k n - (1 / 2 : ℝ) • c - (Xs k n' - (1 / 2 : ℝ) • c) =
      Xs k n - Xs k n' by abel] at hl
    have hq' := le_norm_latt_sub_of_dvd hq hn hcol
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
    have hpi : (1 : ℝ) ≤ 2 * π / 5 := by
      rw [le_div_iff₀ (by norm_num)]; linarith [Real.pi_gt_three]
    have h1 : (2 * π / 5) * ρ * q ≤ q * ‖Xs k n - Xs k n'‖ := by
      calc (2 * π / 5) * ρ * q ≤ (2 * π / 5) * ρ * ‖latt n - latt n'‖ := by gcongr
        _ ≤ A * ‖Xs k n - Xs k n'‖ := hl
        _ ≤ q * ‖Xs k n - Xs k n'‖ := by gcongr
    have h2 : (2 * π / 5) * ρ ≤ ‖Xs k n - Xs k n'‖ := by
      have := h1
      rw [mul_comm (q : ℝ)] at this
      exact le_of_mul_le_mul_right this hqpos
    nlinarith
  · left
    have h := one_le_norm_latt_sub hk
    rw [ctr, ctr, ← smul_sub, norm_smul, Real.norm_of_nonneg hρ.le]
    nlinarith

/-- Positions in a ball force bounded mode indices. -/
theorem abs_mode_le {ζ : E2 → E2 → E2} {A ρ : ℝ} (hρ : 0 < ρ)
    (hlip : ∀ v p p', ‖ζ v p - ζ v p'‖ ≤ A * ‖p - p'‖)
    (Xs : (Fin 2 → ℤ) → (Fin 2 → ℤ) → E2)
    (hXs : ∀ k n, ζ (ctr ρ k) (Xs k n - (1 / 2 : ℝ) • ctr ρ k) =
      ζ (ctr ρ k) (-(1 / 2 : ℝ) • ctr ρ k) + fq ρ n)
    {k n : Fin 2 → ℤ} {d : ℝ} (hX : ‖Xs k n‖ ≤ d) (hA : 0 ≤ A) (j : Fin 2) :
    |(n j : ℝ)| ≤ A * d / ((2 * π / 5) * ρ) := by
  set c := ctr ρ k
  have hdiff : ζ c (Xs k n - (1 / 2 : ℝ) • c) - ζ c (-(1 / 2 : ℝ) • c) = fq ρ n := by
    rw [hXs]; abel
  have hl := hlip c (Xs k n - (1 / 2 : ℝ) • c) (-(1 / 2 : ℝ) • c)
  rw [hdiff, show Xs k n - (1 / 2 : ℝ) • c - -(1 / 2 : ℝ) • c = Xs k n by
    rw [neg_smul, sub_neg_eq_add, sub_add_cancel], norm_fq ρ hρ.le] at hl
  have hpos : 0 < (2 * π / 5) * ρ := by positivity
  rw [le_div_iff₀ hpos]
  calc |(n j : ℝ)| * ((2 * π / 5) * ρ) = (2 * π / 5) * ρ * |(latt n) j| := by simp; ring
    _ ≤ (2 * π / 5) * ρ * ‖latt n‖ := by gcongr; exact abs_apply_le_norm _ _
    _ ≤ A * ‖Xs k n‖ := hl
    _ ≤ A * d := by gcongr

/-- Restrict a family on all window/mode pairs to finitely many windows, and transport it to
`ℕ` along an enumeration. -/
theorem hasSum_restrict_transport {β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    {F : (Fin 2 → ℤ) × (Fin 2 → ℤ) → β} {a : β} (hF : HasSum F a)
    (K : Finset (Fin 2 → ℤ)) (hzero : ∀ p, p.1 ∉ K → F p = 0)
    (e : ℕ ≃ ↥({p | p.1 ∈ K} : Set ((Fin 2 → ℤ) × (Fin 2 → ℤ)))) :
    HasSum (fun i => F (e i).1) a := by
  have hsupp : Function.support F ⊆ {p | p.1 ∈ K} := by
    intro p hp
    by_contra h
    exact hp (hzero p h)
  have h1 := (hasSum_subtype_iff_of_support_subset hsupp).mpr hF
  have h2 := (e.hasSum_iff (f := F ∘ (Subtype.val : ↥({p | p.1 ∈ K} : Set _) → _))).mpr h1
  exact h2

end Submission.Obl.br3_reference_phase_root_fourier_frame.Sites
