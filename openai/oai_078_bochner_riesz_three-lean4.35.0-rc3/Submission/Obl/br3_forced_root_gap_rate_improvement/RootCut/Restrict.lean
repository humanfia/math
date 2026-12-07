import Submission.Obl.br3_forced_root_gap_rate_improvement.RootCut.TableScores
import Submission.Obl.br3_forced_root_gap_rate_improvement.CanonicalRoot
import Submission.Obl.br3_packet_preliminary_rate.Cells

/-!
# Restricted and rescaled root syntheses

At the root cut the local system of a localizer is the original system with its root
coefficients restricted to the localizer and multiplied by a fixed positive factor `θ`.
Nothing in the class bounds involves the coefficients, so the class is unchanged.  With
`θ = ε^(b*/3)` every coefficient root score, the norm option and every endpoint mass term
shift by exactly `-b* ℓ`; this replaces the zoom of the paper's local systems, whose only
effect on the scores is the same shift.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.RootCut

open scoped BigOperators
open Submission.Obl.br3_packet_preliminary_rate

/-- The same system with the root coefficients outside `s` removed and those in `s`
multiplied by `θ`. -/
noncomputable def restrictScale (S : PacketSystem) (s : Finset (Fin S.n)) (θ : ℝ) :
    PacketSystem :=
  { S with co := fun i => if i ∈ s then (θ : ℂ) * S.co i else 0 }

/-- The pairing of a site with the sub-synthesis on `s`, as a finite sum. -/
noncomputable def subPairing (S : PacketSystem) (s : Finset (Fin S.n)) (O : Fin S.m) : ℂ :=
  ∑ i ∈ s, S.co i * S.pairing O (S.atom i)

section

variable {S : PacketSystem} {B : ClassBounds}

theorem restrictScale_co (S : PacketSystem) (s : Finset (Fin S.n)) (θ : ℝ) (i : Fin S.n) :
    (restrictScale S s θ).co i = if i ∈ s then (θ : ℂ) * S.co i else 0 := rfl

theorem inClass_restrictScale (S : PacketSystem) (s : Finset (Fin S.n)) (θ : ℝ)
    (B : ClassBounds) : (restrictScale S s θ).InClass B ↔ S.InClass B := Iff.rfl

theorem endpointLaw_restrictScale_iff_masses (S : PacketSystem) (s : Finset (Fin S.n))
    (θ : ℝ) {k : ℕ} (π : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture) :
    (restrictScale S s θ).EndpointLaw π D ↔
      (∀ O j, 0 ≤ π O j) ∧ (∑ O, ∑ j, π O j) = 1 ∧
        ∀ O j, 0 < π O j → S.Admissible (D j) ∧ S.Compat O (D j) ∧
          0 < (restrictScale S s θ).mass O := Iff.rfl

/-- The pairing of a site with the whole synthesis, as a finite sum over atoms. -/
theorem pairing_input_eq_sum (hS : S.InClass B) (O : Fin S.m) :
    S.pairing O S.input = ∑ i, S.co i * S.pairing O (S.atom i) := by
  rw [PacketSystem.input_eq_superpos,
    PacketSystem.pairing_superpos O _ _ (fun i _ => PacketSystem.integrable_test_atom hS O i)]

theorem pairing_input_eq_subPairing_univ (hS : S.InClass B) (O : Fin S.m) :
    S.pairing O S.input = subPairing S Finset.univ O :=
  pairing_input_eq_sum hS O

theorem pairing_superpos_eq_subPairing (hS : S.InClass B) (O : Fin S.m)
    (s : Finset (Fin S.n)) : S.pairing O (S.superpos s S.co) = subPairing S s O :=
  PacketSystem.pairing_superpos O _ _ (fun i _ => PacketSystem.integrable_test_atom hS O i)

/-- The pairing with a restricted and rescaled coefficient family. -/
theorem pairing_superpos_restrict (hS : S.InClass B) (s : Finset (Fin S.n)) (θ : ℝ)
    (O : Fin S.m) :
    S.pairing O (S.superpos Finset.univ (fun i => if i ∈ s then (θ : ℂ) * S.co i else 0)) =
      (θ : ℂ) * subPairing S s O := by
  rw [PacketSystem.pairing_superpos O _ _ (fun i _ => PacketSystem.integrable_test_atom hS O i)]
  unfold subPairing
  rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ s)]
  have h2 : (∑ i ∈ Finset.univ.filter (fun i => i ∉ s),
      (if i ∈ s then (θ : ℂ) * S.co i else 0) * S.pairing O (S.atom i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [(Finset.mem_filter.mp hi).2]
  rw [h2, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  apply Finset.sum_congr rfl
  intro i hi
  rw [if_pos hi]
  ring

/-- The mass of a site in the restricted and rescaled system. -/
theorem mass_restrictScale (hS : S.InClass B) (s : Finset (Fin S.n)) (θ : ℝ)
    (O : Fin S.m) :
    (restrictScale S s θ).mass O = θ ^ 2 * ‖subPairing S s O‖ ^ 2 := by
  have hin : (restrictScale S s θ).input =
      S.superpos Finset.univ (fun i => if i ∈ s then (θ : ℂ) * S.co i else 0) :=
    PacketSystem.input_eq_superpos (restrictScale S s θ)
  show ‖S.pairing O (restrictScale S s θ).input‖ ^ 2 = _
  rw [hin, pairing_superpos_restrict hS s θ O, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

/-- Positivity of the mass of the restricted and rescaled system. -/
theorem mass_restrictScale_pos (hS : S.InClass B) {s : Finset (Fin S.n)} {θ : ℝ}
    (hθ : θ ≠ 0) {O : Fin S.m} (h : subPairing S s O ≠ 0) :
    0 < (restrictScale S s θ).mass O := by
  rw [mass_restrictScale hS]
  have h1 : 0 < θ ^ 2 := by positivity
  have h2 : 0 < ‖subPairing S s O‖ ^ 2 := by
    have := norm_pos_iff.mpr h
    positivity
  positivity

end

/-! ## Root scores of the restricted and rescaled system -/

section RootScores

variable {n k : ℕ}

/-- The coefficient-root score with coefficients multiplied by `θ` on the support shifts
by `(3/2) log θ²`. -/
theorem rootScoreNat_scale (q : Fin n → Fin k → ℝ) (co co' : Fin n → ℂ) (γ ℓ θ : ℝ)
    (b a : Fin k → ℝ) (hθ : θ ≠ 0) (hq : ∀ i j, 0 ≤ q i j) (hsum : (∑ i, ∑ j, q i j) = 1)
    (hco : ∀ i j, 0 < q i j → co' i = (θ : ℂ) * co i ∧ co i ≠ 0) :
    rootScoreNat q co' γ ℓ b a =
      rootScoreNat q co γ ℓ b a + (3 / 2 : ℝ) * Real.log (θ ^ 2) := by
  unfold rootScoreNat
  have hmass : (∑ i, ∑ j, q i j * Real.log (‖co' i‖ ^ 2)) =
      (∑ i, ∑ j, q i j * Real.log (‖co i‖ ^ 2)) + Real.log (θ ^ 2) := by
    have h : ∀ i j, q i j * Real.log (‖co' i‖ ^ 2) =
        q i j * Real.log (‖co i‖ ^ 2) + q i j * Real.log (θ ^ 2) := by
      intro i j
      rcases (hq i j).eq_or_lt with h0 | hpos
      · rw [← h0]; ring
      · obtain ⟨hc, hne⟩ := hco i j hpos
        have hn : ‖co i‖ ≠ 0 := norm_ne_zero_iff.mpr hne
        rw [hc, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
          Real.log_mul (by positivity) (by positivity)]
        ring
    simp_rw [h, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
  rw [hmass]
  ring

/-- The norm option of a rescaled coefficient family. -/
theorem log_norm_option_scale (co : Fin n → ℂ) (s : Finset (Fin n)) (θ : ℝ) (hθ : θ ≠ 0)
    (hpos : 0 < ∑ i ∈ s, ‖co i‖ ^ 2) :
    Real.log (∑ i, ‖(if i ∈ s then (θ : ℂ) * co i else 0)‖ ^ 2) =
      Real.log (θ ^ 2) + Real.log (∑ i ∈ s, ‖co i‖ ^ 2) := by
  have h : (∑ i, ‖(if i ∈ s then (θ : ℂ) * co i else 0)‖ ^ 2) =
      θ ^ 2 * ∑ i ∈ s, ‖co i‖ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ s)]
    have h2 : (∑ i ∈ Finset.univ.filter (fun i => i ∉ s),
        ‖(if i ∈ s then (θ : ℂ) * co i else 0)‖ ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp [(Finset.mem_filter.mp hi).2]
    rw [h2, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    apply Finset.sum_congr rfl
    intro i hi
    rw [if_pos hi, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [h, Real.log_mul (by positivity) hpos.ne']

end RootScores

end Submission.Obl.br3_forced_root_gap_rate_improvement.RootCut
