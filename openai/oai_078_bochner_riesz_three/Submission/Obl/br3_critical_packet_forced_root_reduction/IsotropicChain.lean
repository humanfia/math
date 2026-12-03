import Submission.Obl.br3_critical_packet_forced_root_reduction.IsotropicState
import Submission.Obl.br3_critical_packet_forced_root_reduction.Iteration
import Submission.Obl.br3_critical_packet_forced_root_reduction.IsotropicStart

/-!
# The finite backward isotropic chain (paper, Section 11, "A finite backward chain")

If `γ/2 < β`, put `c = 4β - 2γ > 0` and choose `q` with `q c > 4`. With `h = 1/(8(q+1))`
the times `t_i = 1/2 - 2 i h` stay in `[1/4, 1/2]` for `i ≤ q`. Starting from credit `0`
at `t_0 = 1/2` (no forced start), a uniform isotropic step at every time raises the
credit by `c h` up to an arbitrarily small error, while the capacity bounds the final
credit by `2h` up to an arbitrarily small error. Summing the steps gives `q c h ≤ 3h`,
a contradiction. Hence `β ≤ γ/2`.

The uniform step is an explicit hypothesis (`hstep`): it is the physical one-step
construction of the isotropic repayment.
-/

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators

/-- Telescoping a chain of credit increments. -/
theorem chain_telescope (k err : ℕ → ℝ) (g : ℝ) (q : ℕ)
    (hk : ∀ i < q, k i + g - err i ≤ k (i + 1)) :
    ∀ n ≤ q, k 0 + n * g - ∑ i ∈ Finset.range n, err i ≤ k n := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    have h2 := hk n (by omega)
    rw [Finset.sum_range_succ]
    push_cast
    linarith

/-- **Finite isotropic chain.** A uniform isotropic step and the isotropic start give
`β ≤ γ/2`. -/
theorem isotropic_chain_bound {γ β : ℝ}
    (hstart : ∀ h η : ℝ, 0 < η → IsotropicAttainable γ β h (1 / 2) η 0)
    (hstep : ∀ h t : ℝ, 0 < h → h ≤ 1 / 8 → 1 / 4 ≤ t - 2 * h → t ≤ 1 / 2 →
      ∀ ε' : ℝ, 0 < ε' → ∀ outTol : ℝ, 0 < outTol → ∃ inTol : ℝ, 0 < inTol ∧
        ∀ k : ℝ, IsotropicAttainable γ β h t inTol k →
          IsotropicAttainable γ β h (t - 2 * h) outTol (k + (4 * β - 2 * γ) * h - ε')) :
    β ≤ γ / 2 := by
  by_contra hlt
  push Not at hlt
  set c := 4 * β - 2 * γ with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  -- the number of steps
  set q : ℕ := ⌈4 / c⌉₊ + 1 with hq
  have hqc : 4 < (q : ℝ) * c := by
    have h1 : 4 / c ≤ (⌈4 / c⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (q : ℝ) = (⌈4 / c⌉₊ : ℝ) + 1 := by rw [hq]; push_cast; ring
    rw [h2]
    have h3 : 4 / c * c = 4 := by field_simp
    nlinarith
  set h : ℝ := 1 / (8 * ((q : ℝ) + 1)) with hh
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hh0 : 0 < h := by rw [hh]; positivity
  have hh8 : h ≤ 1 / 8 := by
    rw [hh, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hqh : (q : ℝ) * h ≤ 1 / 8 := by
    rw [hh]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- the chain
  obtain ⟨k, err, E, hk0, hkstep, hkq, hsum⟩ :=
    finite_repayment_chain_of_uniform_cuts
      (State := ℝ) (fun i η s => IsotropicAttainable γ β h (1 / 2 - 2 * (i : ℝ) * h) η s)
      id q β γ h hh0
      (fun η hη => ⟨0, by simpa using hstart h η hη, rfl⟩)
      (fun ε hε i hi outTol hout => by
        have hiq : (i : ℝ) + 1 ≤ q := by exact_mod_cast hi
        obtain ⟨inTol, hin, hmove⟩ := hstep h (1 / 2 - 2 * (i : ℝ) * h) hh0 hh8
          (by nlinarith) (by nlinarith) ε hε outTol hout
        refine ⟨inTol, hin, fun s hs => ⟨s + (4 * β - 2 * γ) * h - ε, ?_, le_refl _⟩⟩
        have hgood := hmove s hs
        have ht : 1 / 2 - 2 * (((i + 1 : ℕ) : ℝ)) * h = 1 / 2 - 2 * (i : ℝ) * h - 2 * h := by
          push_cast; ring
        show IsotropicAttainable γ β h (1 / 2 - 2 * (((i + 1 : ℕ) : ℝ)) * h) outTol _
        rw [ht]
        exact hgood)
      (fun η hη s hs => hs.capacity hh0.le hη.le)
  -- telescoping
  have htel := chain_telescope k err ((4 * β - 2 * γ) * h) q hkstep q le_rfl
  rw [hk0] at htel
  have : (q : ℝ) * (c * h) ≤ 3 * h := by
    rw [hc] at hqc ⊢
    linarith
  have h4 : (q : ℝ) * c ≤ 3 :=
    le_of_mul_le_mul_right (by nlinarith : (q : ℝ) * c * h ≤ 3 * h) hh0
  linarith

/-- **No forced saturation and a uniform isotropic step give `β ≤ γ/2`.** The start is
`no_forced_isotropic_start`. -/
theorem isotropic_chain_of_no_forced {γ β : ℝ}
    (hnot : ¬ ForcedSaturation γ β) (hG : PacketGrowth γ β)
    (hminimal : ∀ Δ : ℝ, 0 < Δ → ¬ PacketGrowth γ (β - Δ))
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ : 0 < β)
    (hstep : ∀ h t : ℝ, 0 < h → h ≤ 1 / 8 → 1 / 4 ≤ t - 2 * h → t ≤ 1 / 2 →
      ∀ ε' : ℝ, 0 < ε' → ∀ outTol : ℝ, 0 < outTol → ∃ inTol : ℝ, 0 < inTol ∧
        ∀ k : ℝ, IsotropicAttainable γ β h t inTol k →
          IsotropicAttainable γ β h (t - 2 * h) outTol (k + (4 * β - 2 * γ) * h - ε')) :
    β ≤ γ / 2 :=
  isotropic_chain_bound
    (fun h η hη => no_forced_isotropic_start hnot hG hminimal hγ hγ1 hβ h η hη) hstep

end Submission.Obl.br3_critical_packet_forced_root_reduction
