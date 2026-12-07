import Mathlib
import ChallengeDeps
import Submission.Lib.RankedDilation
import Submission.Lib.WideBandCells
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.AffineWindows

open Filter
open Submission.Lib.WideBandCells
open Submission.Obl.E197__uniform_density_for_slices_and_anchors

theorem Submission.E197.uniform_density_for_slices_and_anchors :
    ∀ (e : Bool → ℕ → ℕ), Submission.Lib.RankedDilation.AvoidingPartition e →
    ∀ (L U : ℝ), 0 < L → 2 * L < U →
    ∃ d : ℝ, 0 < d ∧ LowerProportions e L U d ∧ AnchorDensity e d := by
  classical
  intro e he L U hL hwide
  obtain ⟨b, hb, hwindow⟩ := exists_uniform_window_count he hL hwide
  have hU : 0 < U := by linarith
  refine ⟨b / U, div_pos hb hU, ?_, ?_⟩
  · intro M hM v c
    filter_upwards [hwindow M hM v c, eventually_gt_atTop (0 : ℝ)] with T hS hT
    obtain ⟨S, hcount, hinside⟩ := hS
    have hnonempty : 0 < S.card := by exact_mod_cast (mul_pos hb hT).trans_le hcount
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hnonempty
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp (hinside i hi).2
    have hlen : 0 < ((cut U T - cut L T : ℤ) : ℝ) := by
      exact_mod_cast sub_pos.mpr (hlo.trans_lt hhi)
    -- The lower cut is at least one and absorbs the rounding at the upper cut.
    have hlo_one : (1 : ℤ) ≤ cut L T := Int.ceil_pos.mpr (mul_pos hL hT)
    have hlen_le : ((cut U T - cut L T : ℤ) : ℝ) ≤ U * T := by
      have hlo_real : (1 : ℝ) ≤ (cut L T : ℝ) := by exact_mod_cast hlo_one
      rw [Int.cast_sub]
      unfold cut at hlo_real ⊢
      linarith [Int.ceil_lt_add_one (U * T)]
    apply (le_div_iff₀ hlen).mpr
    calc
      b / U * ((cut U T - cut L T : ℤ) : ℝ) ≤ b / U * (U * T) :=
        mul_le_mul_of_nonneg_left hlen_le (div_pos hb hU).le
      _ = b * T := by field_simp
      _ ≤ (S.card : ℝ) := hcount
      _ ≤ _ := by
        unfold intervalCount
        rw [Finset.filter_congr_decidable]
        push_cast
        exact_mod_cast Finset.card_le_card_of_injOn (fun n : ℕ ↦ (n : ℤ))
          (fun n hn ↦ Finset.mem_filter.mpr ⟨(hinside n hn).2, (hinside n hn).1.2.2⟩)
          Int.natCast_strictMono.injective.injOn
  · intro M hM v c
    refine ⟨?_, exists_adjacent_anchors he hM v c⟩
    have hscale : Tendsto (fun n : ℕ ↦ (n : ℝ) / U) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_div_const hU
    filter_upwards [hscale.eventually (hwindow M hM v c)] with n hS
    obtain ⟨S, hcount, hinside⟩ := hS
    have htop : cut U ((n : ℝ) / U) = (n : ℤ) := by
      simp [cut, mul_div_cancel₀ _ hU.ne']
    have hcard : S.card ≤ anchorCount (anchors e M v c) 0 n := by
      apply Finset.card_le_card
      intro i hi
      obtain ⟨ha, hI⟩ := hinside i hi
      have hlt := (Finset.mem_Ico.mp hI).2
      rw [htop] at hlt
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨ha.1, by omega⟩, ha⟩
    calc
      b / U * n = b * ((n : ℝ) / U) := by ring
      _ ≤ (S.card : ℝ) := hcount
      _ ≤ _ := by exact_mod_cast hcard
