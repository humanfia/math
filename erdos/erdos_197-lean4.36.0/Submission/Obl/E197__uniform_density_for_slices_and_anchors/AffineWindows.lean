import Submission.Lib.WideBandCells
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Analysis.Combinatorics.ArithmeticProgression.UniformAnnulusDensity

namespace Submission.Obl.E197__uniform_density_for_slices_and_anchors

open Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Erdos197 Filter Set
open Submission.Lib.RankedDilation Submission.Lib.WideBandCells

/-- Translating sufficiently far along the slice gives a natural affine map
with positive offset. Every point of colour `c` on this tail gives an anchor. -/
private theorem exists_anchor_tail {e : Bool → ℕ → ℕ} (he : AvoidingPartition e)
    {M : ℕ} (hM : 0 < M) (v : ℤ) :
    ∃ k a : ℕ, 0 < a ∧ ∀ (c : Bool) (i : ℕ),
      a + M * i ∈ range (e c) → k + i ∈ anchors e M v c := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (-v))
  have hkpos : (0 : ℤ) < k := (le_max_left _ _).trans_lt hk
  have hone : (1 : ℤ) ≤ M := by exact_mod_cast hM
  have hpos : 0 < (M : ℤ) * k + v := by
    have := le_mul_of_one_le_left hkpos.le hone
    omega
  let a := ((M : ℤ) * k + v).toNat
  have ha : (a : ℤ) = (M : ℤ) * k + v := Int.toNat_of_nonneg hpos.le
  have hapos : 0 < a := by omega
  refine ⟨k, a, hapos, ?_⟩
  intro c i hi
  have hform : (M : ℤ) * ((k + i : ℕ) : ℤ) + v = ((a + M * i : ℕ) : ℤ) := by
    push_cast
    rw [ha]
    ring
  refine ⟨by omega, ?_, ?_⟩
  · rw [hform]
    exact_mod_cast (show 0 < a + M * i by omega)
  · rw [hform]
    simp only [colour, Int.toNat_natCast]
    cases c with
    | false => simp only [Set.disjoint_left.mp he.1.2.1 hi, decide_false]
    | true => simp only [hi, decide_true]

theorem exists_adjacent_anchors {e : Bool → ℕ → ℕ} (he : AvoidingPartition e)
    {M : ℕ} (hM : 0 < M) (v : ℤ) (c : Bool) :
    ∃ p, p ∈ anchors e M v c ∧ p + 1 ∈ anchors e M v c := by
  obtain ⟨k, a, ha, htail⟩ := exists_anchor_tail he hM v
  have hcover : range (fun i : ℕ ↦ a + M * i) ⊆ range (e false) ∪ range (e true) := by
    rw [he.1.2.2]
    rintro _ ⟨i, rfl⟩
    exact lt_of_lt_of_le ha (Nat.le_add_right _ _)
  have hpairs := exists_adjacent_mem_affine_of_disjoint_of_not_hasMonotoneThreeTermAP
    (he.1.1 false) (he.1.1 true) he.1.2.1 (he.2 false) (he.2 true) hM hcover
  have hpair : ∃ i, a + M * i ∈ range (e c) ∧ a + M * (i + 1) ∈ range (e c) := by
    cases c
    · exact hpairs.1
    · exact hpairs.2
  obtain ⟨i, hi, hi'⟩ := hpair
  exact ⟨k + i, htail c i hi, by simpa only [Nat.add_assoc] using htail c (i + 1) hi'⟩

/-- A common linear lower bound for a finite set of anchors inside each
divided window. The gap between the inner and outer upper endpoints absorbs
the fixed translation of the index. -/
theorem exists_uniform_window_count {e : Bool → ℕ → ℕ} (he : AvoidingPartition e)
    {L U : ℝ} (hL : 0 < L) (hwide : 2 * L < U) :
    ∃ b : ℝ, 0 < b ∧ ∀ (M : ℕ), 0 < M → ∀ (v : ℤ) (c : Bool), ∀ᶠ T : ℝ in atTop,
      ∃ S : Finset ℕ, b * T ≤ S.card ∧ ∀ i ∈ S,
        i ∈ anchors e M v c ∧ (i : ℤ) ∈ Finset.Ico (cut L T) (cut U T) := by
  classical
  obtain ⟨W, hW, hWU⟩ := exists_between hwide
  obtain ⟨d, hd, hbound⟩ := exists_pos_eventually_le_annulusProportion_affine_preimage hL hW
  have hLW : 0 < W - L := by linarith
  refine ⟨d * (W - L), mul_pos hd hLW, ?_⟩
  intro M hM v c
  obtain ⟨k, a, _, htail⟩ := exists_anchor_tail he hM v
  filter_upwards [hbound e he.1 he.2 c a M hM, eventually_gt_atTop (0 : ℝ),
    eventually_gt_atTop ((k : ℝ) / (U - W))] with T hcount hT hgap
  let F := (Finset.Icc ⌈T * L⌉₊ ⌊T * W⌋₊).filter (fun i ↦ a + M * i ∈ range (e c))
  change d ≤ (F.card : ℝ) / (T * (W - L)) at hcount
  refine ⟨F.image (k + ·), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (add_right_injective k)]
    calc d * (W - L) * T = d * (T * (W - L)) := by ring
         _ ≤ F.card := (le_div_iff₀ (mul_pos hT hLW)).mp hcount
  · intro n hn
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hI, hc⟩ := Finset.mem_filter.mp hi
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hI
    have hlo' := Nat.ceil_le.mp hlo
    have hhi' := (Nat.le_floor_iff (mul_nonneg hT.le (by linarith : 0 ≤ W))).mp hhi
    have hk : (k : ℝ) < T * (U - W) := (div_lt_iff₀ (sub_pos.mpr hWU)).mp hgap
    refine ⟨htail c i hc, Finset.mem_Ico.mpr ⟨Int.ceil_le.mpr ?_, Int.lt_ceil.mpr ?_⟩⟩
    · push_cast
      nlinarith only [hlo', Nat.cast_nonneg (α := ℝ) k]
    · push_cast
      nlinarith only [hhi', hk]

end Submission.Obl.E197__uniform_density_for_slices_and_anchors
