import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.LogSum

/-!
# Averaging finite information over a localizer label

For a finite law `q` and a label `J`, the conditional laws `q(· | J = j)` recover
expectations and conditional entropies given `(Y, J)` as `P(J = j)`-averages.
This turns per-localizer estimates (positive transport in each localizer's own
coordinates) into the assembled estimates used by the repayment argument.
-/

open MeasureTheory Finset
open Submission.Lib.BR3PacketFinite.Information

namespace Submission.Obl.br3_critical_packet_forced_root_reduction.Cell

open scoped Classical

section Averaging

variable {Ω S T J : Type*} [Fintype Ω] [Fintype S] [Fintype T] [Fintype J]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace T] [MeasurableSingletonClass T]
  [MeasurableSpace J] [MeasurableSingletonClass J]

omit [Fintype J] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype S] [Fintype T]
  [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace T]
  [MeasurableSingletonClass T] [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem fiberMass_nonneg' (q : Ω → ℝ) (hq : ∀ ω, 0 ≤ q ω) (Jv : Ω → J) (j : J) :
    0 ≤ fiberMass q Jv j :=
  Finset.sum_nonneg fun v _ => by split_ifs; exact hq v; exact le_rfl

/-- The conditional law given `J = j` (zero when `P(J = j) = 0`). -/
noncomputable def condTable (q : Ω → ℝ) (Jv : Ω → J) (j : J) (ω : Ω) : ℝ :=
  if Jv ω = j then q ω / fiberMass q Jv j else 0

omit [Fintype S] [Fintype T] [Fintype J] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace T]
  [MeasurableSingletonClass T] [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem condTable_nonneg (q : Ω → ℝ) (hq : ∀ ω, 0 ≤ q ω) (Jv : Ω → J) (j : J) (ω : Ω) :
    0 ≤ condTable q Jv j ω := by
  unfold condTable
  split_ifs
  · exact div_nonneg (hq ω) (Finset.sum_nonneg fun v _ => by
      split_ifs; exact hq v; exact le_rfl)
  · exact le_rfl

omit [Fintype S] [Fintype T] [Fintype J] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace T]
  [MeasurableSingletonClass T] [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem condTable_sum (q : Ω → ℝ) (Jv : Ω → J) (j : J) (hj : 0 < fiberMass q Jv j) :
    ∑ ω, condTable q Jv j ω = 1 := by
  unfold condTable
  have h : ∑ ω, (if Jv ω = j then q ω / fiberMass q Jv j else 0) =
      (∑ ω, if Jv ω = j then q ω else 0) / fiberMass q Jv j := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro ω _
    split_ifs <;> simp
  rw [h]
  exact div_self hj.ne'

omit [Fintype S] [Fintype T] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace T]
  [MeasurableSingletonClass T] [MeasurableSpace J] [MeasurableSingletonClass J] in
/-- Expectations split over the localizer label. -/
theorem sum_eq_sum_condTable (q : Ω → ℝ) (hq : ∀ ω, 0 ≤ q ω) (Jv : Ω → J) (f : Ω → ℝ) :
    ∑ ω, q ω * f ω = ∑ j, fiberMass q Jv j * ∑ ω, condTable q Jv j ω * f ω := by
  have hω : ∀ ω, q ω * f ω = ∑ j, fiberMass q Jv j * (condTable q Jv j ω * f ω) := by
    intro ω
    rw [Finset.sum_eq_single (Jv ω)]
    · unfold condTable
      rw [if_pos rfl]
      rcases (hq ω).eq_or_lt with h0 | hpos
      · simp [← h0]
      · have hm := fiber_mass_pos q hq Jv ω hpos
        field_simp
    · intro j _ hj
      unfold condTable
      simp [Ne.symm hj]
    · simp
  simp_rw [hω]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]

end Averaging

section ConditionalSplit

variable {Ω S T J : Type*} [Fintype Ω] [Fintype S] [Fintype T] [Fintype J]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace T] [MeasurableSingletonClass T]
  [MeasurableSpace J] [MeasurableSingletonClass J]

omit [Fintype S] [Fintype J] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace T]
  [MeasurableSingletonClass T] [MeasurableSpace J] [MeasurableSingletonClass J] in
/-- Joint masses with the label factor through the conditional law. -/
theorem fiberMass_pair_condTable (q : Ω → ℝ) (Jv : Ω → J) (Y : Ω → T) (j : J) (y : T)
    (hj : 0 < fiberMass q Jv j) :
    fiberMass q (fun v => (Y v, Jv v)) (y, j) =
      fiberMass q Jv j * fiberMass (condTable q Jv j) Y y := by
  have hne : fiberMass q Jv j ≠ 0 := hj.ne'
  unfold fiberMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  have hsum : (∑ ω, if Jv ω = j then q ω else 0) = fiberMass q Jv j := rfl
  by_cases hJ : Jv v = j
  · by_cases hY : Y v = y
    · rw [if_pos (show (Y v, Jv v) = (y, j) by rw [hY, hJ]), if_pos hY]
      unfold condTable
      rw [if_pos hJ, hsum, mul_div_cancel₀ _ hne]
    · rw [if_neg (show (Y v, Jv v) ≠ (y, j) from fun h => hY (Prod.mk.inj h).1),
        if_neg hY, mul_zero]
  · rw [if_neg (show (Y v, Jv v) ≠ (y, j) from fun h => hJ (Prod.mk.inj h).2)]
    by_cases hY : Y v = y
    · rw [if_pos hY]
      unfold condTable
      rw [if_neg hJ, mul_zero]
    · rw [if_neg hY, mul_zero]

/-- Conditional entropy given `(Y, J)` is the `P(J = j)`-average of the conditional
entropies given `Y` under the conditional laws. -/
theorem conditional_pair_eq_sum_condTable (q : Ω → ℝ) (hq : ∀ ω, 0 ≤ q ω)
    (hsum : ∑ ω, q ω = 1) (Jv : Ω → J) (X : Ω → S) (Y : Ω → T) :
    conditional (tableMeasure q) X (fun ω => (Y ω, Jv ω)) =
      ∑ j, fiberMass q Jv j * conditional (tableMeasure (condTable q Jv j)) X Y := by
  rw [conditional_table_eq_sum q hq hsum, sum_eq_sum_condTable q hq Jv]
  apply Finset.sum_congr rfl
  intro j _
  rcases (fiberMass_nonneg' q hq Jv j).eq_or_lt with h0 | hj
  · rw [← h0, zero_mul, zero_mul]
  · congr 1
    have hqj := condTable_nonneg q hq Jv j
    have hqjs := condTable_sum q Jv j hj
    rw [conditional_table_eq_sum (condTable q Jv j) hqj hqjs]
    apply Finset.sum_congr rfl
    intro ω _
    rcases (hqj ω).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · congr 1
      have hJω : Jv ω = j := by
        by_contra hne
        simp [condTable, hne] at hpos
      have hY := fiber_mass_pos (condTable q Jv j) hqj Y ω hpos
      have hXY := fiber_mass_pos (condTable q Jv j) hqj (fun v => (X v, Y v)) ω hpos
      have h1 : fiberMass q (fun v => (Y v, Jv v)) (Y ω, Jv ω) =
          fiberMass q Jv j * fiberMass (condTable q Jv j) Y (Y ω) := by
        rw [hJω]; exact fiberMass_pair_condTable q Jv Y j (Y ω) hj
      have h2 : fiberMass q (fun v => (X v, (Y v, Jv v))) (X ω, (Y ω, Jv ω)) =
          fiberMass q Jv j * fiberMass (condTable q Jv j) (fun v => (X v, Y v)) (X ω, Y ω) := by
        rw [hJω]
        have := fiberMass_pair_condTable q Jv (fun v => (X v, Y v)) j (X ω, Y ω) hj
        rw [← this]
        unfold fiberMass
        apply Finset.sum_congr rfl
        intro v _
        by_cases h : X v = X ω ∧ Y v = Y ω ∧ Jv v = j <;>
          simp [Prod.mk.injEq, and_assoc]
      rw [h1, h2, Real.log_mul hj.ne' hY.ne', Real.log_mul hj.ne' hXY.ne']
      ring

end ConditionalSplit

section AveragedBound

variable {Ω T G C J : Type*} [Fintype Ω] [Fintype T] [Fintype G] [Fintype C] [Fintype J]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace T] [MeasurableSingletonClass T]
  [MeasurableSpace G] [MeasurableSingletonClass G]
  [MeasurableSpace C] [MeasurableSingletonClass C]
  [MeasurableSpace J] [MeasurableSingletonClass J]

omit [Fintype J] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype T] [Fintype G]
  [Fintype C] [MeasurableSpace T] [MeasurableSingletonClass T] [MeasurableSpace G]
  [MeasurableSingletonClass G] [MeasurableSpace C] [MeasurableSingletonClass C]
  [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem sum_fiberMass_label (q : Ω → ℝ) (Jv : Ω → J) [Fintype J] (hsum : ∑ ω, q ω = 1) :
    ∑ j, fiberMass q Jv j = 1 := by
  rw [← hsum]
  unfold fiberMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  rw [Finset.sum_ite_eq]
  simp

/-- **Averaged faithful classical bound.** Per-localizer classical bounds under the
conditional laws give the assembled bound with the localizer in every condition. -/
theorem classical_bound_of_localizers (q : Ω → ℝ) (hq : ∀ ω, 0 ≤ q ω)
    (hsum : ∑ ω, q ω = 1) (Tv : Ω → T) (Gv : Ω → G) (Cv : Ω → C) (Jv : Ω → J)
    (w : G → ℝ) (g : J → ℝ) {ℓ κ : ℝ}
    (hper : ∀ j, 0 < fiberMass q Jv j →
      (∑ ω, condTable q Jv j ω * w (Gv ω)) +
          (conditional (tableMeasure (condTable q Jv j)) Tv Gv +
            2 * conditional (tableMeasure (condTable q Jv j)) Cv Tv) / ℓ ≤ g j + κ) :
    (∑ ω, q ω * w (Gv ω)) +
        (conditional (tableMeasure q) Tv (fun ω => (Gv ω, Jv ω)) +
          2 * conditional (tableMeasure q) Cv (fun ω => (Tv ω, Jv ω))) / ℓ ≤
      (∑ ω, q ω * g (Jv ω)) + κ := by
  rw [sum_eq_sum_condTable q hq Jv (fun ω => w (Gv ω)),
    conditional_pair_eq_sum_condTable q hq hsum Jv Tv Gv,
    conditional_pair_eq_sum_condTable q hq hsum Jv Cv Tv]
  have hg : ∑ ω, q ω * g (Jv ω) = ∑ j, fiberMass q Jv j * g j := by
    rw [sum_eq_sum_condTable q hq Jv (fun ω => g (Jv ω))]
    apply Finset.sum_congr rfl
    intro j _
    rcases (fiberMass_nonneg' q hq Jv j).eq_or_lt with h0 | hj
    · rw [← h0, zero_mul, zero_mul]
    · congr 1
      have : ∀ ω, condTable q Jv j ω * g (Jv ω) = condTable q Jv j ω * g j := by
        intro ω
        unfold condTable
        split_ifs with h
        · rw [h]
        · simp
      simp_rw [this]
      rw [← Finset.sum_mul, condTable_sum q Jv j hj, one_mul]
  rw [hg]
  set P := fun j => fiberMass q Jv j with hPdef
  set a := fun j => ∑ ω, condTable q Jv j ω * w (Gv ω) with hadef
  set b := fun j => conditional (tableMeasure (condTable q Jv j)) Tv Gv with hbdef
  set c := fun j => conditional (tableMeasure (condTable q Jv j)) Cv Tv with hcdef
  have hL : (∑ j, P j * a j) + ((∑ j, P j * b j) + 2 * ∑ j, P j * c j) / ℓ =
      ∑ j, P j * (a j + (b j + 2 * c j) / ℓ) := by
    have e : ∀ j, P j * (a j + (b j + 2 * c j) / ℓ) =
        P j * a j + (P j * b j) / ℓ + 2 * (P j * c j) / ℓ := fun j => by ring
    rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum]
    ring
  have hR : (∑ j, P j * g j) + κ = ∑ j, P j * (g j + κ) := by
    rw [Finset.sum_congr rfl (fun j _ => mul_add (P j) (g j) κ), Finset.sum_add_distrib,
      ← Finset.sum_mul, sum_fiberMass_label q Jv hsum, one_mul]
  change (∑ j, P j * a j) + ((∑ j, P j * b j) + 2 * ∑ j, P j * c j) / ℓ ≤
    (∑ j, P j * g j) + κ
  rw [hL, hR]
  apply Finset.sum_le_sum
  intro j _
  rcases (fiberMass_nonneg' q hq Jv j).eq_or_lt with h0 | hj
  · simp only [hPdef, ← h0, zero_mul, le_refl]
  · exact mul_le_mul_of_nonneg_left (hper j hj) hj.le

end AveragedBound

end Submission.Obl.br3_critical_packet_forced_root_reduction.Cell
