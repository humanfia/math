import Submission.Lib.BR3SparseDegrees.Layers
import Submission.Lib.BR3AffineGain.SamplingCore.Scales

/-!
# The own-exponent degree population

Adapted from: here:o144

Own proof from x0527, ad01485, DegreePopulation.lean. All degrees and all retained
incidences are measured in the original configuration. No longitudinal
nonconcentration assertion is inferred from degree selection.
-/

namespace Submission.Lib.BR3SparseDegrees

open scoped BigOperators
open Submission.Lib.BR3Incidence

/-- At near-classical union size, a fixed small power of the actual incidence
mass lies on lines with degree exponent `d-s`. All choices precede the scale.
The point set and all degrees remain those of the original configuration. -/
theorem sparse_degree_population (s d ε : ℝ) (hs : 0 < s) (hsd : s < d)
    (hs1 : s ≤ 1) (hε : 0 < ε) :
    ∃ η D : ℝ, 0 < η ∧ 0 < D ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        Configuration ρ η s d m P T → 0 < m →
        (∀ x ∈ P, (T x).card = m) → (P.card : ℝ) ≤ ρ ^ (-d - η) →
        ((P.biUnion T).card : ℝ) ≤ ρ ^ (-2 * s - ε / 10) →
        ∃ W : Finset Plane, W ⊆ P.biUnion T ∧ W.Nonempty ∧
          ρ ^ ε * ((P.card : ℝ) * m) ≤ ∑ l ∈ W, attachedDegree P T l ∧
          ∀ l ∈ W, ρ ^ (s - d + ε) ≤ attachedDegree P T l ∧
            attachedDegree P T l ≤ ρ ^ (s - d - ε) := by
  classical
  let η : ℝ := ε / 200
  let t : ℝ := ε / 20
  have hη : 0 < η := by dsimp [η]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have hd : 0 < d := hs.trans hsd
  obtain ⟨N, hNgt⟩ := exists_nat_gt ((d + η) / t)
  have hN : 0 < N := Nat.cast_pos.mp (lt_trans (by positivity) hNgt)
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNpower : 0 < t * (N : ℝ) - d - η := by
    have := (div_lt_iff₀ ht).mp hNgt
    nlinarith
  have hC : 0 < energyConstant d s := energyConstant_pos hsd
  have hlowmargin : 0 < ε - t - 2 * η - ε / 10 := by dsimp [η, t]; linarith
  have huppmargin : 0 < ε - t - 3 * η := by dsimp [η, t]; linarith
  obtain ⟨D1, hD1, hmasssmall⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power hε hNreal
  obtain ⟨D2, hD2, hlowsmall⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power hlowmargin hNreal
  obtain ⟨D3, hD3, huppsmall⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
      huppmargin (show 0 < 64 * (N : ℝ) * energyConstant d s by positivity)
  refine ⟨η, min D1 (min D2 (min D3 1)), hη, by positivity, ?_⟩
  intro ρ hρ hρD P m T cfg hmass hfibers hPcap hUcap
  have hρ1 : ρ < 1 := hρD.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hc1 := hmasssmall ρ hρ (hρD.trans_le (min_le_left _ _))
  have hc2 := hlowsmall ρ hρ
    (hρD.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hc3 := huppsmall ρ hρ (hρD.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  let q : ℝ := ρ ^ t
  have hq : 0 < q := by dsimp [q]; positivity
  have hq1 : q < 1 := Real.rpow_lt_one hρ.le hρ1 ht
  have hqN : q ^ N = ρ ^ (t * (N : ℝ)) := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
  have hcut : q ^ N * (P.card : ℝ) < 1 := by
    calc
      q ^ N * (P.card : ℝ) ≤ ρ ^ (t * (N : ℝ)) * ρ ^ (-d - η) := by
        rw [hqN]
        exact mul_le_mul_of_nonneg_left hPcap (by positivity)
      _ = ρ ^ (t * (N : ℝ) - d - η) := by
        rw [← Real.rpow_add hρ]
        congr 1
        ring
      _ < 1 := Real.rpow_lt_one hρ.le hρ1 hNpower
  obtain ⟨W, K, hWU, hW, hK, hrange, hmass, hlower, hupper⟩ :=
    sparse_attachedDegree_layer cfg hmass hfibers hPcap hρ hρ1.le hη.le hs.le hsd hs1 hUcap hq hq1 hN hcut
  have hKl : ρ ^ (s - d + ε) ≤ K := by
    calc
      ρ ^ (s - d + ε) =
          ρ ^ (ε - t - 2 * η - ε / 10) * (q * ρ ^ (s - d + 2 * η + ε / 10)) := by
        dsimp [q]
        rw [← Real.rpow_add hρ, ← Real.rpow_add hρ]
        congr 1
        ring
      _ ≤ ρ ^ (ε - t - 2 * η - ε / 10) * ((N : ℝ) * K) :=
        mul_le_mul_of_nonneg_left hlower (by positivity)
      _ = ((N : ℝ) * ρ ^ (ε - t - 2 * η - ε / 10)) * K := by ring
      _ ≤ K := mul_le_of_le_one_left hK.le hc2
  have hKu : K / q ≤ ρ ^ (s - d - ε) := by
    apply (div_le_iff₀ hq).mpr
    calc
      K ≤ 64 * (N : ℝ) * energyConstant d s * ρ ^ (s - d - 3 * η) := hupper
      _ = (64 * (N : ℝ) * energyConstant d s * ρ ^ (ε - t - 3 * η)) *
          (ρ ^ (s - d - ε) * q) := by
        dsimp [q]
        have heq : ρ ^ (s - d - 3 * η) =
            ρ ^ (ε - t - 3 * η) * (ρ ^ (s - d - ε) * ρ ^ t) := by
          rw [← Real.rpow_add hρ, ← Real.rpow_add hρ]
          congr 1
          ring
        rw [heq]
        ring
      _ ≤ ρ ^ (s - d - ε) * q := mul_le_of_le_one_left (by positivity) hc3
  refine ⟨W, hWU, hW, ?_, fun l hl => ⟨hKl.trans (hrange l hl).1.le,
    (hrange l hl).2.trans hKu⟩⟩
  have hsum : 0 ≤ ∑ l ∈ W, attachedDegree P T l := by
    apply Finset.sum_nonneg
    intro l hl
    exact (hKl.trans (hrange l hl).1.le).trans' (by positivity)
  calc
    ρ ^ ε * ((P.card : ℝ) * m) ≤
        ρ ^ ε * ((N : ℝ) * ∑ l ∈ W, attachedDegree P T l) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = ((N : ℝ) * ρ ^ ε) * ∑ l ∈ W, attachedDegree P T l := by ring
    _ ≤ _ := mul_le_of_le_one_left hsum hc1

end Submission.Lib.BR3SparseDegrees
