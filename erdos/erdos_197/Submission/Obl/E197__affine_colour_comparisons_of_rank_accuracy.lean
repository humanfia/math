import Mathlib
import ChallengeDeps
import Submission.Lib.RankedDilation
import Submission.Lib.WideBandCells
import Submission.Lib.WideBandAnchorPaths
import Submission.Obl.E197__affine_colour_comparisons_of_rank_accuracy.RankTests

open Filter Set
open Submission.Lib.RankedDilation Submission.Lib.WideBandCells
open Submission.Lib.WideBandAnchorPaths

namespace Submission.Obl.E197__affine_colour_comparisons_of_rank_accuracy

/-- Add the eventual error bounds of a fixed finite list, counting repetitions. -/
theorem eventually_fraction_of_list_cover {α : Type*} {lo hi : ℕ → ℤ}
    (hle : ∀ j, lo j ≤ hi j) (E : α → Set ℤ) {δ : ℝ}
    (hE : ∀ t, ∀ᶠ j in atTop, fraction (lo j) (hi j) (E t) ≤ δ)
    (ts : List α) (A : Set ℤ) (hcover : ∀ i ∈ A, ∃ t ∈ ts, i ∈ E t) :
    ∀ᶠ j in atTop, fraction (lo j) (hi j) A ≤ ts.length * δ := by
  classical
  induction ts generalizing A with
  | nil =>
    have hempty : A = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro i hiA
      simpa using hcover i hiA
    simp [hempty, fraction, intervalCount]
  | cons t ts ih =>
    let rest := {i | ∃ u ∈ ts, i ∈ E u}
    filter_upwards [hE t, ih rest (fun _ h ↦ h)] with j ht hr
    apply le_trans (fraction_le_add_of_cover (B := E t) (C := rest) (hle j) ?_)
    · calc
        _ ≤ δ + ts.length * δ := add_le_add ht hr
        _ = _ := by simp [add_mul, add_comm]
    intro i _ hiA
    obtain ⟨u, hu, hbad⟩ := hcover i hiA
    rcases List.mem_cons.mp hu with rfl | htail
    · exact Or.inl hbad
    · exact Or.inr ⟨u, htail, hbad⟩

end Submission.Obl.E197__affine_colour_comparisons_of_rank_accuracy

open Submission.Obl.E197__affine_colour_comparisons_of_rank_accuracy

theorem Submission.E197.affine_colour_comparisons_of_rank_accuracy :
    ∀ (e : Bool → ℕ → ℕ) (N : ℕ → ℝ), AvoidingPartition e → UniformAnchorOrder e →
      (∀ j, 0 < N j) → Tendsto N atTop atTop → ∀ (L U : ℝ), 0 < L → L < U →
      ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ D : Cells,
        D.RankErrors e N L U η → D.ColourErrors e N L U ε := by
  classical
  intro e N he ho hN hlim L U hL hLU ε hε
  obtain ⟨K, hK⟩ := uniform_level_comparisons ho
  let η := ε / (2 * ((K : ℝ) + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨η, hη, ?_⟩
  intro D hR s v t hlevel hv
  obtain ⟨ts, hlen, hforcing⟩ := hK D D.residues D.centre_mem s v t hlevel hv
  let W (i s v : ℤ) := colour e (D.form s v i)
  let failed (a : AnchorTest e D D.residues) := {i | ¬ a.Passes (W i)}
  let A := {i | W i s v ≠ (if s = 2 then !(D.word e i) else D.word e i)}
  have hcover : ∀ i ∈ A, ∃ a ∈ ts, i ∈ failed a := by
    intro i hiA
    by_contra! hall
    exact hiA (hforcing (W i) (fun a ha ↦ Classical.not_not.mp (hall a ha)))
  let lo j := cut L (N j / D.modulus)
  let hi j := cut U (N j / D.modulus)
  have hle (j) : lo j ≤ hi j := Int.ceil_mono
    (mul_le_mul_of_nonneg_right hLU.le (div_nonneg (hN j).le (Nat.cast_nonneg _)))
  have hj := eventually_fraction_of_list_cover hle failed
    (failed_test_fraction he hN hlim hL hLU hR) ts A hcover
  have hsize : (ts.length : ℝ) ≤ (K : ℝ) + 1 := by
    exact_mod_cast hlen.trans (Nat.le_succ K)
  have hbudget : (2 * ((K : ℝ) + 1)) * η = ε := mul_div_cancel₀ _ (by positivity)
  filter_upwards [hj] with j h
  exact h.trans <| (mul_le_mul_of_nonneg_right hsize (by positivity : 0 ≤ 2 * η)).trans_eq
    (by linarith only [hbudget])
