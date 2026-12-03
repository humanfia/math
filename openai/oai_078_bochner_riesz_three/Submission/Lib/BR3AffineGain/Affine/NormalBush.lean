-- Packaged from this workspace: origin/x0093-affine_lib, commit 24b3c6c64b85, Submission/Lib/BR3AffineFurstenberg/NormalBush.lean.
-- Adapted from this tree, o005 branches x0093/x0114.
import Submission.Lib.BR3AffineGain.Affine.NormalChart
import Submission.Lib.BR3AffineGain.Affine.AffineSampling

attribute [local simp]
  Submission.Lib.BR3AffineGain.Affine.NormalChart.rawNormal_zero
  Submission.Lib.BR3AffineGain.Affine.NormalChart.rawNormal_one
  Submission.Lib.BR3AffineGain.Affine.NormalChart.norm_normal
  Submission.Lib.BR3AffineGain.Affine.NormalChart.normal_zero
  Submission.Lib.BR3AffineGain.Affine.NormalChart.normal_one

namespace Submission.Lib.BR3AffineGain.Affine.NormalChart

open Submission.Lib.BR3Incidence

/-- A finite bush with absolute slope counts has a separated normal net with
absolute directional counts. No approximate-incidence hypothesis is needed. -/
theorem exists_absolute_normal_net {ρ R s A : ℝ} {T : Finset Plane}
    (hρ : 0 < ρ) (hR : ρ ≤ R) (hA : 0 ≤ A)
    (hb : ∀ l ∈ T, |l 0| ≤ 1)
    (hNC : ∀ z r : ℝ, ρ ≤ r →
      ((T.filter (fun l => |l 0 - z| ≤ r)).card : ℝ) ≤ A * r ^ s) :
    ∃ U : Finset Plane, U ⊆ T ∧
      (∀ l ∈ U, ∀ l' ∈ U, l ≠ l' → R ≤ dist (normal (l 0)) (normal (l' 0))) ∧
      (T.card : ℝ) ≤ A * (4 * R) ^ s * (U.image (fun l => normal (l 0))).card ∧
      ∀ (z : Plane) (r : ℝ), R ≤ r →
        (((U.image (fun l => normal (l 0))).filter (fun e => dist e z ≤ r)).card : ℝ) ≤
          A * (8 * r) ^ s := by
  classical
  have hRpos : 0 < R := hρ.trans_le hR
  obtain ⟨U, hUT, hsep, hnet⟩ :=
    exists_separated_image_net T (fun l => normal (l 0)) hRpos
  have hinj := image_injOn_of_separated hRpos hsep
  refine ⟨U, hUT, hsep, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj]
    have hcover : T ⊆ U.biUnion (fun u => T.filter (fun l => |l 0 - u 0| ≤ 4 * R)) := by
      intro l hl
      obtain ⟨u, hu, hd⟩ := hnet l hl
      have h := slope_sub_bound (hb l hl) (hb u (hUT hu))
      exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨hl, by linarith⟩⟩
    have hcount : (T.card : ℝ) ≤ ∑ u ∈ U,
        ((T.filter (fun l => |l 0 - u 0| ≤ 4 * R)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    calc
      (T.card : ℝ) ≤ _ := hcount
      _ ≤ ∑ u ∈ U, A * (4 * R) ^ s := Finset.sum_le_sum fun u hu =>
        hNC (u 0) (4 * R) (by linarith)
      _ = _ := by simp [mul_comm]
  · intro z r hr
    let E := (U.image (fun l => normal (l 0))).filter (fun e => dist e z ≤ r)
    have hrpos : 0 < r := hRpos.trans_le hr
    by_cases hE : E.Nonempty
    · obtain ⟨e₀, he₀⟩ := hE
      obtain ⟨he₀U, he₀z⟩ := Finset.mem_filter.mp he₀
      obtain ⟨l₀, hl₀, rfl⟩ := Finset.mem_image.mp he₀U
      have hsub : E ⊆ (T.filter (fun l => |l 0 - l₀ 0| ≤ 8 * r)).image
          (fun l => normal (l 0)) := by
        intro e he
        obtain ⟨heU, hez⟩ := Finset.mem_filter.mp he
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp heU
        have hd : dist (normal (l 0)) (normal (l₀ 0)) ≤ 2 * r := by
          calc
            _ ≤ dist (normal (l 0)) z + dist z (normal (l₀ 0)) := dist_triangle _ _ _
            _ ≤ 2 * r := by rw [dist_comm z]; linarith
        have h := slope_sub_bound (hb l (hUT hl)) (hb l₀ (hUT hl₀))
        exact Finset.mem_image.mpr
          ⟨l, Finset.mem_filter.mpr ⟨hUT hl, by linarith⟩, rfl⟩
      calc
        (E.card : ℝ) ≤ ((T.filter (fun l => |l 0 - l₀ 0| ≤ 8 * r)).image
            (fun l => normal (l 0))).card := by exact_mod_cast Finset.card_le_card hsub
        _ ≤ ((T.filter (fun l => |l 0 - l₀ 0| ≤ 8 * r)).card : ℝ) := by
          exact_mod_cast Finset.card_image_le
        _ ≤ _ := hNC (l₀ 0) (8 * r) (by linarith)
    · have hzero : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
      change (E.card : ℝ) ≤ _
      rw [hzero, Finset.card_empty, Nat.cast_zero]
      positivity

end Submission.Lib.BR3AffineGain.Affine.NormalChart
