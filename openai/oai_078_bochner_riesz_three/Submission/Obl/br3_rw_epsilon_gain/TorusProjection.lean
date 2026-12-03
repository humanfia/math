-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/TorusProjection.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.TorusGrid

namespace Submission.Obl.br3_rw_epsilon_gain.TorusGrid

open Submission.Lib.BR3Incidence

/-- Addition creates at most one carry in the integer floor. -/
theorem floor_add_bit (a b : ℝ) :
    ∃ i : Fin 2, ⌊a + b⌋ = ⌊a⌋ + ⌊b⌋ + ((i : ℕ) : ℤ) := by
  have hl := Int.le_floor_add a b
  have hu := Int.le_floor_add_floor a b
  by_cases heq : ⌊a + b⌋ = ⌊a⌋ + ⌊b⌋
  · exact ⟨0, by simpa using heq⟩
  · exact ⟨1, by simp only [Fin.val_one, Nat.cast_one]; omega⟩

/-- Translating a real-valued function at a fixed mesh increases its occupied
bin count by at most two. -/
theorem translated_bins_card_le {ι : Type*} (P : Finset ι) (g : ι → ℝ) (δ b : ℝ) :
    (P.image (fun p => ⌊(g p + b) / δ⌋)).card ≤
      2 * (P.image (fun p => ⌊g p / δ⌋)).card := by
  classical
  let B := P.image (fun p => ⌊g p / δ⌋)
  let F (i : Fin 2) := B.image (fun z => z + ⌊b / δ⌋ + ((i : ℕ) : ℤ))
  have hcover : P.image (fun p => ⌊(g p + b) / δ⌋) ⊆ Finset.univ.biUnion F := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨i, hi⟩ := floor_add_bit (g p / δ) (b / δ)
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ?_⟩
    refine ⟨⌊g p / δ⌋, Finset.mem_image.mpr ⟨p, hp, rfl⟩, ?_⟩
    simpa only [add_div] using hi.symm
  calc
    _ ≤ (Finset.univ.biUnion F).card := Finset.card_le_card hcover
    _ ≤ ∑ i : Fin 2, (F i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin 2, B.card := Finset.sum_le_sum (fun i _ => Finset.card_image_le)
    _ = _ := by simp [B]

noncomputable def slopeProjection (a : ℝ) (x : Plane) : ℝ := x 1 - a * x 0

noncomputable def projectBins {N : ℕ} (δ a : ℝ) (P : Finset (Grid N)) : Finset ℤ :=
  (cloud P).image (fun x => ⌊slopeProjection a x / δ⌋)

theorem projectBins_eq {N : ℕ} (δ a : ℝ) (P : Finset (Grid N)) :
    projectBins δ a P = P.image (fun p => ⌊slopeProjection a (point N p) / δ⌋) := by
  classical
  simp only [projectBins, cloud, Finset.image_image]
  rfl

variable {N : ℕ} [NeZero N]

/-- Four torus carry pieces and one scalar floor carry cost at most eight
occupied projection bins per translate. -/
theorem translate_projectBins_card_le (δ a : ℝ) (P : Finset (Grid N)) (t : Grid N) :
    (projectBins δ a (FinitePadding.translate t P)).card ≤
      8 * (projectBins δ a P).card := by
  classical
  let F (w : Fin 2 → Fin 2) := P.image (fun p =>
    ⌊(slopeProjection a (point N p) +
      slopeProjection a (point N t - carryVector w)) / δ⌋)
  have hcover : projectBins δ a (FinitePadding.translate t P) ⊆
      Finset.univ.biUnion F := by
    intro z hz
    rw [projectBins_eq, FinitePadding.translate, Finset.image_image] at hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨w, hw⟩ := point_add_carries t p
    refine Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, Finset.mem_image.mpr ⟨p, hp, ?_⟩⟩
    change ⌊_⌋ = ⌊slopeProjection a (point N (t + p)) / δ⌋
    rw [hw]
    congr 2
    simp only [slopeProjection, PiLp.sub_apply, PiLp.add_apply]
    ring
  calc
    _ ≤ (Finset.univ.biUnion F).card := Finset.card_le_card hcover
    _ ≤ ∑ w : (Fin 2 → Fin 2), (F w).card := Finset.card_biUnion_le
    _ ≤ ∑ _w : (Fin 2 → Fin 2), 2 * (projectBins δ a P).card := by
      apply Finset.sum_le_sum
      intro w _
      simpa only [projectBins_eq] using
        translated_bins_card_le P (fun p => slopeProjection a (point N p))
          δ (slopeProjection a (point N t - carryVector w))
    _ = _ := by norm_num; ring

/-- Padding by n finite torus translates increases every projected bin count
by at most 8n. The statement holds for every slope simultaneously. -/
theorem copies_projectBins_card_le {n : ℕ} (δ a : ℝ)
    (f : Fin n → Grid N) (P : Finset (Grid N)) :
    (projectBins δ a (FinitePadding.copies f P)).card ≤
      8 * n * (projectBins δ a P).card := by
  classical
  have heq : projectBins δ a (FinitePadding.copies f P) =
      Finset.univ.biUnion (fun i => projectBins δ a (FinitePadding.translate (f i) P)) := by
    simp only [projectBins, cloud_copies, Finset.biUnion_image]
  rw [heq]
  calc
    _ ≤ ∑ i : Fin n, (projectBins δ a (FinitePadding.translate (f i) P)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin n, 8 * (projectBins δ a P).card :=
      Finset.sum_le_sum (fun i _ => translate_projectBins_card_le δ a P (f i))
    _ = _ := by simp; ring

end Submission.Obl.br3_rw_epsilon_gain.TorusGrid
