import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Sard.MainTheorem
import Mathlib

noncomputable section

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Function Module Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Sard
open scoped ContDiff unitInterval
variable {H A : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H] [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.sard_bound_lt, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/LocalSard.lean:13-26, lib 73afa41051ce.
private lemma sard_bound_lt {n m : ℕ} (hmn : m ≤ n) (hm : 0 < m) :
    (sardMoreiraBound n (n + 1) 0 (m - 1) : ENNReal) < m := by
  have hb : (sardMoreiraBound n (n + 1) 0 (m - 1) : ℝ) < m := by
    simp only [sardMoreiraBound, Set.Icc.coe_zero, add_zero]
    have h1 : ((n - (m - 1) : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n - (m - 1) < n + 1)
    have h2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h3 := (div_lt_one h2).mpr h1
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    change ((m - 1 : ℕ) : ℝ) + ((n - (m - 1) : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) < (m : ℝ)
    linarith
  rw [← ENNReal.coe_natCast, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
  simpa using hb

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.rank_lt_of_not_surjective, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/LocalSard.lean:28-33, lib 73afa41051ce.
private lemma rank_lt_of_not_surjective {L : H →L[ℝ] A} (h : ¬ Surjective L) :
    finrank ℝ L.range < finrank ℝ A := by
  apply Submodule.finrank_lt
  intro htop
  apply h
  exact LinearMap.range_eq_top.mp htop

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.dimH_image_le_sard_bound_local, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/LocalSard.lean:35-47, lib 73afa41051ce.
/-- A uniform dimension bound, independent of the map and critical set. -/
theorem dimH_image_le_sard_bound_local {f : H → A} {s : Set H}
    (hdim : finrank ℝ A ≤ finrank ℝ H) (hm : 0 < finrank ℝ A)
    (hf : ∀ x ∈ s, ContDiffAt ℝ ∞ f x)
    (hs : ∀ x ∈ s, ¬ Surjective (fderiv ℝ f x)) :
    dimH (f '' s) ≤ sardMoreiraBound (finrank ℝ H) (finrank ℝ H + 1) 0
      (finrank ℝ A - 1) := by
  apply dimH_image_le_sardMoreiraBound_of_finrank_le (by omega) (by omega)
  · intro x hx
    exact (hf x hx).contDiffMoreiraHolderAt (by exact_mod_cast WithTop.coe_lt_top _) 0
  · intro x hx
    have := rank_lt_of_not_surjective (hs x hx)
    omega

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.dimH_iUnion_critical_images_lt_local, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/LocalSard.lean:49-62, lib 73afa41051ce.
/-- The same strict dimension bound applies to countably many local critical images. -/
theorem dimH_iUnion_critical_images_lt_local {ι : Type*} [Countable ι]
    {f : ι → H → A} {s : ι → Set H} (hdim : finrank ℝ A ≤ finrank ℝ H)
    (hf : ∀ i x, x ∈ s i → ContDiffAt ℝ ∞ (f i) x)
    (hs : ∀ i x, x ∈ s i → ¬ Surjective (fderiv ℝ (f i) x))
    (hne : (⋃ i, f i '' s i).Nonempty) :
    dimH (⋃ i, f i '' s i) < finrank ℝ A := by
  obtain ⟨_, hy⟩ := hne
  obtain ⟨i, x, hx, _⟩ := Set.mem_iUnion.mp hy
  have hm : 0 < finrank ℝ A :=
    (Nat.zero_le _).trans_lt (rank_lt_of_not_surjective (hs i x hx))
  rw [dimH_iUnion]
  exact (iSup_le fun j => dimH_image_le_sard_bound_local hdim hm (hf j) (hs j)).trans_lt
    (sard_bound_lt hdim hm)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
