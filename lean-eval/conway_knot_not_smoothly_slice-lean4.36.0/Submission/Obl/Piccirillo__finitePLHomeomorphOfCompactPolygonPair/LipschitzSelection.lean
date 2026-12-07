import Mathlib
import ChallengeDeps

open Set Filter LeanEval.KnotTheory
open scoped Topology NNReal

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

/-- A continuous selection from finitely many Lipschitz functions on Euclidean
space has the same uniform Lipschitz bound as its candidates. -/
theorem lipschitz_selection {E : Type*} [PseudoMetricSpace E] [T2Space E]
    {ι : Type*} [Finite ι] (f : R3 → E) (hf : Continuous f) (g : ι → R3 → E) (C : ℝ≥0)
    (hg : ∀ i, LipschitzWith C (g i)) (hsel : ∀ x, ∃ i, f x = g i x) : LipschitzWith C f := by
  have hlocal (x : R3) : ∀ᶠ y in 𝓝 x, dist (f y) (f x) ≤ C * dist y x := by
    have hnear (i : ι) : ∀ᶠ y in 𝓝 x, f y = g i y → f x = g i x := by
      by_cases hi : f x = g i x
      · exact Eventually.of_forall (fun _ _ => hi)
      · have hne : ∀ᶠ y in 𝓝 x, f y ≠ g i y := (isOpen_ne_fun hf (hg i).continuous).mem_nhds hi
        exact hne.mono fun _ hy he => (hy he).elim
    filter_upwards [eventually_all.mpr hnear] with y hy
    obtain ⟨i, hi⟩ := hsel y
    rw [hy i hi, hi]
    exact (hg i).dist_le_mul y x
  apply LipschitzWith.of_dist_le_mul
  intro y x
  let l := AffineMap.lineMap (k := ℝ) x y
  let s := {t : ℝ | dist (f (l t)) (f x) ≤ (C : ℝ) * t * dist x y}
  have hl : Continuous l := l.continuous_of_finiteDimensional
  have hclosed : IsClosed s := isClosed_le ((hf.comp hl).dist continuous_const)
    ((continuous_const.mul continuous_id).mul continuous_const)
  have h0 : (0 : ℝ) ∈ s := by simp [s, l]
  have hsub := (hclosed.inter (isClosed_Icc (a := (0 : ℝ)) (b := 1))).Icc_subset_of_forall_mem_nhdsWithin h0 (by
    intro t ht
    have ht0 : dist (f (l t)) (f x) ≤ (C : ℝ) * t * dist x y := ht.1
    have hnear := (hl.continuousAt (x := t)).tendsto.eventually (hlocal (l t))
    filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with u hu htu
    change dist (f (l u)) (f x) ≤ (C : ℝ) * u * dist x y
    have hdist : dist (l u) (l t) = (u - t) * dist x y := by
      rw [dist_lineMap_lineMap, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_of_lt htu))]
    calc
      dist (f (l u)) (f x) ≤ dist (f (l u)) (f (l t)) + dist (f (l t)) (f x) := dist_triangle ..
      _ ≤ C * dist (l u) (l t) + (C : ℝ) * t * dist x y := add_le_add hu ht0
      _ = (C : ℝ) * u * dist x y := by rw [hdist]; ring)
  simpa [s, l, dist_comm x y] using (hsub (right_mem_Icc.mpr zero_le_one))

/-- Finite affine formulas give a Lipschitz constant even when the pieces
on which they apply are specified only pointwise. -/
theorem lipschitz_of_affine_formulas {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : R3 → E) (hf : Continuous f) (F : Finset (R3 →ᵃ[ℝ] E))
    (hsel : ∀ x, ∃ A ∈ F, f x = A x) : ∃ C : ℝ≥0, LipschitzWith C f := by
  classical
  choose k hk using fun A : F => A.val.lipschitzWith_of_finiteDimensional (𝕜 := ℝ)
  let C := Finset.univ.sup k
  refine ⟨C, lipschitz_selection f hf (fun A : F => A.val) C
    (fun A => (hk A).weaken (Finset.le_sup (Finset.mem_univ A))) ?_⟩
  intro x
  obtain ⟨A,hA,hx⟩ := hsel x
  exact ⟨⟨A,hA⟩,hx⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
