import Submission.Obl.hs304_bicomplex_column_one_obstruction.Staircase

namespace Submission.Obl.hs304_bicomplex_column_one_obstruction

open CategoryTheory

noncomputable section

variable {R : Type} [Ring R]

/-- A total-boundary family whose only nonzero positive-column output is `x`
exhibits the vertical homology class of `x` as a horizontal boundary. -/
theorem e2_boundary_of_family (K : Bicomplex R) (n : ℕ)
    (hE : ∀ s t : ℕ, t < n → Subsingleton ((verticalHomologyRow K t).homology s))
    (x : Cycles.Cycle (K.X 1) n)
    (b : ∀ s t : ℕ, s + t = n + 2 → (K.X s).X t)
    (hcol : horizontal K 1 n (b 2 n (by omega)) -
      vertical K 1 n (b 1 (n + 1) (by omega)) = x.1)
    (hrel : ∀ s t (h : s + t = n + 1), 2 ≤ s →
      horizontal K s t (b (s + 1) t (by omega)) +
        ((-1 : ℤ) ^ s) • vertical K s t (b s (t + 1) (by omega)) = 0) :
    ∃ a : (verticalHomologyRow K n).X 2,
      ((verticalHomologyRow K n).d 2 1).hom a = Cycles.toHomology (K.X 1) n x := by
  have hb := staircase_of_total_family K n b hrel 2 n (by omega) (by omega)
  obtain ⟨a, ha⟩ := staircase_cycle K n hE 2 n (by omega) (b 2 n (by omega)) hb
  refine ⟨Cycles.toHomology (K.X 2) n a, ?_⟩
  change (HomologicalComplex.homologyMap (K.d 2 1) n).hom
    (Cycles.toHomology (K.X 2) n a) = _
  rw [Cycles.naturality]
  apply (Cycles.toHomology_eq_iff _ _ _ _).mpr
  refine ⟨b 1 (n + 1) (by omega), ?_⟩
  simp only [Cycles.map_val]
  change vertical K 1 n (b 1 (n + 1) _) = horizontal K 1 n a.1 - x.1
  change horizontal K 1 n a.1 = horizontal K 1 n (b 2 n _) at ha
  rw [ha, ← hcol]
  exact (sub_sub_cancel _ _).symm

/-- To annihilate E2 in column one it suffices to lift every representative
whose horizontal image is a vertical boundary to a horizontal homology boundary. -/
theorem e2_vanishing_of_boundary_lifts (K : Bicomplex R) (n : ℕ)
    (hlift : ∀ x : Cycles.Cycle (K.X 1) n,
      (∃ y : (K.X 0).X (n + 1), vertical K 0 n y = horizontal K 0 n x.1) →
      ∃ a : (verticalHomologyRow K n).X 2,
        ((verticalHomologyRow K n).d 2 1).hom a = Cycles.toHomology (K.X 1) n x) :
    Subsingleton ((verticalHomologyRow K n).homology 1) := by
  apply Cycles.subsingleton_of_boundaries _ 1
  intro z
  obtain ⟨x, hx⟩ := Cycles.toHomology_surjective (K.X 1) n z.1
  have hz := Cycles.condition (verticalHomologyRow K n) 1 z
  change (HomologicalComplex.homologyMap (K.d 1 0) n).hom z.1 = 0 at hz
  rw [← hx, Cycles.naturality] at hz
  have hy : ∃ y : (K.X 0).X (n + 1), vertical K 0 n y = horizontal K 0 n x.1 := by
    simpa only [Cycles.map_val] using (Cycles.toHomology_eq_zero_iff _ _ _).mp hz
  obtain ⟨a, ha⟩ := hlift x hy
  exact ⟨a, ha.trans hx⟩

end

end Submission.Obl.hs304_bicomplex_column_one_obstruction
