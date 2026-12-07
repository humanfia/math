/-
Adapted from this LOT tree, o078, branch x0518, commit 8af322e04b402c7050d3c81763d9a8a11308f1e6.
Source: Submission/Obl/br3_rw_subcritical_step/HeavyCellSelection.lean.
The source file and its own attribution comments are retained below,
with its local module and namespace names changed for o162.
-/
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.Fragmentation

/-!
# Heavy cells without an original regularity assumption

One dyadic population level is selected in each source fiber, followed by
one common level across the sources. This costs the number of levels in
the point population and twice that number in the fiber population. The
accepted one-set dyadic pruning theorem supplies the only regularization.
-/

namespace Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

/-- Arbitrary equally sized fibers admit common heavy cell populations
and a common positive number of monochromatic cells. Original regularity
of the fibers in any grid is unnecessary. -/
theorem common_heavy_cells {I X B : Type*} [DecidableEq B]
    (P : Finset I) (T : I → Finset X) (cell : X → B)
    (m D q : ℕ) (hP : P.Nonempty) (hm : 0 < m) (hq : 0 < q)
    (hbound : m ≤ 2 ^ D) (hcard : ∀ x ∈ P, (T x).card = m)
    (color : B → Fin q) :
    ∃ (Q : Finset I) (n μ : ℕ) (S : I → Finset B),
      Q ⊆ P ∧ Q.Nonempty ∧ P.card ≤ (D + 1) * Q.card ∧
      0 < n ∧ 0 < μ ∧
      (m : ℝ) ≤ (2 * ((D : ℝ) + 1) * q) * n * μ ∧
      ∀ x ∈ Q, S x ⊆ (T x).image cell ∧ (S x).card = n ∧
        ∃ c : Fin q, ∀ b ∈ S x,
          color b = c ∧ μ ≤ ((T x).filter (fun l => cell l = b)).card := by
  classical
  have hex : ∀ x ∈ P, ∃ (U : Finset X) (j : Fin (D + 1)),
      U ⊆ T x ∧ U.Nonempty ∧
      (T x).card ≤ (2 * (D + 1)) * U.card ∧
      ∀ l ∈ U, (U.filter (fun z => cell z = cell l)).card = 2 ^ j.val := by
    intro x hx
    apply Submission.Obl.br3_rw_regularize.prune_fibers (T x) cell D
    · apply Finset.card_pos.mp
      rw [hcard x hx]
      exact hm
    · intro l hl
      exact (Finset.card_filter_le _ _).trans ((hcard x hx).trans_le hbound)
  choose! U j hUT hU hUcard hUmass using hex
  obtain ⟨x₀, hx₀, hlarge⟩ := Submission.Obl.br3_rw_regularize.large_fiber P j hP
  let Q := P.filter (fun x => j x = j x₀)
  have hQP : Q ⊆ P := Finset.filter_subset _ _
  have hQ : Q.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, rfl⟩⟩
  have hQcard : P.card ≤ (D + 1) * Q.card := by
    have hlevels : (P.image j).card ≤ D + 1 := by
      simpa only [Fintype.card_fin] using (Finset.card_le_univ (s := P.image j))
    exact hlarge.trans (Nat.mul_le_mul_right _ hlevels)
  let μ := 2 ^ (j x₀).val
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hmass : ∀ x ∈ Q, ∀ b ∈ (U x).image cell,
      ((U x).filter (fun l => cell l = b)).card = μ := by
    intro x hx b hb
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hb
    have hxj := (Finset.mem_filter.mp hx).2
    simpa only [hxj, μ] using hUmass x (hQP hx) l hl
  have hUsize : ∀ x ∈ Q, (U x).card = ((U x).image cell).card * μ :=
    fun x hx => Submission.Obl.br3_critical_sparse_of_kt.image_card_mul
      (U x) cell μ (hmass x hx)
  have hcolor : ∀ x ∈ Q, ∃ (Z : Finset B) (c : Fin q),
      Z ⊆ (U x).image cell ∧ Z.Nonempty ∧
      ((U x).image cell).card ≤ q * Z.card ∧ ∀ b ∈ Z, color b = c :=
    fun x hx => colored_cell_subset hq ((U x).image cell) ((hU x (hQP hx)).image cell) color
  choose! Z col hZU hZ hZsize hZcolor using hcolor
  let A : ℝ := 2 * ((D : ℝ) + 1) * q * μ
  have hA : 0 < A := by dsimp [A]; positivity
  let n : ℕ := ⌈(m : ℝ) / A⌉₊
  have hnreal : (m : ℝ) / A ≤ n := Nat.le_ceil _
  have hn : 0 < n := by
    have hmr : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hh : (0 : ℝ) < n := (div_pos hmr hA).trans_le hnreal
    exact_mod_cast hh
  have hmA : (m : ℝ) ≤ A * n := by
    exact ((div_le_iff₀ hA).mp hnreal).trans_eq (mul_comm _ _)
  have hselect : ∀ x ∈ Q, ∃ S ⊆ Z x, S.card = n := by
    intro x hx
    have hpop : m ≤ (2 * (D + 1) * q * μ) * (Z x).card := by
      calc
        m = (T x).card := (hcard x (hQP hx)).symm
        _ ≤ (2 * (D + 1)) * (U x).card := hUcard x (hQP hx)
        _ = (2 * (D + 1)) * (((U x).image cell).card * μ) := by rw [hUsize x hx]
        _ ≤ (2 * (D + 1)) * ((q * (Z x).card) * μ) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hZsize x hx))
        _ = _ := by ring
    have hpopr : (m : ℝ) ≤ A * (Z x).card := by
      dsimp [A]
      exact_mod_cast hpop
    apply Finset.exists_subset_card_eq
    apply Nat.ceil_le.mpr
    exact (div_le_iff₀ hA).mpr (by simpa only [mul_comm] using hpopr)
  choose! S hSZ hScard using hselect
  refine ⟨Q, n, μ, S, hQP, hQ, hQcard, hn, hμ, ?_, ?_⟩
  · dsimp [A] at hmA
    nlinarith
  · intro x hx
    refine ⟨(hSZ x hx).trans ((hZU x hx).trans (Finset.image_subset_image (hUT x (hQP hx)))),
      hScard x hx, col x hx, ?_⟩
    intro b hb
    have hbZ := hSZ x hx hb
    have hbU := hZU x hx hbZ
    refine ⟨hZcolor x hx b hbZ, ?_⟩
    rw [← hmass x hx b hbU]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (hUT x (hQP hx)))

end Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
