-- Adapted from LOT tree oai_304_hilbert_smith, obligation o194, session x0692,
-- commit 82d9ccc9b6cdf264ed30d48474226111fc67ce75, file Submission/Obl/hs304_geometric_pole_rows/SemialgebraicSource/SourceModels/PolyhedralGauge.lean.
-- Earlier source attribution is preserved below.
-- Adapted from this LOT tree oai_304_hilbert_smith, obligation o173, session x0756,
-- commit db2b3e7, file Submission/Obl/hs304_semialgebraic_sphere_comparison/SourceModels/PolyhedralGauge.lean.
-- Existing source credits, including x0610 source-model provenance, are retained below.
-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165, session x0610,
-- commit 7f573f3, file Submission/Obl/hs304_concrete_sphere_lattice/PolyhedralGauge.lean.
-- Original attribution comments, where present, are retained below.
import Mathlib.Analysis.Convex.Gauge
import Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels.RationalPolynomialSets

set_option autoImplicit false

namespace Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels

open Set
open scoped Pointwise

noncomputable section

variable {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℝ E]

/-- The maximum of zero and a finite family of linear functionals. The
extra zero term also handles an empty family of inequalities. -/
def polyhedralGauge (a : ι → E →ₗ[ℝ] ℝ) (x : E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Option ι => i.elim 0 (fun j => a j x))

theorem polyhedralGauge_nonneg (a : ι → E →ₗ[ℝ] ℝ) (x : E) :
    0 ≤ polyhedralGauge a x := by
  exact Finset.le_sup' (fun i : Option ι => i.elim 0 (fun j => a j x))
    (Finset.mem_univ none)

theorem le_polyhedralGauge (a : ι → E →ₗ[ℝ] ℝ) (x : E) (i : ι) :
    a i x ≤ polyhedralGauge a x := by
  exact Finset.le_sup' (fun j : Option ι => j.elim 0 (fun k => a k x))
    (Finset.mem_univ (some i))

theorem polyhedralGauge_le (a : ι → E →ₗ[ℝ] ℝ) (x : E) (r : ℝ)
    (hr : 0 ≤ r) (ha : ∀ i, a i x ≤ r) : polyhedralGauge a x ≤ r := by
  apply Finset.sup'_le
  rintro (_ | i) _
  · exact hr
  · exact ha i

/-- A positive polyhedral gauge is attained by one of the specified
linear functionals. -/
theorem polyhedralGauge_eq_functional (a : ι → E →ₗ[ℝ] ℝ) (x : E)
    (hx : 0 < polyhedralGauge a x) : ∃ i, polyhedralGauge a x = a i x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : Option ι => i.elim 0 (fun j => a j x))
  cases i with
  | none => exact False.elim ((ne_of_gt hx) hi)
  | some i => exact ⟨i, hi⟩

theorem polyhedralGauge_eq_option (a : ι → E →ₗ[ℝ] ℝ) (x : E) :
    ∃ i : Option ι, polyhedralGauge a x = i.elim 0 (fun j => a j x) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : Option ι => i.elim 0 (fun j => a j x))
  exact ⟨i, hi⟩

theorem polyhedralGauge_eq_option_iff (a : ι → E →ₗ[ℝ] ℝ) (x : E) (i : Option ι) :
    polyhedralGauge a x = i.elim 0 (fun j => a j x) ↔
      ∀ k : Option ι, k.elim 0 (fun j => a j x) ≤ i.elim 0 (fun j => a j x) := by
  constructor
  · intro h k
    rw [← h]
    exact Finset.le_sup' (fun k : Option ι => k.elim 0 (fun j => a j x))
      (Finset.mem_univ k)
  · intro h
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun k _ => h k)
    · exact Finset.le_sup' (fun k : Option ι => k.elim 0 (fun j => a j x))
        (Finset.mem_univ i)

/-- The actual Minkowski gauge of a finite intersection of normalized
closed halfspaces is the finite maximum of their linear functionals. -/
theorem gauge_halfspace_eq_polyhedralGauge (a : ι → E →ₗ[ℝ] ℝ) (x : E) :
    gauge {y : E | ∀ i, a i y ≤ 1} x = polyhedralGauge a x := by
  let S : Set E := {y | ∀ i, a i y ≤ 1}
  have hmem : ∀ r : ℝ, 0 < r → polyhedralGauge a x ≤ r → x ∈ r • S := by
    intro r hr hgr
    refine ⟨r⁻¹ • x, ?_, ?_⟩
    · intro i
      simp only [map_smul, smul_eq_mul]
      rw [inv_mul_le_iff₀ hr, mul_one]
      exact (le_polyhedralGauge a x i).trans hgr
    · simp only [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hnonneg := polyhedralGauge_nonneg a x
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    exact gauge_le_of_mem (add_pos_of_nonneg_of_pos hnonneg hε).le
      (hmem _ (add_pos_of_nonneg_of_pos hnonneg hε) (le_add_of_nonneg_right hε.le))
  · apply le_csInf
    · exact ⟨polyhedralGauge a x + 1,
        add_pos_of_nonneg_of_pos hnonneg zero_lt_one,
        hmem _ (add_pos_of_nonneg_of_pos hnonneg zero_lt_one) (by linarith)⟩
    · rintro r ⟨hr, y, hy, rfl⟩
      apply polyhedralGauge_le a _ r hr.le
      intro i
      rw [map_smul, smul_eq_mul]
      exact (mul_le_mul_of_nonneg_left (hy i) hr.le).trans_eq (mul_one r)

/-- The region on which one linear functional attains the actual finite
maximum is a literal Boolean-polynomial set. -/
theorem polynomialSet_polyhedralGauge_eq {n : ℕ}
    (a : ι → (Fin n → ℝ) →ₗ[ℝ] ℝ) (i : Option ι) :
    Submission.Lib.HS304SphereWittInputs.PolynomialSet (Fin n)
      {x | polyhedralGauge a x = i.elim 0 (fun j => a j x)} := by
  let b : Option ι → (Fin n → ℝ) →ₗ[ℝ] ℝ := fun i => i.elim 0 a
  choose p hp using (fun i : Option ι =>
    Submission.Obl.hs304_simplex_dual_semialgebraic_image.PolynomialSets.affine_polynomial
      (b i).toAffineMap)
  have h := Submission.Obl.hs304_simplex_dual_semialgebraic_image.PolynomialSets.all
    (fun k : Option ι => {x | 0 ≤ MvPolynomial.eval x (p i - p k)})
    (fun k => Submission.Obl.hs304_simplex_dual_semialgebraic_image.PolynomialSets.nonnegative _)
  convert h using 1
  ext x
  rw [Set.mem_ofPred_eq, polyhedralGauge_eq_option_iff]
  simp only [Set.mem_ofPred_eq, map_sub, hp, sub_nonneg]
  apply forall_congr'
  intro k
  cases i <;> cases k <;> rfl

end

end Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels
