-- Adapted from LOT tree oai_304_hilbert_smith, obligation o194, session x0692,
-- commit 82d9ccc9b6cdf264ed30d48474226111fc67ce75, file Submission/Obl/hs304_geometric_pole_rows/SemialgebraicSource/SourceModels/PolyhedralRescale.lean.
-- Earlier source attribution is preserved below.
-- Adapted from this LOT tree oai_304_hilbert_smith, obligation o173, session x0756,
-- commit db2b3e7, file Submission/Obl/hs304_semialgebraic_sphere_comparison/SourceModels/PolyhedralRescale.lean.
-- Existing source credits, including x0610 source-model provenance, are retained below.
-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165, session x0610,
-- commit 7f573f3, file Submission/Obl/hs304_concrete_sphere_lattice/PolyhedralRescale.lean.
-- Original attribution comments, where present, are retained below.
import Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels.PolyhedralGauge

set_option autoImplicit false

namespace Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels

open Set MvPolynomial
open Submission.Lib.HS304SphereWittInputs
open Submission.Obl.hs304_simplex_dual_semialgebraic_image

noncomputable section

variable {ι κ σ : Type} [Fintype ι] [Fintype κ] {n : ℕ}

/-- Rescale the source coordinates by a ratio of finite halfspace gauges,
while retaining all target coordinates in a graph formula. -/
def polyhedralRescaleLeft (a : ι → (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (b : κ → (Fin n → ℝ) →ₗ[ℝ] ℝ) (x : (Fin n ⊕ σ) → ℝ) : (Fin n ⊕ σ) → ℝ :=
  Sum.elim
    (fun k => (polyhedralGauge a (fun k => x (Sum.inl k)) /
      polyhedralGauge b (fun k => x (Sum.inl k))) * x (Sum.inl k))
    (fun k => x (Sum.inr k))

/-- Source rescaling by normalized polyhedral gauges preserves the literal
Boolean-polynomial graph formulas wherever the denominator is positive. -/
theorem polynomialSet_polyhedralRescaleLeft_preimage_positive
    (a : ι → (Fin n → ℝ) →ₗ[ℝ] ℝ) (b : κ → (Fin n → ℝ) →ₗ[ℝ] ℝ)
    {s : Set ((Fin n ⊕ σ) → ℝ)} (hs : PolynomialSet (Fin n ⊕ σ) s) :
    PolynomialSet (Fin n ⊕ σ) {x | 0 < polyhedralGauge b (fun k => x (Sum.inl k)) ∧
      polyhedralRescaleLeft a b x ∈ s} := by
  classical
  let a' : Option ι → (Fin n → ℝ) →ₗ[ℝ] ℝ := fun i => i.elim 0 a
  let b' : Option κ → (Fin n → ℝ) →ₗ[ℝ] ℝ := fun i => i.elim 0 b
  choose p hp using (fun i : Option ι => PolynomialSets.affine_polynomial (a' i).toAffineMap)
  choose q hq using (fun i : Option κ => PolynomialSets.affine_polynomial (b' i).toAffineMap)
  let P : Option ι → MvPolynomial (Fin n ⊕ σ) ℝ := fun i => MvPolynomial.rename Sum.inl (p i)
  let Q : Option κ → MvPolynomial (Fin n ⊕ σ) ℝ := fun i => MvPolynomial.rename Sum.inl (q i)
  have hP : ∀ i x, MvPolynomial.eval x (P i) = (a' i) (fun k => x (Sum.inl k)) := by
    intro i x
    simpa only [P, MvPolynomial.eval_rename, Function.comp_def,
      LinearMap.coe_toAffineMap] using hp i (fun k => x (Sum.inl k))
  have hQ : ∀ i x, MvPolynomial.eval x (Q i) = (b' i) (fun k => x (Sum.inl k)) := by
    intro i x
    simpa only [Q, MvPolynomial.eval_rename, Function.comp_def,
      LinearMap.coe_toAffineMap] using hq i (fun k => x (Sum.inl k))
  let num : Option ι × Option κ → (Fin n ⊕ σ) → MvPolynomial (Fin n ⊕ σ) ℝ :=
    fun ij => Sum.elim (fun k => P ij.1 * X (Sum.inl k)) (fun k => Q ij.2 * X (Sum.inr k))
  let piece (ij : Option ι × Option κ) : Set ((Fin n ⊕ σ) → ℝ) :=
    {x | polyhedralGauge a (fun k => x (Sum.inl k)) = (a' ij.1) (fun k => x (Sum.inl k))} ∩
    ({x | polyhedralGauge b (fun k => x (Sum.inl k)) = (b' ij.2) (fun k => x (Sum.inl k))} ∩
      {x | 0 < MvPolynomial.eval x (Q ij.2) ∧
        (fun k => MvPolynomial.eval x (num ij k) / MvPolynomial.eval x (Q ij.2)) ∈ s})
  have hp_piece : ∀ ij, PolynomialSet (Fin n ⊕ σ) (piece ij) := by
    intro ij
    convert (PolynomialSets.coordinate_preimage Sum.inl (polynomialSet_polyhedralGauge_eq a ij.1)).inter
      ((PolynomialSets.coordinate_preimage Sum.inl (polynomialSet_polyhedralGauge_eq b ij.2)).inter
        (polynomialSet_rational_preimage (num ij) (Q ij.2) hs)) using 1
    ext x
    rcases ij with ⟨i, j⟩
    cases i <;> cases j <;> rfl
  have hformula : ∀ (ij : Option ι × Option κ) (x : (Fin n ⊕ σ) → ℝ),
      polyhedralGauge a (fun k => x (Sum.inl k)) = (a' ij.1) (fun k => x (Sum.inl k)) →
      polyhedralGauge b (fun k => x (Sum.inl k)) = (b' ij.2) (fun k => x (Sum.inl k)) →
      MvPolynomial.eval x (Q ij.2) ≠ 0 →
      polyhedralRescaleLeft a b x =
        (fun k => MvPolynomial.eval x (num ij k) / MvPolynomial.eval x (Q ij.2)) := by
    intro ij x ha hb hd
    funext k
    cases k with
    | inl k =>
        simp only [polyhedralRescaleLeft, Sum.elim_inl, num, map_mul, MvPolynomial.eval_X,
          hP, hQ, ha, hb]
        ring
    | inr k =>
        simp only [polyhedralRescaleLeft, Sum.elim_inr, num, map_mul, MvPolynomial.eval_X]
        field_simp
  convert PolynomialSets.exists_mem piece hp_piece using 1
  ext x
  change (0 < polyhedralGauge b (fun k => x (Sum.inl k)) ∧ polyhedralRescaleLeft a b x ∈ s) ↔
    ∃ ij, x ∈ piece ij
  constructor
  · rintro ⟨hb, hx⟩
    obtain ⟨i, hi⟩ := polyhedralGauge_eq_option a (fun k => x (Sum.inl k))
    obtain ⟨j, hj⟩ := polyhedralGauge_eq_option b (fun k => x (Sum.inl k))
    have hi' : polyhedralGauge a (fun k => x (Sum.inl k)) = (a' i) (fun k => x (Sum.inl k)) := by
      cases i <;> exact hi
    have hj' : polyhedralGauge b (fun k => x (Sum.inl k)) = (b' j) (fun k => x (Sum.inl k)) := by
      cases j <;> exact hj
    have hd : 0 < MvPolynomial.eval x (Q j) := by rw [hQ, ← hj']; exact hb
    exact ⟨(i, j), hi', hj', hd, (hformula (i, j) x hi' hj' hd.ne') ▸ hx⟩
  · rintro ⟨ij, ha, hb, hd, hx⟩
    refine ⟨?_, (hformula ij x ha hb hd.ne').symm ▸ hx⟩
    rw [hb, ← hQ]
    exact hd

/-- The zero-denominator piece is polynomial as well: the source coordinates
are all sent to zero. Thus the complete rescaling preserves every literal
Boolean-polynomial graph formula, including its degenerate piece. -/
theorem polynomialSet_polyhedralRescaleLeft_preimage
    (a : ι → (Fin n → ℝ) →ₗ[ℝ] ℝ) (b : κ → (Fin n → ℝ) →ₗ[ℝ] ℝ)
    {s : Set ((Fin n ⊕ σ) → ℝ)} (hs : PolynomialSet (Fin n ⊕ σ) s) :
    PolynomialSet (Fin n ⊕ σ) ((polyhedralRescaleLeft a b) ⁻¹' s) := by
  let z : (Fin n ⊕ σ) → MvPolynomial (Fin n ⊕ σ) ℝ :=
    Sum.elim (fun _ => 0) (fun k => X (Sum.inr k))
  have hzero : PolynomialSet (Fin n ⊕ σ)
      {x | polyhedralGauge b (fun k => x (Sum.inl k)) = 0} :=
    PolynomialSets.coordinate_preimage Sum.inl (polynomialSet_polyhedralGauge_eq b none)
  have hz : PolynomialSet (Fin n ⊕ σ)
      ((fun x k => MvPolynomial.eval x (z k)) ⁻¹' s) := PolynomialSets.preimage z hs
  convert (polynomialSet_polyhedralRescaleLeft_preimage_positive a b hs).union
    (hzero.inter hz) using 1
  ext x
  have hformula : polyhedralGauge b (fun k => x (Sum.inl k)) = 0 →
      polyhedralRescaleLeft a b x = (fun k => MvPolynomial.eval x (z k)) := by
    intro hb
    funext k
    cases k <;> simp [polyhedralRescaleLeft, hb, z]
  change polyhedralRescaleLeft a b x ∈ s ↔
    (0 < polyhedralGauge b (fun k => x (Sum.inl k)) ∧ polyhedralRescaleLeft a b x ∈ s) ∨
    (polyhedralGauge b (fun k => x (Sum.inl k)) = 0 ∧
      (fun k => MvPolynomial.eval x (z k)) ∈ s)
  constructor
  · intro hx
    rcases (polyhedralGauge_nonneg b (fun k => x (Sum.inl k))).eq_or_lt with hb | hb
    · exact Or.inr ⟨hb.symm, hformula hb.symm ▸ hx⟩
    · exact Or.inl ⟨hb, hx⟩
  · rintro (⟨_, hx⟩ | ⟨hb, hx⟩)
    · exact hx
    · exact (hformula hb).symm ▸ hx

end

end Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels
