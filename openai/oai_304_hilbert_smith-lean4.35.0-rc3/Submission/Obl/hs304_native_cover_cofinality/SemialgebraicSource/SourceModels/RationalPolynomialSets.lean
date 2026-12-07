-- Adapted from LOT tree oai_304_hilbert_smith, obligation o194, session x0692,
-- commit 82d9ccc9b6cdf264ed30d48474226111fc67ce75, file Submission/Obl/hs304_geometric_pole_rows/SemialgebraicSource/SourceModels/RationalPolynomialSets.lean.
-- Earlier source attribution is preserved below.
-- Adapted from this LOT tree oai_304_hilbert_smith, obligation o173, session x0756,
-- commit db2b3e7, file Submission/Obl/hs304_semialgebraic_sphere_comparison/SourceModels/RationalPolynomialSets.lean.
-- Existing source credits, including x0610 source-model provenance, are retained below.
-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165, session x0610,
-- commit 7f573f3, file Submission/Obl/hs304_concrete_sphere_lattice/RationalPolynomialSets.lean.
-- Original attribution comments, where present, are retained below.
import Submission.Obl.hs304_simplex_dual_semialgebraic_image.PolynomialSets

set_option autoImplicit false

namespace Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels

open Set MvPolynomial
open Submission.Lib.HS304SphereWittInputs

noncomputable section

/-- A polynomial evaluated at coordinates with one common denominator can
be cleared by one power of that denominator. -/
theorem polynomial_clear_common_denominator {ι κ : Type}
    (a : ι → MvPolynomial κ ℝ) (d : MvPolynomial κ ℝ) (p : MvPolynomial ι ℝ) :
    ∃ (q : MvPolynomial κ ℝ) (n : ℕ), ∀ x : κ → ℝ, MvPolynomial.eval x d ≠ 0 →
      MvPolynomial.eval x q = MvPolynomial.eval x d ^ n *
        MvPolynomial.eval (fun i => MvPolynomial.eval x (a i) / MvPolynomial.eval x d) p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨C c, 0, by intros; simp⟩
  | add p p' hp hp' =>
      obtain ⟨q, n, hq⟩ := hp
      obtain ⟨q', n', hq'⟩ := hp'
      refine ⟨d ^ n' * q + d ^ n * q', n + n', ?_⟩
      intro x hx
      simp only [map_add, map_mul, map_pow, hq x hx, hq' x hx, pow_add]
      ring
  | mul_X p i hp =>
      obtain ⟨q, n, hq⟩ := hp
      refine ⟨q * a i, n + 1, ?_⟩
      intro x hx
      simp only [map_mul, hq x hx, MvPolynomial.eval_X, pow_succ]
      field_simp

/-- The literal Boolean-polynomial predicates are closed under rational
coordinate substitution on the open set where the common denominator is
positive. This does not use any projection theorem. -/
theorem polynomialSet_rational_preimage {ι κ : Type}
    (a : ι → MvPolynomial κ ℝ) (d : MvPolynomial κ ℝ)
    {s : Set (ι → ℝ)} (hs : PolynomialSet ι s) :
    PolynomialSet κ {x | 0 < MvPolynomial.eval x d ∧
      (fun i => MvPolynomial.eval x (a i) / MvPolynomial.eval x d) ∈ s} := by
  induction hs with
  | positive p =>
      obtain ⟨q, n, hq⟩ := polynomial_clear_common_denominator a d p
      convert (PolynomialSet.positive d).inter (PolynomialSet.positive q) using 1
      ext x
      change (0 < MvPolynomial.eval x d ∧
        0 < MvPolynomial.eval (fun i => MvPolynomial.eval x (a i) / MvPolynomial.eval x d) p) ↔
        (0 < MvPolynomial.eval x d ∧ 0 < MvPolynomial.eval x q)
      constructor
      · rintro ⟨hd, hp⟩
        exact ⟨hd, (hq x hd.ne').symm ▸ mul_pos (pow_pos hd n) hp⟩
      · rintro ⟨hd, hp⟩
        rw [hq x hd.ne'] at hp
        exact ⟨hd, (mul_pos_iff_of_pos_left (pow_pos hd n)).mp hp⟩
  | compl hs ih =>
      convert (PolynomialSet.positive d).inter ih.compl using 1
      ext x
      simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
      tauto
  | inter hs ht ihs iht =>
      convert ihs.inter iht using 1
      ext x
      simp only [mem_ofPred_eq, mem_inter_iff]
      tauto
  | union hs ht ihs iht =>
      convert ihs.union iht using 1
      ext x
      simp only [mem_ofPred_eq, mem_union]
      tauto

end

end Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels
