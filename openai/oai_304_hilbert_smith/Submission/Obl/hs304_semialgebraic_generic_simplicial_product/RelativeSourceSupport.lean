import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.ContinuousZeroStatus
import Mathlib

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

noncomputable section

/-- On an arbitrary continuously parameterized base, discard source-monomial
coefficients which vanish throughout a smaller nonempty open. Every remaining
coefficient is then nonzero at every parameter. The specialization is unchanged.
No openness or density assumption on the image of the parameter map is needed. -/
theorem exists_open_source_support_nonvanishing
    {B σ κ : Type*} [TopologicalSpace B]
    (p : MvPolynomial σ (MvPolynomial κ ℝ))
    (u : B → (κ → ℝ)) (hu : Continuous u)
    (V : TopologicalSpace.Opens B) (hV : (V : Set B).Nonempty) :
    ∃ W : TopologicalSpace.Opens B, W ≤ V ∧ (W : Set B).Nonempty ∧
      ∃ q : MvPolynomial σ (MvPolynomial κ ℝ),
        (∀ w : W, MvPolynomial.map (MvPolynomial.eval (u w.val)) q =
          MvPolynomial.map (MvPolynomial.eval (u w.val)) p) ∧
        ∀ (w : W) (v : σ →₀ ℕ), v ∈ q.support →
          MvPolynomial.eval (u w.val) (q.coeff v) ≠ 0 := by
  classical
  let e := (Fintype.equivFin p.support).symm
  let g : Fin (Fintype.card p.support) → C(B, ℝ) := fun i =>
    ⟨fun b => MvPolynomial.eval (u b) (p.coeff (e i).val),
      (p.coeff (e i).val).continuous_eval.comp hu⟩
  obtain ⟨W, hWV, hW, hstatus⟩ := exists_open_constant_zero_status _ g V hV
  have hstat (v : σ →₀ ℕ) (hv : v ∈ p.support) :
      (∀ w : W, MvPolynomial.eval (u w.val) (p.coeff v) = 0) ∨
      (∀ w : W, MvPolynomial.eval (u w.val) (p.coeff v) ≠ 0) := by
    have hs := hstatus (Fintype.equivFin p.support ⟨v, hv⟩)
    simp only [g, e, Equiv.symm_apply_apply, ContinuousMap.coe_mk] at hs
    exact hs.imp (fun hz w => hz w.val w.property) (fun hn w => hn w.val w.property)
  let J := p.support.filter fun v =>
    ∀ w : W, MvPolynomial.eval (u w.val) (p.coeff v) ≠ 0
  let q : MvPolynomial σ (MvPolynomial κ ℝ) :=
    ∑ v ∈ J, MvPolynomial.monomial v (p.coeff v)
  have hqcoeff (v : σ →₀ ℕ) : q.coeff v = if v ∈ J then p.coeff v else 0 := by
    simp [q, MvPolynomial.coeff_monomial]
  refine ⟨W, hWV, hW, q, ?_, ?_⟩
  · intro w
    ext v
    simp only [MvPolynomial.coeff_map]
    rw [hqcoeff]
    by_cases hv : v ∈ J
    · simp only [hv, ite_true]
    · rw [ite_eq_right hv, map_zero]
      by_cases hvS : v ∈ p.support
      · rcases hstat v hvS with hz | hn
        · exact (hz w).symm
        · exact (hv (Finset.mem_filter.mpr ⟨hvS, hn⟩)).elim
      · have hvzero : p.coeff v = 0 := by
          simpa only [MvPolynomial.mem_support_iff, not_not] using hvS
        simp only [hvzero, map_zero]
  · intro w v hv
    have hvJ : v ∈ J := by
      by_contra hh
      exact (MvPolynomial.mem_support_iff.mp hv) (by rw [hqcoeff, ite_eq_right hh])
    rw [hqcoeff, ite_eq_left hvJ]
    exact (Finset.mem_filter.mp hvJ).2 w

end
end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
